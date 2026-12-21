// The lighting is fixed in camera space. Render one sphere for each tint
// once, then hand the transparent sprite sheet to the drawing thread.
function render(cell, palette) {
  const sheet = new OffscreenCanvas(cell * palette.length, cell);
  const gl = sheet.getContext('webgl2', {alpha: true, antialias: false});
  if (!gl || gl.getParameter(gl.ALIASED_POINT_SIZE_RANGE)[1] < cell) return null;

  function shader(type, text) {
    const s = gl.createShader(type);
    gl.shaderSource(s, text);
    gl.compileShader(s);
    if (!gl.getShaderParameter(s, gl.COMPILE_STATUS)) throw Error(gl.getShaderInfoLog(s));
    return s;
  }
  const program = gl.createProgram();
  gl.attachShader(program, shader(gl.VERTEX_SHADER, `#version 300 es
    layout(location=0) in vec3 center;
    layout(location=1) in vec3 tint;
    out vec3 color;
    void main(){
      gl_Position=vec4(center.xy,0.,1.);
      gl_PointSize=center.z;
      color=tint;
    }`));
  gl.attachShader(program, shader(gl.FRAGMENT_SHADER, `#version 300 es
    precision highp float;
    in vec3 color;
    out vec4 pixel;
    void main(){
      vec2 xy=2.*gl_PointCoord-1.;
      float d=dot(xy,xy);
      float edge=max(.01, fwidth(d));
      vec3 normal=vec3(xy,sqrt(max(0.,1.-d)));
      vec3 light=normalize(vec3(-.4,-.6,.8));
      float diffuse=max(0.,dot(light,normal));
      float shine=pow(max(0.,dot(normal,normalize(light+vec3(0.,0.,1.)))),18.);
      float alpha=1.-smoothstep(1.-edge,1.,d);
      vec3 base=color*(.29+.75*diffuse)+.55*shine+.3*pow(1.-normal.z,3.);
      pixel=vec4(base*alpha,alpha);
    }`));
  gl.linkProgram(program);
  if (!gl.getProgramParameter(program, gl.LINK_STATUS)) throw Error(gl.getProgramInfoLog(program));
  gl.useProgram(program);
  gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer());
  for (let i = 0; i < 2; i++) {
    gl.enableVertexAttribArray(i);
    gl.vertexAttribPointer(i, 3, gl.FLOAT, false, 24, i * 12);
  }
  const points = palette.flatMap((rgb, i) =>
    [(2*i + 1)/palette.length - 1, 0, cell, ...rgb.map(c => c/255)]);
  gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(points), gl.STATIC_DRAW);
  gl.drawArrays(gl.POINTS, 0, palette.length);
  if (gl.isContextLost() || gl.getError() !== gl.NO_ERROR) return null;
  const image = sheet.transferToImageBitmap();
  if (gl.isContextLost()) {
    image.close();
    return null;
  }
  return image;
}

self.onmessage = ({data}) => {
  try {
    const image = render(data.cell, data.palette);
    if (image) return self.postMessage(image, [image]);
  } catch {
    // Some browsers support workers but cannot compile or transfer WebGL.
  }
  self.postMessage(null);
};
