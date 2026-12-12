// Optional transcript driver. No third-party packages.
import { readFileSync, readdirSync } from 'node:fs'
import { createHash } from 'node:crypto'
import { spawnSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'

process.chdir(fileURLToPath(new URL('.',import.meta.url)))
function run(cmd, ...args) {
  console.log('$ ' + [cmd, ...args].join(' '))
  const r = spawnSync(cmd, args, {encoding:'utf8', maxBuffer:32*1024*1024})
  if (r.error) throw r.error
  if (r.stdout) console.log(r.stdout.trimEnd())
  if (r.stderr) console.log(r.stderr.trimEnd())
  console.log('exit ' + r.status)
  if (r.status !== 0) throw Error('command failed')
  return r.stdout
}
const files = ['Palintiples.lean', ...readdirSync('Palintiples').filter(s=>s.endsWith('.lean')).sort().map(s=>'Palintiples/'+s)]
let priv=0, pub=0
console.log('SHA-256 of proof and verification inputs in LF format')
for(const f of [...files,'Audit.lean','lean-toolchain','lakefile.toml','lake-manifest.json','verify.mjs']) {
  const data = readFileSync(f,'utf8').replaceAll('\r\n','\n')
  console.log(createHash('sha256').update(data).digest('hex')+'  '+f)
  if(!f.endsWith('.lean')) continue
  if(/\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern|trustCompiler|ofReduceBool|ofReduceNat)\b/.test(data)) throw Error('unexpected token in '+f)
  if(f==='Audit.lean') continue
  priv += (data.match(/^private theorem /gm)||[]).length
  pub += (data.match(/^theorem /gm)||[]).length
}
console.log('Modules '+files.length+', explicit theorem declarations '+pub+' public and '+priv+' private. Source scan passed.')
const v = run('lean','--version')
if(!v.includes('version 4.36.0,')) throw Error('check lean-toolchain')
run('lake','--version')
run('lake','build')
const a = run('lake','env','lean','-DwarningAsError=true','Audit.lean')
if(!a.includes('project declarations checked')) throw Error('audit incomplete')
const check=run('lake','env','leanchecker','--fresh','-v','Palintiples')
if(!check.includes('replaying Palintiples with --fresh')) throw Error('missing replay')
console.log('PASS build, axiom allowlist and fresh kernel replay')
