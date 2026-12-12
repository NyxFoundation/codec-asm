import CodecAsm.Tests.Buffer
import CodecAsm.Tests.AsmCodec
import CodecAsm.Tests.Codec

def main : IO Unit := do
  CodecAsm.Tests.Buffer.run
  CodecAsm.Tests.AsmCodec.run
  CodecAsm.Tests.Codec.run
  IO.println "\nPASS: codec-asm test suite (model, codec, buffer and ISA-model checks)"
