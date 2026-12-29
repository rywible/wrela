import WrelaCore.Core.Canonical

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.pure { name := "canonical_utf8", params := [{ name := "data", ty := (WrelaCore.Core.Canonical.CanonType.seq WrelaCore.Core.Canonical.CanonType.u8 0 1024) }], retTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "i" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "data")]) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "data") (WrelaCore.Core.Canonical.CanonExpr.var "i")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 255))), accept := (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "i" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "data")]) (WrelaCore.Core.Canonical.CanonExpr.letE "b" (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "data") (WrelaCore.Core.Canonical.CanonExpr.var "i")) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "b") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 127)) (WrelaCore.Core.Canonical.CanonExpr.boolLit true) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "b") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 191)) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.letE "p1" (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "data") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "p1") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 194)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "p1") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 244))) (WrelaCore.Core.Canonical.CanonExpr.boolLit true) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "p1") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 128)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "p1") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 191))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2))) (WrelaCore.Core.Canonical.CanonExpr.letE "p2" (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "data") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2))) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "p2") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 224)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "p2") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 244))) (WrelaCore.Core.Canonical.CanonExpr.boolLit true) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "p2") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 128)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "p2") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 191))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 3))) (WrelaCore.Core.Canonical.CanonExpr.letE "p3" (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "data") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 3))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "p3") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 240)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "p3") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 244)))) (WrelaCore.Core.Canonical.CanonExpr.boolLit false)))) (WrelaCore.Core.Canonical.CanonExpr.boolLit false)))) (WrelaCore.Core.Canonical.CanonExpr.boolLit false)) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "b") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 193)) (WrelaCore.Core.Canonical.CanonExpr.boolLit false) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "b") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 223)) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "data")])) (WrelaCore.Core.Canonical.CanonExpr.letE "b1" (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "data") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "b1") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 128)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "b1") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 191))) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "data")])) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.or (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "data") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2))) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 128)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "data") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2))) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 191))) (WrelaCore.Core.Canonical.CanonExpr.boolLit true)))) (WrelaCore.Core.Canonical.CanonExpr.boolLit false)) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "b") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 239)) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "data")])) (WrelaCore.Core.Canonical.CanonExpr.letE "b1" (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "data") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))) (WrelaCore.Core.Canonical.CanonExpr.letE "b2" (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "data") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "b1") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 128)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "b1") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 191))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "b2") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 128)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "b2") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 191))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "b") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 224)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "b1") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 160)) (WrelaCore.Core.Canonical.CanonExpr.boolLit true)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "b") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 237)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "b1") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 159)) (WrelaCore.Core.Canonical.CanonExpr.boolLit true)) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 3)) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "data")])) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.or (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "data") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 3))) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 128)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "data") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 3))) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 191))) (WrelaCore.Core.Canonical.CanonExpr.boolLit true)))))))) (WrelaCore.Core.Canonical.CanonExpr.boolLit false)) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "b") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 244)) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 3)) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "data")])) (WrelaCore.Core.Canonical.CanonExpr.letE "b1" (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "data") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))) (WrelaCore.Core.Canonical.CanonExpr.letE "b2" (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "data") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2))) (WrelaCore.Core.Canonical.CanonExpr.letE "b3" (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "data") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 3))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "b1") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 128)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "b1") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 191))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "b2") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 128)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "b2") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 191))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "b3") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 128)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "b3") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 191))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "b") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 240)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "b1") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 144)) (WrelaCore.Core.Canonical.CanonExpr.boolLit true)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "b") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 244)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "b1") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 143)) (WrelaCore.Core.Canonical.CanonExpr.boolLit true)) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4)) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "data")])) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.or (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "data") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4))) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 128)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "data") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4))) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 191))) (WrelaCore.Core.Canonical.CanonExpr.boolLit true)))))))))) (WrelaCore.Core.Canonical.CanonExpr.boolLit false)) (WrelaCore.Core.Canonical.CanonExpr.boolLit false))))))))), ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.countQ "i" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "data")]) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.or (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "data") (WrelaCore.Core.Canonical.CanonExpr.var "i")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 128)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "data") (WrelaCore.Core.Canonical.CanonExpr.var "i")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 192))))), tie := WrelaCore.Core.Canonical.CanonTiePolicy.unique }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "rv64im", stepBudget := { linNum := 24, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }, maxEffects := 0, maxMemBytes := 16384, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

def candidateWords : List (BitVec 32) :=
  [0x00000293#32, 0x00050313#32, 0x00000393#32, 0x04000793#32, 0x08000e13#32, 0x10b2f663#32, 0x00033403#32, 0x01c47a63#32, 0x00128293#32, 0x00830313#32, 0x00138393#32, 0xfe9ff06f#32, 0x0c200f13#32, 0x11e46063#32, 0x0e000f13#32, 0x03e47463#32, 0x00128f93#32, 0x0ebff863#32, 0x00833483#32, 0xf8048f13#32, 0x0eff7263#32, 0x00228293#32, 0x01030313#32, 0x00138393#32, 0xfb5ff06f#32, 0x0f000f13#32, 0x05e47a63#32, 0x00228f93#32, 0x0cbff263#32, 0x00833483#32, 0x01033603#32, 0xf8048f13#32, 0x0aff7a63#32, 0xf8060f13#32, 0x0aff7663#32, 0x0e000f13#32, 0x01e41663#32, 0x0a000f13#32, 0x09e4ee63#32, 0x0ed00f13#32, 0x01e41663#32, 0x0a000f13#32, 0x09e4f663#32, 0x00328293#32, 0x01830313#32, 0x00138393#32, 0xf5dff06f#32, 0x0f500f13#32, 0x07e47a63#32, 0x00328f93#32, 0x06bff663#32, 0x00833483#32, 0x01033603#32, 0x01833683#32, 0xf8048f13#32, 0x04ff7c63#32, 0xf8060f13#32, 0x04ff7863#32, 0xf8068f13#32, 0x04ff7463#32, 0x0f000f13#32, 0x01e41663#32, 0x09000f13#32, 0x03e4ec63#32, 0x0f400f13#32, 0x01e41663#32, 0x09000f13#32, 0x03e4f463#32, 0x00428293#32, 0x02030313#32, 0x00138393#32, 0xef9ff06f#32, 0x00083023#32, 0x00783423#32, 0x00038513#32, 0x00000593#32, 0x00008067#32, 0x00100513#32, 0x00100593#32, 0x00b83023#32, 0x00a83423#32, 0x00008067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 12, linDen := 1, logMul := 0, quadMul := 0, constVal := 24 }, mem := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 4 }, branch := { linNum := 10, linDen := 1, logMul := 0, quadMul := 0, constVal := 20 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact :
  candidateWords = [0x00000293#32, 0x00050313#32, 0x00000393#32, 0x04000793#32, 0x08000e13#32, 0x10b2f663#32, 0x00033403#32, 0x01c47a63#32, 0x00128293#32, 0x00830313#32, 0x00138393#32, 0xfe9ff06f#32, 0x0c200f13#32, 0x11e46063#32, 0x0e000f13#32, 0x03e47463#32, 0x00128f93#32, 0x0ebff863#32, 0x00833483#32, 0xf8048f13#32, 0x0eff7263#32, 0x00228293#32, 0x01030313#32, 0x00138393#32, 0xfb5ff06f#32, 0x0f000f13#32, 0x05e47a63#32, 0x00228f93#32, 0x0cbff263#32, 0x00833483#32, 0x01033603#32, 0xf8048f13#32, 0x0aff7a63#32, 0xf8060f13#32, 0x0aff7663#32, 0x0e000f13#32, 0x01e41663#32, 0x0a000f13#32, 0x09e4ee63#32, 0x0ed00f13#32, 0x01e41663#32, 0x0a000f13#32, 0x09e4f663#32, 0x00328293#32, 0x01830313#32, 0x00138393#32, 0xf5dff06f#32, 0x0f500f13#32, 0x07e47a63#32, 0x00328f93#32, 0x06bff663#32, 0x00833483#32, 0x01033603#32, 0x01833683#32, 0xf8048f13#32, 0x04ff7c63#32, 0xf8060f13#32, 0x04ff7863#32, 0xf8068f13#32, 0x04ff7463#32, 0x0f000f13#32, 0x01e41663#32, 0x09000f13#32, 0x03e4ec63#32, 0x0f400f13#32, 0x01e41663#32, 0x09000f13#32, 0x03e4f463#32, 0x00428293#32, 0x02030313#32, 0x00138393#32, 0xef9ff06f#32, 0x00083023#32, 0x00783423#32, 0x00038513#32, 0x00000593#32, 0x00008067#32, 0x00100513#32, 0x00100593#32, 0x00b83023#32, 0x00a83423#32, 0x00008067#32] := rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 12, linDen := 1, logMul := 0, quadMul := 0, constVal := 24 }, mem := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 4 }, branch := { linNum := 10, linDen := 1, logMul := 0, quadMul := 0, constVal := 20 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := rfl

section CanonicalUtf8Proof

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical

private inductive StepReg (s : MachineState) (rd : Reg) (v pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState) (hstep : step s = some s') (hpc : s'.pc = pc')
       (hcode : s'.code = s.code) (hmem : s'.mem = s.mem) (hcost : s'.cost = s.cost + c)
       (hreg : ∀ r, s'.getReg r = if r = rd then v else s.getReg r)

private inductive StepPC (s : MachineState) (pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState) (hstep : step s = some s') (hpc : s'.pc = pc')
       (hcode : s'.code = s.code) (hmem : s'.mem = s.mem) (hcost : s'.cost = s.cost + c)
       (hreg : ∀ r, s'.getReg r = s.getReg r)

private inductive StepMem (s : MachineState) (m' : Word → BitVec 8) (pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState) (hstep : step s = some s') (hpc : s'.pc = pc')
       (hcode : s'.code = s.code) (hmem : s'.mem = m') (hcost : s'.cost = s.cost + c)
       (hreg : ∀ r, s'.getReg r = s.getReg r)

private theorem mk_step_reg {s : MachineState} {rd : Reg} {v pc' : Word} {c : CostVec}
    (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) (hrd : rd ≠ .x0) :
    StepReg s rd v pc' c :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_step_pc {s : MachineState} {pc' : Word} {c : CostVec}
    (hstep : step s = some ((s.setPC pc').addCost c)) : StepPC s pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_mem {s : MachineState} {m' : Word → BitVec 8} {pc' : Word} {c : CostVec}
    (hstep : step s = some (((s.setMem m').setPC pc').addCost c)) : StepMem s m' pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_ret {s : MachineState} {pc' : Word}
    (hstep : step s = some (((s.setReg .x0 (s.pc + 4#64)).setPC pc').addCost { branch := 1 })) :
    StepPC s pc' { branch := 1 } :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by simp⟩

private theorem fetch_at (k : Nat) (i : Instr)
    (hk : candidateWords[k]? = some (encode i)) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE candidateWords k hb, hk]

private theorem add_zero_imm (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  have h : BitVec.signExtend 64 0#12 = 0#64 := rfl
  rw [h]; simp

private theorem inBase_add_toNat (off : Nat) (h : off < 0x4000) :
    (IN_BASE + BitVec.ofNat 64 off).toNat = IN_BASE.toNat + off := by
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem outBase_add_toNat (off : Nat) (h : off < 0xC000) :
    (OUT_BASE + BitVec.ofNat 64 off).toNat = OUT_BASE.toNat + off := by
  have hb : OUT_BASE.toNat = 0x40004000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem my_inBase_valid_dword (i : Nat) (hi : i < 1024) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 (8 * i)) 8 = true := by
  unfold isValidAlignedAddr
  rw [inBase_add_toNat (8 * i) (by omega)]
  have h1 : RAM_BASE.toNat = 0x40000000 := rfl
  have h2 : RAM_END.toNat = 0x40010000 := rfl
  have h3 : IN_BASE.toNat = 0x40000000 := rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

private theorem outBase_valid_dword (off : Nat) (hoff : off < 0xB000) (halign : off % 8 = 0) :
    isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 off) 8 = true := by
  unfold isValidAlignedAddr
  rw [outBase_add_toNat off (by omega)]
  have h1 : RAM_BASE.toNat = 0x40000000 := rfl
  have h2 : RAM_END.toNat = 0x40010000 := rfl
  have h3 : OUT_BASE.toNat = 0x40004000 := rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

private theorem addr_add_imm (base : Word) (off d : Nat) (imm : BitVec 12)
    (himm : BitVec.signExtend 64 imm = BitVec.ofNat 64 d) (h : off + d < 2 ^ 64) :
    (base + BitVec.ofNat 64 off) + BitVec.signExtend 64 imm = base + BitVec.ofNat 64 (off + d) := by
  rw [himm, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem ofNat_add_imm (k d : Nat) (imm : BitVec 12)
    (himm : BitVec.signExtend 64 imm = BitVec.ofNat 64 d) (h : k + d < 2 ^ 64) :
    BitVec.ofNat 64 k + BitVec.signExtend 64 imm = BitVec.ofNat 64 (k + d) := by
  rw [himm]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem ult_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  unfold BitVec.ult
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem ult_word_imm (w : Word) (c : Nat) (hc : c < 2 ^ 64) :
    BitVec.ult w (BitVec.ofNat 64 c) = decide (w.toNat < c) := by
  unfold BitVec.ult
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

private theorem word_beq_ofNat (w : Word) (c : Nat) (hc : c < 2 ^ 64) :
    (w == BitVec.ofNat 64 c) = decide (w.toNat = c) := by
  by_cases h : w.toNat = c
  · have hw : w = BitVec.ofNat 64 c := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, h]
    rw [hw, beq_self_eq_true, decide_eq_true (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc])]
  · have hw : w ≠ BitVec.ofNat 64 c := by
      intro heq; apply h; rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
    simp [hw, h]

private theorem cont_check_ult (w : Word) (hw : w.toNat ≤ 255) :
    BitVec.ult (w + BitVec.signExtend 64 0xf80#12) 64#64 = decide (128 ≤ w.toNat ∧ w.toNat ≤ 191) := by
  have hm : (BitVec.signExtend 64 0xf80#12).toNat = 2 ^ 64 - 128 := rfl
  have h64 : (64#64 : Word).toNat = 64 := rfl
  unfold BitVec.ult
  rw [BitVec.toNat_add, hm, h64]
  by_cases hlo : w.toNat < 128
  · have hlt : w.toNat + (2 ^ 64 - 128) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h1 : ¬ (w.toNat + (2 ^ 64 - 128) < 64) := by omega
    have h2 : ¬ (128 ≤ w.toNat ∧ w.toNat ≤ 191) := by omega
    simp [h1, h2]
  · have hrew : w.toNat + (2 ^ 64 - 128) = (w.toNat - 128) + 2 ^ 64 := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    by_cases hhi : w.toNat ≤ 191
    · have h1 : w.toNat - 128 < 64 := by omega
      have h2 : 128 ≤ w.toNat ∧ w.toNat ≤ 191 := by omega
      simp [h1, h2]
    · have h1 : ¬ (w.toNat - 128 < 64) := by omega
      have h2 : ¬ (128 ≤ w.toNat ∧ w.toNat ≤ 191) := by omega
      simp [h1, h2]

-- Pure RFC 3629 UTF-8 predicates & equivalence between local spec and sequential scanner
private def isContNat (b : Nat) : Bool := decide (128 ≤ b ∧ b ≤ 191)

private def isLeadOrAscii (b : Nat) : Bool := decide (b < 128 ∨ b ≥ 192)

private def getByte (xs : List Word) (i : Nat) : Nat :=
  match xs[i]? with | some w => w.toNat | none => 0

private def utf8LocalValid (xs : List Word) (i : Nat) : Bool :=
  let b := getByte xs i
  if b ≤ 127 then true
  else if b ≤ 191 then
    if i ≥ 1 then
      let p1 := getByte xs (i - 1)
      if 194 ≤ p1 ∧ p1 ≤ 244 then true
      else if (128 ≤ p1 ∧ p1 ≤ 191) ∧ i ≥ 2 then
        let p2 := getByte xs (i - 2)
        if 224 ≤ p2 ∧ p2 ≤ 244 then true
        else if (128 ≤ p2 ∧ p2 ≤ 191) ∧ i ≥ 3 then
          let p3 := getByte xs (i - 3)
          decide (240 ≤ p3 ∧ p3 ≤ 244)
        else false
      else false
    else false
  else if b ≤ 193 then false
  else if b ≤ 223 then
    if i + 1 < xs.length then
      let b1 := getByte xs (i + 1)
      decide (128 ≤ b1 ∧ b1 ≤ 191) &&
        (if i + 2 < xs.length then decide (getByte xs (i + 2) < 128 ∨ getByte xs (i + 2) > 191) else true)
    else false
  else if b ≤ 239 then
    if i + 2 < xs.length then
      let b1 := getByte xs (i + 1)
      let b2 := getByte xs (i + 2)
      decide (128 ≤ b1 ∧ b1 ≤ 191) && decide (128 ≤ b2 ∧ b2 ≤ 191) &&
        (if b = 224 then decide (b1 ≥ 160) else true) &&
        (if b = 237 then decide (b1 ≤ 159) else true) &&
        (if i + 3 < xs.length then decide (getByte xs (i + 3) < 128 ∨ getByte xs (i + 3) > 191) else true)
    else false
  else if b ≤ 244 then
    if i + 3 < xs.length then
      let b1 := getByte xs (i + 1)
      let b2 := getByte xs (i + 2)
      let b3 := getByte xs (i + 3)
      decide (128 ≤ b1 ∧ b1 ≤ 191) && decide (128 ≤ b2 ∧ b2 ≤ 191) && decide (128 ≤ b3 ∧ b3 ≤ 191) &&
        (if b = 240 then decide (b1 ≥ 144) else true) &&
        (if b = 244 then decide (b1 ≤ 143) else true) &&
        (if i + 4 < xs.length then decide (getByte xs (i + 4) < 128 ∨ getByte xs (i + 4) > 191) else true)
    else false
  else false

private def utf8ScanAux (xs : List Word) : Nat → Nat → Option Nat
  | 0, _ => some 0
  | rem + 1, i =>
    if i ≥ xs.length then some 0
    else
      let b0 := getByte xs i
      if b0 ≤ 127 then (utf8ScanAux xs rem (i + 1)).map (· + 1)
      else if b0 ≤ 193 then none
      else if b0 ≤ 223 then
        if i + 1 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 then
          (utf8ScanAux xs (rem - 1) (i + 2)).map (· + 1)
        else none
      else if b0 ≤ 239 then
        if i + 2 < xs.length ∧
           128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
           128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
           (b0 = 224 → getByte xs (i + 1) ≥ 160) ∧
           (b0 = 237 → getByte xs (i + 1) ≤ 159) then
          (utf8ScanAux xs (rem - 2) (i + 3)).map (· + 1)
        else none
      else if b0 ≤ 244 then
        if i + 3 < xs.length ∧
           128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
           128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
           128 ≤ getByte xs (i + 3) ∧ getByte xs (i + 3) ≤ 191 ∧
           (b0 = 240 → getByte xs (i + 1) ≥ 144) ∧
           (b0 = 244 → getByte xs (i + 1) ≤ 143) then
          (utf8ScanAux xs (rem - 3) (i + 4)).map (· + 1)
        else none
      else none

private def countLeadsFrom (xs : List Word) (start : Nat) : Nat :=
  ((List.range (xs.length - start)).map (fun k => start + k)).countP (fun i => isLeadOrAscii (getByte xs i))

private theorem countLeadsFrom_end (xs : List Word) (i : Nat) (hi : xs.length ≤ i) :
    countLeadsFrom xs i = 0 := by
  unfold countLeadsFrom
  have : xs.length - i = 0 := by omega
  rw [this]; rfl

private theorem countLeadsFrom_step (xs : List Word) (i : Nat) (hi : i < xs.length) :
    countLeadsFrom xs i = (if isLeadOrAscii (getByte xs i) then 1 else 0) + countLeadsFrom xs (i + 1) := by
  unfold countLeadsFrom
  have hsub : xs.length - i = (xs.length - (i + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map, List.map_cons, List.countP_cons, List.map_map]
  have hfn : ((fun k => i + k) ∘ Nat.succ) = (fun k => (i + 1) + k) := by
    funext k; simp; omega
  rw [hfn]
  simp only [Nat.add_zero]
  cases isLeadOrAscii (getByte xs i) <;> simp <;> omega

private theorem utf8ScanAux_first_not_cont (xs : List Word) (rem i c : Nat)
    (hsum : i + rem = xs.length) (hi : i < xs.length) (h : utf8ScanAux xs rem i = some c) :
    getByte xs i < 128 ∨ getByte xs i > 191 := by
  cases rem with
  | zero => omega
  | succ rem' =>
    unfold utf8ScanAux at h
    have hng : ¬ (i ≥ xs.length) := by omega
    simp only [hng, ↓reduceIte] at h
    by_cases h1 : getByte xs i ≤ 127
    · left; omega
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : getByte xs i ≤ 193
      · simp [h2] at h
      · right; omega

private theorem utf8ScanAux_sound (xs : List Word) :
    ∀ rem i c, i + rem = xs.length → utf8ScanAux xs rem i = some c →
      (∀ j, i ≤ j → j < xs.length → utf8LocalValid xs j = true) ∧ c = countLeadsFrom xs i := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro i c hsum hscan
    cases rem with
    | zero =>
      have hi : i = xs.length := by omega
      simp only [utf8ScanAux, Option.some.injEq] at hscan
      subst hscan
      refine ⟨fun j hj1 hj2 => by omega, ?_⟩
      rw [countLeadsFrom_end xs i (by omega)]
    | succ rem' =>
      have hi : i < xs.length := by omega
      unfold utf8ScanAux at hscan
      have hng : ¬ (i ≥ xs.length) := by omega
      simp only [hng, ↓reduceIte] at hscan
      by_cases h1 : getByte xs i ≤ 127
      · simp only [h1, ↓reduceIte] at hscan
        cases hsub : utf8ScanAux xs rem' (i + 1) with
        | none => rw [hsub] at hscan; cases hscan
        | some c' =>
          rw [hsub] at hscan; simp only [Option.map_some, Option.some.injEq] at hscan
          obtain ⟨hloc, hcnt⟩ := ih rem' (by omega) (i + 1) c' (by omega) hsub
          refine ⟨fun j hj1 hj2 => ?_, ?_⟩
          · by_cases hjeq : j = i
            · subst hjeq; unfold utf8LocalValid; simp [h1]
            · exact hloc j (by omega) hj2
          · rw [countLeadsFrom_step xs i hi]
            have hL : isLeadOrAscii (getByte xs i) = true := by unfold isLeadOrAscii; simp; omega
            rw [hL]; simp; omega
      · simp only [h1, ↓reduceIte] at hscan
        by_cases h2 : getByte xs i ≤ 193
        · simp [h2] at hscan
        · simp only [h2, ↓reduceIte] at hscan
          by_cases h3 : getByte xs i ≤ 223
          · simp only [h3, ↓reduceIte] at hscan
            split at hscan
            · rename_i hcond
              rcases hcond with ⟨hlt1, h1lo, h1hi⟩
              cases hsub : utf8ScanAux xs (rem' - 1) (i + 2) with
              | none => rw [hsub] at hscan; cases hscan
              | some c' =>
                rw [hsub] at hscan; simp only [Option.map_some, Option.some.injEq] at hscan
                obtain ⟨hloc, hcnt⟩ := ih (rem' - 1) (by omega) (i + 2) c' (by omega) hsub
                refine ⟨fun j hj1 hj2 => ?_, ?_⟩
                · by_cases h0 : j = i
                  · subst h0; unfold utf8LocalValid
                    have hn1 : ¬ (getByte xs j ≤ 127) := h1
                    have hn2 : ¬ (getByte xs j ≤ 191) := by omega
                    have hn3 : ¬ (getByte xs j ≤ 193) := h2
                    simp only [hn1, hn2, hn3, h3, hlt1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
                    refine ⟨⟨h1lo, h1hi⟩, ?_⟩
                    split
                    · rename_i hlt2
                      exact decide_eq_true (utf8ScanAux_first_not_cont xs (rem' - 1) (j + 2) c' (by omega) hlt2 hsub)
                    · rfl
                  · by_cases h01 : j = i + 1
                    · subst h01; unfold utf8LocalValid
                      have hn1 : ¬ (getByte xs (i + 1) ≤ 127) := by omega
                      have hle1 : getByte xs (i + 1) ≤ 191 := h1hi
                      have hge1 : i + 1 ≥ 1 := by omega
                      have hsub1 : i + 1 - 1 = i := by omega
                      simp only [hn1, hle1, hge1, hsub1, ↓reduceIte]
                      have hp1 : 194 ≤ getByte xs i ∧ getByte xs i ≤ 244 := by omega
                      simp [hp1]
                    · exact hloc j (by omega) hj2
                · rw [countLeadsFrom_step xs i hi, countLeadsFrom_step xs (i + 1) hlt1]
                  have hL0 : isLeadOrAscii (getByte xs i) = true := by unfold isLeadOrAscii; simp; omega
                  have hL1 : isLeadOrAscii (getByte xs (i + 1)) = false := by
                    unfold isLeadOrAscii; simp only [decide_eq_false_iff_not]; omega
                  rw [hL0, hL1, show i + 1 + 1 = i + 2 by omega]; simp; omega
            · cases hscan
          · simp only [h3, ↓reduceIte] at hscan
            by_cases h4 : getByte xs i ≤ 239
            · simp only [h4, ↓reduceIte] at hscan
              split at hscan
              · rename_i hcond
                rcases hcond with ⟨hlt2, h1lo, h1hi, h2lo, h2hi, hov, hsur⟩
                cases hsub : utf8ScanAux xs (rem' - 2) (i + 3) with
                | none => rw [hsub] at hscan; cases hscan
                | some c' =>
                  rw [hsub] at hscan; simp only [Option.map_some, Option.some.injEq] at hscan
                  obtain ⟨hloc, hcnt⟩ := ih (rem' - 2) (by omega) (i + 3) c' (by omega) hsub
                  refine ⟨fun j hj1 hj2 => ?_, ?_⟩
                  · by_cases h0 : j = i
                    · subst h0; unfold utf8LocalValid
                      have hn1 : ¬ (getByte xs j ≤ 127) := h1
                      have hn2 : ¬ (getByte xs j ≤ 191) := by omega
                      have hn3 : ¬ (getByte xs j ≤ 193) := h2
                      have hn4 : ¬ (getByte xs j ≤ 223) := h3
                      simp only [hn1, hn2, hn3, hn4, h4, hlt2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
                      refine ⟨⟨⟨⟨⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩⟩, ?_⟩, ?_⟩, ?_⟩
                      · split; · rename_i heq; exact decide_eq_true (hov heq)
                        · rfl
                      · split; · rename_i heq; exact decide_eq_true (hsur heq)
                        · rfl
                      · split
                        · rename_i hlt3
                          exact decide_eq_true (utf8ScanAux_first_not_cont xs (rem' - 2) (j + 3) c' (by omega) hlt3 hsub)
                        · rfl
                    · by_cases h01 : j = i + 1
                      · subst h01; unfold utf8LocalValid
                        have hn1 : ¬ (getByte xs (i + 1) ≤ 127) := by omega
                        have hsub1 : i + 1 - 1 = i := by omega
                        simp only [hn1, h1hi, show i + 1 ≥ 1 by omega, hsub1, ↓reduceIte]
                        have hp1 : 194 ≤ getByte xs i ∧ getByte xs i ≤ 244 := by omega
                        simp [hp1]
                      · by_cases h02 : j = i + 2
                        · subst h02; unfold utf8LocalValid
                          have hn1 : ¬ (getByte xs (i + 2) ≤ 127) := by omega
                          have hsub1 : i + 2 - 1 = i + 1 := by omega
                          have hsub2 : i + 2 - 2 = i := by omega
                          simp only [hn1, h2hi, show i + 2 ≥ 1 by omega, hsub1, ↓reduceIte]
                          have hnp1 : ¬ (194 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 244) := by omega
                          have hcp1 : (128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191) ∧ i + 2 ≥ 2 := by omega
                          have hp2 : 224 ≤ getByte xs i ∧ getByte xs i ≤ 244 := by omega
                          simp [hnp1, hcp1, hsub2, hp2]
                        · exact hloc j (by omega) hj2
                  · rw [countLeadsFrom_step xs i hi, countLeadsFrom_step xs (i + 1) (by omega),
                        countLeadsFrom_step xs (i + 2) hlt2]
                    have hL0 : isLeadOrAscii (getByte xs i) = true := by unfold isLeadOrAscii; simp; omega
                    have hL1 : isLeadOrAscii (getByte xs (i + 1)) = false := by
                      unfold isLeadOrAscii; simp only [decide_eq_false_iff_not]; omega
                    have hL2 : isLeadOrAscii (getByte xs (i + 2)) = false := by
                      unfold isLeadOrAscii; simp only [decide_eq_false_iff_not]; omega
                    rw [hL0, hL1, hL2, show i + 2 + 1 = i + 3 by omega]; simp; omega
              · cases hscan
            · simp only [h4, ↓reduceIte] at hscan
              by_cases h5 : getByte xs i ≤ 244
              · simp only [h5, ↓reduceIte] at hscan
                split at hscan
                · rename_i hcond
                  rcases hcond with ⟨hlt3, h1lo, h1hi, h2lo, h2hi, h3lo, h3hi, hov, hmax⟩
                  cases hsub : utf8ScanAux xs (rem' - 3) (i + 4) with
                  | none => rw [hsub] at hscan; cases hscan
                  | some c' =>
                    rw [hsub] at hscan; simp only [Option.map_some, Option.some.injEq] at hscan
                    obtain ⟨hloc, hcnt⟩ := ih (rem' - 3) (by omega) (i + 4) c' (by omega) hsub
                    refine ⟨fun j hj1 hj2 => ?_, ?_⟩
                    · by_cases h0 : j = i
                      · subst h0; unfold utf8LocalValid
                        have hn1 : ¬ (getByte xs j ≤ 127) := h1
                        have hn2 : ¬ (getByte xs j ≤ 191) := by omega
                        have hn3 : ¬ (getByte xs j ≤ 193) := h2
                        have hn4 : ¬ (getByte xs j ≤ 223) := h3
                        have hn5 : ¬ (getByte xs j ≤ 239) := h4
                        simp only [hn1, hn2, hn3, hn4, hn5, h5, hlt3, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
                        refine ⟨⟨⟨⟨⟨⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩⟩, ⟨h3lo, h3hi⟩⟩, ?_⟩, ?_⟩, ?_⟩
                        · split; · rename_i heq; exact decide_eq_true (hov heq)
                          · rfl
                        · split; · rename_i heq; exact decide_eq_true (hmax heq)
                          · rfl
                        · split
                          · rename_i hlt4
                            exact decide_eq_true (utf8ScanAux_first_not_cont xs (rem' - 3) (j + 4) c' (by omega) hlt4 hsub)
                          · rfl
                      · by_cases h01 : j = i + 1
                        · subst h01; unfold utf8LocalValid
                          have hn1 : ¬ (getByte xs (i + 1) ≤ 127) := by omega
                          have hsub1 : i + 1 - 1 = i := by omega
                          simp only [hn1, h1hi, show i + 1 ≥ 1 by omega, hsub1, ↓reduceIte]
                          have hp1 : 194 ≤ getByte xs i ∧ getByte xs i ≤ 244 := by omega
                          simp [hp1]
                        · by_cases h02 : j = i + 2
                          · subst h02; unfold utf8LocalValid
                            have hn1 : ¬ (getByte xs (i + 2) ≤ 127) := by omega
                            have hsub1 : i + 2 - 1 = i + 1 := by omega
                            have hsub2 : i + 2 - 2 = i := by omega
                            simp only [hn1, h2hi, show i + 2 ≥ 1 by omega, hsub1, ↓reduceIte]
                            have hnp1 : ¬ (194 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 244) := by omega
                            have hcp1 : (128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191) ∧ i + 2 ≥ 2 := by omega
                            have hp2 : 224 ≤ getByte xs i ∧ getByte xs i ≤ 244 := by omega
                            simp [hnp1, hcp1, hsub2, hp2]
                          · by_cases h03 : j = i + 3
                            · subst h03; unfold utf8LocalValid
                              have hn1 : ¬ (getByte xs (i + 3) ≤ 127) := by omega
                              have hsub1 : i + 3 - 1 = i + 2 := by omega
                              have hsub2 : i + 3 - 2 = i + 1 := by omega
                              have hsub3 : i + 3 - 3 = i := by omega
                              simp only [hn1, h3hi, show i + 3 ≥ 1 by omega, hsub1, ↓reduceIte]
                              have hnp1 : ¬ (194 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 244) := by omega
                              have hcp1 : (128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191) ∧ i + 3 ≥ 2 := by omega
                              have hnp2 : ¬ (224 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 244) := by omega
                              have hcp2 : (128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191) ∧ i + 3 ≥ 3 := by omega
                              have hp3 : 240 ≤ getByte xs i ∧ getByte xs i ≤ 244 := by omega
                              simp [hnp1, hcp1, hsub2, hnp2, hcp2, hsub3, hp3]
                            · exact hloc j (by omega) hj2
                    · rw [countLeadsFrom_step xs i hi, countLeadsFrom_step xs (i + 1) (by omega),
                          countLeadsFrom_step xs (i + 2) (by omega), countLeadsFrom_step xs (i + 3) hlt3]
                      have hL0 : isLeadOrAscii (getByte xs i) = true := by unfold isLeadOrAscii; simp; omega
                      have hL1 : isLeadOrAscii (getByte xs (i + 1)) = false := by
                        unfold isLeadOrAscii; simp only [decide_eq_false_iff_not]; omega
                      have hL2 : isLeadOrAscii (getByte xs (i + 2)) = false := by
                        unfold isLeadOrAscii; simp only [decide_eq_false_iff_not]; omega
                      have hL3 : isLeadOrAscii (getByte xs (i + 3)) = false := by
                        unfold isLeadOrAscii; simp only [decide_eq_false_iff_not]; omega
                      rw [hL0, hL1, hL2, hL3, show i + 3 + 1 = i + 4 by omega]; simp; omega
                · cases hscan
              · simp [h5] at hscan

private theorem utf8ScanAux_complete (xs : List Word)
    (hAll : ∀ j < xs.length, utf8LocalValid xs j = true) :
    ∀ rem i, i + rem = xs.length →
      (i < xs.length → getByte xs i < 128 ∨ getByte xs i > 191) →
      ∃ c, utf8ScanAux xs rem i = some c := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro i hsum hnotCont
    cases rem with
    | zero => exact ⟨0, by simp [utf8ScanAux]⟩
    | succ rem' =>
      have hi : i < xs.length := by omega
      have hloc := hAll i hi
      have hnc := hnotCont hi
      unfold utf8ScanAux
      have hng : ¬ (i ≥ xs.length) := by omega
      simp only [hng, ↓reduceIte]
      by_cases h1 : getByte xs i ≤ 127
      · simp only [h1, ↓reduceIte]
        have hnextNC : i + 1 < xs.length → getByte xs (i + 1) < 128 ∨ getByte xs (i + 1) > 191 := by
          intro hlt
          by_cases hmid : 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191
          · exfalso
            have hloc1 := hAll (i + 1) hlt
            unfold utf8LocalValid at hloc1
            have hn1 : ¬ (getByte xs (i + 1) ≤ 127) := by omega
            have hle1 : getByte xs (i + 1) ≤ 191 := by omega
            have hsub1 : i + 1 - 1 = i := by omega
            simp only [hn1, hle1, show i + 1 ≥ 1 by omega, hsub1, ↓reduceIte] at hloc1
            have hnp1 : ¬ (194 ≤ getByte xs i ∧ getByte xs i ≤ 244) := by omega
            have hnc1 : ¬ ((128 ≤ getByte xs i ∧ getByte xs i ≤ 191) ∧ i + 1 ≥ 2) := by omega
            simp only [hnp1, ↓reduceIte] at hloc1
            have hnc1' : ¬ ((128 ≤ getByte xs i ∧ getByte xs i ≤ 191) ∧ 1 ≤ i) := by omega
            split at hloc1
            · exact hnc1' (by rename_i hc; omega)
            · cases hloc1
          · omega
        obtain ⟨c', hc'⟩ := ih rem' (by omega) (i + 1) (by omega) hnextNC
        exact ⟨c' + 1, by rw [hc']; rfl⟩
      · simp only [h1, ↓reduceIte]
        unfold utf8LocalValid at hloc
        have hn2 : ¬ (getByte xs i ≤ 191) := by omega
        simp only [h1, hn2, ↓reduceIte] at hloc
        by_cases h2 : getByte xs i ≤ 193
        · simp [h2] at hloc
        · simp only [h2, ↓reduceIte] at hloc ⊢
          by_cases h3 : getByte xs i ≤ 223
          · simp only [h3, ↓reduceIte] at hloc ⊢
            split at hloc
            · rename_i hlt1
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hloc
              rcases hloc with ⟨⟨h1lo, h1hi⟩, h2nc⟩
              have hcond : i + 1 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 :=
                ⟨hlt1, h1lo, h1hi⟩
              rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn)]
              have hnextNC : i + 2 < xs.length → getByte xs (i + 2) < 128 ∨ getByte xs (i + 2) > 191 := by
                intro hlt2
                simp only [hlt2, ↓reduceIte, decide_eq_true_eq] at h2nc
                exact h2nc
              obtain ⟨c', hc'⟩ := ih (rem' - 1) (by omega) (i + 2) (by omega) hnextNC
              exact ⟨c' + 1, by rw [hc']; rfl⟩
            · cases hloc
          · simp only [h3, ↓reduceIte] at hloc ⊢
            by_cases h4 : getByte xs i ≤ 239
            · simp only [h4, ↓reduceIte] at hloc ⊢
              split at hloc
              · rename_i hlt2
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hloc
                rcases hloc with ⟨⟨⟨⟨⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩⟩, hov⟩, hsur⟩, h3nc⟩
                have hov' : getByte xs i = 224 → getByte xs (i + 1) ≥ 160 := by
                  intro heq; simp only [heq, ↓reduceIte, decide_eq_true_eq] at hov; exact hov
                have hsur' : getByte xs i = 237 → getByte xs (i + 1) ≤ 159 := by
                  intro heq; simp only [heq, ↓reduceIte, decide_eq_true_eq] at hsur; exact hsur
                have hcond : i + 2 < xs.length ∧
                    128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
                    128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
                    (getByte xs i = 224 → getByte xs (i + 1) ≥ 160) ∧
                    (getByte xs i = 237 → getByte xs (i + 1) ≤ 159) :=
                  ⟨hlt2, h1lo, h1hi, h2lo, h2hi, hov', hsur'⟩
                rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn)]
                have hnextNC : i + 3 < xs.length → getByte xs (i + 3) < 128 ∨ getByte xs (i + 3) > 191 := by
                  intro hlt3
                  simp only [hlt3, ↓reduceIte, decide_eq_true_eq] at h3nc
                  exact h3nc
                obtain ⟨c', hc'⟩ := ih (rem' - 2) (by omega) (i + 3) (by omega) hnextNC
                exact ⟨c' + 1, by rw [hc']; rfl⟩
              · cases hloc
            · simp only [h4, ↓reduceIte] at hloc ⊢
              by_cases h5 : getByte xs i ≤ 244
              · simp only [h5, ↓reduceIte] at hloc ⊢
                split at hloc
                · rename_i hlt3
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hloc
                  rcases hloc with ⟨⟨⟨⟨⟨⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩⟩, ⟨h3lo, h3hi⟩⟩, hov⟩, hmax⟩, h4nc⟩
                  have hov' : getByte xs i = 240 → getByte xs (i + 1) ≥ 144 := by
                    intro heq; simp only [heq, ↓reduceIte, decide_eq_true_eq] at hov; exact hov
                  have hmax' : getByte xs i = 244 → getByte xs (i + 1) ≤ 143 := by
                    intro heq; simp only [heq, ↓reduceIte, decide_eq_true_eq] at hmax; exact hmax
                  have hcond : i + 3 < xs.length ∧
                      128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
                      128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
                      128 ≤ getByte xs (i + 3) ∧ getByte xs (i + 3) ≤ 191 ∧
                      (getByte xs i = 240 → getByte xs (i + 1) ≥ 144) ∧
                      (getByte xs i = 244 → getByte xs (i + 1) ≤ 143) :=
                    ⟨hlt3, h1lo, h1hi, h2lo, h2hi, h3lo, h3hi, hov', hmax'⟩
                  rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn)]
                  have hnextNC : i + 4 < xs.length → getByte xs (i + 4) < 128 ∨ getByte xs (i + 4) > 191 := by
                    intro hlt4
                    simp only [hlt4, ↓reduceIte, decide_eq_true_eq] at h4nc
                    exact h4nc
                  obtain ⟨c', hc'⟩ := ih (rem' - 3) (by omega) (i + 4) (by omega) hnextNC
                  exact ⟨c' + 1, by rw [hc']; rfl⟩
                · cases hloc
              · simp [h5] at hloc

private theorem utf8Scan_zero_iff (xs : List Word) :
    (∃ c, utf8ScanAux xs xs.length 0 = some c) ↔ (∀ j < xs.length, utf8LocalValid xs j = true) := by
  constructor
  · rintro ⟨c, hc⟩ j hj
    exact (utf8ScanAux_sound xs xs.length 0 c (by omega) hc).1 j (Nat.zero_le _) hj
  · intro hAll
    apply utf8ScanAux_complete xs hAll xs.length 0 (by omega)
    intro h0
    by_cases hmid : 128 ≤ getByte xs 0 ∧ getByte xs 0 ≤ 191
    · exfalso
      have hloc0 := hAll 0 h0
      unfold utf8LocalValid at hloc0
      have hn1 : ¬ (getByte xs 0 ≤ 127) := by omega
      have hle1 : getByte xs 0 ≤ 191 := by omega
      simp [hn1, hle1] at hloc0
    · omega

-- 1-step evaluator lemmas
private theorem eval_binOp_step (f : Nat) (o c n : CanonEnv) (op : CanonBinOp)
    (e1 e2 : CanonExpr) (v1 v2 : CanonVal)
    (h1 : WrelaCore.Core.Canonical.evalExpr f o c n e1 = some v1) (h2 : WrelaCore.Core.Canonical.evalExpr f o c n e2 = some v2) :
    WrelaCore.Core.Canonical.evalExpr (f + 1) o c n (.binOp op e1 e2) = evalBinOp op v1 v2 := by
  show (match WrelaCore.Core.Canonical.evalExpr f o c n e1, WrelaCore.Core.Canonical.evalExpr f o c n e2 with
        | some a, some b => evalBinOp op a b
        | _, _ => none) = evalBinOp op v1 v2
  rw [h1, h2]

private theorem eval_ifE_step (f : Nat) (o c n : CanonEnv) (cond t e : CanonExpr) (b : Bool)
    (hc : WrelaCore.Core.Canonical.evalExpr f o c n cond = some (.bool b)) :
    WrelaCore.Core.Canonical.evalExpr (f + 1) o c n (.ifE cond t e) = if b then WrelaCore.Core.Canonical.evalExpr f o c n t else WrelaCore.Core.Canonical.evalExpr f o c n e := by
  show (match WrelaCore.Core.Canonical.evalExpr f o c n cond with
        | some (.bool true) => WrelaCore.Core.Canonical.evalExpr f o c n t
        | some (.bool false) => WrelaCore.Core.Canonical.evalExpr f o c n e
        | _ => none) = _
  rw [hc]; cases b <;> rfl

private theorem eval_letE_step (f : Nat) (o c n : CanonEnv) (vnm : String)
    (e1 e2 : CanonExpr) (v1 : CanonVal)
    (h1 : WrelaCore.Core.Canonical.evalExpr f o c n e1 = some v1) :
    WrelaCore.Core.Canonical.evalExpr (f + 1) o c n (.letE vnm e1 e2) = WrelaCore.Core.Canonical.evalExpr f o (envBind c vnm v1) n e2 := by
  show (match WrelaCore.Core.Canonical.evalExpr f o c n e1 with
        | some v => WrelaCore.Core.Canonical.evalExpr f o (envBind c vnm v) n e2
        | none => none) = _
  rw [h1]

private theorem eval_len_var (f : Nat) (o c n : CanonEnv) (vnm : String) (vals : List CanonVal)
    (hl : envLookup c vnm = some (.seq vals)) :
    WrelaCore.Core.Canonical.evalExpr (f + 2) o c n (.call "len" [.var vnm]) = some (.u64 vals.length) := by
  show (match [CanonExpr.var vnm].mapM (WrelaCore.Core.Canonical.evalExpr (f + 1) o c n) with
        | some args => evalBuiltinCall "len" args
        | none => none) = some (.u64 vals.length)
  have h1 : WrelaCore.Core.Canonical.evalExpr (f + 1) o c n (.var vnm) = some (.seq vals) := hl
  simp only [List.mapM, List.mapM.loop, h1, Option.bind_eq_bind, Option.bind_some,
    List.reverse_cons, List.reverse_nil, List.nil_append, evalBuiltinCall]
  rfl

private theorem eval_index_step (f : Nat) (o c n : CanonEnv) (e1 e2 : CanonExpr)
    (vals : List CanonVal) (idx : Nat)
    (h1 : WrelaCore.Core.Canonical.evalExpr f o c n e1 = some (.seq vals))
    (h2 : WrelaCore.Core.Canonical.evalExpr f o c n e2 = some (.u64 idx)) :
    WrelaCore.Core.Canonical.evalExpr (f + 1) o c n (.index e1 e2) = vals[idx]? := by
  show (match WrelaCore.Core.Canonical.evalExpr f o c n e1, WrelaCore.Core.Canonical.evalExpr f o c n e2 with
        | some (.seq xs), some (.u64 i) => xs[i]?
        | _, _ => none) = vals[idx]?
  rw [h1, h2]

private theorem foldlM_forall_iff (f : Nat) (o c n : CanonEnv) (vnm : String) (body : CanonExpr)
    (p : Nat → Bool) :
    ∀ (idxs : List Nat),
      (∀ i ∈ idxs, WrelaCore.Core.Canonical.evalExpr f o (envBind c vnm (.u64 i)) n body = some (.bool (p i))) →
      ∀ (acc : Bool),
        idxs.foldlM (fun (a : Bool) i =>
          if !a then some false
          else
            match WrelaCore.Core.Canonical.evalExpr f o (envBind c vnm (.u64 i)) n body with
            | some (.bool b) => some b
            | _ => none) acc = some (acc && idxs.all p) := by
  intro idxs
  induction idxs with
  | nil => intro _ acc; simp
  | cons x tl ih =>
    intro hbody acc
    simp only [List.foldlM_cons, List.all_cons]
    cases acc
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_and]
      have hrest := ih (fun i hi => hbody i (List.mem_cons_of_mem x hi)) false
      simpa using hrest
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      rw [hbody x (List.mem_cons_self ..)]
      exact ih (fun i hi => hbody i (List.mem_cons_of_mem x hi)) (p x)

private theorem eval_quant_forall_eq (f : Nat) (o c n : CanonEnv) (vnm : String)
    (loE hiE body : CanonExpr) (loN hiN : Nat) (p : Nat → Bool)
    (hlo : WrelaCore.Core.Canonical.evalExpr f o c n loE = some (.u64 loN))
    (hhi : WrelaCore.Core.Canonical.evalExpr f o c n hiE = some (.u64 hiN))
    (hloLe : loN ≤ hiN) (hcap : hiN - loN ≤ CANON_MAX_LIST_LEN)
    (hbody : ∀ k < hiN - loN, WrelaCore.Core.Canonical.evalExpr f o (envBind c vnm (.u64 (loN + k))) n body = some (.bool (p (loN + k)))) :
    WrelaCore.Core.Canonical.evalExpr (f + 1) o c n (.quant .forallQ vnm loE hiE body) =
      some (.bool (((List.range (hiN - loN)).map (fun k => loN + k)).all p)) := by
  show (match WrelaCore.Core.Canonical.evalExpr f o c n loE, WrelaCore.Core.Canonical.evalExpr f o c n hiE with
        | some (.u64 l), some (.u64 h) =>
          if h < l || h - l > CANON_MAX_LIST_LEN then none
          else
            let idxs := (List.range (h - l)).map (fun k => l + k)
            (idxs.foldlM (fun (acc : Bool) i =>
              if !acc then some false
              else
                match WrelaCore.Core.Canonical.evalExpr f o (envBind c vnm (.u64 i)) n body with
                | some (.bool b) => some b
                | _ => none) true).map CanonVal.bool
        | _, _ => none) = _
  rw [hlo, hhi]
  dsimp only
  have hcond : (hiN < loN || hiN - loN > CANON_MAX_LIST_LEN) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [foldlM_forall_iff f o c n vnm body p _ (by
    intro i hi; rw [List.mem_map] at hi; rcases hi with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk; exact hbody k hk) true]
  simp

private theorem foldlM_count_eq (f : Nat) (o c n : CanonEnv) (vnm : String) (body : CanonExpr)
    (p : Nat → Bool) :
    ∀ (idxs : List Nat),
      (∀ i ∈ idxs, WrelaCore.Core.Canonical.evalExpr f o (envBind c vnm (.u64 i)) n body = some (.bool (p i))) →
      ∀ (acc : Nat),
        idxs.foldlM (fun (a : Nat) i =>
          match WrelaCore.Core.Canonical.evalExpr f o (envBind c vnm (.u64 i)) n body with
          | some (.bool true) => some (a + 1)
          | some (.bool false) => some a
          | _ => none) acc = some (acc + idxs.countP p) := by
  intro idxs
  induction idxs with
  | nil => intro _ acc; simp
  | cons x tl ih =>
    intro hbody acc
    simp only [List.foldlM_cons, List.countP_cons]
    rw [hbody x (List.mem_cons_self ..)]
    cases hp : p x
    · simp only [Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun i hi => hbody i (List.mem_cons_of_mem x hi)) acc
    · simp only [Option.bind_eq_bind, Option.bind_some, ↓reduceIte]
      rw [ih (fun i hi => hbody i (List.mem_cons_of_mem x hi)) (acc + 1)]
      congr 1; omega

private theorem eval_quant_count_eq (f : Nat) (o c n : CanonEnv) (vnm : String)
    (loE hiE body : CanonExpr) (loN hiN : Nat) (p : Nat → Bool)
    (hlo : WrelaCore.Core.Canonical.evalExpr f o c n loE = some (.u64 loN))
    (hhi : WrelaCore.Core.Canonical.evalExpr f o c n hiE = some (.u64 hiN))
    (hloLe : loN ≤ hiN) (hcap : hiN - loN ≤ CANON_MAX_LIST_LEN)
    (hbody : ∀ k < hiN - loN, WrelaCore.Core.Canonical.evalExpr f o (envBind c vnm (.u64 (loN + k))) n body = some (.bool (p (loN + k)))) :
    WrelaCore.Core.Canonical.evalExpr (f + 1) o c n (.quant .countQ vnm loE hiE body) =
      some (.u64 (((List.range (hiN - loN)).map (fun k => loN + k)).countP p)) := by
  show (match WrelaCore.Core.Canonical.evalExpr f o c n loE, WrelaCore.Core.Canonical.evalExpr f o c n hiE with
        | some (.u64 l), some (.u64 h) =>
          if h < l || h - l > CANON_MAX_LIST_LEN then none
          else
            let idxs := (List.range (h - l)).map (fun k => l + k)
            (idxs.foldlM (fun (acc : Nat) i =>
              match WrelaCore.Core.Canonical.evalExpr f o (envBind c vnm (.u64 i)) n body with
              | some (.bool true) => some (acc + 1)
              | some (.bool false) => some acc
              | _ => none) 0).map CanonVal.u64
        | _, _ => none) = _
  rw [hlo, hhi]
  dsimp only
  have hcond : (hiN < loN || hiN - loN > CANON_MAX_LIST_LEN) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [foldlM_count_eq f o c n vnm body p _ (by
    intro i hi; rw [List.mem_map] at hi; rcases hi with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk; exact hbody k hk) 0]
  simp

private theorem extract_dom_utf8 (xs : List Word) (hLen : xs.length ≤ 1024)
    (hDom : evalProp [] [("data", .seq (xs.map wordToCanonVal))] []
      (.quant .forallQ "i" (.u64Lit 0) (.call "len" [.var "data"])
        (.binOp .le (.index (.var "data") (.var "i")) (.u64Lit 255)))) :
    ∀ i (hi : i < xs.length), (xs[i]'hi).toNat ≤ 255 := by
  unfold evalProp at hDom
  have hfuel : CANON_EVAL_FUEL = 255 + 1 := rfl
  rw [hfuel] at hDom
  let vals := xs.map wordToCanonVal
  let env : CanonEnv := [("data", .seq vals)]
  let p : Nat → Bool := fun i => decide (getByte xs i ≤ 255)
  have hLen255 : WrelaCore.Core.Canonical.evalExpr 255 [] env [] (.call "len" [.var "data"]) = some (.u64 xs.length) := by
    rw [eval_len_var 253 [] env [] "data" vals rfl]; simp [vals]
  rw [eval_quant_forall_eq 255 [] env [] "i" _ _ _ 0 xs.length p
    rfl hLen255 (Nat.zero_le _) (by unfold CANON_MAX_LIST_LEN; omega)
    (by
      intro k hk; simp only [Nat.zero_add]
      let envI : CanonEnv := envBind env "i" (.u64 k)
      have hidx : WrelaCore.Core.Canonical.evalExpr 254 [] envI [] (.index (.var "data") (.var "i")) = some (.u64 (getByte xs k)) := by
        rw [eval_index_step 253 [] envI [] (.var "data") (.var "i") vals k rfl rfl,
            List.getElem?_eq_getElem (by simp [vals]; exact hk)]
        simp [vals, wordToCanonVal, getByte, List.getElem?_eq_getElem hk]
      rw [eval_binOp_step 254 [] envI [] .le _ (.u64Lit 255) _ (.u64 255) hidx rfl]
      rfl)] at hDom
  simp only [Option.some.injEq, CanonVal.bool.injEq, List.all_eq_true] at hDom
  intro i hi
  have hmem : i ∈ (List.range xs.length).map (fun k => 0 + k) :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, by omega⟩
  have hp := hDom i hmem
  simp [p, getByte, List.getElem?_eq_getElem hi] at hp
  exact hp

-- Helper to evaluate `data[i + d]` and `data[i - d]` at any sufficient fuel
private theorem eval_u64Lit (f : Nat) (o c n : CanonEnv) (v : Nat) (hv : v < 2 ^ 64) :
    WrelaCore.Core.Canonical.evalExpr (f + 1) o c n (.u64Lit v) = some (.u64 v) := by
  unfold WrelaCore.Core.Canonical.evalExpr u64InRange; simp [hv]

private theorem eval_data_at_add (f : Nat) (xs : List Word) (env : CanonEnv) (k d : Nat)
    (hData : envLookup env "data" = some (.seq (xs.map wordToCanonVal)))
    (hI : envLookup env "i" = some (.u64 k))
    (hlt : k + d < xs.length) (hLen : xs.length ≤ 1024) :
    WrelaCore.Core.Canonical.evalExpr (f + 3) [] env [] (.index (.var "data") (.binOp .add (.var "i") (.u64Lit d))) =
      some (.u64 (getByte xs (k + d))) := by
  have hadd : WrelaCore.Core.Canonical.evalExpr (f + 2) [] env [] (.binOp .add (.var "i") (.u64Lit d)) = some (.u64 (k + d)) := by
    rw [eval_binOp_step (f + 1) [] env [] .add (.var "i") (.u64Lit d) (.u64 k) (.u64 d) hI (eval_u64Lit f [] env [] d (by omega))]
    have hrg : u64InRange (k + d) = true := by unfold u64InRange; simp; omega
    simp [evalBinOp, hrg]
  rw [eval_index_step (f + 2) [] env [] (.var "data") _ (xs.map wordToCanonVal) (k + d) hData hadd,
      List.getElem?_eq_getElem (by simp; exact hlt)]
  simp [wordToCanonVal, getByte, List.getElem?_eq_getElem hlt]

private theorem eval_data_at_sub (f : Nat) (xs : List Word) (env : CanonEnv) (k d : Nat)
    (hData : envLookup env "data" = some (.seq (xs.map wordToCanonVal)))
    (hI : envLookup env "i" = some (.u64 k))
    (hge : d ≤ k) (hlt : k < xs.length) (hd : d < 2 ^ 64) :
    WrelaCore.Core.Canonical.evalExpr (f + 3) [] env [] (.index (.var "data") (.binOp .sub (.var "i") (.u64Lit d))) =
      some (.u64 (getByte xs (k - d))) := by
  have hsub : WrelaCore.Core.Canonical.evalExpr (f + 2) [] env [] (.binOp .sub (.var "i") (.u64Lit d)) = some (.u64 (k - d)) := by
    rw [eval_binOp_step (f + 1) [] env [] .sub (.var "i") (.u64Lit d) (.u64 k) (.u64 d) hI (eval_u64Lit f [] env [] d hd)]
    simp [evalBinOp, hge]
  have hlt' : k - d < xs.length := by omega
  rw [eval_index_step (f + 2) [] env [] (.var "data") _ (xs.map wordToCanonVal) (k - d) hData hsub,
      List.getElem?_eq_getElem (by simp; exact hlt')]
  simp [wordToCanonVal, getByte, List.getElem?_eq_getElem hlt']

private theorem eval_next_non_cont (f : Nat) (xs : List Word) (env : CanonEnv) (k d : Nat)
    (hData : envLookup env "data" = some (.seq (xs.map wordToCanonVal)))
    (hI : envLookup env "i" = some (.u64 k))
    (hLen : xs.length ≤ 1024) (hd : k + d < 2 ^ 64) :
    WrelaCore.Core.Canonical.evalExpr (f + 6) [] env []
      (.ifE (.binOp .lt (.binOp .add (.var "i") (.u64Lit d)) (.call "len" [.var "data"]))
        (.binOp .or
          (.binOp .lt (.index (.var "data") (.binOp .add (.var "i") (.u64Lit d))) (.u64Lit 128))
          (.binOp .gt (.index (.var "data") (.binOp .add (.var "i") (.u64Lit d))) (.u64Lit 191)))
        (.boolLit true)) =
      some (.bool (if k + d < xs.length then decide (getByte xs (k + d) < 128 ∨ getByte xs (k + d) > 191) else true)) := by
  have hadd : WrelaCore.Core.Canonical.evalExpr (f + 4) [] env [] (.binOp .add (.var "i") (.u64Lit d)) = some (.u64 (k + d)) := by
    rw [eval_binOp_step (f + 3) [] env [] .add (.var "i") (.u64Lit d) (.u64 k) (.u64 d) hI (eval_u64Lit (f + 2) [] env [] d (by omega))]
    have hrg : u64InRange (k + d) = true := by unfold u64InRange; simp; omega
    simp [evalBinOp, hrg]
  have hlen : WrelaCore.Core.Canonical.evalExpr (f + 4) [] env [] (.call "len" [.var "data"]) = some (.u64 xs.length) := by
    rw [eval_len_var (f + 2) [] env [] "data" (xs.map wordToCanonVal) hData]; simp
  have hcond : WrelaCore.Core.Canonical.evalExpr (f + 5) [] env []
      (.binOp .lt (.binOp .add (.var "i") (.u64Lit d)) (.call "len" [.var "data"])) =
      some (.bool (decide (k + d < xs.length))) := by
    rw [eval_binOp_step (f + 4) [] env [] .lt _ _ _ _ hadd hlen]; rfl
  rw [eval_ifE_step (f + 5) [] env [] _ _ _ (decide (k + d < xs.length)) hcond]
  by_cases hlt : k + d < xs.length
  · simp only [hlt, decide_true, ↓reduceIte]
    have hidx : WrelaCore.Core.Canonical.evalExpr (f + 3) [] env [] (.index (.var "data") (.binOp .add (.var "i") (.u64Lit d))) =
        some (.u64 (getByte xs (k + d))) := eval_data_at_add f xs env k d hData hI hlt hLen
    have h1 : WrelaCore.Core.Canonical.evalExpr (f + 4) [] env []
        (.binOp .lt (.index (.var "data") (.binOp .add (.var "i") (.u64Lit d))) (.u64Lit 128)) =
        some (.bool (decide (getByte xs (k + d) < 128))) := by
      rw [eval_binOp_step (f + 3) [] env [] .lt _ (.u64Lit 128) _ (.u64 128) hidx rfl]; rfl
    have h2 : WrelaCore.Core.Canonical.evalExpr (f + 4) [] env []
        (.binOp .gt (.index (.var "data") (.binOp .add (.var "i") (.u64Lit d))) (.u64Lit 191)) =
        some (.bool (decide (getByte xs (k + d) > 191))) := by
      rw [eval_binOp_step (f + 3) [] env [] .gt _ (.u64Lit 191) _ (.u64 191) hidx rfl]; rfl
    rw [eval_binOp_step (f + 4) [] env [] .or _ _ _ _ h1 h2]
    simp [evalBinOp]
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem eval_in_range (f : Nat) (env : CanonEnv) (vnm : String) (v lo hi : Nat)
    (hv : envLookup env vnm = some (.u64 v)) (hlo : lo < 2 ^ 64) (hhi : hi < 2 ^ 64) :
    WrelaCore.Core.Canonical.evalExpr (f + 3) [] env []
      (.binOp .and (.binOp .ge (.var vnm) (.u64Lit lo)) (.binOp .le (.var vnm) (.u64Lit hi))) =
      some (.bool (decide (lo ≤ v ∧ v ≤ hi))) := by
  have h1 : WrelaCore.Core.Canonical.evalExpr (f + 2) [] env [] (.binOp .ge (.var vnm) (.u64Lit lo)) = some (.bool (decide (v ≥ lo))) := by
    rw [eval_binOp_step (f + 1) [] env [] .ge (.var vnm) (.u64Lit lo) (.u64 v) (.u64 lo) hv (eval_u64Lit f [] env [] lo hlo)]; rfl
  have h2 : WrelaCore.Core.Canonical.evalExpr (f + 2) [] env [] (.binOp .le (.var vnm) (.u64Lit hi)) = some (.bool (decide (v ≤ hi))) := by
    rw [eval_binOp_step (f + 1) [] env [] .le (.var vnm) (.u64Lit hi) (.u64 v) (.u64 hi) hv (eval_u64Lit f [] env [] hi hhi)]; rfl
  rw [eval_binOp_step (f + 2) [] env [] .and _ _ _ _ h1 h2]
  simp [evalBinOp, ge_iff_le]

private theorem eval_accept_utf8_iff (xs : List Word) (hLen : xs.length ≤ 1024) :
    evalProp [] [("data", .seq (xs.map wordToCanonVal))] []
      (match canonicalBehavior with | .pure p => p.accept | _ => .boolLit false) ↔
    (∀ j < xs.length, utf8LocalValid xs j = true) := by
  unfold evalProp
  have hfuel : CANON_EVAL_FUEL = 255 + 1 := rfl
  rw [hfuel]
  dsimp only [canonicalBehavior]
  let vals := xs.map wordToCanonVal
  let env : CanonEnv := [("data", .seq vals)]
  have hLen255 : WrelaCore.Core.Canonical.evalExpr 255 [] env [] (.call "len" [.var "data"]) = some (.u64 xs.length) := by
    rw [eval_len_var 253 [] env [] "data" vals rfl]; simp [vals]
  rw [eval_quant_forall_eq 255 [] env [] "i" _ _ _ 0 xs.length (utf8LocalValid xs)
    rfl hLen255 (Nat.zero_le _) (by unfold CANON_MAX_LIST_LEN; omega)
    (by
      intro k hk
      simp only [Nat.zero_add]
      let envI : CanonEnv := envBind env "i" (.u64 k)
      have hbIdx : WrelaCore.Core.Canonical.evalExpr 254 [] envI [] (.index (.var "data") (.var "i")) = some (.u64 (getByte xs k)) := by
        rw [eval_index_step 253 [] envI [] (.var "data") (.var "i") vals k rfl rfl,
            List.getElem?_eq_getElem (by simp [vals]; exact hk)]
        simp [vals, wordToCanonVal, getByte, List.getElem?_eq_getElem hk]
      rw [eval_letE_step 254 [] envI [] "b" _ _ _ hbIdx]
      let envB : CanonEnv := envBind envI "b" (.u64 (getByte xs k))
      have hDataB : envLookup envB "data" = some (.seq vals) := rfl
      have hIB : envLookup envB "i" = some (.u64 k) := rfl
      have hBB : envLookup envB "b" = some (.u64 (getByte xs k)) := rfl
      unfold utf8LocalValid
      -- Case 1: b <= 127
      have hc1 : WrelaCore.Core.Canonical.evalExpr 253 [] envB [] (.binOp .le (.var "b") (.u64Lit 127)) =
          some (.bool (decide (getByte xs k ≤ 127))) := by
        rw [eval_binOp_step 252 [] envB [] .le (.var "b") (.u64Lit 127) _ (.u64 127) hBB rfl]; rfl
      rw [eval_ifE_step 253 [] envB [] _ _ _ _ hc1]
      by_cases h1 : getByte xs k ≤ 127
      · simp [h1]; rfl
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- Case 2: b <= 191 (continuation)
        have hc2 : WrelaCore.Core.Canonical.evalExpr 252 [] envB [] (.binOp .le (.var "b") (.u64Lit 191)) =
            some (.bool (decide (getByte xs k ≤ 191))) := by
          rw [eval_binOp_step 251 [] envB [] .le (.var "b") (.u64Lit 191) _ (.u64 191) hBB rfl]; rfl
        rw [eval_ifE_step 252 [] envB [] _ _ _ _ hc2]
        by_cases h2 : getByte xs k ≤ 191
        · simp only [h2, decide_true, ↓reduceIte]
          have hge1 : WrelaCore.Core.Canonical.evalExpr 251 [] envB [] (.binOp .ge (.var "i") (.u64Lit 1)) =
              some (.bool (decide (k ≥ 1))) := by
            rw [eval_binOp_step 250 [] envB [] .ge (.var "i") (.u64Lit 1) _ (.u64 1) hIB rfl]; rfl
          rw [eval_ifE_step 251 [] envB [] _ _ _ _ hge1]
          by_cases hk1 : k ≥ 1
          · simp only [hk1, decide_true, ↓reduceIte]
            have hp1e : WrelaCore.Core.Canonical.evalExpr 250 [] envB []
                (.index (.var "data") (.binOp .sub (.var "i") (.u64Lit 1))) =
                some (.u64 (getByte xs (k - 1))) :=
              eval_data_at_sub 247 xs envB k 1 hDataB hIB hk1 hk (by decide)
            rw [eval_letE_step 250 [] envB [] "p1" _ _ _ hp1e]
            let envP1 : CanonEnv := envBind envB "p1" (.u64 (getByte xs (k - 1)))
            have hrp1 : WrelaCore.Core.Canonical.evalExpr 249 [] envP1 []
                (.binOp .and (.binOp .ge (.var "p1") (.u64Lit 194)) (.binOp .le (.var "p1") (.u64Lit 244))) =
                some (.bool (decide (194 ≤ getByte xs (k - 1) ∧ getByte xs (k - 1) ≤ 244))) :=
              eval_in_range 246 envP1 "p1" (getByte xs (k - 1)) 194 244 rfl (by decide) (by decide)
            rw [eval_ifE_step 249 [] envP1 [] _ _ _ _ hrp1]
            by_cases hp1ok : 194 ≤ getByte xs (k - 1) ∧ getByte xs (k - 1) ≤ 244
            · simp [hp1ok]; rfl
            · simp only [hp1ok, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hcp1 : WrelaCore.Core.Canonical.evalExpr 248 [] envP1 []
                  (.binOp .and
                    (.binOp .and (.binOp .ge (.var "p1") (.u64Lit 128)) (.binOp .le (.var "p1") (.u64Lit 191)))
                    (.binOp .ge (.var "i") (.u64Lit 2))) =
                  some (.bool (decide ((128 ≤ getByte xs (k - 1) ∧ getByte xs (k - 1) ≤ 191) ∧ k ≥ 2))) := by
                have hA := eval_in_range 244 envP1 "p1" (getByte xs (k - 1)) 128 191 rfl (by decide) (by decide)
                have hB : WrelaCore.Core.Canonical.evalExpr 247 [] envP1 [] (.binOp .ge (.var "i") (.u64Lit 2)) =
                    some (.bool (decide (k ≥ 2))) := by
                  rw [eval_binOp_step 246 [] envP1 [] .ge (.var "i") (.u64Lit 2) (.u64 k) (.u64 2) rfl rfl]; rfl
                rw [eval_binOp_step 247 [] envP1 [] .and _ _ _ _ hA hB]; simp [evalBinOp]
              rw [eval_ifE_step 248 [] envP1 [] _ _ _ _ hcp1]
              by_cases hcont1 : (128 ≤ getByte xs (k - 1) ∧ getByte xs (k - 1) ≤ 191) ∧ k ≥ 2
              · simp only [hcont1, decide_true, ↓reduceIte]
                have hp2e : WrelaCore.Core.Canonical.evalExpr 247 [] envP1 []
                    (.index (.var "data") (.binOp .sub (.var "i") (.u64Lit 2))) =
                    some (.u64 (getByte xs (k - 2))) :=
                  eval_data_at_sub 244 xs envP1 k 2 rfl rfl hcont1.2 hk (by decide)
                rw [eval_letE_step 247 [] envP1 [] "p2" _ _ _ hp2e]
                let envP2 : CanonEnv := envBind envP1 "p2" (.u64 (getByte xs (k - 2)))
                have hrp2 : WrelaCore.Core.Canonical.evalExpr 246 [] envP2 []
                    (.binOp .and (.binOp .ge (.var "p2") (.u64Lit 224)) (.binOp .le (.var "p2") (.u64Lit 244))) =
                    some (.bool (decide (224 ≤ getByte xs (k - 2) ∧ getByte xs (k - 2) ≤ 244))) :=
                  eval_in_range 243 envP2 "p2" (getByte xs (k - 2)) 224 244 rfl (by decide) (by decide)
                rw [eval_ifE_step 246 [] envP2 [] _ _ _ _ hrp2]
                by_cases hp2ok : 224 ≤ getByte xs (k - 2) ∧ getByte xs (k - 2) ≤ 244
                · simp [hp2ok]; rfl
                · simp only [hp2ok, decide_false, Bool.false_eq_true, ↓reduceIte]
                  have hcp2 : WrelaCore.Core.Canonical.evalExpr 245 [] envP2 []
                      (.binOp .and
                        (.binOp .and (.binOp .ge (.var "p2") (.u64Lit 128)) (.binOp .le (.var "p2") (.u64Lit 191)))
                        (.binOp .ge (.var "i") (.u64Lit 3))) =
                      some (.bool (decide ((128 ≤ getByte xs (k - 2) ∧ getByte xs (k - 2) ≤ 191) ∧ k ≥ 3))) := by
                    have hA := eval_in_range 241 envP2 "p2" (getByte xs (k - 2)) 128 191 rfl (by decide) (by decide)
                    have hB : WrelaCore.Core.Canonical.evalExpr 244 [] envP2 [] (.binOp .ge (.var "i") (.u64Lit 3)) =
                        some (.bool (decide (k ≥ 3))) := by
                      rw [eval_binOp_step 243 [] envP2 [] .ge (.var "i") (.u64Lit 3) (.u64 k) (.u64 3) rfl rfl]; rfl
                    rw [eval_binOp_step 244 [] envP2 [] .and _ _ _ _ hA hB]; simp [evalBinOp]
                  rw [eval_ifE_step 245 [] envP2 [] _ _ _ _ hcp2]
                  by_cases hcont2 : (128 ≤ getByte xs (k - 2) ∧ getByte xs (k - 2) ≤ 191) ∧ k ≥ 3
                  · simp only [hcont2, decide_true, ↓reduceIte]
                    have hp3e : WrelaCore.Core.Canonical.evalExpr 244 [] envP2 []
                        (.index (.var "data") (.binOp .sub (.var "i") (.u64Lit 3))) =
                        some (.u64 (getByte xs (k - 3))) :=
                      eval_data_at_sub 241 xs envP2 k 3 rfl rfl hcont2.2 hk (by decide)
                    rw [eval_letE_step 244 [] envP2 [] "p3" _ _ _ hp3e]
                    exact eval_in_range 241 (envBind envP2 "p3" (.u64 (getByte xs (k - 3))))
                      "p3" (getByte xs (k - 3)) 240 244 rfl (by decide) (by decide)
                  · simp [hcont2]; rfl
              · simp [hcont1]; rfl
          · simp [hk1]; rfl
        · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
          -- Case 3: b <= 193
          have hc3 : WrelaCore.Core.Canonical.evalExpr 251 [] envB [] (.binOp .le (.var "b") (.u64Lit 193)) =
              some (.bool (decide (getByte xs k ≤ 193))) := by
            rw [eval_binOp_step 250 [] envB [] .le (.var "b") (.u64Lit 193) _ (.u64 193) hBB rfl]; rfl
          rw [eval_ifE_step 251 [] envB [] _ _ _ _ hc3]
          by_cases h3 : getByte xs k ≤ 193
          · simp [h3]; rfl
          · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
            -- Case 4: b <= 223 (2-byte)
            have hc4 : WrelaCore.Core.Canonical.evalExpr 250 [] envB [] (.binOp .le (.var "b") (.u64Lit 223)) =
                some (.bool (decide (getByte xs k ≤ 223))) := by
              rw [eval_binOp_step 249 [] envB [] .le (.var "b") (.u64Lit 223) _ (.u64 223) hBB rfl]; rfl
            rw [eval_ifE_step 250 [] envB [] _ _ _ _ hc4]
            by_cases h4 : getByte xs k ≤ 223
            · simp only [h4, decide_true, ↓reduceIte]
              have hlt1E : WrelaCore.Core.Canonical.evalExpr 249 [] envB []
                  (.binOp .lt (.binOp .add (.var "i") (.u64Lit 1)) (.call "len" [.var "data"])) =
                  some (.bool (decide (k + 1 < xs.length))) := by
                have ha : WrelaCore.Core.Canonical.evalExpr 248 [] envB [] (.binOp .add (.var "i") (.u64Lit 1)) = some (.u64 (k + 1)) := by
                  rw [eval_binOp_step 247 [] envB [] .add (.var "i") (.u64Lit 1) (.u64 k) (.u64 1) hIB rfl]
                  have hrg : u64InRange (k + 1) = true := by unfold u64InRange; simp; omega
                  simp [evalBinOp, hrg]
                have hl : WrelaCore.Core.Canonical.evalExpr 248 [] envB [] (.call "len" [.var "data"]) = some (.u64 xs.length) := by
                  rw [eval_len_var 246 [] envB [] "data" vals hDataB]; simp [vals]
                rw [eval_binOp_step 248 [] envB [] .lt _ _ _ _ ha hl]; rfl
              rw [eval_ifE_step 249 [] envB [] _ _ _ _ hlt1E]
              by_cases hlt1 : k + 1 < xs.length
              · simp only [hlt1, decide_true, ↓reduceIte]
                have hb1e : WrelaCore.Core.Canonical.evalExpr 248 [] envB []
                    (.index (.var "data") (.binOp .add (.var "i") (.u64Lit 1))) =
                    some (.u64 (getByte xs (k + 1))) :=
                  eval_data_at_add 245 xs envB k 1 hDataB hIB hlt1 hLen
                rw [eval_letE_step 248 [] envB [] "b1" _ _ _ hb1e]
                let env1 : CanonEnv := envBind envB "b1" (.u64 (getByte xs (k + 1)))
                have hA := eval_in_range 244 env1 "b1" (getByte xs (k + 1)) 128 191 rfl (by decide) (by decide)
                have hB := eval_next_non_cont 241 xs env1 k 2 rfl rfl hLen (by omega)
                rw [eval_binOp_step 247 [] env1 [] .and _ _ _ _ hA hB]; rfl
              · simp [hlt1]; rfl
            · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte]
              -- Case 5: b <= 239 (3-byte)
              have hc5 : WrelaCore.Core.Canonical.evalExpr 249 [] envB [] (.binOp .le (.var "b") (.u64Lit 239)) =
                  some (.bool (decide (getByte xs k ≤ 239))) := by
                rw [eval_binOp_step 248 [] envB [] .le (.var "b") (.u64Lit 239) _ (.u64 239) hBB rfl]; rfl
              rw [eval_ifE_step 249 [] envB [] _ _ _ _ hc5]
              by_cases h5 : getByte xs k ≤ 239
              · simp only [h5, decide_true, ↓reduceIte]
                have hlt2E : WrelaCore.Core.Canonical.evalExpr 248 [] envB []
                    (.binOp .lt (.binOp .add (.var "i") (.u64Lit 2)) (.call "len" [.var "data"])) =
                    some (.bool (decide (k + 2 < xs.length))) := by
                  have ha : WrelaCore.Core.Canonical.evalExpr 247 [] envB [] (.binOp .add (.var "i") (.u64Lit 2)) = some (.u64 (k + 2)) := by
                    rw [eval_binOp_step 246 [] envB [] .add (.var "i") (.u64Lit 2) (.u64 k) (.u64 2) hIB rfl]
                    have hrg : u64InRange (k + 2) = true := by unfold u64InRange; simp; omega
                    simp [evalBinOp, hrg]
                  have hl : WrelaCore.Core.Canonical.evalExpr 247 [] envB [] (.call "len" [.var "data"]) = some (.u64 xs.length) := by
                    rw [eval_len_var 245 [] envB [] "data" vals hDataB]; simp [vals]
                  rw [eval_binOp_step 247 [] envB [] .lt _ _ _ _ ha hl]; rfl
                rw [eval_ifE_step 248 [] envB [] _ _ _ _ hlt2E]
                by_cases hlt2 : k + 2 < xs.length
                · simp only [hlt2, decide_true, ↓reduceIte]
                  have hb1e := eval_data_at_add 244 xs envB k 1 hDataB hIB (by omega) hLen
                  rw [eval_letE_step 247 [] envB [] "b1" _ _ _ hb1e]
                  let env1 : CanonEnv := envBind envB "b1" (.u64 (getByte xs (k + 1)))
                  have hb2e := eval_data_at_add 243 xs env1 k 2 rfl rfl hlt2 hLen
                  rw [eval_letE_step 246 [] env1 [] "b2" _ _ _ hb2e]
                  let env2 : CanonEnv := envBind env1 "b2" (.u64 (getByte xs (k + 2)))
                  have hC1 := eval_in_range 242 env2 "b1" (getByte xs (k + 1)) 128 191 rfl (by decide) (by decide)
                  have hC2 := eval_in_range 241 env2 "b2" (getByte xs (k + 2)) 128 191 rfl (by decide) (by decide)
                  have hOv : WrelaCore.Core.Canonical.evalExpr 243 [] env2 []
                      (.ifE (.binOp .eq (.var "b") (.u64Lit 224)) (.binOp .ge (.var "b1") (.u64Lit 160)) (.boolLit true)) =
                      some (.bool (if getByte xs k = 224 then decide (getByte xs (k + 1) ≥ 160) else true)) := by
                    have heq : WrelaCore.Core.Canonical.evalExpr 242 [] env2 [] (.binOp .eq (.var "b") (.u64Lit 224)) =
                        some (.bool (getByte xs k == 224)) := by
                      rw [eval_binOp_step 241 [] env2 [] .eq (.var "b") (.u64Lit 224) _ (.u64 224) rfl rfl]; rfl
                    rw [eval_ifE_step 242 [] env2 [] _ _ _ _ heq]
                    by_cases h224 : getByte xs k = 224
                    · simp only [h224, beq_self_eq_true, ↓reduceIte]
                      rw [eval_binOp_step 241 [] env2 [] .ge (.var "b1") (.u64Lit 160) _ (.u64 160) rfl rfl]; rfl
                    · have hbf : (getByte xs k == 224) = false := beq_false_of_ne h224
                      simp [h224, hbf]; rfl
                  have hSur : WrelaCore.Core.Canonical.evalExpr 242 [] env2 []
                      (.ifE (.binOp .eq (.var "b") (.u64Lit 237)) (.binOp .le (.var "b1") (.u64Lit 159)) (.boolLit true)) =
                      some (.bool (if getByte xs k = 237 then decide (getByte xs (k + 1) ≤ 159) else true)) := by
                    have heq : WrelaCore.Core.Canonical.evalExpr 241 [] env2 [] (.binOp .eq (.var "b") (.u64Lit 237)) =
                        some (.bool (getByte xs k == 237)) := by
                      rw [eval_binOp_step 240 [] env2 [] .eq (.var "b") (.u64Lit 237) _ (.u64 237) rfl rfl]; rfl
                    rw [eval_ifE_step 241 [] env2 [] _ _ _ _ heq]
                    by_cases h237 : getByte xs k = 237
                    · simp only [h237, beq_self_eq_true, ↓reduceIte]
                      rw [eval_binOp_step 240 [] env2 [] .le (.var "b1") (.u64Lit 159) _ (.u64 159) rfl rfl]; rfl
                    · have hbf : (getByte xs k == 237) = false := beq_false_of_ne h237
                      simp [h237, hbf]; rfl
                  have hNxt := eval_next_non_cont 236 xs env2 k 3 rfl rfl hLen (by omega)
                  have hR1 := eval_binOp_step 242 [] env2 [] .and _ _ _ _ hSur hNxt
                  have hR2 := eval_binOp_step 243 [] env2 [] .and _ _ _ _ hOv hR1
                  have hR3 := eval_binOp_step 244 [] env2 [] .and _ _ _ _ hC2 hR2
                  rw [eval_binOp_step 245 [] env2 [] .and _ _ _ _ hC1 hR3]
                  simp [evalBinOp, Bool.and_assoc]
                · simp [hlt2]; rfl
              · simp only [h5, decide_false, Bool.false_eq_true, ↓reduceIte]
                -- Case 6: b <= 244 (4-byte)
                have hc6 : WrelaCore.Core.Canonical.evalExpr 248 [] envB [] (.binOp .le (.var "b") (.u64Lit 244)) =
                    some (.bool (decide (getByte xs k ≤ 244))) := by
                  rw [eval_binOp_step 247 [] envB [] .le (.var "b") (.u64Lit 244) _ (.u64 244) hBB rfl]; rfl
                rw [eval_ifE_step 248 [] envB [] _ _ _ _ hc6]
                by_cases h6 : getByte xs k ≤ 244
                · simp only [h6, decide_true, ↓reduceIte]
                  have hlt3E : WrelaCore.Core.Canonical.evalExpr 247 [] envB []
                      (.binOp .lt (.binOp .add (.var "i") (.u64Lit 3)) (.call "len" [.var "data"])) =
                      some (.bool (decide (k + 3 < xs.length))) := by
                    have ha : WrelaCore.Core.Canonical.evalExpr 246 [] envB [] (.binOp .add (.var "i") (.u64Lit 3)) = some (.u64 (k + 3)) := by
                      rw [eval_binOp_step 245 [] envB [] .add (.var "i") (.u64Lit 3) (.u64 k) (.u64 3) hIB rfl]
                      have hrg : u64InRange (k + 3) = true := by unfold u64InRange; simp; omega
                      simp [evalBinOp, hrg]
                    have hl : WrelaCore.Core.Canonical.evalExpr 246 [] envB [] (.call "len" [.var "data"]) = some (.u64 xs.length) := by
                      rw [eval_len_var 244 [] envB [] "data" vals hDataB]; simp [vals]
                    rw [eval_binOp_step 246 [] envB [] .lt _ _ _ _ ha hl]; rfl
                  rw [eval_ifE_step 247 [] envB [] _ _ _ _ hlt3E]
                  by_cases hlt3 : k + 3 < xs.length
                  · simp only [hlt3, decide_true, ↓reduceIte]
                    have hb1e := eval_data_at_add 243 xs envB k 1 hDataB hIB (by omega) hLen
                    rw [eval_letE_step 246 [] envB [] "b1" _ _ _ hb1e]
                    let env1 : CanonEnv := envBind envB "b1" (.u64 (getByte xs (k + 1)))
                    have hb2e := eval_data_at_add 242 xs env1 k 2 rfl rfl (by omega) hLen
                    rw [eval_letE_step 245 [] env1 [] "b2" _ _ _ hb2e]
                    let env2 : CanonEnv := envBind env1 "b2" (.u64 (getByte xs (k + 2)))
                    have hb3e := eval_data_at_add 241 xs env2 k 3 rfl rfl hlt3 hLen
                    rw [eval_letE_step 244 [] env2 [] "b3" _ _ _ hb3e]
                    let env3 : CanonEnv := envBind env2 "b3" (.u64 (getByte xs (k + 3)))
                    have hC1 := eval_in_range 240 env3 "b1" (getByte xs (k + 1)) 128 191 rfl (by decide) (by decide)
                    have hC2 := eval_in_range 239 env3 "b2" (getByte xs (k + 2)) 128 191 rfl (by decide) (by decide)
                    have hC3 := eval_in_range 238 env3 "b3" (getByte xs (k + 3)) 128 191 rfl (by decide) (by decide)
                    have hOv : WrelaCore.Core.Canonical.evalExpr 240 [] env3 []
                        (.ifE (.binOp .eq (.var "b") (.u64Lit 240)) (.binOp .ge (.var "b1") (.u64Lit 144)) (.boolLit true)) =
                        some (.bool (if getByte xs k = 240 then decide (getByte xs (k + 1) ≥ 144) else true)) := by
                      have heq : WrelaCore.Core.Canonical.evalExpr 239 [] env3 [] (.binOp .eq (.var "b") (.u64Lit 240)) =
                          some (.bool (getByte xs k == 240)) := by
                        rw [eval_binOp_step 238 [] env3 [] .eq (.var "b") (.u64Lit 240) _ (.u64 240) rfl rfl]; rfl
                      rw [eval_ifE_step 239 [] env3 [] _ _ _ _ heq]
                      by_cases h240 : getByte xs k = 240
                      · simp only [h240, beq_self_eq_true, ↓reduceIte]
                        rw [eval_binOp_step 238 [] env3 [] .ge (.var "b1") (.u64Lit 144) _ (.u64 144) rfl rfl]; rfl
                      · have hbf : (getByte xs k == 240) = false := beq_false_of_ne h240
                        simp [h240, hbf]; rfl
                    have hMax : WrelaCore.Core.Canonical.evalExpr 239 [] env3 []
                        (.ifE (.binOp .eq (.var "b") (.u64Lit 244)) (.binOp .le (.var "b1") (.u64Lit 143)) (.boolLit true)) =
                        some (.bool (if getByte xs k = 244 then decide (getByte xs (k + 1) ≤ 143) else true)) := by
                      have heq : WrelaCore.Core.Canonical.evalExpr 238 [] env3 [] (.binOp .eq (.var "b") (.u64Lit 244)) =
                          some (.bool (getByte xs k == 244)) := by
                        rw [eval_binOp_step 237 [] env3 [] .eq (.var "b") (.u64Lit 244) _ (.u64 244) rfl rfl]; rfl
                      rw [eval_ifE_step 238 [] env3 [] _ _ _ _ heq]
                      by_cases h244 : getByte xs k = 244
                      · simp only [h244, beq_self_eq_true, ↓reduceIte]
                        rw [eval_binOp_step 237 [] env3 [] .le (.var "b1") (.u64Lit 143) _ (.u64 143) rfl rfl]; rfl
                      · have hbf : (getByte xs k == 244) = false := beq_false_of_ne h244
                        simp [h244, hbf]; rfl
                    have hNxt := eval_next_non_cont 233 xs env3 k 4 rfl rfl hLen (by omega)
                    have hR1 := eval_binOp_step 239 [] env3 [] .and _ _ _ _ hMax hNxt
                    have hR2 := eval_binOp_step 240 [] env3 [] .and _ _ _ _ hOv hR1
                    have hR3 := eval_binOp_step 241 [] env3 [] .and _ _ _ _ hC3 hR2
                    have hR4 := eval_binOp_step 242 [] env3 [] .and _ _ _ _ hC2 hR3
                    rw [eval_binOp_step 243 [] env3 [] .and _ _ _ _ hC1 hR4]
                    simp [evalBinOp, Bool.and_assoc]
                  · simp [hlt3]; rfl
                · simp [h6]; rfl)]
  simp only [Option.some.injEq, CanonVal.bool.injEq, List.all_eq_true]
  constructor
  · intro hAll j hj
    have hmem : j ∈ (List.range xs.length).map (fun k => 0 + k) :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, by omega⟩
    exact hAll j hmem
  · intro hAll j hmem
    rw [List.mem_map] at hmem; rcases hmem with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk; simp only [Nat.zero_add]; exact hAll k (by omega)

private theorem eval_ensure_utf8 (xs : List Word) (hLen : xs.length ≤ 1024) :
    evalProp []
      (envBind [("data", .seq (xs.map wordToCanonVal))] "result" (.u64 (countLeadsFrom xs 0))) []
      (match canonicalBehavior with | .pure p => p.ensure | _ => .boolLit false) := by
  unfold evalProp
  have hfuel : CANON_EVAL_FUEL = 255 + 1 := rfl
  rw [hfuel]
  dsimp only [canonicalBehavior]
  let vals := xs.map wordToCanonVal
  let env : CanonEnv := envBind [("data", .seq vals)] "result" (.u64 (countLeadsFrom xs 0))
  have hLen254 : WrelaCore.Core.Canonical.evalExpr 254 [] env [] (.call "len" [.var "data"]) = some (.u64 xs.length) := by
    rw [eval_len_var 252 [] env [] "data" vals rfl]; simp [vals]
  have hCnt : WrelaCore.Core.Canonical.evalExpr 255 [] env []
      (.quant .countQ "i" (.u64Lit 0) (.call "len" [.var "data"])
        (.binOp .or
          (.binOp .lt (.index (.var "data") (.var "i")) (.u64Lit 128))
          (.binOp .ge (.index (.var "data") (.var "i")) (.u64Lit 192)))) =
      some (.u64 (countLeadsFrom xs 0)) := by
    rw [eval_quant_count_eq 254 [] env [] "i" _ _ _ 0 xs.length (fun i => isLeadOrAscii (getByte xs i))
      rfl hLen254 (Nat.zero_le _) (by unfold CANON_MAX_LIST_LEN; omega)
      (by
        intro k hk; simp only [Nat.zero_add]
        let envI : CanonEnv := envBind env "i" (.u64 k)
        have hidx : WrelaCore.Core.Canonical.evalExpr 252 [] envI [] (.index (.var "data") (.var "i")) = some (.u64 (getByte xs k)) := by
          rw [eval_index_step 251 [] envI [] (.var "data") (.var "i") vals k rfl rfl,
              List.getElem?_eq_getElem (by simp [vals]; exact hk)]
          simp [vals, wordToCanonVal, getByte, List.getElem?_eq_getElem hk]
        have h1 : WrelaCore.Core.Canonical.evalExpr 253 [] envI [] (.binOp .lt (.index (.var "data") (.var "i")) (.u64Lit 128)) =
            some (.bool (decide (getByte xs k < 128))) := by
          rw [eval_binOp_step 252 [] envI [] .lt _ (.u64Lit 128) _ (.u64 128) hidx rfl]; rfl
        have h2 : WrelaCore.Core.Canonical.evalExpr 253 [] envI [] (.binOp .ge (.index (.var "data") (.var "i")) (.u64Lit 192)) =
            some (.bool (decide (getByte xs k ≥ 192))) := by
          rw [eval_binOp_step 252 [] envI [] .ge _ (.u64Lit 192) _ (.u64 192) hidx rfl]; rfl
        rw [eval_binOp_step 253 [] envI [] .or _ _ _ _ h1 h2]
        simp [evalBinOp, isLeadOrAscii])]
    rfl
  rw [eval_binOp_step 255 [] env [] .eq (.var "result") _ _ _ rfl hCnt]
  simp [evalBinOp, evalValEq]

-- RV64IM modular step helpers for canonical_utf8
private theorem cont_step (s : MachineState) (idx : Nat) (src : Reg) (off : BitVec 13) (w : Word)
    (hsc : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hsrc : s.getReg src = w) (hw : w.toNat ≤ 255) (hx15 : s.getReg .x15 = 64#64)
    (hfetch1 : candidateWords[idx]? = some (encode (.ADDI .x30 src 0xf80#12)))
    (hfetch2 : candidateWords[idx + 1]? = some (encode (.BGEU .x30 .x15 off)))
    (hidx : 4 * (idx + 2) < 2 ^ 64)
    (hpc1 : (CODE_BASE + BitVec.ofNat 64 (4 * idx)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)))
    (hpc2 : (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1))) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)))
    (hrej : (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1))) + BitVec.signExtend 64 off = CODE_BASE + 308#64)
    (heven : off.toNat % 2 = 0)
    (halignT : isAlignedPC ((CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1))) + BitVec.signExtend 64 off) = true) :
    ∃ s', stepN 2 s = some s' ∧ s'.code = loadWords CODE_BASE candidateWords ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + { alu := 1, mem := 0, branch := 1, mulDiv := 0 } ∧
      (∀ r, r ≠ .x30 → s'.getReg r = s.getReg r) ∧
      ((128 ≤ w.toNat ∧ w.toNat ≤ 191 ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2))) ∨
       (¬ (128 ≤ w.toNat ∧ w.toNat ≤ 191) ∧ s'.pc = CODE_BASE + 308#64)) := by
  obtain ⟨s1, hs1, hp1, hc1, hm1, hco1, hr1⟩ := mk_step_reg (by
    have hf : s.code s.pc = some (encode (.ADDI .x30 src 0xf80#12)) := by
      rw [hsc, hpc]; exact fetch_at idx (.ADDI .x30 src 0xf80#12) hfetch1 (by omega)
    have hst := step_ADDI s .x30 src 0xf80#12 hf
    rw [hpc, hpc1, hsrc] at hst; exact hst) (by decide)
  rw [hsc] at hc1
  have hult : BitVec.ult (s1.getReg .x30) (s1.getReg .x15) = decide (128 ≤ w.toNat ∧ w.toNat ≤ 191) := by
    rw [hr1 .x30, hr1 .x15]; simp only [↓reduceIte, reduceCtorEq, hx15]
    exact cont_check_ult w hw
  by_cases hc : 128 ≤ w.toNat ∧ w.toNat ≤ 191
  · obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_pc (by
      have hf : s1.code s1.pc = some (encode (.BGEU .x30 .x15 off)) := by
        rw [hc1, hp1]; exact fetch_at (idx + 1) (.BGEU .x30 .x15 off) hfetch2 (by omega)
      have hst := step_BGEU s1 .x30 .x15 off hf heven (fun _ => by rw [hp1]; exact halignT)
      rw [hult, hp1, hpc2] at hst; simp [hc] at hst; exact hst)
    rw [hc1] at hc2; rw [hm1] at hm2; rw [hco1] at hco2
    refine ⟨s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2]; rfl,
      hc2, hm2, by rw [hco2]; cases s.cost; rfl,
      fun r hr => by rw [hr2 r, hr1 r]; simp [hr], Or.inl ⟨hc.1, hc.2, hp2⟩⟩
  · obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_pc (by
      have hf : s1.code s1.pc = some (encode (.BGEU .x30 .x15 off)) := by
        rw [hc1, hp1]; exact fetch_at (idx + 1) (.BGEU .x30 .x15 off) hfetch2 (by omega)
      have hst := step_BGEU s1 .x30 .x15 off hf heven (fun _ => by rw [hp1]; exact halignT)
      rw [hult, hp1, hrej] at hst; simp [hc] at hst; exact hst)
    rw [hc1] at hc2; rw [hm1] at hm2; rw [hco1] at hco2
    refine ⟨s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2]; rfl,
      hc2, hm2, by rw [hco2]; cases s.cost; rfl,
      fun r hr => by rw [hr2 r, hr1 r]; simp [hr], Or.inr ⟨hc, hp2⟩⟩

private theorem advance_step (s : MachineState) (baseIdx k : Nat) (kImm ptrImm : BitVec 12) (jOff : BitVec 21)
    (i sc : Nat) (hi : i + k < 2 ^ 64) (hptr : 8 * (i + k) < 2 ^ 64) (hscB : sc + 1 < 2 ^ 64)
    (hsc : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * baseIdx))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 i)
    (hx6 : s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * i))
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 sc)
    (hcase : (baseIdx = 8 ∧ k = 1 ∧ kImm = 1#12 ∧ ptrImm = 8#12 ∧ jOff = BitVec.ofNat 21 (2097152 - 24)) ∨
             (baseIdx = 21 ∧ k = 2 ∧ kImm = 2#12 ∧ ptrImm = 16#12 ∧ jOff = BitVec.ofNat 21 (2097152 - 76)) ∨
             (baseIdx = 43 ∧ k = 3 ∧ kImm = 3#12 ∧ ptrImm = 24#12 ∧ jOff = BitVec.ofNat 21 (2097152 - 164)) ∨
             (baseIdx = 68 ∧ k = 4 ∧ kImm = 4#12 ∧ ptrImm = 32#12 ∧ jOff = BitVec.ofNat 21 (2097152 - 264))) :
    ∃ s', stepN 4 s = some s' ∧ s'.pc = CODE_BASE + 20#64 ∧ s'.code = loadWords CODE_BASE candidateWords ∧
      s'.mem = s.mem ∧ s'.cost = s.cost + { alu := 3, mem := 0, branch := 1, mulDiv := 0 } ∧
      s'.getReg .x5 = BitVec.ofNat 64 (i + k) ∧
      s'.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * (i + k)) ∧
      s'.getReg .x7 = BitVec.ofNat 64 (sc + 1) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s'.getReg r = s.getReg r) := by
  have hdata :
      candidateWords[baseIdx]? = some (encode (.ADDI .x5 .x5 kImm)) ∧
      candidateWords[baseIdx + 1]? = some (encode (.ADDI .x6 .x6 ptrImm)) ∧
      candidateWords[baseIdx + 2]? = some (encode (.ADDI .x7 .x7 1#12)) ∧
      candidateWords[baseIdx + 3]? = some (encode (.JAL .x0 jOff)) ∧
      BitVec.signExtend 64 kImm = BitVec.ofNat 64 k ∧
      BitVec.signExtend 64 ptrImm = BitVec.ofNat 64 (8 * k) ∧
      (CODE_BASE + BitVec.ofNat 64 (4 * baseIdx)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (baseIdx + 1)) ∧
      (CODE_BASE + BitVec.ofNat 64 (4 * (baseIdx + 1))) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (baseIdx + 2)) ∧
      (CODE_BASE + BitVec.ofNat 64 (4 * (baseIdx + 2))) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (baseIdx + 3)) ∧
      (CODE_BASE + BitVec.ofNat 64 (4 * (baseIdx + 3))) + BitVec.signExtend 64 jOff = CODE_BASE + 20#64 ∧
      jOff.toNat % 2 = 0 ∧
      4 * (baseIdx + 3) < 2 ^ 64 := by
    rcases hcase with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
                      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by omega⟩
  obtain ⟨hf0, hf1, hf2, hf3, hkE, hpE, hp01, hp12, hp23, hjT, hjE, hbLt⟩ := hdata
  obtain ⟨s1, hs1, hp1, hc1, hm1, hco1, hr1⟩ := mk_step_reg (by
    have hf : s.code s.pc = some (encode (.ADDI .x5 .x5 kImm)) := by
      rw [hsc, hpc]; exact fetch_at baseIdx (.ADDI .x5 .x5 kImm) hf0 (by omega)
    have hst := step_ADDI s .x5 .x5 kImm hf
    rw [hpc, hp01, hx5, ofNat_add_imm i k kImm hkE hi] at hst; exact hst) (by decide)
  rw [hsc] at hc1
  obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_reg (by
    have hf : s1.code s1.pc = some (encode (.ADDI .x6 .x6 ptrImm)) := by
      rw [hc1, hp1]; exact fetch_at (baseIdx + 1) (.ADDI .x6 .x6 ptrImm) hf1 (by omega)
    have hx6_1 : s1.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * i) := by rw [hr1 .x6]; simp [hx6]
    have hst := step_ADDI s1 .x6 .x6 ptrImm hf
    rw [hp1, hp12, hx6_1, addr_add_imm IN_BASE (8 * i) (8 * k) ptrImm hpE (by omega),
        show 8 * i + 8 * k = 8 * (i + k) by omega] at hst
    exact hst) (by decide)
  rw [hc1] at hc2; rw [hm1] at hm2; rw [hco1] at hco2
  obtain ⟨s3, hs3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_reg (by
    have hf : s2.code s2.pc = some (encode (.ADDI .x7 .x7 1#12)) := by
      rw [hc2, hp2]; exact fetch_at (baseIdx + 2) (.ADDI .x7 .x7 1#12) hf2 (by omega)
    have hx7_2 : s2.getReg .x7 = BitVec.ofNat 64 sc := by rw [hr2 .x7, hr1 .x7]; simp [hx7]
    have hst := step_ADDI s2 .x7 .x7 1#12 hf
    rw [hp2, hp23, hx7_2, ofNat_add_imm sc 1 1#12 rfl hscB] at hst; exact hst) (by decide)
  rw [hc2] at hc3; rw [hm2] at hm3; rw [hco2] at hco3
  obtain ⟨s4, hs4, hp4, hc4, hm4, hco4, hr4⟩ := mk_step_pc (by
    have hf : s3.code s3.pc = some (encode (.JAL .x0 jOff)) := by
      rw [hc3, hp3]; exact fetch_at (baseIdx + 3) (.JAL .x0 jOff) hf3 (by omega)
    have hst := step_JAL s3 .x0 jOff hf hjE (by rw [hp3, hjT]; decide)
    simp only [MachineState.setReg_x0] at hst
    rw [hp3, hjT] at hst; exact hst)
  rw [hc3] at hc4; rw [hm3] at hm4; rw [hco3] at hco4
  refine ⟨s4,
    by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4]; rfl,
    hp4, hc4, hm4, by rw [hco4]; cases s.cost; rfl,
    by simp [hr4, hr3, hr2, hr1],
    by simp [hr4, hr3, hr2],
    by rw [hr4, hr3]; rfl,
    fun r h5 h6 h7 => by rw [hr4 r, hr3 r, hr2 r, hr1 r]; simp [h5, h6, h7]⟩

theorem candidate_total_correct :
  WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, ?_, ?_⟩
  · intro param hp; simp at hp; subst hp; rfl
  · intro inp argVals entropyTape seedOpstTape hArgs hDom _
    cases hArr : inp.arrays with
    | nil => simp [pureInputToArgs, hArr] at hArgs
    | cons xs arrRest =>
      cases arrRest with
      | cons _ _ =>
        rw [hArr] at hArgs
        cases hSc : inp.scalars <;> simp [pureInputToArgs] at hArgs
      | nil =>
        cases hSc : inp.scalars with
        | cons _ _ => simp [pureInputToArgs, hArr, hSc] at hArgs
        | nil =>
          have hBounds : xs.length ≤ 1024 ∧ argVals = [.seq (xs.map wordToCanonVal)] := by
            simp only [pureInputToArgs, hArr, hSc, Nat.zero_le, decide_true, Bool.true_and,
              Option.map_some] at hArgs
            split at hArgs
            · rename_i hle; simp only [decide_eq_true_eq] at hle
              exact ⟨hle, (Option.some.inj hArgs).symm⟩
            · cases hArgs
          rcases hBounds with ⟨hLen, rfl⟩
          have hInpEq : inp = { arrays := [xs], scalars := [] } := by cases inp; simp_all
          subst hInpEq
          have hBytes : ∀ i (hi : i < xs.length), (xs[i]'hi).toNat ≤ 255 := by
            rcases hDom with ⟨_, pEnv, hpEnv, hProp⟩
            have hpEq : pEnv = [("data", .seq (xs.map wordToCanonVal))] := by
              simp [bindParams] at hpEnv; exact hpEnv.symm
            subst hpEq
            exact extract_dom_utf8 xs hLen hProp
          let s0 := initPureStateAtFrame standardFrame candidateWords
            { arrays := [xs], scalars := [] } entropyTape seedOpstTape
          have hcode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
          have hpc0 : s0.pc = CODE_BASE := rfl
          have hcost0 : s0.cost = CostVec.zero := rfl
          have hmem0Eq : s0.mem = initMemWords IN_BASE xs := by
            simp [s0, initPureStateAtFrame, standardFrame]
          have hmem0 : ∀ i (hi : i < xs.length),
              readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = xs[i]'hi := by
            intro i hi; rw [hmem0Eq]; exact readDword_initMemWords IN_BASE xs i hi (by omega)
          -- Prologue: 5 instructions (idx 0..4) -> loop at idx 5 (PC = CODE_BASE + 20)
          obtain ⟨s1, hs1, hp1, hc1, hm1, hco1, hr1⟩ := mk_step_reg (by
            have hf : s0.code s0.pc = some (encode (.ADDI .x5 .x0 0#12)) := by
              rw [hcode0, hpc0]; simpa using fetch_at 0 (.ADDI .x5 .x0 0#12) rfl (by decide)
            have hst := step_ADDI s0 .x5 .x0 0#12 hf
            rw [hpc0] at hst
            simpa [show s0.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
          rw [hcode0] at hc1; rw [hcost0] at hco1
          obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_reg (by
            have hf : s1.code s1.pc = some (encode (.ADDI .x6 .x10 0#12)) := by
              rw [hc1, hp1]; exact fetch_at 1 (.ADDI .x6 .x10 0#12) rfl (by decide)
            have hx10 : s1.getReg .x10 = IN_BASE := by simp [hr1]; rfl
            have hst := step_ADDI s1 .x6 .x10 0#12 hf
            rw [hp1, hx10, add_zero_imm] at hst
            simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide] using hst) (by decide)
          rw [hc1] at hc2; rw [hm1] at hm2; rw [hco1] at hco2
          obtain ⟨s3, hs3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_reg (by
            have hf : s2.code s2.pc = some (encode (.ADDI .x7 .x0 0#12)) := by
              rw [hc2, hp2]; exact fetch_at 2 (.ADDI .x7 .x0 0#12) rfl (by decide)
            have hst := step_ADDI s2 .x7 .x0 0#12 hf
            rw [hp2] at hst
            simpa [show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide,
                   show s2.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
          rw [hc2] at hc3; rw [hm2] at hm3; rw [hco2] at hco3
          obtain ⟨s4, hs4, hp4, hc4, hm4, hco4, hr4⟩ := mk_step_reg (by
            have hf : s3.code s3.pc = some (encode (.ADDI .x15 .x0 64#12)) := by
              rw [hc3, hp3]; exact fetch_at 3 (.ADDI .x15 .x0 64#12) rfl (by decide)
            have hst := step_ADDI s3 .x15 .x0 64#12 hf
            rw [hp3] at hst
            simpa [show (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 by decide,
                   show s3.getReg .x0 + BitVec.signExtend 64 64#12 = 64#64 by simp] using hst) (by decide)
          rw [hc3] at hc4; rw [hm3] at hm4; rw [hco3] at hco4
          obtain ⟨s5, hs5, hp5, hc5, hm5, hco5, hr5⟩ := mk_step_reg (by
            have hf : s4.code s4.pc = some (encode (.ADDI .x28 .x0 128#12)) := by
              rw [hc4, hp4]; exact fetch_at 4 (.ADDI .x28 .x0 128#12) rfl (by decide)
            have hst := step_ADDI s4 .x28 .x0 128#12 hf
            rw [hp4] at hst
            simpa [show (CODE_BASE + 16#64) + 4#64 = CODE_BASE + 20#64 by decide,
                   show s4.getReg .x0 + BitVec.signExtend 64 128#12 = 128#64 by simp] using hst) (by decide)
          rw [hc4] at hc5; rw [hm4] at hm5; rw [hco4] at hco5
          have hpro5 : stepN 5 s0 = some s5 := by
            rw [stepN_cons 4 s0 s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3,
                stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5]; rfl
          have hc5eq : s5.cost = { alu := 5, mem := 0, branch := 0, mulDiv := 0 } := by rw [hco5]; rfl
          -- Two epilogues: accept (idx 72..76) and reject (idx 77..81)
          have hepiAcc : ∀ (s : MachineState) (sc : Nat),
              s.code = loadWords CODE_BASE candidateWords → s.pc = CODE_BASE + 288#64 →
              s.getReg .x1 = HALT_ADDR → s.getReg .x16 = OUT_BASE → s.getReg .x7 = BitVec.ofNat 64 sc →
              ∃ s', stepN 5 s = some s' ∧ s'.pc = HALT_ADDR ∧
                s'.cost = s.cost + { alu := 2, mem := 2, branch := 1, mulDiv := 0 } ∧
                s'.getReg .x10 = BitVec.ofNat 64 sc ∧ s'.getReg .x11 = 0#64 := by
            intro s sc hsc hpc hx1 hx16 hx7
            obtain ⟨t1, ht1, hp1, hc1, _, hco1, hr1⟩ := mk_step_mem (by
              have hf : s.code s.pc = some (encode (.SD .x16 .x0 0#12)) := by
                rw [hsc, hpc]; exact fetch_at 72 (.SD .x16 .x0 0#12) rfl (by decide)
              have hv : isValidAlignedAddr (s.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
                rw [hx16, add_zero_imm]; exact outBase_valid_dword 0 (by decide) (by decide)
              have hst := step_SD s .x16 .x0 0#12 hf hv
              rw [hpc] at hst; simpa [show (CODE_BASE + 288#64) + 4#64 = CODE_BASE + 292#64 by decide] using hst)
            rw [hsc] at hc1
            obtain ⟨t2, ht2, hp2, hc2, _, hco2, hr2⟩ := mk_step_mem (by
              have hf : t1.code t1.pc = some (encode (.SD .x16 .x7 8#12)) := by
                rw [hc1, hp1]; exact fetch_at 73 (.SD .x16 .x7 8#12) rfl (by decide)
              have hv : isValidAlignedAddr (t1.getReg .x16 + BitVec.signExtend 64 8#12) 8 = true := by
                rw [hr1, hx16]; exact outBase_valid_dword 8 (by decide) (by decide)
              have hst := step_SD t1 .x16 .x7 8#12 hf hv
              rw [hp1] at hst; simpa [show (CODE_BASE + 292#64) + 4#64 = CODE_BASE + 296#64 by decide] using hst)
            rw [hc1] at hc2; rw [hco1] at hco2
            obtain ⟨t3, ht3, hp3, hc3, _, hco3, hr3⟩ := mk_step_reg (by
              have hf : t2.code t2.pc = some (encode (.ADDI .x10 .x7 0#12)) := by
                rw [hc2, hp2]; exact fetch_at 74 (.ADDI .x10 .x7 0#12) rfl (by decide)
              have hst := step_ADDI t2 .x10 .x7 0#12 hf
              rw [hp2, hr2, hr1, hx7, add_zero_imm] at hst
              simpa [show (CODE_BASE + 296#64) + 4#64 = CODE_BASE + 300#64 by decide] using hst) (by decide)
            rw [hc2] at hc3; rw [hco2] at hco3
            obtain ⟨t4, ht4, hp4, hc4, _, hco4, hr4⟩ := mk_step_reg (by
              have hf : t3.code t3.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
                rw [hc3, hp3]; exact fetch_at 75 (.ADDI .x11 .x0 0#12) rfl (by decide)
              have hst := step_ADDI t3 .x11 .x0 0#12 hf
              rw [hp3] at hst
              simpa [show (CODE_BASE + 300#64) + 4#64 = CODE_BASE + 304#64 by decide,
                     show t3.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
            rw [hc3] at hc4; rw [hco3] at hco4
            obtain ⟨t5, ht5, hp5, _, _, hco5, hr5⟩ := mk_step_ret (by
              have hf : t4.code t4.pc = some (encode (.JALR .x0 .x1 0#12)) := by
                rw [hc4, hp4]; exact fetch_at 76 (.JALR .x0 .x1 0#12) rfl (by decide)
              have hx1_4 : t4.getReg .x1 = HALT_ADDR := by simp [hr4, hr3, hr2, hr1, hx1]
              have hst := step_JALR t4 .x0 .x1 0#12 hf (by rw [hx1_4]; decide)
              rw [hx1_4] at hst
              simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
            rw [hco4] at hco5
            refine ⟨t5,
              by rw [stepN_cons 4 s t1 ht1, stepN_cons 3 t1 t2 ht2, stepN_cons 2 t2 t3 ht3,
                     stepN_cons 1 t3 t4 ht4, stepN_cons 0 t4 t5 ht5]; rfl,
              hp5, by rw [hco5]; cases s.cost; rfl,
              by rw [hr5, hr4]; simp [hr3], by rw [hr5, hr4]; rfl⟩
          have hepiRej : ∀ (s : MachineState),
              s.code = loadWords CODE_BASE candidateWords → s.pc = CODE_BASE + 308#64 →
              s.getReg .x1 = HALT_ADDR → s.getReg .x16 = OUT_BASE →
              ∃ s', stepN 5 s = some s' ∧ s'.pc = HALT_ADDR ∧
                s'.cost = s.cost + { alu := 2, mem := 2, branch := 1, mulDiv := 0 } ∧
                s'.getReg .x10 = 1#64 ∧ s'.getReg .x11 = 1#64 := by
            intro s hsc hpc hx1 hx16
            obtain ⟨t1, ht1, hp1, hc1, _, hco1, hr1⟩ := mk_step_reg (by
              have hf : s.code s.pc = some (encode (.ADDI .x10 .x0 1#12)) := by
                rw [hsc, hpc]; exact fetch_at 77 (.ADDI .x10 .x0 1#12) rfl (by decide)
              have hst := step_ADDI s .x10 .x0 1#12 hf
              rw [hpc] at hst
              simpa [show (CODE_BASE + 308#64) + 4#64 = CODE_BASE + 312#64 by decide,
                     show s.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
            rw [hsc] at hc1
            obtain ⟨t2, ht2, hp2, hc2, _, hco2, hr2⟩ := mk_step_reg (by
              have hf : t1.code t1.pc = some (encode (.ADDI .x11 .x0 1#12)) := by
                rw [hc1, hp1]; exact fetch_at 78 (.ADDI .x11 .x0 1#12) rfl (by decide)
              have hst := step_ADDI t1 .x11 .x0 1#12 hf
              rw [hp1] at hst
              simpa [show (CODE_BASE + 312#64) + 4#64 = CODE_BASE + 316#64 by decide,
                     show t1.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
            rw [hc1] at hc2; rw [hco1] at hco2
            obtain ⟨t3, ht3, hp3, hc3, _, hco3, hr3⟩ := mk_step_mem (by
              have hf : t2.code t2.pc = some (encode (.SD .x16 .x11 0#12)) := by
                rw [hc2, hp2]; exact fetch_at 79 (.SD .x16 .x11 0#12) rfl (by decide)
              have hv : isValidAlignedAddr (t2.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
                simp [hr2, hr1, hx16]; exact outBase_valid_dword 0 (by decide) (by decide)
              have hst := step_SD t2 .x16 .x11 0#12 hf hv
              rw [hp2] at hst; simpa [show (CODE_BASE + 316#64) + 4#64 = CODE_BASE + 320#64 by decide] using hst)
            rw [hc2] at hc3; rw [hco2] at hco3
            obtain ⟨t4, ht4, hp4, hc4, _, hco4, hr4⟩ := mk_step_mem (by
              have hf : t3.code t3.pc = some (encode (.SD .x16 .x10 8#12)) := by
                rw [hc3, hp3]; exact fetch_at 80 (.SD .x16 .x10 8#12) rfl (by decide)
              have hv : isValidAlignedAddr (t3.getReg .x16 + BitVec.signExtend 64 8#12) 8 = true := by
                simp [hr3, hr2, hr1, hx16]; exact outBase_valid_dword 8 (by decide) (by decide)
              have hst := step_SD t3 .x16 .x10 8#12 hf hv
              rw [hp3] at hst; simpa [show (CODE_BASE + 320#64) + 4#64 = CODE_BASE + 324#64 by decide] using hst)
            rw [hc3] at hc4; rw [hco3] at hco4
            obtain ⟨t5, ht5, hp5, _, _, hco5, hr5⟩ := mk_step_ret (by
              have hf : t4.code t4.pc = some (encode (.JALR .x0 .x1 0#12)) := by
                rw [hc4, hp4]; exact fetch_at 81 (.JALR .x0 .x1 0#12) rfl (by decide)
              have hx1_4 : t4.getReg .x1 = HALT_ADDR := by simp [hr4, hr3, hr2, hr1, hx1]
              have hst := step_JALR t4 .x0 .x1 0#12 hf (by rw [hx1_4]; decide)
              rw [hx1_4] at hst
              simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
            rw [hco4] at hco5
            refine ⟨t5,
              by rw [stepN_cons 4 s t1 ht1, stepN_cons 3 t1 t2 ht2, stepN_cons 2 t2 t3 ht3,
                     stepN_cons 1 t3 t4 ht4, stepN_cons 0 t4 t5 ht5]; rfl,
              hp5, by rw [hco5]; cases s.cost; rfl,
              by simp [hr5, hr4, hr3, hr2, hr1], by simp [hr5, hr4, hr3, hr2]⟩
          -- Main loop strong induction over rem = xs.length - i
          have hloop : ∀ (rem : Nat) (s : MachineState) (i sc : Nat),
              i + rem = xs.length → sc ≤ i →
              s.code = loadWords CODE_BASE candidateWords →
              s.pc = CODE_BASE + 20#64 →
              s.getReg .x1 = HALT_ADDR →
              s.getReg .x5 = BitVec.ofNat 64 i →
              s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * i) →
              s.getReg .x7 = BitVec.ofNat 64 sc →
              s.getReg .x11 = BitVec.ofNat 64 xs.length →
              s.getReg .x15 = 64#64 →
              s.getReg .x16 = OUT_BASE →
              s.getReg .x28 = 128#64 →
              s.mem = s0.mem →
              ∃ steps s', stepN steps s = some s' ∧
                s'.code = loadWords CODE_BASE candidateWords ∧
                s'.getReg .x1 = HALT_ADDR ∧ s'.getReg .x16 = OUT_BASE ∧
                s'.cost.le (s.cost + { alu := 12 * rem + 14, mem := rem, branch := 10 * rem + 14, mulDiv := 0 }) ∧
                ((∃ c, utf8ScanAux xs rem i = some c ∧ s'.pc = CODE_BASE + 288#64 ∧
                       s'.getReg .x7 = BitVec.ofNat 64 (sc + c)) ∨
                 (utf8ScanAux xs rem i = none ∧ s'.pc = CODE_BASE + 308#64)) := by
            intro rem
            induction rem using Nat.strongRecOn with
            | ind rem ih =>
              intro s i sc hsum hscLe hcode hpc hx1 hx5 hx6 hx7 hx11 hx15 hx16 hx28 hmem
              cases rem with
              | zero =>
                have hiEq : i = xs.length := by omega
                have hultF : BitVec.ult (s.getReg .x5) (s.getReg .x11) = false := by
                  rw [hx5, hx11, hiEq]; simp [BitVec.ult]
                obtain ⟨t1, ht1, hp1, hc1, _, hco1, hr1⟩ := mk_step_pc (by
                  have hf : s.code s.pc = some (encode (.BGEU .x5 .x11 268#13)) := by
                    rw [hcode, hpc]; exact fetch_at 5 (.BGEU .x5 .x11 268#13) rfl (by decide)
                  have hst := step_BGEU s .x5 .x11 268#13 hf rfl (fun _ => by rw [hpc]; decide)
                  rw [hultF, hpc] at hst
                  simpa [show (CODE_BASE + 20#64) + BitVec.signExtend 64 268#13 = CODE_BASE + 288#64 by decide] using hst)
                rw [hcode] at hc1
                refine ⟨1, t1, by rw [stepN_cons 0 s t1 ht1]; rfl, hc1,
                  by rw [hr1]; exact hx1, by rw [hr1]; exact hx16,
                  by rw [hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                  Or.inl ⟨0, by simp [utf8ScanAux], hp1, by rw [hr1, hx7]; simp⟩⟩
              | succ rem' =>
                have hiLt : i < xs.length := by omega
                have hb0Le : (xs[i]'hiLt).toNat ≤ 255 := hBytes i hiLt
                have hb0Eq : getByte xs i = (xs[i]'hiLt).toNat := by simp [getByte, List.getElem?_eq_getElem hiLt]
                -- Inst 5: BGEU x5 x11 268 NOT taken
                have hult5 : BitVec.ult (s.getReg .x5) (s.getReg .x11) = true := by
                  rw [hx5, hx11, ult_ofNat i xs.length (by omega) (by omega)]
                  exact decide_eq_true hiLt
                obtain ⟨t1, ht1, hp1, hc1, hm1, hco1, hr1⟩ := mk_step_pc (by
                  have hf : s.code s.pc = some (encode (.BGEU .x5 .x11 268#13)) := by
                    rw [hcode, hpc]; exact fetch_at 5 (.BGEU .x5 .x11 268#13) rfl (by decide)
                  have hst := step_BGEU s .x5 .x11 268#13 hf rfl (fun _ => by rw [hpc]; decide)
                  rw [hult5, hpc] at hst
                  simpa [show (CODE_BASE + 20#64) + 4#64 = CODE_BASE + 24#64 by decide] using hst)
                rw [hcode] at hc1; rw [hmem] at hm1
                -- Inst 6: LD x8, 0(x6)
                obtain ⟨t2, ht2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_reg (by
                  have hf : t1.code t1.pc = some (encode (.LD .x8 .x6 0#12)) := by
                    rw [hc1, hp1]; exact fetch_at 6 (.LD .x8 .x6 0#12) rfl (by decide)
                  have hx6_1 : t1.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * i) := by rw [hr1]; exact hx6
                  have hv : isValidAlignedAddr (t1.getReg .x6 + BitVec.signExtend 64 0#12) 8 = true := by
                    rw [hx6_1, add_zero_imm]; exact my_inBase_valid_dword i (by omega)
                  have hst := step_LD t1 .x8 .x6 0#12 hf hv
                  rw [hp1, hx6_1, add_zero_imm, hm1, hmem0 i hiLt] at hst
                  simpa [show (CODE_BASE + 24#64) + 4#64 = CODE_BASE + 28#64 by decide] using hst) (by decide)
                rw [hc1] at hc2; rw [hm1] at hm2; rw [hco1] at hco2
                -- Inst 7: BGEU x8 x28 20 (-> idx 12 if b0 >= 128)
                have hult7 : BitVec.ult (t2.getReg .x8) (t2.getReg .x28) = decide (getByte xs i ≤ 127) := by
                  rw [hr2 .x8, hr2 .x28]; simp only [↓reduceIte, reduceCtorEq, hr1, hx28]
                  have h128 : (128#64 : Word) = BitVec.ofNat 64 128 := rfl
                  rw [h128, ult_word_imm _ 128 (by decide), hb0Eq]
                  by_cases h : (xs[i]'hiLt).toNat ≤ 127 <;> simp [h] <;> omega
                by_cases h1 : getByte xs i ≤ 127
                · -- 1-byte ASCII path (idx 7 -> 8..11 -> loop)
                  obtain ⟨t3, ht3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_pc (by
                    have hf : t2.code t2.pc = some (encode (.BGEU .x8 .x28 20#13)) := by
                      rw [hc2, hp2]; exact fetch_at 7 (.BGEU .x8 .x28 20#13) rfl (by decide)
                    have hst := step_BGEU t2 .x8 .x28 20#13 hf rfl (fun _ => by rw [hp2]; decide)
                    rw [hult7, hp2] at hst; simp [h1] at hst
                    simpa [show (CODE_BASE + 28#64) + 4#64 = CODE_BASE + 32#64 by decide] using hst)
                  rw [hc2] at hc3; rw [hm2] at hm3; rw [hco2] at hco3
                  obtain ⟨tA, htA, hpA, hcA, hmA, hcoA, hx5A, hx6A, hx7A, hrA⟩ :=
                    advance_step t3 8 1 1#12 8#12 (BitVec.ofNat 21 (2097152 - 24)) i sc (by omega) (by omega) (by omega)
                      hc3 hp3 (by simp [hr3, hr2, hr1, hx5]) (by simp [hr3, hr2, hr1, hx6])
                      (by simp [hr3, hr2, hr1, hx7]) (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
                  obtain ⟨stR, sR, hsR, hcR, hx1R, hx16R, hcoR, hresR⟩ :=
                    ih rem' (by omega) tA (i + 1) (sc + 1) (by omega) (by omega) hcA hpA
                      (by rw [hrA .x1 (by decide) (by decide) (by decide)]; simp [hr3, hr2, hr1, hx1])
                      hx5A hx6A hx7A
                      (by rw [hrA .x11 (by decide) (by decide) (by decide)]; simp [hr3, hr2, hr1, hx11])
                      (by rw [hrA .x15 (by decide) (by decide) (by decide)]; simp [hr3, hr2, hr1, hx15])
                      (by rw [hrA .x16 (by decide) (by decide) (by decide)]; simp [hr3, hr2, hr1, hx16])
                      (by rw [hrA .x28 (by decide) (by decide) (by decide)]; simp [hr3, hr2, hr1, hx28])
                      (by rw [hmA]; exact hm3)
                  refine ⟨3 + 4 + stR, sR,
                    stepN_trans (stepN_trans (by rw [stepN_cons 2 s t1 ht1, stepN_cons 1 t1 t2 ht2, stepN_cons 0 t2 t3 ht3]; rfl) htA) hsR,
                    hcR, hx1R, hx16R, ?_, ?_⟩
                  · refine ⟨?_, ?_, ?_, ?_⟩
                    · have := hcoR.1; rw [hcoA, hco3] at this; simp at this ⊢; omega
                    · have := hcoR.2.1; rw [hcoA, hco3] at this; simp at this ⊢; omega
                    · have := hcoR.2.2.1; rw [hcoA, hco3] at this; simp at this ⊢; omega
                    · have := hcoR.2.2.2; rw [hcoA, hco3] at this; simp at this ⊢; omega
                  · unfold utf8ScanAux
                    have hng : ¬ (i ≥ xs.length) := by omega
                    simp only [hng, h1, ↓reduceIte]
                    rcases hresR with ⟨c', hc', hpR, hx7R⟩ | ⟨hnone, hpR⟩
                    · left; refine ⟨c' + 1, by rw [hc']; rfl, hpR, ?_⟩
                      rw [hx7R]; congr 1; omega
                    · right; exact ⟨by rw [hnone]; rfl, hpR⟩
                · -- Non-ASCII: BGEU idx 7 TAKEN -> idx 12 (PC = CODE_BASE + 48)
                  obtain ⟨t3, ht3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_pc (by
                    have hf : t2.code t2.pc = some (encode (.BGEU .x8 .x28 20#13)) := by
                      rw [hc2, hp2]; exact fetch_at 7 (.BGEU .x8 .x28 20#13) rfl (by decide)
                    have hst := step_BGEU t2 .x8 .x28 20#13 hf rfl (fun _ => by rw [hp2]; decide)
                    rw [hult7, hp2] at hst; simp [h1] at hst
                    simpa [show (CODE_BASE + 28#64) + BitVec.signExtend 64 20#13 = CODE_BASE + 48#64 by decide] using hst)
                  rw [hc2] at hc3; rw [hm2] at hm3; rw [hco2] at hco3
                  -- Inst 12: ADDI x30, x0, 194
                  obtain ⟨t4, ht4, hp4, hc4, hm4, hco4, hr4⟩ := mk_step_reg (by
                    have hf : t3.code t3.pc = some (encode (.ADDI .x30 .x0 194#12)) := by
                      rw [hc3, hp3]; exact fetch_at 12 (.ADDI .x30 .x0 194#12) rfl (by decide)
                    have hst := step_ADDI t3 .x30 .x0 194#12 hf
                    rw [hp3] at hst
                    simpa [show (CODE_BASE + 48#64) + 4#64 = CODE_BASE + 52#64 by decide,
                           show t3.getReg .x0 + BitVec.signExtend 64 194#12 = 194#64 by simp] using hst) (by decide)
                  rw [hc3] at hc4; rw [hm3] at hm4; rw [hco3] at hco4
                  -- Inst 13: BLTU x8, x30, 256 (-> idx 77 reject if b0 <= 193)
                  have hult13 : BitVec.ult (t4.getReg .x8) (t4.getReg .x30) = decide (getByte xs i ≤ 193) := by
                    rw [hr4 .x8, hr4 .x30]; simp only [reduceCtorEq, ↓reduceIte, hr3, hr2]
                    have h194 : (194#64 : Word) = BitVec.ofNat 64 194 := rfl
                    rw [h194, ult_word_imm _ 194 (by decide), hb0Eq]
                    by_cases h : (xs[i]'hiLt).toNat ≤ 193 <;> simp [h] <;> omega
                  by_cases h2 : getByte xs i ≤ 193
                  · obtain ⟨t5, ht5, hp5, hc5, _, hco5, hr5⟩ := mk_step_pc (by
                      have hf : t4.code t4.pc = some (encode (.BLTU .x8 .x30 256#13)) := by
                        rw [hc4, hp4]; exact fetch_at 13 (.BLTU .x8 .x30 256#13) rfl (by decide)
                      have hst := step_BLTU t4 .x8 .x30 256#13 hf rfl (fun _ => by rw [hp4]; decide)
                      rw [hult13, hp4] at hst; simp [h2] at hst
                      simpa [show (CODE_BASE + 52#64) + BitVec.signExtend 64 256#13 = CODE_BASE + 308#64 by decide] using hst)
                    rw [hc4] at hc5; rw [hco4] at hco5
                    refine ⟨5, t5,
                      by rw [stepN_cons 4 s t1 ht1, stepN_cons 3 t1 t2 ht2, stepN_cons 2 t2 t3 ht3,
                             stepN_cons 1 t3 t4 ht4, stepN_cons 0 t4 t5 ht5]; rfl,
                      hc5, by simp [hr5, hr4, hr3, hr2, hr1, hx1], by simp [hr5, hr4, hr3, hr2, hr1, hx16],
                      by rw [hco5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                      Or.inr ⟨by unfold utf8ScanAux; (have hng : ¬ (i ≥ xs.length) := by omega); simp [hng, h1, h2], hp5⟩⟩
                  · obtain ⟨t5, ht5, hp5, hc5, hm5, hco5, hr5⟩ := mk_step_pc (by
                      have hf : t4.code t4.pc = some (encode (.BLTU .x8 .x30 256#13)) := by
                        rw [hc4, hp4]; exact fetch_at 13 (.BLTU .x8 .x30 256#13) rfl (by decide)
                      have hst := step_BLTU t4 .x8 .x30 256#13 hf rfl (fun _ => by rw [hp4]; decide)
                      rw [hult13, hp4] at hst; simp [h2] at hst
                      simpa [show (CODE_BASE + 52#64) + 4#64 = CODE_BASE + 56#64 by decide] using hst)
                    rw [hc4] at hc5; rw [hm4] at hm5; rw [hco4] at hco5
                    -- Inst 14: ADDI x30, x0, 224
                    obtain ⟨t6, ht6, hp6, hc6, hm6, hco6, hr6⟩ := mk_step_reg (by
                      have hf : t5.code t5.pc = some (encode (.ADDI .x30 .x0 224#12)) := by
                        rw [hc5, hp5]; exact fetch_at 14 (.ADDI .x30 .x0 224#12) rfl (by decide)
                      have hst := step_ADDI t5 .x30 .x0 224#12 hf
                      rw [hp5] at hst
                      simpa [show (CODE_BASE + 56#64) + 4#64 = CODE_BASE + 60#64 by decide,
                             show t5.getReg .x0 + BitVec.signExtend 64 224#12 = 224#64 by simp] using hst) (by decide)
                    rw [hc5] at hc6; rw [hm5] at hm6; rw [hco5] at hco6
                    have hst6 : stepN 6 s = some t6 := by
                      rw [stepN_cons 5 s t1 ht1, stepN_cons 4 t1 t2 ht2, stepN_cons 3 t2 t3 ht3,
                          stepN_cons 2 t3 t4 ht4, stepN_cons 1 t4 t5 ht5, stepN_cons 0 t5 t6 ht6]; rfl
                    -- Inst 15: BGEU x8, x30, 40 (-> idx 25 if b0 >= 224)
                    have hult15 : BitVec.ult (t6.getReg .x8) (t6.getReg .x30) = decide (getByte xs i ≤ 223) := by
                      rw [hr6 .x8, hr6 .x30]; simp only [reduceCtorEq, ↓reduceIte, hr5, hr4, hr3, hr2]
                      have h224 : (224#64 : Word) = BitVec.ofNat 64 224 := rfl
                      rw [h224, ult_word_imm _ 224 (by decide), hb0Eq]
                      by_cases h : (xs[i]'hiLt).toNat ≤ 223 <;> simp [h] <;> omega
                    by_cases h3 : getByte xs i ≤ 223
                    · -- 2-byte path (idx 15 -> 16..24)
                      obtain ⟨t7, ht7, hp7, hc7, hm7, hco7, hr7⟩ := mk_step_pc (by
                        have hf : t6.code t6.pc = some (encode (.BGEU .x8 .x30 40#13)) := by
                          rw [hc6, hp6]; exact fetch_at 15 (.BGEU .x8 .x30 40#13) rfl (by decide)
                        have hst := step_BGEU t6 .x8 .x30 40#13 hf rfl (fun _ => by rw [hp6]; decide)
                        rw [hult15, hp6] at hst; simp [h3] at hst
                        simpa [show (CODE_BASE + 60#64) + 4#64 = CODE_BASE + 64#64 by decide] using hst)
                      rw [hc6] at hc7; rw [hm6] at hm7; rw [hco6] at hco7
                      -- Inst 16: ADDI x31, x5, 1
                      obtain ⟨t8, ht8, hp8, hc8, hm8, hco8, hr8⟩ := mk_step_reg (by
                        have hf : t7.code t7.pc = some (encode (.ADDI .x31 .x5 1#12)) := by
                          rw [hc7, hp7]; exact fetch_at 16 (.ADDI .x31 .x5 1#12) rfl (by decide)
                        have hx5_7 : t7.getReg .x5 = BitVec.ofNat 64 i := by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx5]
                        have hst := step_ADDI t7 .x31 .x5 1#12 hf
                        rw [hp7, hx5_7, ofNat_add_imm i 1 1#12 rfl (by omega)] at hst
                        simpa [show (CODE_BASE + 64#64) + 4#64 = CODE_BASE + 68#64 by decide] using hst) (by decide)
                      rw [hc7] at hc8; rw [hm7] at hm8; rw [hco7] at hco8
                      have hult17 : BitVec.ult (t8.getReg .x31) (t8.getReg .x11) = decide (i + 1 < xs.length) := by
                        rw [hr8 .x31, hr8 .x11]; simp only [↓reduceIte, reduceCtorEq, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx11]
                        exact ult_ofNat (i + 1) xs.length (by omega) (by omega)
                      by_cases hlt1 : i + 1 < xs.length
                      · obtain ⟨t9, ht9, hp9, hc9, hm9, hco9, hr9⟩ := mk_step_pc (by
                          have hf : t8.code t8.pc = some (encode (.BGEU .x31 .x11 240#13)) := by
                            rw [hc8, hp8]; exact fetch_at 17 (.BGEU .x31 .x11 240#13) rfl (by decide)
                          have hst := step_BGEU t8 .x31 .x11 240#13 hf rfl (fun _ => by rw [hp8]; decide)
                          rw [hult17, hp8] at hst; simp [hlt1] at hst
                          simpa [show (CODE_BASE + 68#64) + 4#64 = CODE_BASE + 72#64 by decide] using hst)
                        rw [hc8] at hc9; rw [hm8] at hm9; rw [hco8] at hco9
                        -- Inst 18: LD x9, 8(x6)
                        obtain ⟨t10, ht10, hp10, hc10, hm10, hco10, hr10⟩ := mk_step_reg (by
                          have hf : t9.code t9.pc = some (encode (.LD .x9 .x6 8#12)) := by
                            rw [hc9, hp9]; exact fetch_at 18 (.LD .x9 .x6 8#12) rfl (by decide)
                          have hx6_9 : t9.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * i) := by
                            simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6]
                          have had : t9.getReg .x6 + BitVec.signExtend 64 8#12 = IN_BASE + BitVec.ofNat 64 (8 * (i + 1)) := by
                            rw [hx6_9, addr_add_imm IN_BASE (8 * i) 8 8#12 rfl (by omega), show 8 * i + 8 = 8 * (i + 1) by omega]
                          have hv : isValidAlignedAddr (t9.getReg .x6 + BitVec.signExtend 64 8#12) 8 = true := by
                            rw [had]; exact my_inBase_valid_dword (i + 1) (by omega)
                          have hst := step_LD t9 .x9 .x6 8#12 hf hv
                          rw [hp9, had, hm9, hmem0 (i + 1) hlt1] at hst
                          simpa [show (CODE_BASE + 72#64) + 4#64 = CODE_BASE + 76#64 by decide] using hst) (by decide)
                        rw [hc9] at hc10; rw [hm9] at hm10; rw [hco9] at hco10
                        have hst10 : stepN 10 s = some t10 :=
                          stepN_trans hst6 (by rw [stepN_cons 3 t6 t7 ht7, stepN_cons 2 t7 t8 ht8, stepN_cons 1 t8 t9 ht9, stepN_cons 0 t9 t10 ht10]; rfl)
                        -- Inst 19..20: cont check on x9
                        have hb1Eq : getByte xs (i + 1) = (xs[i + 1]'hlt1).toNat := by simp [getByte, List.getElem?_eq_getElem hlt1]
                        obtain ⟨tC, htC, hcC, hmC, hcoC, hrC, hresC⟩ :=
                          cont_step t10 19 .x9 228#13 (xs[i + 1]'hlt1) hc10 hp10
                            (by rw [hr10 .x9]; rfl) (hBytes (i + 1) hlt1)
                            (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx15])
                            rfl rfl (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
                        rcases hresC with ⟨hc1lo, hc1hi, hpC⟩ | ⟨hnc1, hpC⟩
                        · -- Valid 2-byte sequence! Advance by 2
                          obtain ⟨tA, htA, hpA, hcA, hmA, hcoA, hx5A, hx6A, hx7A, hrA⟩ :=
                            advance_step tC 21 2 2#12 16#12 (BitVec.ofNat 21 (2097152 - 76)) i sc (by omega) (by omega) (by omega)
                              hcC hpC
                              (by rw [hrC .x5 (by decide)]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx5])
                              (by rw [hrC .x6 (by decide)]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6])
                              (by rw [hrC .x7 (by decide)]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx7])
                              (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))
                          obtain ⟨stR, sR, hsR, hcR, hx1R, hx16R, hcoR, hresR⟩ :=
                            ih (rem' - 1) (by omega) tA (i + 2) (sc + 1) (by omega) (by omega) hcA hpA
                              (by rw [hrA .x1 (by decide) (by decide) (by decide), hrC .x1 (by decide)]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1])
                              hx5A hx6A hx7A
                              (by rw [hrA .x11 (by decide) (by decide) (by decide), hrC .x11 (by decide)]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx11])
                              (by rw [hrA .x15 (by decide) (by decide) (by decide), hrC .x15 (by decide)]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx15])
                              (by rw [hrA .x16 (by decide) (by decide) (by decide), hrC .x16 (by decide)]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16])
                              (by rw [hrA .x28 (by decide) (by decide) (by decide), hrC .x28 (by decide)]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx28])
                              (by rw [hmA, hmC]; exact hm10)
                          refine ⟨10 + 2 + 4 + stR, sR, stepN_trans (stepN_trans (stepN_trans hst10 htC) htA) hsR,
                            hcR, hx1R, hx16R, ?_, ?_⟩
                          · refine ⟨?_, ?_, ?_, ?_⟩
                            · have := hcoR.1; rw [hcoA, hcoC, hco10] at this; simp at this ⊢; omega
                            · have := hcoR.2.1; rw [hcoA, hcoC, hco10] at this; simp at this ⊢; omega
                            · have := hcoR.2.2.1; rw [hcoA, hcoC, hco10] at this; simp at this ⊢; omega
                            · have := hcoR.2.2.2; rw [hcoA, hcoC, hco10] at this; simp at this ⊢; omega
                          · unfold utf8ScanAux
                            have hng : ¬ (i ≥ xs.length) := by omega
                            have hok : i + 1 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 := by
                              rw [hb1Eq]; exact ⟨hlt1, hc1lo, hc1hi⟩
                            simp only [hng, h1, h2, h3, hok, ↓reduceIte]
                            rcases hresR with ⟨c', hc', hpR, hx7R⟩ | ⟨hnone, hpR⟩
                            · left; refine ⟨c' + 1, by rw [hc']; rfl, hpR, ?_⟩
                              rw [hx7R]; congr 1; omega
                            · right; exact ⟨by rw [hnone]; rfl, hpR⟩
                        · -- Invalid continuation in 2-byte -> reject
                          refine ⟨10 + 2, tC, stepN_trans hst10 htC, hcC,
                            by rw [hrC .x1 (by decide)]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                            by rw [hrC .x16 (by decide)]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                            by rw [hcoC, hco10]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                            Or.inr ⟨by
                              unfold utf8ScanAux
                              have hng : ¬ (i ≥ xs.length) := by omega
                              have hbad : ¬ (i + 1 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191) := by
                                rw [hb1Eq]; intro ⟨_, a, b⟩; exact hnc1 ⟨a, b⟩
                              simp [hng, h1, h2, h3, hbad], hpC⟩⟩
                      · -- Truncated 2-byte -> reject
                        obtain ⟨t9, ht9, hp9, hc9, _, hco9, hr9⟩ := mk_step_pc (by
                          have hf : t8.code t8.pc = some (encode (.BGEU .x31 .x11 240#13)) := by
                            rw [hc8, hp8]; exact fetch_at 17 (.BGEU .x31 .x11 240#13) rfl (by decide)
                          have hst := step_BGEU t8 .x31 .x11 240#13 hf rfl (fun _ => by rw [hp8]; decide)
                          rw [hult17, hp8] at hst; simp [hlt1] at hst
                          simpa [show (CODE_BASE + 68#64) + BitVec.signExtend 64 240#13 = CODE_BASE + 308#64 by decide] using hst)
                        rw [hc8] at hc9; rw [hco8] at hco9
                        refine ⟨6 + 3, t9,
                          stepN_trans hst6 (by rw [stepN_cons 2 t6 t7 ht7, stepN_cons 1 t7 t8 ht8, stepN_cons 0 t8 t9 ht9]; rfl),
                          hc9, by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                          by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                          by rw [hco9]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                          Or.inr ⟨by unfold utf8ScanAux; (have hng : ¬ (i ≥ xs.length) := by omega); simp [hng, h1, h2, h3, hlt1], hp9⟩⟩
                    · -- b0 >= 224: BGEU idx 15 TAKEN -> idx 25 (PC = CODE_BASE + 100)
                      obtain ⟨t7, ht7, hp7, hc7, hm7, hco7, hr7⟩ := mk_step_pc (by
                        have hf : t6.code t6.pc = some (encode (.BGEU .x8 .x30 40#13)) := by
                          rw [hc6, hp6]; exact fetch_at 15 (.BGEU .x8 .x30 40#13) rfl (by decide)
                        have hst := step_BGEU t6 .x8 .x30 40#13 hf rfl (fun _ => by rw [hp6]; decide)
                        rw [hult15, hp6] at hst; simp [h3] at hst
                        simpa [show (CODE_BASE + 60#64) + BitVec.signExtend 64 40#13 = CODE_BASE + 100#64 by decide] using hst)
                      rw [hc6] at hc7; rw [hm6] at hm7; rw [hco6] at hco7
                      -- Inst 25: ADDI x30, x0, 240
                      obtain ⟨t8, ht8, hp8, hc8, hm8, hco8, hr8⟩ := mk_step_reg (by
                        have hf : t7.code t7.pc = some (encode (.ADDI .x30 .x0 240#12)) := by
                          rw [hc7, hp7]; exact fetch_at 25 (.ADDI .x30 .x0 240#12) rfl (by decide)
                        have hst := step_ADDI t7 .x30 .x0 240#12 hf
                        rw [hp7] at hst
                        simpa [show (CODE_BASE + 100#64) + 4#64 = CODE_BASE + 104#64 by decide,
                               show t7.getReg .x0 + BitVec.signExtend 64 240#12 = 240#64 by simp] using hst) (by decide)
                      rw [hc7] at hc8; rw [hm7] at hm8; rw [hco7] at hco8
                      have hst8 : stepN 8 s = some t8 :=
                        stepN_trans hst6 (by rw [stepN_cons 1 t6 t7 ht7, stepN_cons 0 t7 t8 ht8]; rfl)
                      have hult26 : BitVec.ult (t8.getReg .x8) (t8.getReg .x30) = decide (getByte xs i ≤ 239) := by
                        rw [hr8 .x8, hr8 .x30]; simp only [reduceCtorEq, ↓reduceIte, hr7, hr6, hr5, hr4, hr3, hr2]
                        have h240 : (240#64 : Word) = BitVec.ofNat 64 240 := rfl
                        rw [h240, ult_word_imm _ 240 (by decide), hb0Eq]
                        by_cases h : (xs[i]'hiLt).toNat ≤ 239 <;> simp [h] <;> omega
                      by_cases h4 : getByte xs i ≤ 239
                      · -- 3-byte path (idx 26 -> 27..46)
                        obtain ⟨t9, ht9, hp9, hc9, hm9, hco9, hr9⟩ := mk_step_pc (by
                          have hf : t8.code t8.pc = some (encode (.BGEU .x8 .x30 84#13)) := by
                            rw [hc8, hp8]; exact fetch_at 26 (.BGEU .x8 .x30 84#13) rfl (by decide)
                          have hst := step_BGEU t8 .x8 .x30 84#13 hf rfl (fun _ => by rw [hp8]; decide)
                          rw [hult26, hp8] at hst; simp [h4] at hst
                          simpa [show (CODE_BASE + 104#64) + 4#64 = CODE_BASE + 108#64 by decide] using hst)
                        rw [hc8] at hc9; rw [hm8] at hm9; rw [hco8] at hco9
                        obtain ⟨t10, ht10, hp10, hc10, hm10, hco10, hr10⟩ := mk_step_reg (by
                          have hf : t9.code t9.pc = some (encode (.ADDI .x31 .x5 2#12)) := by
                            rw [hc9, hp9]; exact fetch_at 27 (.ADDI .x31 .x5 2#12) rfl (by decide)
                          have hx5_9 : t9.getReg .x5 = BitVec.ofNat 64 i := by
                            simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx5]
                          have hst := step_ADDI t9 .x31 .x5 2#12 hf
                          rw [hp9, hx5_9, ofNat_add_imm i 2 2#12 rfl (by omega)] at hst
                          simpa [show (CODE_BASE + 108#64) + 4#64 = CODE_BASE + 112#64 by decide] using hst) (by decide)
                        rw [hc9] at hc10; rw [hm9] at hm10; rw [hco9] at hco10
                        have hult28 : BitVec.ult (t10.getReg .x31) (t10.getReg .x11) = decide (i + 2 < xs.length) := by
                          rw [hr10 .x31, hr10 .x11]; simp only [↓reduceIte, reduceCtorEq, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx11]
                          exact ult_ofNat (i + 2) xs.length (by omega) (by omega)
                        by_cases hlt2 : i + 2 < xs.length
                        · obtain ⟨t11, ht11, hp11, hc11, hm11, hco11, hr11⟩ := mk_step_pc (by
                            have hf : t10.code t10.pc = some (encode (.BGEU .x31 .x11 196#13)) := by
                              rw [hc10, hp10]; exact fetch_at 28 (.BGEU .x31 .x11 196#13) rfl (by decide)
                            have hst := step_BGEU t10 .x31 .x11 196#13 hf rfl (fun _ => by rw [hp10]; decide)
                            rw [hult28, hp10] at hst; simp [hlt2] at hst
                            simpa [show (CODE_BASE + 112#64) + 4#64 = CODE_BASE + 116#64 by decide] using hst)
                          rw [hc10] at hc11; rw [hm10] at hm11; rw [hco10] at hco11
                          -- Inst 29: LD x9, 8(x6)
                          obtain ⟨t12, ht12, hp12, hc12, hm12, hco12, hr12⟩ := mk_step_reg (by
                            have hf : t11.code t11.pc = some (encode (.LD .x9 .x6 8#12)) := by
                              rw [hc11, hp11]; exact fetch_at 29 (.LD .x9 .x6 8#12) rfl (by decide)
                            have hx6_11 : t11.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * i) := by
                              simp [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6]
                            have had : t11.getReg .x6 + BitVec.signExtend 64 8#12 = IN_BASE + BitVec.ofNat 64 (8 * (i + 1)) := by
                              rw [hx6_11, addr_add_imm IN_BASE (8 * i) 8 8#12 rfl (by omega), show 8 * i + 8 = 8 * (i + 1) by omega]
                            have hv : isValidAlignedAddr (t11.getReg .x6 + BitVec.signExtend 64 8#12) 8 = true := by
                              rw [had]; exact my_inBase_valid_dword (i + 1) (by omega)
                            have hst := step_LD t11 .x9 .x6 8#12 hf hv
                            rw [hp11, had, hm11, hmem0 (i + 1) (by omega)] at hst
                            simpa [show (CODE_BASE + 116#64) + 4#64 = CODE_BASE + 120#64 by decide] using hst) (by decide)
                          rw [hc11] at hc12; rw [hm11] at hm12; rw [hco11] at hco12
                          -- Inst 30: LD x12, 16(x6)
                          obtain ⟨t13, ht13, hp13, hc13, hm13, hco13, hr13⟩ := mk_step_reg (by
                            have hf : t12.code t12.pc = some (encode (.LD .x12 .x6 16#12)) := by
                              rw [hc12, hp12]; exact fetch_at 30 (.LD .x12 .x6 16#12) rfl (by decide)
                            have hx6_12 : t12.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * i) := by
                              simp [hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6]
                            have had : t12.getReg .x6 + BitVec.signExtend 64 16#12 = IN_BASE + BitVec.ofNat 64 (8 * (i + 2)) := by
                              rw [hx6_12, addr_add_imm IN_BASE (8 * i) 16 16#12 rfl (by omega), show 8 * i + 16 = 8 * (i + 2) by omega]
                            have hv : isValidAlignedAddr (t12.getReg .x6 + BitVec.signExtend 64 16#12) 8 = true := by
                              rw [had]; exact my_inBase_valid_dword (i + 2) (by omega)
                            have hst := step_LD t12 .x12 .x6 16#12 hf hv
                            rw [hp12, had, hm12, hmem0 (i + 2) hlt2] at hst
                            simpa [show (CODE_BASE + 120#64) + 4#64 = CODE_BASE + 124#64 by decide] using hst) (by decide)
                          rw [hc12] at hc13; rw [hm12] at hm13; rw [hco12] at hco13
                          have hst13 : stepN 13 s = some t13 :=
                            stepN_trans hst8 (by rw [stepN_cons 4 t8 t9 ht9, stepN_cons 3 t9 t10 ht10, stepN_cons 2 t10 t11 ht11, stepN_cons 1 t11 t12 ht12, stepN_cons 0 t12 t13 ht13]; rfl)
                          have hb1Eq : getByte xs (i + 1) = (xs[i + 1]'(by omega)).toNat := by simp [getByte, List.getElem?_eq_getElem (show i + 1 < xs.length by omega)]
                          have hb2Eq : getByte xs (i + 2) = (xs[i + 2]'hlt2).toNat := by simp [getByte, List.getElem?_eq_getElem hlt2]
                          -- Inst 31..32: cont check b1
                          obtain ⟨tC1, htC1, hcC1, hmC1, hcoC1, hrC1, hresC1⟩ :=
                            cont_step t13 31 .x9 180#13 (xs[i + 1]'(by omega)) hc13 hp13
                              (by simp [hr13, hr12]) (hBytes (i + 1) (by omega))
                              (by simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx15])
                              rfl rfl (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
                          rcases hresC1 with ⟨hc1lo, hc1hi, hpC1⟩ | ⟨hnc1, hpC1⟩
                          · -- Inst 33..34: cont check b2
                            obtain ⟨tC2, htC2, hcC2, hmC2, hcoC2, hrC2, hresC2⟩ :=
                              cont_step tC1 33 .x12 172#13 (xs[i + 2]'hlt2) hcC1 hpC1
                                (by rw [hrC1 .x12 (by decide)]; simp [hr13]) (hBytes (i + 2) hlt2)
                                (by rw [hrC1 .x15 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx15])
                                rfl rfl (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
                            rcases hresC2 with ⟨hc2lo, hc2hi, hpC2⟩ | ⟨hnc2, hpC2⟩
                            · -- Overlong (b0 == 224 => b1 >= 160) & surrogate (b0 == 237 => b1 < 160) checks (idx 35..42)
                              have hst17 : stepN 17 s = some tC2 := stepN_trans (stepN_trans hst13 htC1) htC2
                              have hx8C2 : tC2.getReg .x8 = xs[i]'hiLt := by
                                rw [hrC2 .x8 (by decide), hrC1 .x8 (by decide)]
                                simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2]
                              have hx9C2 : tC2.getReg .x9 = xs[i + 1]'(by omega) := by
                                rw [hrC2 .x9 (by decide), hrC1 .x9 (by decide)]; simp [hr13, hr12]
                              -- Helper from idx 35 to either idx 39 (chk_surr) or idx 77 (reject)
                              have hchkOv : ∃ stOv sOv, stepN stOv tC2 = some sOv ∧
                                  sOv.code = loadWords CODE_BASE candidateWords ∧ sOv.mem = tC2.mem ∧
                                  (∀ r, r ≠ .x30 → sOv.getReg r = tC2.getReg r) ∧
                                  sOv.cost.le (tC2.cost + { alu := 2, mem := 0, branch := 2, mulDiv := 0 }) ∧
                                  (((getByte xs i = 224 → getByte xs (i + 1) ≥ 160) ∧ sOv.pc = CODE_BASE + 156#64) ∨
                                   (getByte xs i = 224 ∧ getByte xs (i + 1) < 160 ∧ sOv.pc = CODE_BASE + 308#64)) := by
                                obtain ⟨u1, hu1, hpu1, hcu1, hmu1, hcou1, hru1⟩ := mk_step_reg (by
                                  have hf : tC2.code tC2.pc = some (encode (.ADDI .x30 .x0 224#12)) := by
                                    rw [hcC2, hpC2]; exact fetch_at 35 (.ADDI .x30 .x0 224#12) rfl (by decide)
                                  have hst := step_ADDI tC2 .x30 .x0 224#12 hf
                                  rw [hpC2] at hst
                                  simpa [show (CODE_BASE + 140#64) + 4#64 = CODE_BASE + 144#64 by decide,
                                         show tC2.getReg .x0 + BitVec.signExtend 64 224#12 = 224#64 by simp] using hst) (by decide)
                                rw [hcC2] at hcu1
                                have hne36 : (u1.getReg .x8 != u1.getReg .x30) = decide (getByte xs i ≠ 224) := by
                                  rw [hru1 .x8, hru1 .x30]; simp only [reduceCtorEq, ↓reduceIte, hx8C2]
                                  have h224 : (224#64 : Word) = BitVec.ofNat 64 224 := rfl
                                  rw [bne, h224, word_beq_ofNat _ 224 (by decide), hb0Eq]
                                  by_cases h : (xs[i]'hiLt).toNat = 224 <;> simp [h]
                                by_cases h224 : getByte xs i = 224
                                · obtain ⟨u2, hu2, hpu2, hcu2, hmu2, hcou2, hru2⟩ := mk_step_pc (by
                                    have hf : u1.code u1.pc = some (encode (.BNE .x8 .x30 12#13)) := by
                                      rw [hcu1, hpu1]; exact fetch_at 36 (.BNE .x8 .x30 12#13) rfl (by decide)
                                    have hst := step_BNE u1 .x8 .x30 12#13 hf rfl (fun _ => by rw [hpu1]; decide)
                                    rw [hne36, hpu1] at hst; simp [h224] at hst
                                    simpa [show (CODE_BASE + 144#64) + 4#64 = CODE_BASE + 148#64 by decide] using hst)
                                  rw [hcu1] at hcu2; rw [hmu1] at hmu2; rw [hcou1] at hcou2
                                  obtain ⟨u3, hu3, hpu3, hcu3, hmu3, hcou3, hru3⟩ := mk_step_reg (by
                                    have hf : u2.code u2.pc = some (encode (.ADDI .x30 .x0 160#12)) := by
                                      rw [hcu2, hpu2]; exact fetch_at 37 (.ADDI .x30 .x0 160#12) rfl (by decide)
                                    have hst := step_ADDI u2 .x30 .x0 160#12 hf
                                    rw [hpu2] at hst
                                    simpa [show (CODE_BASE + 148#64) + 4#64 = CODE_BASE + 152#64 by decide,
                                           show u2.getReg .x0 + BitVec.signExtend 64 160#12 = 160#64 by simp] using hst) (by decide)
                                  rw [hcu2] at hcu3; rw [hmu2] at hmu3; rw [hcou2] at hcou3
                                  have hult38 : BitVec.ult (u3.getReg .x9) (u3.getReg .x30) = decide (getByte xs (i + 1) < 160) := by
                                    rw [hru3 .x9, hru3 .x30]; simp only [reduceCtorEq, ↓reduceIte, hru2, hru1, hx9C2]
                                    have h160 : (160#64 : Word) = BitVec.ofNat 64 160 := rfl
                                    rw [h160, ult_word_imm _ 160 (by decide), hb1Eq]
                                  by_cases hlt160 : getByte xs (i + 1) < 160
                                  · obtain ⟨u4, hu4, hpu4, hcu4, hmu4, hcou4, hru4⟩ := mk_step_pc (by
                                      have hf : u3.code u3.pc = some (encode (.BLTU .x9 .x30 156#13)) := by
                                        rw [hcu3, hpu3]; exact fetch_at 38 (.BLTU .x9 .x30 156#13) rfl (by decide)
                                      have hst := step_BLTU u3 .x9 .x30 156#13 hf rfl (fun _ => by rw [hpu3]; decide)
                                      rw [hult38, hpu3] at hst; simp [hlt160] at hst
                                      simpa [show (CODE_BASE + 152#64) + BitVec.signExtend 64 156#13 = CODE_BASE + 308#64 by decide] using hst)
                                    rw [hcu3] at hcu4; rw [hmu3] at hmu4; rw [hcou3] at hcou4
                                    refine ⟨4, u4,
                                      by rw [stepN_cons 3 tC2 u1 hu1, stepN_cons 2 u1 u2 hu2, stepN_cons 1 u2 u3 hu3, stepN_cons 0 u3 u4 hu4]; rfl,
                                      hcu4, hmu4, fun r hr => by rw [hru4 r, hru3 r, hru2 r, hru1 r]; simp [hr],
                                      by rw [hcou4]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                      Or.inr ⟨h224, hlt160, hpu4⟩⟩
                                  · obtain ⟨u4, hu4, hpu4, hcu4, hmu4, hcou4, hru4⟩ := mk_step_pc (by
                                      have hf : u3.code u3.pc = some (encode (.BLTU .x9 .x30 156#13)) := by
                                        rw [hcu3, hpu3]; exact fetch_at 38 (.BLTU .x9 .x30 156#13) rfl (by decide)
                                      have hst := step_BLTU u3 .x9 .x30 156#13 hf rfl (fun _ => by rw [hpu3]; decide)
                                      rw [hult38, hpu3] at hst; simp [hlt160] at hst
                                      simpa [show (CODE_BASE + 152#64) + 4#64 = CODE_BASE + 156#64 by decide] using hst)
                                    rw [hcu3] at hcu4; rw [hmu3] at hmu4; rw [hcou3] at hcou4
                                    refine ⟨4, u4,
                                      by rw [stepN_cons 3 tC2 u1 hu1, stepN_cons 2 u1 u2 hu2, stepN_cons 1 u2 u3 hu3, stepN_cons 0 u3 u4 hu4]; rfl,
                                      hcu4, hmu4, fun r hr => by rw [hru4 r, hru3 r, hru2 r, hru1 r]; simp [hr],
                                      by rw [hcou4]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                      Or.inl ⟨fun _ => by omega, hpu4⟩⟩
                                · obtain ⟨u2, hu2, hpu2, hcu2, hmu2, hcou2, hru2⟩ := mk_step_pc (by
                                    have hf : u1.code u1.pc = some (encode (.BNE .x8 .x30 12#13)) := by
                                      rw [hcu1, hpu1]; exact fetch_at 36 (.BNE .x8 .x30 12#13) rfl (by decide)
                                    have hst := step_BNE u1 .x8 .x30 12#13 hf rfl (fun _ => by rw [hpu1]; decide)
                                    rw [hne36, hpu1] at hst; simp [h224] at hst
                                    simpa [show (CODE_BASE + 144#64) + BitVec.signExtend 64 12#13 = CODE_BASE + 156#64 by decide] using hst)
                                  rw [hcu1] at hcu2; rw [hmu1] at hmu2; rw [hcou1] at hcou2
                                  refine ⟨2, u2,
                                    by rw [stepN_cons 1 tC2 u1 hu1, stepN_cons 0 u1 u2 hu2]; rfl,
                                    hcu2, hmu2, fun r hr => by rw [hru2 r, hru1 r]; simp [hr],
                                    by rw [hcou2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                    Or.inl ⟨fun h => absurd h h224, hpu2⟩⟩
                              obtain ⟨stOv, sOv, hsOv, hcOv, hmOv, hrOv, hcoOv, hresOv⟩ := hchkOv
                              rcases hresOv with ⟨hOvOk, hpOv⟩ | ⟨h224, hlt160, hpOv⟩
                              · -- Surrogate check (idx 39..42 -> idx 43 ok_3byte or idx 77 reject)
                                have hx8Ov : sOv.getReg .x8 = xs[i]'hiLt := by rw [hrOv .x8 (by decide)]; exact hx8C2
                                have hx9Ov : sOv.getReg .x9 = xs[i + 1]'(by omega) := by rw [hrOv .x9 (by decide)]; exact hx9C2
                                have hchkSur : ∃ stSr sSr, stepN stSr sOv = some sSr ∧
                                    sSr.code = loadWords CODE_BASE candidateWords ∧ sSr.mem = sOv.mem ∧
                                    (∀ r, r ≠ .x30 → sSr.getReg r = sOv.getReg r) ∧
                                    sSr.cost.le (sOv.cost + { alu := 2, mem := 0, branch := 2, mulDiv := 0 }) ∧
                                    (((getByte xs i = 237 → getByte xs (i + 1) ≤ 159) ∧ sSr.pc = CODE_BASE + 172#64) ∨
                                     (getByte xs i = 237 ∧ getByte xs (i + 1) ≥ 160 ∧ sSr.pc = CODE_BASE + 308#64)) := by
                                  obtain ⟨u1, hu1, hpu1, hcu1, hmu1, hcou1, hru1⟩ := mk_step_reg (by
                                    have hf : sOv.code sOv.pc = some (encode (.ADDI .x30 .x0 237#12)) := by
                                      rw [hcOv, hpOv]; exact fetch_at 39 (.ADDI .x30 .x0 237#12) rfl (by decide)
                                    have hst := step_ADDI sOv .x30 .x0 237#12 hf
                                    rw [hpOv] at hst
                                    simpa [show (CODE_BASE + 156#64) + 4#64 = CODE_BASE + 160#64 by decide,
                                           show sOv.getReg .x0 + BitVec.signExtend 64 237#12 = 237#64 by simp] using hst) (by decide)
                                  rw [hcOv] at hcu1
                                  have hne40 : (u1.getReg .x8 != u1.getReg .x30) = decide (getByte xs i ≠ 237) := by
                                    rw [hru1 .x8, hru1 .x30]; simp only [reduceCtorEq, ↓reduceIte, hx8Ov]
                                    have h237 : (237#64 : Word) = BitVec.ofNat 64 237 := rfl
                                    rw [bne, h237, word_beq_ofNat _ 237 (by decide), hb0Eq]
                                    by_cases h : (xs[i]'hiLt).toNat = 237 <;> simp [h]
                                  by_cases h237 : getByte xs i = 237
                                  · obtain ⟨u2, hu2, hpu2, hcu2, hmu2, hcou2, hru2⟩ := mk_step_pc (by
                                      have hf : u1.code u1.pc = some (encode (.BNE .x8 .x30 12#13)) := by
                                        rw [hcu1, hpu1]; exact fetch_at 40 (.BNE .x8 .x30 12#13) rfl (by decide)
                                      have hst := step_BNE u1 .x8 .x30 12#13 hf rfl (fun _ => by rw [hpu1]; decide)
                                      rw [hne40, hpu1] at hst; simp [h237] at hst
                                      simpa [show (CODE_BASE + 160#64) + 4#64 = CODE_BASE + 164#64 by decide] using hst)
                                    rw [hcu1] at hcu2; rw [hmu1] at hmu2; rw [hcou1] at hcou2
                                    obtain ⟨u3, hu3, hpu3, hcu3, hmu3, hcou3, hru3⟩ := mk_step_reg (by
                                      have hf : u2.code u2.pc = some (encode (.ADDI .x30 .x0 160#12)) := by
                                        rw [hcu2, hpu2]; exact fetch_at 41 (.ADDI .x30 .x0 160#12) rfl (by decide)
                                      have hst := step_ADDI u2 .x30 .x0 160#12 hf
                                      rw [hpu2] at hst
                                      simpa [show (CODE_BASE + 164#64) + 4#64 = CODE_BASE + 168#64 by decide,
                                             show u2.getReg .x0 + BitVec.signExtend 64 160#12 = 160#64 by simp] using hst) (by decide)
                                    rw [hcu2] at hcu3; rw [hmu2] at hmu3; rw [hcou2] at hcou3
                                    have hult42 : BitVec.ult (u3.getReg .x9) (u3.getReg .x30) = decide (getByte xs (i + 1) ≤ 159) := by
                                      rw [hru3 .x9, hru3 .x30]; simp only [reduceCtorEq, ↓reduceIte, hru2, hru1, hx9Ov]
                                      have h160 : (160#64 : Word) = BitVec.ofNat 64 160 := rfl
                                      rw [h160, ult_word_imm _ 160 (by decide), hb1Eq]
                                      by_cases h : (xs[i + 1]'(by omega)).toNat ≤ 159 <;> simp [h] <;> omega
                                    by_cases hle159 : getByte xs (i + 1) ≤ 159
                                    · obtain ⟨u4, hu4, hpu4, hcu4, hmu4, hcou4, hru4⟩ := mk_step_pc (by
                                        have hf : u3.code u3.pc = some (encode (.BGEU .x9 .x30 140#13)) := by
                                          rw [hcu3, hpu3]; exact fetch_at 42 (.BGEU .x9 .x30 140#13) rfl (by decide)
                                        have hst := step_BGEU u3 .x9 .x30 140#13 hf rfl (fun _ => by rw [hpu3]; decide)
                                        rw [hult42, hpu3] at hst; simp [hle159] at hst
                                        simpa [show (CODE_BASE + 168#64) + 4#64 = CODE_BASE + 172#64 by decide] using hst)
                                      rw [hcu3] at hcu4; rw [hmu3] at hmu4; rw [hcou3] at hcou4
                                      refine ⟨4, u4,
                                        by rw [stepN_cons 3 sOv u1 hu1, stepN_cons 2 u1 u2 hu2, stepN_cons 1 u2 u3 hu3, stepN_cons 0 u3 u4 hu4]; rfl,
                                        hcu4, hmu4, fun r hr => by rw [hru4 r, hru3 r, hru2 r, hru1 r]; simp [hr],
                                        by rw [hcou4]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                        Or.inl ⟨fun _ => hle159, hpu4⟩⟩
                                    · obtain ⟨u4, hu4, hpu4, hcu4, hmu4, hcou4, hru4⟩ := mk_step_pc (by
                                        have hf : u3.code u3.pc = some (encode (.BGEU .x9 .x30 140#13)) := by
                                          rw [hcu3, hpu3]; exact fetch_at 42 (.BGEU .x9 .x30 140#13) rfl (by decide)
                                        have hst := step_BGEU u3 .x9 .x30 140#13 hf rfl (fun _ => by rw [hpu3]; decide)
                                        rw [hult42, hpu3] at hst; simp [hle159] at hst
                                        simpa [show (CODE_BASE + 168#64) + BitVec.signExtend 64 140#13 = CODE_BASE + 308#64 by decide] using hst)
                                      rw [hcu3] at hcu4; rw [hmu3] at hmu4; rw [hcou3] at hcou4
                                      refine ⟨4, u4,
                                        by rw [stepN_cons 3 sOv u1 hu1, stepN_cons 2 u1 u2 hu2, stepN_cons 1 u2 u3 hu3, stepN_cons 0 u3 u4 hu4]; rfl,
                                        hcu4, hmu4, fun r hr => by rw [hru4 r, hru3 r, hru2 r, hru1 r]; simp [hr],
                                        by rw [hcou4]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                        Or.inr ⟨h237, by omega, hpu4⟩⟩
                                  · obtain ⟨u2, hu2, hpu2, hcu2, hmu2, hcou2, hru2⟩ := mk_step_pc (by
                                      have hf : u1.code u1.pc = some (encode (.BNE .x8 .x30 12#13)) := by
                                        rw [hcu1, hpu1]; exact fetch_at 40 (.BNE .x8 .x30 12#13) rfl (by decide)
                                      have hst := step_BNE u1 .x8 .x30 12#13 hf rfl (fun _ => by rw [hpu1]; decide)
                                      rw [hne40, hpu1] at hst; simp [h237] at hst
                                      simpa [show (CODE_BASE + 160#64) + BitVec.signExtend 64 12#13 = CODE_BASE + 172#64 by decide] using hst)
                                    rw [hcu1] at hcu2; rw [hmu1] at hmu2; rw [hcou1] at hcou2
                                    refine ⟨2, u2,
                                      by rw [stepN_cons 1 sOv u1 hu1, stepN_cons 0 u1 u2 hu2]; rfl,
                                      hcu2, hmu2, fun r hr => by rw [hru2 r, hru1 r]; simp [hr],
                                      by rw [hcou2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                      Or.inl ⟨fun h => absurd h h237, hpu2⟩⟩
                                obtain ⟨stSr, sSr, hsSr, hcSr, hmSr, hrSr, hcoSr, hresSr⟩ := hchkSur
                                have hregSr : ∀ r, r ≠ .x30 → sSr.getReg r = tC2.getReg r := fun r hr => by
                                  rw [hrSr r hr, hrOv r hr]
                                rcases hresSr with ⟨hSurOk, hpSr⟩ | ⟨h237, hge160, hpSr⟩
                                · -- Valid 3-byte sequence! Advance by 3
                                  obtain ⟨tA, htA, hpA, hcA, hmA, hcoA, hx5A, hx6A, hx7A, hrA⟩ :=
                                    advance_step sSr 43 3 3#12 24#12 (BitVec.ofNat 21 (2097152 - 164)) i sc (by omega) (by omega) (by omega)
                                      hcSr hpSr
                                      (by rw [hregSr .x5 (by decide), hrC2 .x5 (by decide), hrC1 .x5 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx5])
                                      (by rw [hregSr .x6 (by decide), hrC2 .x6 (by decide), hrC1 .x6 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6])
                                      (by rw [hregSr .x7 (by decide), hrC2 .x7 (by decide), hrC1 .x7 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx7])
                                      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)))
                                  obtain ⟨stR, sR, hsR, hcR, hx1R, hx16R, hcoR, hresR⟩ :=
                                    ih (rem' - 2) (by omega) tA (i + 3) (sc + 1) (by omega) (by omega) hcA hpA
                                      (by rw [hrA .x1 (by decide) (by decide) (by decide), hregSr .x1 (by decide), hrC2 .x1 (by decide), hrC1 .x1 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1])
                                      hx5A hx6A hx7A
                                      (by rw [hrA .x11 (by decide) (by decide) (by decide), hregSr .x11 (by decide), hrC2 .x11 (by decide), hrC1 .x11 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx11])
                                      (by rw [hrA .x15 (by decide) (by decide) (by decide), hregSr .x15 (by decide), hrC2 .x15 (by decide), hrC1 .x15 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx15])
                                      (by rw [hrA .x16 (by decide) (by decide) (by decide), hregSr .x16 (by decide), hrC2 .x16 (by decide), hrC1 .x16 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16])
                                      (by rw [hrA .x28 (by decide) (by decide) (by decide), hregSr .x28 (by decide), hrC2 .x28 (by decide), hrC1 .x28 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx28])
                                      (by rw [hmA, hmSr, hmOv, hmC2, hmC1]; exact hm13)
                                  refine ⟨17 + stOv + stSr + 4 + stR, sR,
                                    stepN_trans (stepN_trans (stepN_trans (stepN_trans hst17 hsOv) hsSr) htA) hsR,
                                    hcR, hx1R, hx16R, ?_, ?_⟩
                                  · have h1 := hcoR.1; have h2 := hcoR.2.1; have h3 := hcoR.2.2.1; have h4 := hcoR.2.2.2
                                    have h5 := hcoSr.1; have h6 := hcoSr.2.1; have h7 := hcoSr.2.2.1; have h8 := hcoSr.2.2.2
                                    have h9 := hcoOv.1; have h10 := hcoOv.2.1; have h11 := hcoOv.2.2.1; have h12 := hcoOv.2.2.2
                                    rw [hcoA] at h1 h2 h3 h4
                                    rw [hcoC2, hcoC1, hco13] at h9 h10 h11 h12
                                    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ⊢ <;> omega
                                  · unfold utf8ScanAux
                                    dsimp only
                                    have hng : ¬ (i ≥ xs.length) := by omega
                                    have hok : i + 2 < xs.length ∧
                                        128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
                                        128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
                                        (getByte xs i = 224 → getByte xs (i + 1) ≥ 160) ∧
                                        (getByte xs i = 237 → getByte xs (i + 1) ≤ 159) := by
                                      refine ⟨hlt2, ?_, ?_, ?_, ?_, hOvOk, hSurOk⟩
                                      · rw [hb1Eq]; exact hc1lo
                                      · rw [hb1Eq]; exact hc1hi
                                      · rw [hb2Eq]; exact hc2lo
                                      · rw [hb2Eq]; exact hc2hi
                                    simp only [hng, h1, h2, h3, h4, ↓reduceIte]
                                    rw [ite_eq_left_iff.mpr (fun hn => absurd hok hn)]
                                    rcases hresR with ⟨c', hc', hpR, hx7R⟩ | ⟨hnone, hpR⟩
                                    · left; refine ⟨c' + 1, by rw [hc']; rfl, hpR, ?_⟩
                                      rw [hx7R]; congr 1; omega
                                    · right; exact ⟨by rw [hnone]; rfl, hpR⟩
                                · -- Surrogate rejected -> idx 77
                                  refine ⟨17 + stOv + stSr, sSr, stepN_trans (stepN_trans hst17 hsOv) hsSr, hcSr,
                                    by rw [hregSr .x1 (by decide), hrC2 .x1 (by decide), hrC1 .x1 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                                    by rw [hregSr .x16 (by decide), hrC2 .x16 (by decide), hrC1 .x16 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                                    ?_, Or.inr ⟨by
                                      unfold utf8ScanAux
                                      have hng : ¬ (i ≥ xs.length) := by omega
                                      have hbad : ¬ (i + 2 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
                                          128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
                                          (getByte xs i = 224 → getByte xs (i + 1) ≥ 160) ∧
                                          (getByte xs i = 237 → getByte xs (i + 1) ≤ 159)) := by
                                        intro ⟨_, _, _, _, _, _, hsr⟩; have := hsr h237; omega
                                      simp [hng, h1, h2, h3, h4, hbad], hpSr⟩⟩
                                  have h5 := hcoSr.1; have h6 := hcoSr.2.1; have h7 := hcoSr.2.2.1; have h8 := hcoSr.2.2.2
                                  have h9 := hcoOv.1; have h10 := hcoOv.2.1; have h11 := hcoOv.2.2.1; have h12 := hcoOv.2.2.2
                                  rw [hcoC2, hcoC1, hco13] at h9 h10 h11 h12
                                  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at h5 h6 h7 h8 h9 h10 h11 h12 ⊢ <;> omega
                              · -- Overlong 3-byte rejected -> idx 77
                                refine ⟨17 + stOv, sOv, stepN_trans hst17 hsOv, hcOv,
                                  by rw [hrOv .x1 (by decide), hrC2 .x1 (by decide), hrC1 .x1 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                                  by rw [hrOv .x16 (by decide), hrC2 .x16 (by decide), hrC1 .x16 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                                  ?_, Or.inr ⟨by
                                    unfold utf8ScanAux
                                    have hng : ¬ (i ≥ xs.length) := by omega
                                    have hbad : ¬ (i + 2 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
                                        128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
                                        (getByte xs i = 224 → getByte xs (i + 1) ≥ 160) ∧
                                        (getByte xs i = 237 → getByte xs (i + 1) ≤ 159)) := by
                                      intro ⟨_, _, _, _, _, hov, _⟩; have := hov h224; omega
                                    simp [hng, h1, h2, h3, h4, hbad], hpOv⟩⟩
                                have h9 := hcoOv.1; have h10 := hcoOv.2.1; have h11 := hcoOv.2.2.1; have h12 := hcoOv.2.2.2
                                rw [hcoC2, hcoC1, hco13] at h9 h10 h11 h12
                                refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at h9 h10 h11 h12 ⊢ <;> omega
                            · -- Invalid b2 -> reject
                              refine ⟨13 + 2 + 2, tC2, stepN_trans (stepN_trans hst13 htC1) htC2, hcC2,
                                by rw [hrC2 .x1 (by decide), hrC1 .x1 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                                by rw [hrC2 .x16 (by decide), hrC1 .x16 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                                by rw [hcoC2, hcoC1, hco13]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                Or.inr ⟨by
                                  unfold utf8ScanAux
                                  have hng : ¬ (i ≥ xs.length) := by omega
                                  have hbad : ¬ (i + 2 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
                                      128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
                                      (getByte xs i = 224 → getByte xs (i + 1) ≥ 160) ∧
                                      (getByte xs i = 237 → getByte xs (i + 1) ≤ 159)) := by
                                    rw [hb2Eq]; intro ⟨_, _, _, a, b, _, _⟩; exact hnc2 ⟨a, b⟩
                                  simp [hng, h1, h2, h3, h4, hbad], hpC2⟩⟩
                          · -- Invalid b1 -> reject
                            refine ⟨13 + 2, tC1, stepN_trans hst13 htC1, hcC1,
                              by rw [hrC1 .x1 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                              by rw [hrC1 .x16 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                              by rw [hcoC1, hco13]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                              Or.inr ⟨by
                                unfold utf8ScanAux
                                have hng : ¬ (i ≥ xs.length) := by omega
                                have hbad : ¬ (i + 2 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
                                    128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
                                    (getByte xs i = 224 → getByte xs (i + 1) ≥ 160) ∧
                                    (getByte xs i = 237 → getByte xs (i + 1) ≤ 159)) := by
                                  rw [hb1Eq]; intro ⟨_, a, b, _, _, _, _⟩; exact hnc1 ⟨a, b⟩
                                simp [hng, h1, h2, h3, h4, hbad], hpC1⟩⟩
                        · -- Truncated 3-byte -> reject
                          obtain ⟨t11, ht11, hp11, hc11, _, hco11, hr11⟩ := mk_step_pc (by
                            have hf : t10.code t10.pc = some (encode (.BGEU .x31 .x11 196#13)) := by
                              rw [hc10, hp10]; exact fetch_at 28 (.BGEU .x31 .x11 196#13) rfl (by decide)
                            have hst := step_BGEU t10 .x31 .x11 196#13 hf rfl (fun _ => by rw [hp10]; decide)
                            rw [hult28, hp10] at hst; simp [hlt2] at hst
                            simpa [show (CODE_BASE + 112#64) + BitVec.signExtend 64 196#13 = CODE_BASE + 308#64 by decide] using hst)
                          rw [hc10] at hc11; rw [hco10] at hco11
                          refine ⟨8 + 3, t11,
                            stepN_trans hst8 (by rw [stepN_cons 2 t8 t9 ht9, stepN_cons 1 t9 t10 ht10, stepN_cons 0 t10 t11 ht11]; rfl),
                            hc11, by simp [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                            by simp [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                            by rw [hco11]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                            Or.inr ⟨by unfold utf8ScanAux; (have hng : ¬ (i ≥ xs.length) := by omega); simp [hng, h1, h2, h3, h4, hlt2], hp11⟩⟩
                      · -- b0 >= 240: BGEU idx 26 TAKEN -> idx 47 (PC = CODE_BASE + 188)
                        obtain ⟨t9, ht9, hp9, hc9, hm9, hco9, hr9⟩ := mk_step_pc (by
                          have hf : t8.code t8.pc = some (encode (.BGEU .x8 .x30 84#13)) := by
                            rw [hc8, hp8]; exact fetch_at 26 (.BGEU .x8 .x30 84#13) rfl (by decide)
                          have hst := step_BGEU t8 .x8 .x30 84#13 hf rfl (fun _ => by rw [hp8]; decide)
                          rw [hult26, hp8] at hst; simp [h4] at hst
                          simpa [show (CODE_BASE + 104#64) + BitVec.signExtend 64 84#13 = CODE_BASE + 188#64 by decide] using hst)
                        rw [hc8] at hc9; rw [hm8] at hm9; rw [hco8] at hco9
                        -- Inst 47: ADDI x30, x0, 245
                        obtain ⟨t10, ht10, hp10, hc10, hm10, hco10, hr10⟩ := mk_step_reg (by
                          have hf : t9.code t9.pc = some (encode (.ADDI .x30 .x0 245#12)) := by
                            rw [hc9, hp9]; exact fetch_at 47 (.ADDI .x30 .x0 245#12) rfl (by decide)
                          have hst := step_ADDI t9 .x30 .x0 245#12 hf
                          rw [hp9] at hst
                          simpa [show (CODE_BASE + 188#64) + 4#64 = CODE_BASE + 192#64 by decide,
                                 show t9.getReg .x0 + BitVec.signExtend 64 245#12 = 245#64 by simp] using hst) (by decide)
                        rw [hc9] at hc10; rw [hm9] at hm10; rw [hco9] at hco10
                        have hst10 : stepN 10 s = some t10 :=
                          stepN_trans hst8 (by rw [stepN_cons 1 t8 t9 ht9, stepN_cons 0 t9 t10 ht10]; rfl)
                        have hult48 : BitVec.ult (t10.getReg .x8) (t10.getReg .x30) = decide (getByte xs i ≤ 244) := by
                          rw [hr10 .x8, hr10 .x30]; simp only [reduceCtorEq, ↓reduceIte, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2]
                          have h245 : (245#64 : Word) = BitVec.ofNat 64 245 := rfl
                          rw [h245, ult_word_imm _ 245 (by decide), hb0Eq]
                          by_cases h : (xs[i]'hiLt).toNat ≤ 244 <;> simp [h] <;> omega
                        by_cases h5 : getByte xs i ≤ 244
                        · -- 4-byte path (idx 48 -> 49..71)
                          obtain ⟨t11, ht11, hp11, hc11, hm11, hco11, hr11⟩ := mk_step_pc (by
                            have hf : t10.code t10.pc = some (encode (.BGEU .x8 .x30 116#13)) := by
                              rw [hc10, hp10]; exact fetch_at 48 (.BGEU .x8 .x30 116#13) rfl (by decide)
                            have hst := step_BGEU t10 .x8 .x30 116#13 hf rfl (fun _ => by rw [hp10]; decide)
                            rw [hult48, hp10] at hst; simp [h5] at hst
                            simpa [show (CODE_BASE + 192#64) + 4#64 = CODE_BASE + 196#64 by decide] using hst)
                          rw [hc10] at hc11; rw [hm10] at hm11; rw [hco10] at hco11
                          obtain ⟨t12, ht12, hp12, hc12, hm12, hco12, hr12⟩ := mk_step_reg (by
                            have hf : t11.code t11.pc = some (encode (.ADDI .x31 .x5 3#12)) := by
                              rw [hc11, hp11]; exact fetch_at 49 (.ADDI .x31 .x5 3#12) rfl (by decide)
                            have hx5_11 : t11.getReg .x5 = BitVec.ofNat 64 i := by
                              simp [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx5]
                            have hst := step_ADDI t11 .x31 .x5 3#12 hf
                            rw [hp11, hx5_11, ofNat_add_imm i 3 3#12 rfl (by omega)] at hst
                            simpa [show (CODE_BASE + 196#64) + 4#64 = CODE_BASE + 200#64 by decide] using hst) (by decide)
                          rw [hc11] at hc12; rw [hm11] at hm12; rw [hco11] at hco12
                          have hult50 : BitVec.ult (t12.getReg .x31) (t12.getReg .x11) = decide (i + 3 < xs.length) := by
                            rw [hr12 .x31, hr12 .x11]; simp only [↓reduceIte, reduceCtorEq, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx11]
                            exact ult_ofNat (i + 3) xs.length (by omega) (by omega)
                          by_cases hlt3 : i + 3 < xs.length
                          · obtain ⟨t13, ht13, hp13, hc13, hm13, hco13, hr13⟩ := mk_step_pc (by
                              have hf : t12.code t12.pc = some (encode (.BGEU .x31 .x11 108#13)) := by
                                rw [hc12, hp12]; exact fetch_at 50 (.BGEU .x31 .x11 108#13) rfl (by decide)
                              have hst := step_BGEU t12 .x31 .x11 108#13 hf rfl (fun _ => by rw [hp12]; decide)
                              rw [hult50, hp12] at hst; simp [hlt3] at hst
                              simpa [show (CODE_BASE + 200#64) + 4#64 = CODE_BASE + 204#64 by decide] using hst)
                            rw [hc12] at hc13; rw [hm12] at hm13; rw [hco12] at hco13
                            -- Inst 51: LD x9, 8(x6)
                            obtain ⟨t14, ht14, hp14, hc14, hm14, hco14, hr14⟩ := mk_step_reg (by
                              have hf : t13.code t13.pc = some (encode (.LD .x9 .x6 8#12)) := by
                                rw [hc13, hp13]; exact fetch_at 51 (.LD .x9 .x6 8#12) rfl (by decide)
                              have hx6_13 : t13.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * i) := by
                                simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6]
                              have had : t13.getReg .x6 + BitVec.signExtend 64 8#12 = IN_BASE + BitVec.ofNat 64 (8 * (i + 1)) := by
                                rw [hx6_13, addr_add_imm IN_BASE (8 * i) 8 8#12 rfl (by omega), show 8 * i + 8 = 8 * (i + 1) by omega]
                              have hv : isValidAlignedAddr (t13.getReg .x6 + BitVec.signExtend 64 8#12) 8 = true := by
                                rw [had]; exact my_inBase_valid_dword (i + 1) (by omega)
                              have hst := step_LD t13 .x9 .x6 8#12 hf hv
                              rw [hp13, had, hm13, hmem0 (i + 1) (by omega)] at hst
                              simpa [show (CODE_BASE + 204#64) + 4#64 = CODE_BASE + 208#64 by decide] using hst) (by decide)
                            rw [hc13] at hc14; rw [hm13] at hm14; rw [hco13] at hco14
                            -- Inst 52: LD x12, 16(x6)
                            obtain ⟨t15, ht15, hp15, hc15, hm15, hco15, hr15⟩ := mk_step_reg (by
                              have hf : t14.code t14.pc = some (encode (.LD .x12 .x6 16#12)) := by
                                rw [hc14, hp14]; exact fetch_at 52 (.LD .x12 .x6 16#12) rfl (by decide)
                              have hx6_14 : t14.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * i) := by
                                simp [hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6]
                              have had : t14.getReg .x6 + BitVec.signExtend 64 16#12 = IN_BASE + BitVec.ofNat 64 (8 * (i + 2)) := by
                                rw [hx6_14, addr_add_imm IN_BASE (8 * i) 16 16#12 rfl (by omega), show 8 * i + 16 = 8 * (i + 2) by omega]
                              have hv : isValidAlignedAddr (t14.getReg .x6 + BitVec.signExtend 64 16#12) 8 = true := by
                                rw [had]; exact my_inBase_valid_dword (i + 2) (by omega)
                              have hst := step_LD t14 .x12 .x6 16#12 hf hv
                              rw [hp14, had, hm14, hmem0 (i + 2) (by omega)] at hst
                              simpa [show (CODE_BASE + 208#64) + 4#64 = CODE_BASE + 212#64 by decide] using hst) (by decide)
                            rw [hc14] at hc15; rw [hm14] at hm15; rw [hco14] at hco15
                            -- Inst 53: LD x13, 24(x6)
                            obtain ⟨t16, ht16, hp16, hc16, hm16, hco16, hr16⟩ := mk_step_reg (by
                              have hf : t15.code t15.pc = some (encode (.LD .x13 .x6 24#12)) := by
                                rw [hc15, hp15]; exact fetch_at 53 (.LD .x13 .x6 24#12) rfl (by decide)
                              have hx6_15 : t15.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * i) := by
                                simp [hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6]
                              have had : t15.getReg .x6 + BitVec.signExtend 64 24#12 = IN_BASE + BitVec.ofNat 64 (8 * (i + 3)) := by
                                rw [hx6_15, addr_add_imm IN_BASE (8 * i) 24 24#12 rfl (by omega), show 8 * i + 24 = 8 * (i + 3) by omega]
                              have hv : isValidAlignedAddr (t15.getReg .x6 + BitVec.signExtend 64 24#12) 8 = true := by
                                rw [had]; exact my_inBase_valid_dword (i + 3) (by omega)
                              have hst := step_LD t15 .x13 .x6 24#12 hf hv
                              rw [hp15, had, hm15, hmem0 (i + 3) hlt3] at hst
                              simpa [show (CODE_BASE + 212#64) + 4#64 = CODE_BASE + 216#64 by decide] using hst) (by decide)
                            rw [hc15] at hc16; rw [hm15] at hm16; rw [hco15] at hco16
                            have hst16 : stepN 16 s = some t16 :=
                              stepN_trans hst10 (by rw [stepN_cons 5 t10 t11 ht11, stepN_cons 4 t11 t12 ht12, stepN_cons 3 t12 t13 ht13, stepN_cons 2 t13 t14 ht14, stepN_cons 1 t14 t15 ht15, stepN_cons 0 t15 t16 ht16]; rfl)
                            have hb1Eq : getByte xs (i + 1) = (xs[i + 1]'(by omega)).toNat := by simp [getByte, List.getElem?_eq_getElem (show i + 1 < xs.length by omega)]
                            have hb2Eq : getByte xs (i + 2) = (xs[i + 2]'(by omega)).toNat := by simp [getByte, List.getElem?_eq_getElem (show i + 2 < xs.length by omega)]
                            have hb3Eq : getByte xs (i + 3) = (xs[i + 3]'hlt3).toNat := by simp [getByte, List.getElem?_eq_getElem hlt3]
                            -- Inst 54..59: 3 continuation checks
                            obtain ⟨tC1, htC1, hcC1, hmC1, hcoC1, hrC1, hresC1⟩ :=
                              cont_step t16 54 .x9 88#13 (xs[i + 1]'(by omega)) hc16 hp16
                                (by simp [hr16, hr15, hr14]) (hBytes (i + 1) (by omega))
                                (by simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx15])
                                rfl rfl (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
                            rcases hresC1 with ⟨hc1lo, hc1hi, hpC1⟩ | ⟨hnc1, hpC1⟩
                            · obtain ⟨tC2, htC2, hcC2, hmC2, hcoC2, hrC2, hresC2⟩ :=
                                cont_step tC1 56 .x12 80#13 (xs[i + 2]'(by omega)) hcC1 hpC1
                                  (by rw [hrC1 .x12 (by decide)]; simp [hr16, hr15]) (hBytes (i + 2) (by omega))
                                  (by rw [hrC1 .x15 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx15])
                                  rfl rfl (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
                              rcases hresC2 with ⟨hc2lo, hc2hi, hpC2⟩ | ⟨hnc2, hpC2⟩
                              · obtain ⟨tC3, htC3, hcC3, hmC3, hcoC3, hrC3, hresC3⟩ :=
                                  cont_step tC2 58 .x13 72#13 (xs[i + 3]'hlt3) hcC2 hpC2
                                    (by rw [hrC2 .x13 (by decide), hrC1 .x13 (by decide)]; simp [hr16]) (hBytes (i + 3) hlt3)
                                    (by rw [hrC2 .x15 (by decide), hrC1 .x15 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx15])
                                    rfl rfl (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
                                rcases hresC3 with ⟨hc3lo, hc3hi, hpC3⟩ | ⟨hnc3, hpC3⟩
                                · -- Overlong (b0 == 240 => b1 >= 144) & max-scalar (b0 == 244 => b1 <= 143) checks (idx 60..67)
                                  have hst22 : stepN 22 s = some tC3 := stepN_trans (stepN_trans (stepN_trans hst16 htC1) htC2) htC3
                                  have hregC3 : ∀ r, r ≠ .x30 → tC3.getReg r = t16.getReg r := fun r hr => by
                                    rw [hrC3 r hr, hrC2 r hr, hrC1 r hr]
                                  have hx8C3 : tC3.getReg .x8 = xs[i]'hiLt := by
                                    rw [hregC3 .x8 (by decide)]
                                    simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2]
                                  have hx9C3 : tC3.getReg .x9 = xs[i + 1]'(by omega) := by
                                    rw [hregC3 .x9 (by decide)]; simp [hr16, hr15, hr14]
                                  have hchkOv4 : ∃ stOv sOv, stepN stOv tC3 = some sOv ∧
                                      sOv.code = loadWords CODE_BASE candidateWords ∧ sOv.mem = tC3.mem ∧
                                      (∀ r, r ≠ .x30 → sOv.getReg r = tC3.getReg r) ∧
                                      sOv.cost.le (tC3.cost + { alu := 2, mem := 0, branch := 2, mulDiv := 0 }) ∧
                                      (((getByte xs i = 240 → getByte xs (i + 1) ≥ 144) ∧ sOv.pc = CODE_BASE + 256#64) ∨
                                       (getByte xs i = 240 ∧ getByte xs (i + 1) < 144 ∧ sOv.pc = CODE_BASE + 308#64)) := by
                                    obtain ⟨u1, hu1, hpu1, hcu1, hmu1, hcou1, hru1⟩ := mk_step_reg (by
                                      have hf : tC3.code tC3.pc = some (encode (.ADDI .x30 .x0 240#12)) := by
                                        rw [hcC3, hpC3]; exact fetch_at 60 (.ADDI .x30 .x0 240#12) rfl (by decide)
                                      have hst := step_ADDI tC3 .x30 .x0 240#12 hf
                                      rw [hpC3] at hst
                                      simpa [show (CODE_BASE + 240#64) + 4#64 = CODE_BASE + 244#64 by decide,
                                             show tC3.getReg .x0 + BitVec.signExtend 64 240#12 = 240#64 by simp] using hst) (by decide)
                                    rw [hcC3] at hcu1
                                    have hne61 : (u1.getReg .x8 != u1.getReg .x30) = decide (getByte xs i ≠ 240) := by
                                      rw [hru1 .x8, hru1 .x30]; simp only [reduceCtorEq, ↓reduceIte, hx8C3]
                                      have h240 : (240#64 : Word) = BitVec.ofNat 64 240 := rfl
                                      rw [bne, h240, word_beq_ofNat _ 240 (by decide), hb0Eq]
                                      by_cases h : (xs[i]'hiLt).toNat = 240 <;> simp [h]
                                    by_cases h240 : getByte xs i = 240
                                    · obtain ⟨u2, hu2, hpu2, hcu2, hmu2, hcou2, hru2⟩ := mk_step_pc (by
                                        have hf : u1.code u1.pc = some (encode (.BNE .x8 .x30 12#13)) := by
                                          rw [hcu1, hpu1]; exact fetch_at 61 (.BNE .x8 .x30 12#13) rfl (by decide)
                                        have hst := step_BNE u1 .x8 .x30 12#13 hf rfl (fun _ => by rw [hpu1]; decide)
                                        rw [hne61, hpu1] at hst; simp [h240] at hst
                                        simpa [show (CODE_BASE + 244#64) + 4#64 = CODE_BASE + 248#64 by decide] using hst)
                                      rw [hcu1] at hcu2; rw [hmu1] at hmu2; rw [hcou1] at hcou2
                                      obtain ⟨u3, hu3, hpu3, hcu3, hmu3, hcou3, hru3⟩ := mk_step_reg (by
                                        have hf : u2.code u2.pc = some (encode (.ADDI .x30 .x0 144#12)) := by
                                          rw [hcu2, hpu2]; exact fetch_at 62 (.ADDI .x30 .x0 144#12) rfl (by decide)
                                        have hst := step_ADDI u2 .x30 .x0 144#12 hf
                                        rw [hpu2] at hst
                                        simpa [show (CODE_BASE + 248#64) + 4#64 = CODE_BASE + 252#64 by decide,
                                               show u2.getReg .x0 + BitVec.signExtend 64 144#12 = 144#64 by simp] using hst) (by decide)
                                      rw [hcu2] at hcu3; rw [hmu2] at hmu3; rw [hcou2] at hcou3
                                      have hult63 : BitVec.ult (u3.getReg .x9) (u3.getReg .x30) = decide (getByte xs (i + 1) < 144) := by
                                        rw [hru3 .x9, hru3 .x30]; simp only [reduceCtorEq, ↓reduceIte, hru2, hru1, hx9C3]
                                        have h144 : (144#64 : Word) = BitVec.ofNat 64 144 := rfl
                                        rw [h144, ult_word_imm _ 144 (by decide), hb1Eq]
                                      by_cases hlt144 : getByte xs (i + 1) < 144
                                      · obtain ⟨u4, hu4, hpu4, hcu4, hmu4, hcou4, hru4⟩ := mk_step_pc (by
                                          have hf : u3.code u3.pc = some (encode (.BLTU .x9 .x30 56#13)) := by
                                            rw [hcu3, hpu3]; exact fetch_at 63 (.BLTU .x9 .x30 56#13) rfl (by decide)
                                          have hst := step_BLTU u3 .x9 .x30 56#13 hf rfl (fun _ => by rw [hpu3]; decide)
                                          rw [hult63, hpu3] at hst; simp [hlt144] at hst
                                          simpa [show (CODE_BASE + 252#64) + BitVec.signExtend 64 56#13 = CODE_BASE + 308#64 by decide] using hst)
                                        rw [hcu3] at hcu4; rw [hmu3] at hmu4; rw [hcou3] at hcou4
                                        refine ⟨4, u4,
                                          by rw [stepN_cons 3 tC3 u1 hu1, stepN_cons 2 u1 u2 hu2, stepN_cons 1 u2 u3 hu3, stepN_cons 0 u3 u4 hu4]; rfl,
                                          hcu4, hmu4, fun r hr => by rw [hru4 r, hru3 r, hru2 r, hru1 r]; simp [hr],
                                          by rw [hcou4]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                          Or.inr ⟨h240, hlt144, hpu4⟩⟩
                                      · obtain ⟨u4, hu4, hpu4, hcu4, hmu4, hcou4, hru4⟩ := mk_step_pc (by
                                          have hf : u3.code u3.pc = some (encode (.BLTU .x9 .x30 56#13)) := by
                                            rw [hcu3, hpu3]; exact fetch_at 63 (.BLTU .x9 .x30 56#13) rfl (by decide)
                                          have hst := step_BLTU u3 .x9 .x30 56#13 hf rfl (fun _ => by rw [hpu3]; decide)
                                          rw [hult63, hpu3] at hst; simp [hlt144] at hst
                                          simpa [show (CODE_BASE + 252#64) + 4#64 = CODE_BASE + 256#64 by decide] using hst)
                                        rw [hcu3] at hcu4; rw [hmu3] at hmu4; rw [hcou3] at hcou4
                                        refine ⟨4, u4,
                                          by rw [stepN_cons 3 tC3 u1 hu1, stepN_cons 2 u1 u2 hu2, stepN_cons 1 u2 u3 hu3, stepN_cons 0 u3 u4 hu4]; rfl,
                                          hcu4, hmu4, fun r hr => by rw [hru4 r, hru3 r, hru2 r, hru1 r]; simp [hr],
                                          by rw [hcou4]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                          Or.inl ⟨fun _ => by omega, hpu4⟩⟩
                                    · obtain ⟨u2, hu2, hpu2, hcu2, hmu2, hcou2, hru2⟩ := mk_step_pc (by
                                        have hf : u1.code u1.pc = some (encode (.BNE .x8 .x30 12#13)) := by
                                          rw [hcu1, hpu1]; exact fetch_at 61 (.BNE .x8 .x30 12#13) rfl (by decide)
                                        have hst := step_BNE u1 .x8 .x30 12#13 hf rfl (fun _ => by rw [hpu1]; decide)
                                        rw [hne61, hpu1] at hst; simp [h240] at hst
                                        simpa [show (CODE_BASE + 244#64) + BitVec.signExtend 64 12#13 = CODE_BASE + 256#64 by decide] using hst)
                                      rw [hcu1] at hcu2; rw [hmu1] at hmu2; rw [hcou1] at hcou2
                                      refine ⟨2, u2,
                                        by rw [stepN_cons 1 tC3 u1 hu1, stepN_cons 0 u1 u2 hu2]; rfl,
                                        hcu2, hmu2, fun r hr => by rw [hru2 r, hru1 r]; simp [hr],
                                        by rw [hcou2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                        Or.inl ⟨fun h => absurd h h240, hpu2⟩⟩
                                  obtain ⟨stOv, sOv, hsOv, hcOv, hmOv, hrOv, hcoOv, hresOv⟩ := hchkOv4
                                  rcases hresOv with ⟨hOv4Ok, hpOv⟩ | ⟨h240, hlt144, hpOv⟩
                                  · have hx8Ov : sOv.getReg .x8 = xs[i]'hiLt := by rw [hrOv .x8 (by decide)]; exact hx8C3
                                    have hx9Ov : sOv.getReg .x9 = xs[i + 1]'(by omega) := by rw [hrOv .x9 (by decide)]; exact hx9C3
                                    have hchkMax : ∃ stMx sMx, stepN stMx sOv = some sMx ∧
                                        sMx.code = loadWords CODE_BASE candidateWords ∧ sMx.mem = sOv.mem ∧
                                        (∀ r, r ≠ .x30 → sMx.getReg r = sOv.getReg r) ∧
                                        sMx.cost.le (sOv.cost + { alu := 2, mem := 0, branch := 2, mulDiv := 0 }) ∧
                                        (((getByte xs i = 244 → getByte xs (i + 1) ≤ 143) ∧ sMx.pc = CODE_BASE + 272#64) ∨
                                         (getByte xs i = 244 ∧ getByte xs (i + 1) ≥ 144 ∧ sMx.pc = CODE_BASE + 308#64)) := by
                                      obtain ⟨u1, hu1, hpu1, hcu1, hmu1, hcou1, hru1⟩ := mk_step_reg (by
                                        have hf : sOv.code sOv.pc = some (encode (.ADDI .x30 .x0 244#12)) := by
                                          rw [hcOv, hpOv]; exact fetch_at 64 (.ADDI .x30 .x0 244#12) rfl (by decide)
                                        have hst := step_ADDI sOv .x30 .x0 244#12 hf
                                        rw [hpOv] at hst
                                        simpa [show (CODE_BASE + 256#64) + 4#64 = CODE_BASE + 260#64 by decide,
                                               show sOv.getReg .x0 + BitVec.signExtend 64 244#12 = 244#64 by simp] using hst) (by decide)
                                      rw [hcOv] at hcu1
                                      have hne65 : (u1.getReg .x8 != u1.getReg .x30) = decide (getByte xs i ≠ 244) := by
                                        rw [hru1 .x8, hru1 .x30]; simp only [reduceCtorEq, ↓reduceIte, hx8Ov]
                                        have h244 : (244#64 : Word) = BitVec.ofNat 64 244 := rfl
                                        rw [bne, h244, word_beq_ofNat _ 244 (by decide), hb0Eq]
                                        by_cases h : (xs[i]'hiLt).toNat = 244 <;> simp [h]
                                      by_cases h244 : getByte xs i = 244
                                      · obtain ⟨u2, hu2, hpu2, hcu2, hmu2, hcou2, hru2⟩ := mk_step_pc (by
                                          have hf : u1.code u1.pc = some (encode (.BNE .x8 .x30 12#13)) := by
                                            rw [hcu1, hpu1]; exact fetch_at 65 (.BNE .x8 .x30 12#13) rfl (by decide)
                                          have hst := step_BNE u1 .x8 .x30 12#13 hf rfl (fun _ => by rw [hpu1]; decide)
                                          rw [hne65, hpu1] at hst; simp [h244] at hst
                                          simpa [show (CODE_BASE + 260#64) + 4#64 = CODE_BASE + 264#64 by decide] using hst)
                                        rw [hcu1] at hcu2; rw [hmu1] at hmu2; rw [hcou1] at hcou2
                                        obtain ⟨u3, hu3, hpu3, hcu3, hmu3, hcou3, hru3⟩ := mk_step_reg (by
                                          have hf : u2.code u2.pc = some (encode (.ADDI .x30 .x0 144#12)) := by
                                            rw [hcu2, hpu2]; exact fetch_at 66 (.ADDI .x30 .x0 144#12) rfl (by decide)
                                          have hst := step_ADDI u2 .x30 .x0 144#12 hf
                                          rw [hpu2] at hst
                                          simpa [show (CODE_BASE + 264#64) + 4#64 = CODE_BASE + 268#64 by decide,
                                                 show u2.getReg .x0 + BitVec.signExtend 64 144#12 = 144#64 by simp] using hst) (by decide)
                                        rw [hcu2] at hcu3; rw [hmu2] at hmu3; rw [hcou2] at hcou3
                                        have hult67 : BitVec.ult (u3.getReg .x9) (u3.getReg .x30) = decide (getByte xs (i + 1) ≤ 143) := by
                                          rw [hru3 .x9, hru3 .x30]; simp only [reduceCtorEq, ↓reduceIte, hru2, hru1, hx9Ov]
                                          have h144 : (144#64 : Word) = BitVec.ofNat 64 144 := rfl
                                          rw [h144, ult_word_imm _ 144 (by decide), hb1Eq]
                                          by_cases h : (xs[i + 1]'(by omega)).toNat ≤ 143 <;> simp [h] <;> omega
                                        by_cases hle143 : getByte xs (i + 1) ≤ 143
                                        · obtain ⟨u4, hu4, hpu4, hcu4, hmu4, hcou4, hru4⟩ := mk_step_pc (by
                                            have hf : u3.code u3.pc = some (encode (.BGEU .x9 .x30 40#13)) := by
                                              rw [hcu3, hpu3]; exact fetch_at 67 (.BGEU .x9 .x30 40#13) rfl (by decide)
                                            have hst := step_BGEU u3 .x9 .x30 40#13 hf rfl (fun _ => by rw [hpu3]; decide)
                                            rw [hult67, hpu3] at hst; simp [hle143] at hst
                                            simpa [show (CODE_BASE + 268#64) + 4#64 = CODE_BASE + 272#64 by decide] using hst)
                                          rw [hcu3] at hcu4; rw [hmu3] at hmu4; rw [hcou3] at hcou4
                                          refine ⟨4, u4,
                                            by rw [stepN_cons 3 sOv u1 hu1, stepN_cons 2 u1 u2 hu2, stepN_cons 1 u2 u3 hu3, stepN_cons 0 u3 u4 hu4]; rfl,
                                            hcu4, hmu4, fun r hr => by rw [hru4 r, hru3 r, hru2 r, hru1 r]; simp [hr],
                                            by rw [hcou4]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                            Or.inl ⟨fun _ => hle143, hpu4⟩⟩
                                        · obtain ⟨u4, hu4, hpu4, hcu4, hmu4, hcou4, hru4⟩ := mk_step_pc (by
                                            have hf : u3.code u3.pc = some (encode (.BGEU .x9 .x30 40#13)) := by
                                              rw [hcu3, hpu3]; exact fetch_at 67 (.BGEU .x9 .x30 40#13) rfl (by decide)
                                            have hst := step_BGEU u3 .x9 .x30 40#13 hf rfl (fun _ => by rw [hpu3]; decide)
                                            rw [hult67, hpu3] at hst; simp [hle143] at hst
                                            simpa [show (CODE_BASE + 268#64) + BitVec.signExtend 64 40#13 = CODE_BASE + 308#64 by decide] using hst)
                                          rw [hcu3] at hcu4; rw [hmu3] at hmu4; rw [hcou3] at hcou4
                                          refine ⟨4, u4,
                                            by rw [stepN_cons 3 sOv u1 hu1, stepN_cons 2 u1 u2 hu2, stepN_cons 1 u2 u3 hu3, stepN_cons 0 u3 u4 hu4]; rfl,
                                            hcu4, hmu4, fun r hr => by rw [hru4 r, hru3 r, hru2 r, hru1 r]; simp [hr],
                                            by rw [hcou4]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                            Or.inr ⟨h244, by omega, hpu4⟩⟩
                                      · obtain ⟨u2, hu2, hpu2, hcu2, hmu2, hcou2, hru2⟩ := mk_step_pc (by
                                          have hf : u1.code u1.pc = some (encode (.BNE .x8 .x30 12#13)) := by
                                            rw [hcu1, hpu1]; exact fetch_at 65 (.BNE .x8 .x30 12#13) rfl (by decide)
                                          have hst := step_BNE u1 .x8 .x30 12#13 hf rfl (fun _ => by rw [hpu1]; decide)
                                          rw [hne65, hpu1] at hst; simp [h244] at hst
                                          simpa [show (CODE_BASE + 260#64) + BitVec.signExtend 64 12#13 = CODE_BASE + 272#64 by decide] using hst)
                                        rw [hcu1] at hcu2; rw [hmu1] at hmu2; rw [hcou1] at hcou2
                                        refine ⟨2, u2,
                                          by rw [stepN_cons 1 sOv u1 hu1, stepN_cons 0 u1 u2 hu2]; rfl,
                                          hcu2, hmu2, fun r hr => by rw [hru2 r, hru1 r]; simp [hr],
                                          by rw [hcou2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                          Or.inl ⟨fun h => absurd h h244, hpu2⟩⟩
                                    obtain ⟨stMx, sMx, hsMx, hcMx, hmMx, hrMx, hcoMx, hresMx⟩ := hchkMax
                                    have hregMx : ∀ r, r ≠ .x30 → sMx.getReg r = t16.getReg r := fun r hr => by
                                      rw [hrMx r hr, hrOv r hr, hregC3 r hr]
                                    rcases hresMx with ⟨hMaxOk, hpMx⟩ | ⟨h244, hge144, hpMx⟩
                                    · -- Valid 4-byte sequence! Advance by 4
                                      obtain ⟨tA, htA, hpA, hcA, hmA, hcoA, hx5A, hx6A, hx7A, hrA⟩ :=
                                        advance_step sMx 68 4 4#12 32#12 (BitVec.ofNat 21 (2097152 - 264)) i sc (by omega) (by omega) (by omega)
                                          hcMx hpMx
                                          (by rw [hregMx .x5 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx5])
                                          (by rw [hregMx .x6 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6])
                                          (by rw [hregMx .x7 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx7])
                                          (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)))
                                      obtain ⟨stR, sR, hsR, hcR, hx1R, hx16R, hcoR, hresR⟩ :=
                                        ih (rem' - 3) (by omega) tA (i + 4) (sc + 1) (by omega) (by omega) hcA hpA
                                          (by rw [hrA .x1 (by decide) (by decide) (by decide), hregMx .x1 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1])
                                          hx5A hx6A hx7A
                                          (by rw [hrA .x11 (by decide) (by decide) (by decide), hregMx .x11 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx11])
                                          (by rw [hrA .x15 (by decide) (by decide) (by decide), hregMx .x15 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx15])
                                          (by rw [hrA .x16 (by decide) (by decide) (by decide), hregMx .x16 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16])
                                          (by rw [hrA .x28 (by decide) (by decide) (by decide), hregMx .x28 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx28])
                                          (by rw [hmA, hmMx, hmOv, hmC3, hmC2, hmC1]; exact hm16)
                                      refine ⟨22 + stOv + stMx + 4 + stR, sR,
                                        stepN_trans (stepN_trans (stepN_trans (stepN_trans hst22 hsOv) hsMx) htA) hsR,
                                        hcR, hx1R, hx16R, ?_, ?_⟩
                                      · have h1 := hcoR.1; have h2 := hcoR.2.1; have h3 := hcoR.2.2.1; have h4 := hcoR.2.2.2
                                        have h5 := hcoMx.1; have h6 := hcoMx.2.1; have h7 := hcoMx.2.2.1; have h8 := hcoMx.2.2.2
                                        have h9 := hcoOv.1; have h10 := hcoOv.2.1; have h11 := hcoOv.2.2.1; have h12 := hcoOv.2.2.2
                                        rw [hcoA] at h1 h2 h3 h4
                                        rw [hcoC3, hcoC2, hcoC1, hco16] at h9 h10 h11 h12
                                        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ⊢ <;> omega
                                      · unfold utf8ScanAux
                                        dsimp only
                                        have hng : ¬ (i ≥ xs.length) := by omega
                                        have hok : i + 3 < xs.length ∧
                                            128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
                                            128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
                                            128 ≤ getByte xs (i + 3) ∧ getByte xs (i + 3) ≤ 191 ∧
                                            (getByte xs i = 240 → getByte xs (i + 1) ≥ 144) ∧
                                            (getByte xs i = 244 → getByte xs (i + 1) ≤ 143) := by
                                          refine ⟨hlt3, ?_, ?_, ?_, ?_, ?_, ?_, hOv4Ok, hMaxOk⟩
                                          · rw [hb1Eq]; exact hc1lo
                                          · rw [hb1Eq]; exact hc1hi
                                          · rw [hb2Eq]; exact hc2lo
                                          · rw [hb2Eq]; exact hc2hi
                                          · rw [hb3Eq]; exact hc3lo
                                          · rw [hb3Eq]; exact hc3hi
                                        simp only [hng, h1, h2, h3, h4, h5, ↓reduceIte]
                                        rw [ite_eq_left_iff.mpr (fun hn => absurd hok hn)]
                                        rcases hresR with ⟨c', hc', hpR, hx7R⟩ | ⟨hnone, hpR⟩
                                        · left; refine ⟨c' + 1, by rw [hc']; rfl, hpR, ?_⟩
                                          rw [hx7R]; congr 1; omega
                                        · right; exact ⟨by rw [hnone]; rfl, hpR⟩
                                    · -- OOR > U+10FFFF rejected -> idx 77
                                      refine ⟨22 + stOv + stMx, sMx, stepN_trans (stepN_trans hst22 hsOv) hsMx, hcMx,
                                        by rw [hregMx .x1 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                                        by rw [hregMx .x16 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                                        ?_, Or.inr ⟨by
                                          unfold utf8ScanAux
                                          have hng : ¬ (i ≥ xs.length) := by omega
                                          have hbad : ¬ (i + 3 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
                                              128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
                                              128 ≤ getByte xs (i + 3) ∧ getByte xs (i + 3) ≤ 191 ∧
                                              (getByte xs i = 240 → getByte xs (i + 1) ≥ 144) ∧
                                              (getByte xs i = 244 → getByte xs (i + 1) ≤ 143)) := by
                                            intro ⟨_, _, _, _, _, _, _, _, hmx⟩; have := hmx h244; omega
                                          simp [hng, h1, h2, h3, h4, h5, hbad], hpMx⟩⟩
                                      have h5 := hcoMx.1; have h6 := hcoMx.2.1; have h7 := hcoMx.2.2.1; have h8 := hcoMx.2.2.2
                                      have h9 := hcoOv.1; have h10 := hcoOv.2.1; have h11 := hcoOv.2.2.1; have h12 := hcoOv.2.2.2
                                      rw [hcoC3, hcoC2, hcoC1, hco16] at h9 h10 h11 h12
                                      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at h5 h6 h7 h8 h9 h10 h11 h12 ⊢ <;> omega
                                  · -- Overlong 4-byte rejected -> idx 77
                                    refine ⟨22 + stOv, sOv, stepN_trans hst22 hsOv, hcOv,
                                      by rw [hrOv .x1 (by decide), hregC3 .x1 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                                      by rw [hrOv .x16 (by decide), hregC3 .x16 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                                      ?_, Or.inr ⟨by
                                        unfold utf8ScanAux
                                        have hng : ¬ (i ≥ xs.length) := by omega
                                        have hbad : ¬ (i + 3 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
                                            128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
                                            128 ≤ getByte xs (i + 3) ∧ getByte xs (i + 3) ≤ 191 ∧
                                            (getByte xs i = 240 → getByte xs (i + 1) ≥ 144) ∧
                                            (getByte xs i = 244 → getByte xs (i + 1) ≤ 143)) := by
                                          intro ⟨_, _, _, _, _, _, _, hov, _⟩; have := hov h240; omega
                                        simp [hng, h1, h2, h3, h4, h5, hbad], hpOv⟩⟩
                                    have h9 := hcoOv.1; have h10 := hcoOv.2.1; have h11 := hcoOv.2.2.1; have h12 := hcoOv.2.2.2
                                    rw [hcoC3, hcoC2, hcoC1, hco16] at h9 h10 h11 h12
                                    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at h9 h10 h11 h12 ⊢ <;> omega
                                · -- Invalid b3 -> reject
                                  refine ⟨16 + 2 + 2 + 2, tC3, stepN_trans (stepN_trans (stepN_trans hst16 htC1) htC2) htC3, hcC3,
                                    by rw [hrC3 .x1 (by decide), hrC2 .x1 (by decide), hrC1 .x1 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                                    by rw [hrC3 .x16 (by decide), hrC2 .x16 (by decide), hrC1 .x16 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                                    by rw [hcoC3, hcoC2, hcoC1, hco16]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                    Or.inr ⟨by
                                      unfold utf8ScanAux
                                      have hng : ¬ (i ≥ xs.length) := by omega
                                      have hbad : ¬ (i + 3 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
                                          128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
                                          128 ≤ getByte xs (i + 3) ∧ getByte xs (i + 3) ≤ 191 ∧
                                          (getByte xs i = 240 → getByte xs (i + 1) ≥ 144) ∧
                                          (getByte xs i = 244 → getByte xs (i + 1) ≤ 143)) := by
                                        rw [hb3Eq]; intro ⟨_, _, _, _, _, a, b, _, _⟩; exact hnc3 ⟨a, b⟩
                                      simp [hng, h1, h2, h3, h4, h5, hbad], hpC3⟩⟩
                              · -- Invalid b2 -> reject
                                refine ⟨16 + 2 + 2, tC2, stepN_trans (stepN_trans hst16 htC1) htC2, hcC2,
                                  by rw [hrC2 .x1 (by decide), hrC1 .x1 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                                  by rw [hrC2 .x16 (by decide), hrC1 .x16 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                                  by rw [hcoC2, hcoC1, hco16]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                  Or.inr ⟨by
                                    unfold utf8ScanAux
                                    have hng : ¬ (i ≥ xs.length) := by omega
                                    have hbad : ¬ (i + 3 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
                                        128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
                                        128 ≤ getByte xs (i + 3) ∧ getByte xs (i + 3) ≤ 191 ∧
                                        (getByte xs i = 240 → getByte xs (i + 1) ≥ 144) ∧
                                        (getByte xs i = 244 → getByte xs (i + 1) ≤ 143)) := by
                                      rw [hb2Eq]; intro ⟨_, _, _, a, b, _, _, _, _⟩; exact hnc2 ⟨a, b⟩
                                    simp [hng, h1, h2, h3, h4, h5, hbad], hpC2⟩⟩
                            · -- Invalid b1 -> reject
                              refine ⟨16 + 2, tC1, stepN_trans hst16 htC1, hcC1,
                                by rw [hrC1 .x1 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                                by rw [hrC1 .x16 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                                by rw [hcoC1, hco16]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                Or.inr ⟨by
                                  unfold utf8ScanAux
                                  have hng : ¬ (i ≥ xs.length) := by omega
                                  have hbad : ¬ (i + 3 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
                                      128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
                                      128 ≤ getByte xs (i + 3) ∧ getByte xs (i + 3) ≤ 191 ∧
                                      (getByte xs i = 240 → getByte xs (i + 1) ≥ 144) ∧
                                      (getByte xs i = 244 → getByte xs (i + 1) ≤ 143)) := by
                                    rw [hb1Eq]; intro ⟨_, a, b, _, _, _, _, _, _⟩; exact hnc1 ⟨a, b⟩
                                  simp [hng, h1, h2, h3, h4, h5, hbad], hpC1⟩⟩
                          · -- Truncated 4-byte -> reject
                            obtain ⟨t13, ht13, hp13, hc13, _, hco13, hr13⟩ := mk_step_pc (by
                              have hf : t12.code t12.pc = some (encode (.BGEU .x31 .x11 108#13)) := by
                                rw [hc12, hp12]; exact fetch_at 50 (.BGEU .x31 .x11 108#13) rfl (by decide)
                              have hst := step_BGEU t12 .x31 .x11 108#13 hf rfl (fun _ => by rw [hp12]; decide)
                              rw [hult50, hp12] at hst; simp [hlt3] at hst
                              simpa [show (CODE_BASE + 200#64) + BitVec.signExtend 64 108#13 = CODE_BASE + 308#64 by decide] using hst)
                            rw [hc12] at hc13; rw [hco12] at hco13
                            refine ⟨10 + 3, t13,
                              stepN_trans hst10 (by rw [stepN_cons 2 t10 t11 ht11, stepN_cons 1 t11 t12 ht12, stepN_cons 0 t12 t13 ht13]; rfl),
                              hc13, by simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                              by simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                              by rw [hco13]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                              Or.inr ⟨by unfold utf8ScanAux; (have hng : ¬ (i ≥ xs.length) := by omega); simp [hng, h1, h2, h3, h4, h5, hlt3], hp13⟩⟩
                        · -- b0 >= 245 (0xF5..0xFF) -> reject
                          obtain ⟨t11, ht11, hp11, hc11, _, hco11, hr11⟩ := mk_step_pc (by
                            have hf : t10.code t10.pc = some (encode (.BGEU .x8 .x30 116#13)) := by
                              rw [hc10, hp10]; exact fetch_at 48 (.BGEU .x8 .x30 116#13) rfl (by decide)
                            have hst := step_BGEU t10 .x8 .x30 116#13 hf rfl (fun _ => by rw [hp10]; decide)
                            rw [hult48, hp10] at hst; simp [h5] at hst
                            simpa [show (CODE_BASE + 192#64) + BitVec.signExtend 64 116#13 = CODE_BASE + 308#64 by decide] using hst)
                          rw [hc10] at hc11; rw [hco10] at hco11
                          refine ⟨10 + 1, t11, stepN_trans hst10 (by rw [stepN_cons 0 t10 t11 ht11]; rfl),
                            hc11, by simp [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                            by simp [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                            by rw [hco11]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                            Or.inr ⟨by unfold utf8ScanAux; (have hng : ¬ (i ≥ xs.length) := by omega); simp [hng, h1, h2, h3, h4, h5], hp11⟩⟩
          obtain ⟨stL, sL, hsL, hcL, hx1L, hx16L, hcoL, hresL⟩ :=
            hloop xs.length s5 0 0 (by omega) (by omega) hc5 hp5
              (by simp [hr5, hr4, hr3, hr2, hr1]; rfl)
              (by simp [hr5, hr4, hr3, hr2, hr1])
              (by simp [hr5, hr4, hr3, hr2])
              (by simp [hr5, hr4, hr3])
              (by simp [hr5, hr4, hr3, hr2, hr1]; rfl)
              (by simp [hr5, hr4])
              (by simp [hr5, hr4, hr3, hr2, hr1]; rfl)
              (by rw [hr5]; rfl) hm5
          have hsz : pureInputSize [xs] = xs.length := rfl
          rcases hresL with ⟨c, hscan, hpL, hx7L⟩ | ⟨hnone, hpL⟩
          · -- Accept path
            obtain ⟨hLocAll, hcEq⟩ := utf8ScanAux_sound xs xs.length 0 c (by omega) hscan
            have hcLt : c < 2 ^ 64 := by
              rw [hcEq]; unfold countLeadsFrom
              rw [Nat.sub_zero]
              have hle := List.countP_le_length (p := fun i => isLeadOrAscii (getByte xs i))
                (l := (List.range xs.length).map (fun k => 0 + k))
              rw [List.length_map, List.length_range] at hle
              omega
            obtain ⟨sF, hsF, hpF, hcoF, hx10F, hx11F⟩ :=
              hepiAcc sL c hcL hpL hx1L hx16L (by simpa using hx7L)
            refine ⟨5 + stL + 5, sF, stepN_trans (stepN_trans hpro5 hsL) hsF, hpF, ?_, ?_⟩
            · rw [hsz, hcoF]
              have h1 := hcoL.1; have h2 := hcoL.2.1; have h3 := hcoL.2.2.1; have h4 := hcoL.2.2.2
              rw [hc5eq] at h1 h2 h3 h4
              refine ⟨?_, ?_, ?_, ?_⟩ <;>
                (simp [candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv] at h1 h2 h3 h4 ⊢; omega)
            · have hmod : c % 2 ^ 64 = countLeadsFrom xs 0 := by rw [Nat.mod_eq_of_lt hcLt, hcEq]
              simp only [hx11F, beq_self_eq_true, ↓reduceIte, hx10F, wordToCanonVal, BitVec.toNat_ofNat, hmod]
              refine ⟨rfl, rfl, rfl, [("data", .seq (xs.map wordToCanonVal))], rfl, ?_⟩
              exact ⟨(eval_accept_utf8_iff xs hLen).mpr (fun j hj => hLocAll j (Nat.zero_le _) hj),
                     eval_ensure_utf8 xs hLen⟩
          · -- Reject path
            obtain ⟨sF, hsF, hpF, hcoF, _, hx11F⟩ := hepiRej sL hcL hpL hx1L hx16L
            refine ⟨5 + stL + 5, sF, stepN_trans (stepN_trans hpro5 hsL) hsF, hpF, ?_, ?_⟩
            · rw [hsz, hcoF]
              have h1 := hcoL.1; have h2 := hcoL.2.1; have h3 := hcoL.2.2.1; have h4 := hcoL.2.2.2
              rw [hc5eq] at h1 h2 h3 h4
              refine ⟨?_, ?_, ?_, ?_⟩ <;>
                (simp [candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv] at h1 h2 h3 h4 ⊢; omega)
            · simp only [hx11F, show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
              refine ⟨rfl, rfl, rfl, [("data", .seq (xs.map wordToCanonVal))], rfl, ?_⟩
              intro hAcc
              have hAll := (eval_accept_utf8_iff xs hLen).mp hAcc
              obtain ⟨c, hc⟩ := (utf8Scan_zero_iff xs).mpr hAll
              rw [hnone] at hc; cases hc

theorem candidate_budget_ok :
  WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 0 1024 := by
  refine ⟨rfl, by decide, rfl, by decide, ⟨by decide, by decide, by decide, by decide⟩,
          by decide, by decide, by decide, by decide, by decide, trivial, ?_, ?_⟩
  · intro n _ _
    simp [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
          CanonStepBudget.toAxisBound, ceilDiv, canonicalDeploy, candidateCostBound]
    omega
  · intro kv hkv
    cases hkv

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior := by
  refine ⟨⟨[], rfl⟩,
          ⟨[], ("canonical_utf8", [.seq []]), [], .u64 0, [],
            ⟨[], rfl, ReachableFrom.refl []⟩,
            ⟨rfl, [("data", .seq [])], rfl, rfl⟩,
            ⟨rfl, [("data", .seq [])], rfl, rfl⟩,
            ⟨rfl, rfl, rfl, [("data", .seq [])], rfl, rfl, rfl⟩⟩,
          ?_⟩
  intro _
  refine ⟨[], ("canonical_utf8", [.seq [.u64 0x80]]), [], .u64 1, [],
    ⟨[], rfl, ReachableFrom.refl []⟩,
    ⟨rfl, [("data", .seq [.u64 0x80])], rfl, rfl⟩,
    ?_,
    ⟨rfl, rfl, rfl, [("data", .seq [.u64 0x80])], rfl, ?_⟩⟩
  · rintro ⟨_, pEnv, hp, hacc⟩
    have hpEq : pEnv = [("data", .seq [.u64 0x80])] := by
      simp [bindParams] at hp; exact hp.symm
    subst hpEq
    cases hacc
  · intro hacc; cases hacc

end CanonicalUtf8Proof
