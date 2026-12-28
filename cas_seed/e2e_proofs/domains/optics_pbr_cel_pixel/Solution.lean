import WrelaCore.Constitution.ExtendedSpec
import WrelaTargets.Domains.PhysicsBridge

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Constitution.ExtendedSpec
open WrelaTargets.Domains.PhysicsBridge
open WrelaCore.Core.HyperProbReflect
open WrelaCore.Core.DataAndStreams

def candidateWords : List (BitVec 32) := [0x00010fb7#32, 0x27100f13#32, 0x004f1f13#32, 0x01853283#32, 0x02053303#32, 0x02853383#32, 0x04853e03#32, 0x05053e83#32, 0x05853583#32, 0x03c28e33#32, 0x03fe4e33#32, 0x03d30eb3#32, 0x03feceb3#32, 0x02b385b3#32, 0x03f5c5b3#32, 0x01de0633#32, 0x00b60633#32, 0x00062e33#32, 0xfffe0e13#32, 0x01c67633#32, 0x03053e03#32, 0x03853e83#32, 0x04053583#32, 0x03c28e33#32, 0x03fe4e33#32, 0x03d30eb3#32, 0x03feceb3#32, 0x02b385b3#32, 0x03f5c5b3#32, 0x01de06b3#32, 0x00b686b3#32, 0x12853e03#32, 0x0006aeb3#32, 0x00de2e33#32, 0x01ceee33#32, 0x41c008b3#32, 0x07853283#32, 0x06053e03#32, 0x03c282b3#32, 0x03f2c2b3#32, 0x02c282b3#32, 0x03f2c2b3#32, 0x00583c23#32, 0x08053303#32, 0x06853e03#32, 0x03c30333#32, 0x03f34333#32, 0x02c30333#32, 0x03f34333#32, 0x02683023#32, 0x08853383#32, 0x07053e03#32, 0x03c383b3#32, 0x03f3c3b3#32, 0x02c383b3#32, 0x03f3c3b3#32, 0x02783423#32, 0x42700e13#32, 0x001e1e13#32, 0x03c282b3#32, 0x1bf00e13#32, 0x004e1e13#32, 0x03c30333#32, 0x2d200e13#32, 0x03c383b3#32, 0x00628933#32, 0x00790933#32, 0x03e94933#32, 0x01283423#32, 0x05283823#32, 0x05f83c23#32, 0x0a053703#32, 0x0a853e03#32, 0x01c92e33#32, 0x001e4993#32, 0x0b053e03#32, 0x01c92e33#32, 0x001e4e13#32, 0x01c989b3#32, 0x0b853e03#32, 0x01c92e33#32, 0x001e4e13#32, 0x00200e93#32, 0x00eebeb3#32, 0x01de7e33#32, 0x01c989b3#32, 0x0c053e03#32, 0x01c92e33#32, 0x001e4e13#32, 0x00300e93#32, 0x00eebeb3#32, 0x01de7e33#32, 0x01c989b3#32, 0x00e9be33#32, 0x001e4e13#32, 0x41c989b3#32, 0x00053a03#32, 0x00853e03#32, 0x41c90e33#32, 0x000e2eb3#32, 0x41d00eb3#32, 0x01de4e33#32, 0x41de0e33#32, 0x13053e83#32, 0x01de2e33#32, 0x41c00e33#32, 0x013a4ab3#32, 0x01cafab3#32, 0x0159cab3#32, 0x01583023#32, 0x05583423#32, 0x004a9e13#32, 0x003a9e93#32, 0x01de0e33#32, 0x01c50e33#32, 0x0c8e3283#32, 0x0d0e3303#32, 0x0d8e3383#32, 0x0112f2b3#32, 0x01137333#32, 0x0113f3b3#32, 0x02583823#32, 0x02683c23#32, 0x04783023#32, 0x01053e03#32, 0x001e0e13#32, 0x01c83823#32, 0x00000513#32, 0x00000613#32, 0x00008067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound := { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 61 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 40 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 28 } }

theorem candidate_words_exact :
    candidateWords = [0x00010fb7#32, 0x27100f13#32, 0x004f1f13#32, 0x01853283#32, 0x02053303#32, 0x02853383#32, 0x04853e03#32, 0x05053e83#32, 0x05853583#32, 0x03c28e33#32, 0x03fe4e33#32, 0x03d30eb3#32, 0x03feceb3#32, 0x02b385b3#32, 0x03f5c5b3#32, 0x01de0633#32, 0x00b60633#32, 0x00062e33#32, 0xfffe0e13#32, 0x01c67633#32, 0x03053e03#32, 0x03853e83#32, 0x04053583#32, 0x03c28e33#32, 0x03fe4e33#32, 0x03d30eb3#32, 0x03feceb3#32, 0x02b385b3#32, 0x03f5c5b3#32, 0x01de06b3#32, 0x00b686b3#32, 0x12853e03#32, 0x0006aeb3#32, 0x00de2e33#32, 0x01ceee33#32, 0x41c008b3#32, 0x07853283#32, 0x06053e03#32, 0x03c282b3#32, 0x03f2c2b3#32, 0x02c282b3#32, 0x03f2c2b3#32, 0x00583c23#32, 0x08053303#32, 0x06853e03#32, 0x03c30333#32, 0x03f34333#32, 0x02c30333#32, 0x03f34333#32, 0x02683023#32, 0x08853383#32, 0x07053e03#32, 0x03c383b3#32, 0x03f3c3b3#32, 0x02c383b3#32, 0x03f3c3b3#32, 0x02783423#32, 0x42700e13#32, 0x001e1e13#32, 0x03c282b3#32, 0x1bf00e13#32, 0x004e1e13#32, 0x03c30333#32, 0x2d200e13#32, 0x03c383b3#32, 0x00628933#32, 0x00790933#32, 0x03e94933#32, 0x01283423#32, 0x05283823#32, 0x05f83c23#32, 0x0a053703#32, 0x0a853e03#32, 0x01c92e33#32, 0x001e4993#32, 0x0b053e03#32, 0x01c92e33#32, 0x001e4e13#32, 0x01c989b3#32, 0x0b853e03#32, 0x01c92e33#32, 0x001e4e13#32, 0x00200e93#32, 0x00eebeb3#32, 0x01de7e33#32, 0x01c989b3#32, 0x0c053e03#32, 0x01c92e33#32, 0x001e4e13#32, 0x00300e93#32, 0x00eebeb3#32, 0x01de7e33#32, 0x01c989b3#32, 0x00e9be33#32, 0x001e4e13#32, 0x41c989b3#32, 0x00053a03#32, 0x00853e03#32, 0x41c90e33#32, 0x000e2eb3#32, 0x41d00eb3#32, 0x01de4e33#32, 0x41de0e33#32, 0x13053e83#32, 0x01de2e33#32, 0x41c00e33#32, 0x013a4ab3#32, 0x01cafab3#32, 0x0159cab3#32, 0x01583023#32, 0x05583423#32, 0x004a9e13#32, 0x003a9e93#32, 0x01de0e33#32, 0x01c50e33#32, 0x0c8e3283#32, 0x0d0e3303#32, 0x0d8e3383#32, 0x0112f2b3#32, 0x01137333#32, 0x0113f3b3#32, 0x02583823#32, 0x02683c23#32, 0x04783023#32, 0x01053e03#32, 0x001e0e13#32, 0x01c83823#32, 0x00000513#32, 0x00000613#32, 0x00008067#32] := rfl

theorem candidate_cost_exact :
    candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 61 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 40 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 28 } } := rfl

private def opticsStreamSpec : ExtStreamSpec := { name := "optics_pbr_cel_pixel", params := [{ name := "UNIT_ONE", ty := (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536), val := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]) }, { name := "RADIANCE_EPS", ty := WrelaCore.Constitution.ExtendedSpec.ExtType.rat, val := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ratLit (1 : Int) 256) }], structs := [{ name := "Vec3", isLinear := false, fields := [⟨"x", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"y", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"z", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩] }, { name := "SpectrumRGB", isLinear := false, fields := [⟨"r", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"g", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"b", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩] }, { name := "MaterialPBR", isLinear := false, fields := [⟨"albedo", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"roughness", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"metallic", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩] }, { name := "CelPalette", isLinear := false, fields := [⟨"band_count", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"thresholds", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536) 4 4)⟩, ⟨"palette", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB") 4 4)⟩, ⟨"rim_edge_cutoff", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"hysteresis", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩] }, { name := "SurfaceSample", isLinear := false, fields := [⟨"normal", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "Vec3")⟩, ⟨"view_dir", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "Vec3")⟩, ⟨"light_dir", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "Vec3")⟩, ⟨"light_rad", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"mat", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "MaterialPBR")⟩] }], enums := [], defs := [{ name := "dot3", params := [⟨"a", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "Vec3")⟩, ⟨"b", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "Vec3")⟩], retTy := (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536), body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "a") "x") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b") "x")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "a") "y") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b") "y"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "a") "z") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b") "z"))) }, { name := "clamp_nonneg", params := [⟨"v", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩], retTy := (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536), body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ite (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "v") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "v")) }, { name := "unit_channel", params := [⟨"c", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "c") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "c") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "UNIT_ONE"))) }, { name := "energy_conserving_brdf", params := [⟨"mat", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "MaterialPBR")⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mat") "albedo") "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mat") "albedo") "g")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mat") "albedo") "b")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mat") "roughness") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1024#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mat") "roughness") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "UNIT_ONE"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mat") "metallic")])) }, { name := "lambert_radiance", params := [⟨"albedo", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"incident", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"ndotl", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩], retTy := (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB"), body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "cos_pos" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "clamp_nonneg" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "ndotl")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.structLit "SpectrumRGB" [("r", (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "albedo") "r") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "incident") "r")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "cos_pos"))), ("g", (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "albedo") "g") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "incident") "g")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "cos_pos"))), ("b", (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "albedo") "b") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "incident") "b")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "cos_pos")))])) }, { name := "kajiya_radiance_bound", params := [⟨"out_rad", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"exact_rad", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"eps", WrelaCore.Constitution.ExtendedSpec.ExtType.rat⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out_rad") "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "exact_rad") "r")]))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "eps")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out_rad") "g")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "exact_rad") "g")]))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "eps"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out_rad") "b")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "exact_rad") "b")]))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "eps"))) }, { name := "luminance", params := [⟨"c", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩], retTy := (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536), body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.div (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "c") "r") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 2126#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "c") "g") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 7152#64))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "c") "b") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 722#64))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 10000#64)) }, { name := "valid_cel_palette", params := [⟨"pal", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "CelPalette")⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "band_count") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 2#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "band_count") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 4#64))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.gt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "rim_edge_cutoff") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "rim_edge_cutoff") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 32768#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "hysteresis") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "hysteresis") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 4096#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "band_count") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "g")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "b")])))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "band_count") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "band_count")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "thresholds") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "thresholds") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64))))))) }, { name := "quantize_band", params := [⟨"lum", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"pal", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "CelPalette")⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.countRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "band_count") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "thresholds") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")))) }, { name := "is_silhouette_edge", params := [⟨"ndotv", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"pal", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "CelPalette")⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "ndotv") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "ndotv") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "rim_edge_cutoff"))) }, { name := "temporally_coherent", params := [⟨"prev_band", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"next_band", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"lum_delta", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"pal", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "CelPalette")⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum_delta")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "hysteresis")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "next_band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_band"))) }], vocabs := ["OpticsPBR", "CelStyle"], states := [{ name := "prev_band", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.ephemeral, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }, { name := "prev_lum", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.ephemeral, ty := (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536), init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) }, { name := "frame_index", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.ephemeral, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }], inputs := [⟨"sample", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SurfaceSample")⟩, ⟨"palette", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "CelPalette")⟩], outputs := [⟨"radiance", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"pixel", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"band", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"lum_real", (WrelaCore.Constitution.ExtendedSpec.ExtType.realEps (1 : Int) 256)⟩], entropies := [("path_rng", 16)], invariants := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 4#64)), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1048576#64)])))], chunkStmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.ens (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "ndotl" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "dot3" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "normal"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_dir")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "ndotv" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "dot3" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "normal"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "view_dir")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "exact_rad" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "lambert_radiance" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "mat") "albedo"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_rad"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "ndotl")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "lum" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "luminance" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "radiance")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "raw_band" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "quantize_band" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "clamped_band" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ite (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "raw_band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "band_count")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "band_count") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "raw_band")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "kajiya_radiance_bound" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "radiance"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "exact_rad"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "RADIANCE_EPS")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "band_count"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "temporally_coherent" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_band")), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "band"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_lum"))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_lum")))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "hysteresis")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clamped_band")))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "is_silhouette_edge" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "ndotv"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") "r") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") "g") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") "b") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)]))))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.unOp WrelaCore.Constitution.ExtendedSpec.ExtUnOp.not (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "is_silhouette_edge" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "ndotv"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "band"))))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum_real") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum")]))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "RADIANCE_EPS")))))))))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.ens (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") "g")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") "b")]))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.ens (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "luminance" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "radiance")]))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "prev_band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "band")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "prev_lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "luminance" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "radiance")])), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "frame_index") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "frame_index")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)))], requires := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "valid_cel_palette" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette")]), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "energy_conserving_brdf" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "mat")]), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "band_count")), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "normal") "x")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "normal") "y")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "normal") "z")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "view_dir") "x")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "view_dir") "y")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "view_dir") "z")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_dir") "x")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_dir") "y")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_dir") "z")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_rad") "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_rad") "g")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_rad") "b")])), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "b" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 4#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b")) "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b")) "g")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b")) "b")])))], ensures := [], hypers := [], productive := true }

private def opticsDeploy : DeployBudgetExtSpec := { stepBudget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 512 }, maxEffects := 0, streamWithinSteps := (some { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 512 }), encodeStepBudget := none, decodeStepBudget := none, expectedStepsNum := none, expectedStepsDen := none, expectedStepBudget := none }

/-! ## 1. Domain Model, Exact Fixed-Point Math, & ABI Layout -/

private def vec3Val (x y z : Int) : ExtVal :=
  .structVal "Vec3" [("x", .fixed 65536 x), ("y", .fixed 65536 y), ("z", .fixed 65536 z)]

private def rgbVal (r g b : Int) : ExtVal :=
  .structVal "SpectrumRGB" [("r", .fixed 65536 r), ("g", .fixed 65536 g), ("b", .fixed 65536 b)]

private def matVal (ar ag ab rough met : Int) : ExtVal :=
  .structVal "MaterialPBR" [("albedo", rgbVal ar ag ab), ("roughness", .fixed 65536 rough), ("metallic", .fixed 65536 met)]

private structure OpticsIn where
  pb : Word
  pl : Int
  fi : Word
  nx : Int
  ny : Int
  nz : Int
  vx : Int
  vy : Int
  vz : Int
  lx : Int
  ly : Int
  lz : Int
  lr : Int
  lg : Int
  lb : Int
  ar : Int
  ag : Int
  ab : Int
  rough : Int
  met : Int
  bc : Word
  t0 : Int
  t1 : Int
  t2 : Int
  t3 : Int
  p0r : Int
  p0g : Int
  p0b : Int
  p1r : Int
  p1g : Int
  p1b : Int
  p2r : Int
  p2g : Int
  p2b : Int
  p3r : Int
  p3g : Int
  p3b : Int
  rim : Int
  hyst : Int

namespace OpticsIn

def sampleVal (x : OpticsIn) : ExtVal :=
  .structVal "SurfaceSample"
    [("normal", vec3Val x.nx x.ny x.nz),
     ("view_dir", vec3Val x.vx x.vy x.vz),
     ("light_dir", vec3Val x.lx x.ly x.lz),
     ("light_rad", rgbVal x.lr x.lg x.lb),
     ("mat", matVal x.ar x.ag x.ab x.rough x.met)]

def paletteVal (x : OpticsIn) : ExtVal :=
  .structVal "CelPalette"
    [("band_count", .u64 x.bc),
     ("thresholds", .arr [.fixed 65536 x.t0, .fixed 65536 x.t1, .fixed 65536 x.t2, .fixed 65536 x.t3]),
     ("palette", .arr [rgbVal x.p0r x.p0g x.p0b, rgbVal x.p1r x.p1g x.p1b,
                       rgbVal x.p2r x.p2g x.p2b, rgbVal x.p3r x.p3g x.p3b]),
     ("rim_edge_cutoff", .fixed 65536 x.rim),
     ("hysteresis", .fixed 65536 x.hyst)]

def stVals (x : OpticsIn) : List ExtVal :=
  [.u64 x.pb, .fixed 65536 x.pl, .u64 x.fi]

def inVals (x : OpticsIn) : List ExtVal :=
  [x.sampleVal, x.paletteVal]

def encodeWords (x : OpticsIn) : List Word :=
  [ x.pb, I64.ofSignedInt x.pl, x.fi,
    I64.ofSignedInt x.nx, I64.ofSignedInt x.ny, I64.ofSignedInt x.nz,
    I64.ofSignedInt x.vx, I64.ofSignedInt x.vy, I64.ofSignedInt x.vz,
    I64.ofSignedInt x.lx, I64.ofSignedInt x.ly, I64.ofSignedInt x.lz,
    I64.ofSignedInt x.lr, I64.ofSignedInt x.lg, I64.ofSignedInt x.lb,
    I64.ofSignedInt x.ar, I64.ofSignedInt x.ag, I64.ofSignedInt x.ab,
    I64.ofSignedInt x.rough, I64.ofSignedInt x.met,
    x.bc,
    I64.ofSignedInt x.t0, I64.ofSignedInt x.t1, I64.ofSignedInt x.t2, I64.ofSignedInt x.t3,
    I64.ofSignedInt x.p0r, I64.ofSignedInt x.p0g, I64.ofSignedInt x.p0b,
    I64.ofSignedInt x.p1r, I64.ofSignedInt x.p1g, I64.ofSignedInt x.p1b,
    I64.ofSignedInt x.p2r, I64.ofSignedInt x.p2g, I64.ofSignedInt x.p2b,
    I64.ofSignedInt x.p3r, I64.ofSignedInt x.p3g, I64.ofSignedInt x.p3b,
    I64.ofSignedInt x.rim, I64.ofSignedInt x.hyst ]

def ndotl (x : OpticsIn) : Int :=
  (x.nx * x.lx).tdiv 65536 + (x.ny * x.ly).tdiv 65536 + (x.nz * x.lz).tdiv 65536

def cosPos (x : OpticsIn) : Int :=
  if x.ndotl < 0 then 0 else x.ndotl

def ndotv (x : OpticsIn) : Int :=
  (x.nx * x.vx).tdiv 65536 + (x.ny * x.vy).tdiv 65536 + (x.nz * x.vz).tdiv 65536

def isSil (x : OpticsIn) : Bool :=
  decide (0 ≤ x.ndotv ∧ x.ndotv ≤ x.rim)

def radR (x : OpticsIn) : Int := (((x.ar * x.lr).tdiv 65536) * x.cosPos).tdiv 65536
def radG (x : OpticsIn) : Int := (((x.ag * x.lg).tdiv 65536) * x.cosPos).tdiv 65536
def radB (x : OpticsIn) : Int := (((x.ab * x.lb).tdiv 65536) * x.cosPos).tdiv 65536

def lum (x : OpticsIn) : Int :=
  (x.radR * 2126 + x.radG * 7152 + x.radB * 722).tdiv 10000

def rawBand (x : OpticsIn) : Nat :=
  (if x.t0 ≤ x.lum then 1 else 0) +
  (if x.t1 ≤ x.lum then 1 else 0) +
  (if x.t2 ≤ x.lum ∧ 2 < x.bc.toNat then 1 else 0) +
  (if x.t3 ≤ x.lum ∧ 3 < x.bc.toNat then 1 else 0)

def clampedBand (x : OpticsIn) : Nat :=
  if x.bc.toNat ≤ x.rawBand then x.bc.toNat - 1 else x.rawBand

def band (x : OpticsIn) : Nat :=
  if Int.ofNat (x.lum - x.pl).natAbs < x.hyst then x.pb.toNat else x.clampedBand

def palR (x : OpticsIn) : Nat → Int
  | 0 => x.p0r | 1 => x.p1r | 2 => x.p2r | _ => x.p3r

def palG (x : OpticsIn) : Nat → Int
  | 0 => x.p0g | 1 => x.p1g | 2 => x.p2g | _ => x.p3g

def palB (x : OpticsIn) : Nat → Int
  | 0 => x.p0b | 1 => x.p1b | 2 => x.p2b | _ => x.p3b

def pixR (x : OpticsIn) : Int := if x.isSil then 0 else x.palR x.band
def pixG (x : OpticsIn) : Int := if x.isSil then 0 else x.palG x.band
def pixB (x : OpticsIn) : Int := if x.isSil then 0 else x.palB x.band

def postStVals (x : OpticsIn) : List ExtVal :=
  [.u64 (BitVec.ofNat 64 x.band), .fixed 65536 x.lum, .u64 (x.fi + 1#64)]

def outVals (x : OpticsIn) : List ExtVal :=
  [rgbVal x.radR x.radG x.radB, rgbVal x.pixR x.pixG x.pixB,
   .u64 (BitVec.ofNat 64 x.band), .rat x.lum 65536]

structure Valid (x : OpticsIn) : Prop where
  hpb4   : x.pb.toNat < 4
  hpbBc  : x.pb.toNat < x.bc.toNat
  hpl    : 0 ≤ x.pl ∧ x.pl ≤ 1048576
  hnx    : -65536 ≤ x.nx ∧ x.nx ≤ 65536
  hny    : -65536 ≤ x.ny ∧ x.ny ≤ 65536
  hnz    : -65536 ≤ x.nz ∧ x.nz ≤ 65536
  hvx    : -65536 ≤ x.vx ∧ x.vx ≤ 65536
  hvy    : -65536 ≤ x.vy ∧ x.vy ≤ 65536
  hvz    : -65536 ≤ x.vz ∧ x.vz ≤ 65536
  hlx    : -65536 ≤ x.lx ∧ x.lx ≤ 65536
  hly    : -65536 ≤ x.ly ∧ x.ly ≤ 65536
  hlz    : -65536 ≤ x.lz ∧ x.lz ≤ 65536
  hlr    : 0 ≤ x.lr ∧ x.lr ≤ 65536
  hlg    : 0 ≤ x.lg ∧ x.lg ≤ 65536
  hlb    : 0 ≤ x.lb ∧ x.lb ≤ 65536
  har    : 0 ≤ x.ar ∧ x.ar ≤ 65536
  hag    : 0 ≤ x.ag ∧ x.ag ≤ 65536
  hab    : 0 ≤ x.ab ∧ x.ab ≤ 65536
  hrough : 1024 ≤ x.rough ∧ x.rough ≤ 65536
  hmet   : 0 ≤ x.met ∧ x.met ≤ 65536
  hbc    : 2 ≤ x.bc.toNat ∧ x.bc.toNat ≤ 4
  ht0    : I64.inSignedRange x.t0
  ht1    : I64.inSignedRange x.t1
  ht2    : I64.inSignedRange x.t2
  ht3    : I64.inSignedRange x.t3
  hp0r   : 0 ≤ x.p0r ∧ x.p0r ≤ 65536
  hp0g   : 0 ≤ x.p0g ∧ x.p0g ≤ 65536
  hp0b   : 0 ≤ x.p0b ∧ x.p0b ≤ 65536
  hp1r   : 0 ≤ x.p1r ∧ x.p1r ≤ 65536
  hp1g   : 0 ≤ x.p1g ∧ x.p1g ≤ 65536
  hp1b   : 0 ≤ x.p1b ∧ x.p1b ≤ 65536
  hp2r   : 0 ≤ x.p2r ∧ x.p2r ≤ 65536
  hp2g   : 0 ≤ x.p2g ∧ x.p2g ≤ 65536
  hp2b   : 0 ≤ x.p2b ∧ x.p2b ≤ 65536
  hp3r   : 0 ≤ x.p3r ∧ x.p3r ≤ 65536
  hp3g   : 0 ≤ x.p3g ∧ x.p3g ≤ 65536
  hp3b   : 0 ≤ x.p3b ∧ x.p3b ≤ 65536
  hrim   : 0 < x.rim ∧ x.rim < 32768
  hhyst  : 0 ≤ x.hyst ∧ x.hyst ≤ 4096

theorem encodeWords_length (x : OpticsIn) : x.encodeWords.length = 39 := rfl

end OpticsIn

private theorem encode_optics_eq (x : OpticsIn) :
    encodeExtState opticsStreamSpec.structs [] opticsStreamSpec.states x.stVals ++
    encodeExtChunk opticsStreamSpec x.inVals = x.encodeWords := rfl

private theorem tdiv_abs_le (a b : Int) (hb : 0 < b) (k : Int) (hk : 0 ≤ k)
    (hlo : -(k * b) ≤ a) (hhi : a ≤ k * b) : -k ≤ a.tdiv b ∧ a.tdiv b ≤ k := by
  have hna : a.natAbs ≤ (k * b).natAbs := by omega
  have hnb : (a.tdiv b).natAbs ≤ k.natAbs := by
    rw [Int.natAbs_tdiv]
    have hmul : (k * b).natAbs = k.natAbs * b.natAbs := Int.natAbs_mul k b
    rw [hmul] at hna
    have hbpos : 0 < b.natAbs := by omega
    calc a.natAbs / b.natAbs ≤ (k.natAbs * b.natAbs) / b.natAbs := Nat.div_le_div_right hna
      _ = k.natAbs := Nat.mul_div_cancel k.natAbs hbpos
  omega

private theorem tdiv_nonneg_le (a b k : Int) (hb : 0 < b) (hk0 : 0 ≤ k) (ha0 : 0 ≤ a) (hhi : a ≤ k * b) :
    0 ≤ a.tdiv b ∧ a.tdiv b ≤ k := by
  have h0 : 0 ≤ a.tdiv b := Int.tdiv_nonneg ha0 (by omega)
  have hna : a.natAbs ≤ k.natAbs * b.natAbs := by
    have hmul : (k * b).natAbs = k.natAbs * b.natAbs := Int.natAbs_mul k b
    omega
  have hbpos : 0 < b.natAbs := by omega
  have hle : (a.tdiv b).natAbs ≤ k.natAbs := by
    rw [Int.natAbs_tdiv]
    calc a.natAbs / b.natAbs ≤ (k.natAbs * b.natAbs) / b.natAbs := Nat.div_le_div_right hna
      _ = k.natAbs := Nat.mul_div_cancel k.natAbs hbpos
  omega

private theorem mul_bound_65536 (a b : Int) (ha : -65536 ≤ a ∧ a ≤ 65536) (hb : -65536 ≤ b ∧ b ≤ 65536) :
    -(65536 * 65536 : Int) ≤ a * b ∧ a * b ≤ (65536 * 65536 : Int) := by
  have hna : a.natAbs ≤ 65536 := by omega
  have hnb : b.natAbs ≤ 65536 := by omega
  have hm : (a * b).natAbs ≤ 65536 * 65536 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hna hnb
  omega

private theorem mul_nonneg_bound (a b A B : Int) (ha : 0 ≤ a ∧ a ≤ A) (hb : 0 ≤ b ∧ b ≤ B) :
    0 ≤ a * b ∧ a * b ≤ A * B := by
  refine ⟨Int.mul_nonneg ha.1 hb.1, ?_⟩
  have hna : a.natAbs ≤ A.natAbs := by omega
  have hnb : b.natAbs ≤ B.natAbs := by omega
  have hm : (a * b).natAbs ≤ A.natAbs * B.natAbs := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hna hnb
  have hAB : (A * B).natAbs = A.natAbs * B.natAbs := Int.natAbs_mul A B
  have hAB0 : 0 ≤ A * B := Int.mul_nonneg (by omega) (by omega)
  have hab0 : 0 ≤ a * b := Int.mul_nonneg ha.1 hb.1
  omega

private theorem tdiv_65536_bound (a b : Int) (ha : -65536 ≤ a ∧ a ≤ 65536) (hb : -65536 ≤ b ∧ b ≤ 65536) :
    -65536 ≤ (a * b).tdiv 65536 ∧ (a * b).tdiv 65536 ≤ 65536 := by
  have hm := mul_bound_65536 a b ha hb
  exact tdiv_abs_le (a * b) 65536 (by decide) 65536 (by decide) hm.1 hm.2

private theorem inSignedRange_of_bounds (n : Int) (hlo : -(2 ^ 62 : Int) ≤ n) (hhi : n ≤ 2 ^ 62) :
    I64.inSignedRange n := by
  unfold I64.inSignedRange I64.MIN_INT I64.MAX_INT; omega

private theorem optics_ndotl_bounds (x : OpticsIn) (hv : x.Valid) :
    -196608 ≤ x.ndotl ∧ x.ndotl ≤ 196608 := by
  have h1 := tdiv_65536_bound x.nx x.lx hv.hnx hv.hlx
  have h2 := tdiv_65536_bound x.ny x.ly hv.hny hv.hly
  have h3 := tdiv_65536_bound x.nz x.lz hv.hnz hv.hlz
  unfold OpticsIn.ndotl; omega

private theorem optics_cosPos_bounds (x : OpticsIn) (hv : x.Valid) :
    0 ≤ x.cosPos ∧ x.cosPos ≤ 196608 := by
  have h := optics_ndotl_bounds x hv
  unfold OpticsIn.cosPos; split <;> omega

private theorem optics_ndotv_bounds (x : OpticsIn) (hv : x.Valid) :
    -196608 ≤ x.ndotv ∧ x.ndotv ≤ 196608 := by
  have h1 := tdiv_65536_bound x.nx x.vx hv.hnx hv.hvx
  have h2 := tdiv_65536_bound x.ny x.vy hv.hny hv.hvy
  have h3 := tdiv_65536_bound x.nz x.vz hv.hnz hv.hvz
  unfold OpticsIn.ndotv; omega

private theorem optics_rad_ch_bounds (a l cp : Int)
    (ha : 0 ≤ a ∧ a ≤ 65536) (hl : 0 ≤ l ∧ l ≤ 65536) (hc : 0 ≤ cp ∧ cp ≤ 196608) :
    0 ≤ (a * l).tdiv 65536 ∧ (a * l).tdiv 65536 ≤ 65536 ∧
    0 ≤ (((a * l).tdiv 65536) * cp).tdiv 65536 ∧ (((a * l).tdiv 65536) * cp).tdiv 65536 ≤ 196608 := by
  have hm1 := mul_nonneg_bound a l 65536 65536 ha hl
  have hd1 := tdiv_nonneg_le (a * l) 65536 65536 (by decide) (by decide) hm1.1 (by omega)
  have hm2 := mul_nonneg_bound ((a * l).tdiv 65536) cp 65536 196608 hd1 hc
  have hd2 := tdiv_nonneg_le (((a * l).tdiv 65536) * cp) 65536 196608 (by decide) (by decide) hm2.1 (by omega)
  exact ⟨hd1.1, hd1.2, hd2.1, hd2.2⟩

private theorem optics_rad_bounds (x : OpticsIn) (hv : x.Valid) :
    (0 ≤ x.radR ∧ x.radR ≤ 196608) ∧
    (0 ≤ x.radG ∧ x.radG ≤ 196608) ∧
    (0 ≤ x.radB ∧ x.radB ≤ 196608) := by
  have hc := optics_cosPos_bounds x hv
  have hr := optics_rad_ch_bounds x.ar x.lr x.cosPos hv.har hv.hlr hc
  have hg := optics_rad_ch_bounds x.ag x.lg x.cosPos hv.hag hv.hlg hc
  have hb := optics_rad_ch_bounds x.ab x.lb x.cosPos hv.hab hv.hlb hc
  exact ⟨⟨hr.2.2.1, hr.2.2.2⟩, ⟨hg.2.2.1, hg.2.2.2⟩, ⟨hb.2.2.1, hb.2.2.2⟩⟩

private theorem optics_lum_bounds (x : OpticsIn) (hv : x.Valid) :
    0 ≤ x.lum ∧ x.lum ≤ 196608 := by
  obtain ⟨hr, hg, hb⟩ := optics_rad_bounds x hv
  unfold OpticsIn.lum
  exact tdiv_nonneg_le (x.radR * 2126 + x.radG * 7152 + x.radB * 722) 10000 196608
    (by decide) (by decide) (by omega) (by omega)

private theorem optics_rawBand_le_bc (x : OpticsIn) (hv : x.Valid) :
    x.rawBand ≤ x.bc.toNat := by
  unfold OpticsIn.rawBand
  have hbc := hv.hbc
  by_cases h0 : x.t0 ≤ x.lum <;> by_cases h1 : x.t1 ≤ x.lum <;>
    by_cases h2 : x.t2 ≤ x.lum ∧ 2 < x.bc.toNat <;> by_cases h3 : x.t3 ≤ x.lum ∧ 3 < x.bc.toNat <;>
    simp [h0, h1, h2, h3] <;> omega

private theorem optics_clampedBand_lt (x : OpticsIn) (hv : x.Valid) :
    x.clampedBand < x.bc.toNat := by
  have hr := optics_rawBand_le_bc x hv
  have hbc := hv.hbc
  unfold OpticsIn.clampedBand
  by_cases h : x.bc.toNat ≤ x.rawBand <;> simp only [h, ↓reduceIte] <;> omega

private theorem optics_band_lt (x : OpticsIn) (hv : x.Valid) :
    x.band < x.bc.toNat ∧ x.band < 4 := by
  have hc := optics_clampedBand_lt x hv
  have hbc := hv.hbc
  have hpb := hv.hpbBc
  unfold OpticsIn.band
  by_cases h : Int.ofNat (x.lum - x.pl).natAbs < x.hyst <;> simp only [h, ↓reduceIte] <;> omega

private theorem optics_pal_bounds (x : OpticsIn) (hv : x.Valid) (b : Nat) :
    (0 ≤ x.palR b ∧ x.palR b ≤ 65536) ∧
    (0 ≤ x.palG b ∧ x.palG b ≤ 65536) ∧
    (0 ≤ x.palB b ∧ x.palB b ≤ 65536) := by
  rcases b with _ | _ | _ | b
  · exact ⟨hv.hp0r, hv.hp0g, hv.hp0b⟩
  · exact ⟨hv.hp1r, hv.hp1g, hv.hp1b⟩
  · exact ⟨hv.hp2r, hv.hp2g, hv.hp2b⟩
  · exact ⟨hv.hp3r, hv.hp3g, hv.hp3b⟩

private theorem optics_pix_bounds (x : OpticsIn) (hv : x.Valid) :
    (0 ≤ x.pixR ∧ x.pixR ≤ 65536) ∧
    (0 ≤ x.pixG ∧ x.pixG ≤ 65536) ∧
    (0 ≤ x.pixB ∧ x.pixB ≤ 65536) := by
  have hp := optics_pal_bounds x hv x.band
  unfold OpticsIn.pixR OpticsIn.pixG OpticsIn.pixB
  cases x.isSil
  · simpa using hp
  · exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-! ## 2. RV64IM Signed Arithmetic, Bitwise Mask, Memory, & Step Combinators -/

private theorem if_t {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp [h]

private theorem if_f {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

private theorem step_DIV (s : MachineState) (rd rs1 rs2 : Reg)
    (h : s.code s.pc = some (encode (.DIV rd rs1 rs2))) :
    step s = some (((s.setReg rd (rvDiv64 (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4#64)).addCost { mulDiv := 1 }) := by
  rw [step_encode s (.DIV rd rs1 rs2) h trivial]; rfl

private theorem ofInt_add (a b : Int) (ha : I64.inSignedRange a) (hb : I64.inSignedRange b)
    (hab : I64.inSignedRange (a + b)) :
    I64.ofSignedInt a + I64.ofSignedInt b = I64.ofSignedInt (a + b) := by
  have h1 := I64.sadd_exact (I64.ofSignedInt a) (I64.ofSignedInt b)
    (by rw [I64.toSignedInt_ofSignedInt a ha, I64.toSignedInt_ofSignedInt b hb]; exact hab)
  rw [I64.toSignedInt_ofSignedInt a ha, I64.toSignedInt_ofSignedInt b hb] at h1
  have h2 := congrArg I64.ofSignedInt h1
  simpa [I64.sadd, I64.ofSignedInt_toSignedInt] using h2

private theorem ofInt_sub (a b : Int) (ha : I64.inSignedRange a) (hb : I64.inSignedRange b)
    (hab : I64.inSignedRange (a - b)) :
    I64.ofSignedInt a - I64.ofSignedInt b = I64.ofSignedInt (a - b) := by
  have h1 := I64.ssub_exact (I64.ofSignedInt a) (I64.ofSignedInt b)
    (by rw [I64.toSignedInt_ofSignedInt a ha, I64.toSignedInt_ofSignedInt b hb]; exact hab)
  rw [I64.toSignedInt_ofSignedInt a ha, I64.toSignedInt_ofSignedInt b hb] at h1
  have h2 := congrArg I64.ofSignedInt h1
  simpa [I64.ssub, I64.ofSignedInt_toSignedInt] using h2

private theorem ofInt_mul (a b : Int) (ha : I64.inSignedRange a) (hb : I64.inSignedRange b)
    (hab : I64.inSignedRange (a * b)) :
    I64.ofSignedInt a * I64.ofSignedInt b = I64.ofSignedInt (a * b) := by
  have h1 := I64.smul_exact (I64.ofSignedInt a) (I64.ofSignedInt b)
    (by rw [I64.toSignedInt_ofSignedInt a ha, I64.toSignedInt_ofSignedInt b hb]; exact hab)
  rw [I64.toSignedInt_ofSignedInt a ha, I64.toSignedInt_ofSignedInt b hb] at h1
  have h2 := congrArg I64.ofSignedInt h1
  simpa [I64.smul, I64.ofSignedInt_toSignedInt] using h2

private theorem ofInt_div_pos (a b : Int) (ha : I64.inSignedRange a) (hb : I64.inSignedRange b)
    (hbPos : 0 < b) :
    rvDiv64 (I64.ofSignedInt a) (I64.ofSignedInt b) = I64.ofSignedInt (Int.tdiv a b) := by
  have hbNe0 : I64.ofSignedInt b ≠ 0#64 := by
    intro h
    have ht := congrArg I64.toSignedInt h
    rw [I64.toSignedInt_ofSignedInt b hb] at ht
    have h0 : I64.toSignedInt 0#64 = 0 := rfl
    rw [h0] at ht; omega
  have hbNeM1 : I64.ofSignedInt b ≠ 0xffffffffffffffff#64 := by
    intro h
    have ht := congrArg I64.toSignedInt h
    rw [I64.toSignedInt_ofSignedInt b hb] at ht
    have hm1 : I64.toSignedInt 0xffffffffffffffff#64 = -1 := by decide
    rw [hm1] at ht; omega
  have h4 := (I64.sdiv_rv64_exact (I64.ofSignedInt a) (I64.ofSignedInt b)).2.2.2 hbNe0 (fun h => hbNeM1 h.2)
  rw [I64.toSignedInt_ofSignedInt a ha, I64.toSignedInt_ofSignedInt b hb] at h4
  have h2 := congrArg I64.ofSignedInt h4
  rw [← I64.sdiv_eq_rvDiv64_of_ne_zero (I64.ofSignedInt a) (I64.ofSignedInt b) hbNe0]
  simpa [I64.ofSignedInt_toSignedInt] using h2

private theorem ofInt_slt (a b : Int) (ha : I64.inSignedRange a) (hb : I64.inSignedRange b) :
    BitVec.slt (I64.ofSignedInt a) (I64.ofSignedInt b) = decide (a < b) := by
  have h := I64.slt_iff (I64.ofSignedInt a) (I64.ofSignedInt b)
  rw [I64.toSignedInt_ofSignedInt a ha, I64.toSignedInt_ofSignedInt b hb] at h
  unfold I64.slt at h
  cases hs : BitVec.slt (I64.ofSignedInt a) (I64.ofSignedInt b)
  · rw [hs] at h; symm; exact decide_eq_false (fun hlt => by have := h.mpr hlt; cases this)
  · rw [hs] at h; symm; exact decide_eq_true (h.mp rfl)

private theorem ofInt_zero : I64.ofSignedInt 0 = 0#64 := rfl

private theorem clamp_nonneg_mask (a : Int) (_ha : I64.inSignedRange a) :
    I64.ofSignedInt a &&& ((if decide (a < 0) then 1#64 else 0#64) + BitVec.signExtend 64 (BitVec.ofInt 12 (-1))) =
      I64.ofSignedInt (if a < 0 then 0 else a) := by
  by_cases h : a < 0
  · simp only [h, decide_true, ↓reduceIte]
    have h0 : (1#64 : Word) + BitVec.signExtend 64 (BitVec.ofInt 12 (-1)) = 0#64 := by decide
    rw [h0, BitVec.and_zero]; rfl
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hm : (0#64 : Word) + BitVec.signExtend 64 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 := by decide
    rw [hm, BitVec.and_allOnes]

private theorem abs_mask (a : Int) (ha : I64.inSignedRange a) (hna : I64.inSignedRange (-a)) :
    let m : Word := 0#64 - (if decide (a < 0) then 1#64 else 0#64)
    (I64.ofSignedInt a ^^^ m) - m = I64.ofSignedInt (Int.ofNat a.natAbs) := by
  dsimp only
  by_cases h : a < 0
  · simp only [h, decide_true, ↓reduceIte]
    have hm1 : (0#64 : Word) - 1#64 = BitVec.allOnes 64 := by decide
    have hneg : ∀ w : Word, (w ^^^ BitVec.allOnes 64) - BitVec.allOnes 64 = 0#64 - w := by
      intro w
      have hnot : w ^^^ BitVec.allOnes 64 = ~~~w := by
        apply BitVec.eq_of_getElem_eq; intro i hi
        rw [BitVec.getElem_xor, BitVec.getElem_allOnes, BitVec.getElem_not, Bool.xor_true]
      rw [hnot]
      have hsub : ~~~w - BitVec.allOnes 64 = ~~~w + 1#64 := by
        have : -(BitVec.allOnes 64) = (1#64 : Word) := by decide
        rw [BitVec.sub_eq_add_neg, this]
      have hnegw : 0#64 - w = -w := by simp
      have htwos : ~~~w + 1#64 = -w := (BitVec.neg_eq_not_add w).symm
      rw [hsub, hnegw, htwos]
    rw [hm1, hneg, ← ofInt_zero, ofInt_sub 0 a (inSignedRange_of_bounds 0 (by decide) (by decide)) ha (by rw [Int.zero_sub]; exact hna)]
    congr 1
    cases a with
    | ofNat n => exact absurd h (Int.not_lt.mpr (Int.natCast_nonneg n))
    | negSucc n => simp [Int.natAbs]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have h0 : (0#64 : Word) - 0#64 = 0#64 := rfl
    rw [h0, BitVec.xor_zero, BitVec.sub_zero]
    congr 1
    cases a with
    | ofNat n => rfl
    | negSucc n => exact absurd (Int.negSucc_lt_zero n) h

private theorem select_mask (x y : Word) (c : Bool) :
    y ^^^ ((x ^^^ y) &&& (0#64 - (if c then 1#64 else 0#64))) = if c then x else y := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 : (0#64 : Word) - 0#64 = 0#64 := rfl
    rw [h0, BitVec.and_zero, BitVec.xor_zero]
  · simp only [↓reduceIte]
    have hm : (0#64 : Word) - 1#64 = BitVec.allOnes 64 := by decide
    rw [hm, BitVec.and_allOnes]
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_xor]
    cases y.getLsbD i <;> cases x.getLsbD i <;> rfl

private theorem and_not_sil_mask (x : Word) (c : Bool) :
    x &&& (0#64 - (if c then 1#64 else 0#64)) = if c then x else 0#64 := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 : (0#64 : Word) - 0#64 = 0#64 := rfl
    rw [h0, BitVec.and_zero]
  · simp only [↓reduceIte]
    have hm : (0#64 : Word) - 1#64 = BitVec.allOnes 64 := by decide
    rw [hm, BitVec.and_allOnes]

private theorem xori_one_bool (c : Bool) :
    (if c then 1#64 else 0#64) ^^^ BitVec.signExtend 64 1#12 = if !c then 1#64 else 0#64 := by
  cases c <;> decide

private theorem or_bool_word (a b : Bool) :
    (if a then 1#64 else 0#64) ||| (if b then 1#64 else 0#64) = if (a || b) then 1#64 else 0#64 := by
  cases a <;> cases b <;> decide

private theorem and_bool_word (a b : Bool) :
    (if a then 1#64 else 0#64) &&& (if b then 1#64 else 0#64) = if (a && b) then 1#64 else 0#64 := by
  cases a <;> cases b <;> decide

private theorem in_valid_dword (idx : Nat) (h : idx < 39) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 (8 * idx)) 8 = true := by
  rw [isValidAlignedAddr_eq_true]
  have hi : IN_BASE.toNat = 0x40000000 := rfl
  have hr : RAM_BASE.toNat = 0x40000000 := rfl
  have he : RAM_END.toNat = 0x40010000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hi, hr, he]
  exact ⟨by omega, by omega, by omega⟩

private theorem out_valid_dword (idx : Nat) (h : idx < 12) :
    isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 (8 * idx)) 8 = true := by
  rw [isValidAlignedAddr_eq_true]
  have ho : OUT_BASE.toNat = 0x40004000 := rfl
  have hr : RAM_BASE.toNat = 0x40000000 := rfl
  have he : RAM_END.toNat = 0x40010000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ho, hr, he]
  exact ⟨by omega, by omega, by omega⟩

private theorem readDword_writeDword_disj (m : Word → BitVec 8) (a b v : Word)
    (hdisj : a.toNat + 8 ≤ 2 ^ 64 ∧ b.toNat + 8 ≤ 2 ^ 64 ∧ (a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)) :
    readDword (writeDword m a v) b = readDword m b :=
  readDword_writeDword_disjoint m a b v hdisj.1 hdisj.2.1 hdisj.2.2

private theorem out_in_disj (oi ii : Nat) (ho : oi < 12) (hi : ii < 39) :
    (OUT_BASE + BitVec.ofNat 64 (8 * oi)).toNat + 8 ≤ 2 ^ 64 ∧
    (IN_BASE + BitVec.ofNat 64 (8 * ii)).toNat + 8 ≤ 2 ^ 64 ∧
    ((OUT_BASE + BitVec.ofNat 64 (8 * oi)).toNat + 8 ≤ (IN_BASE + BitVec.ofNat 64 (8 * ii)).toNat ∨
     (IN_BASE + BitVec.ofNat 64 (8 * ii)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * oi)).toNat) := by
  have hoB : OUT_BASE.toNat = 0x40004000 := rfl
  have hiB : IN_BASE.toNat = 0x40000000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hoB, hiB]
  exact ⟨by omega, by omega, Or.inr (by omega)⟩

private theorem out_out_disj (o1 o2 : Nat) (h1 : o1 < 12) (h2 : o2 < 12) (hne : o1 ≠ o2) :
    (OUT_BASE + BitVec.ofNat 64 (8 * o1)).toNat + 8 ≤ 2 ^ 64 ∧
    (OUT_BASE + BitVec.ofNat 64 (8 * o2)).toNat + 8 ≤ 2 ^ 64 ∧
    ((OUT_BASE + BitVec.ofNat 64 (8 * o1)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * o2)).toNat ∨
     (OUT_BASE + BitVec.ofNat 64 (8 * o2)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * o1)).toNat) := by
  have hoB : OUT_BASE.toNat = 0x40004000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hoB]
  refine ⟨by omega, by omega, ?_⟩
  by_cases hlt : o1 < o2
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem readDword_initMemWords_in (ws : List Word) (hlen : ws.length = 39) (k : Nat) (hk : k < 39) :
    readDword (initMemWords IN_BASE ws) (IN_BASE + BitVec.ofNat 64 (8 * k)) = ws[k]'(by omega) :=
  readDword_initMemWords IN_BASE ws k (by omega) (by omega)

private theorem pc_inc (idx : Nat) (_h : idx < 200) :
    CODE_BASE + BitVec.ofNat 64 (4 * idx) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem fetch_at (s : MachineState) (idx : Nat) (i : Instr)
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hword : candidateWords[idx]? = some (encode i)) (hlt : idx < 130) :
    s.code s.pc = some (encode i) := by
  rw [hcode, hpc, loadWords_at CODE_BASE candidateWords idx (by omega), hword]

private def StepRegC (s : MachineState) (rd : Reg) (val nextPC : Word) (dc : CostVec) : Prop :=
  ∃ s', step s = some s' ∧ s'.pc = nextPC ∧ s'.code = loadWords CODE_BASE candidateWords ∧
        s'.mem = s.mem ∧ s'.cost = s.cost + dc ∧
        (∀ r, s'.getReg r = if r = rd then val else s.getReg r)

private def StepMemC (s : MachineState) (newMem : Word → BitVec 8) (nextPC : Word) (dc : CostVec) : Prop :=
  ∃ s', step s = some s' ∧ s'.pc = nextPC ∧ s'.code = loadWords CODE_BASE candidateWords ∧
        s'.mem = newMem ∧ s'.cost = s.cost + dc ∧ (∀ r, s'.getReg r = s.getReg r)

private def StepPCC (s : MachineState) (nextPC : Word) (dc : CostVec) : Prop :=
  ∃ s', step s = some s' ∧ s'.pc = nextPC ∧ s'.code = loadWords CODE_BASE candidateWords ∧
        s'.mem = s.mem ∧ s'.cost = s.cost + dc ∧ (∀ r, s'.getReg r = s.getReg r)

private theorem mk_step_reg {s : MachineState} {rd : Reg} {val nextPC : Word} {dc : CostVec}
    (hcode : s.code = loadWords CODE_BASE candidateWords) (hrd : rd ≠ .x0)
    (h : step s = some (((s.setReg rd val).setPC nextPC).addCost dc)) :
    StepRegC s rd val nextPC dc :=
  ⟨_, h, rfl, by simp [hcode], by simp, by simp, fun r => by by_cases h' : r = rd <;> simp [h', hrd]⟩

private theorem mk_step_mem {s : MachineState} {newMem : Word → BitVec 8} {nextPC : Word} {dc : CostVec}
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (h : step s = some (((s.setMem newMem).setPC nextPC).addCost dc)) :
    StepMemC s newMem nextPC dc :=
  ⟨_, h, rfl, hcode, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_pc {s : MachineState} {nextPC : Word} {dc : CostVec}
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (h : step s = some ((s.setPC nextPC).addCost dc)) :
    StepPCC s nextPC dc :=
  ⟨_, h, rfl, hcode, rfl, rfl, fun _ => rfl⟩

private theorem stepN_cons {s s1 s2 : MachineState} {k : Nat}
    (h1 : step s = some s1) (h2 : stepN k s1 = some s2) :
    stepN (k + 1) s = some s2 := by
  unfold stepN; rw [h1]; exact h2

private theorem stepN_add {s s1 s2 : MachineState} {k1 k2 : Nat}
    (h1 : stepN k1 s = some s1) (h2 : stepN k2 s1 = some s2) :
    stepN (k1 + k2) s = some s2 := by
  induction k1 generalizing s with
  | zero =>
    simp only [stepN_zero, Option.some.injEq] at h1; subst h1
    simpa [Nat.zero_add] using h2
  | succ m ih =>
    unfold stepN at h1
    cases hs : step s with
    | none => rw [hs] at h1; cases h1
    | some s' =>
      rw [hs] at h1; dsimp only at h1
      have hsucc : (m + 1) + k2 = (m + k2) + 1 := by omega
      rw [hsucc]
      exact stepN_cons hs (ih h1)

/-! ## 3. Modular Straight-Line RV64IM Execution Proof (7 Phases, 129 Steps) -/

private theorem phase1_ndotl (x : OpticsIn) (hv : x.Valid) (s0 : MachineState)
    (hcode0 : s0.code = loadWords CODE_BASE candidateWords)
    (hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 0))
    (hx10 : s0.getReg .x10 = IN_BASE)
    (hmemIn : ∀ k (hk : k < 39), readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = x.encodeWords[k]'(by rw [x.encodeWords_length]; exact hk)) :
    ∃ s',
      stepN 20 s0 = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * 20) ∧
      s'.code = loadWords CODE_BASE candidateWords ∧
      s'.mem = s0.mem ∧
      s'.cost = s0.cost + { alu := 8, mem := 6, branch := 0, mulDiv := 6 } ∧
      s'.getReg .x31 = I64.ofSignedInt 65536 ∧
      s'.getReg .x30 = I64.ofSignedInt 10000 ∧
      s'.getReg .x5 = I64.ofSignedInt x.nx ∧
      s'.getReg .x6 = I64.ofSignedInt x.ny ∧
      s'.getReg .x7 = I64.ofSignedInt x.nz ∧
      s'.getReg .x12 = I64.ofSignedInt x.cosPos ∧
      s'.getReg .x1 = s0.getReg .x1 ∧
      s'.getReg .x10 = IN_BASE ∧
      s'.getReg .x16 = s0.getReg .x16 := by
  have hr65 : I64.inSignedRange 65536 := inSignedRange_of_bounds 65536 (by decide) (by decide)
  have hnxr : I64.inSignedRange x.nx := inSignedRange_of_bounds x.nx (by have := hv.hnx; omega) (by have := hv.hnx; omega)
  have hnyr : I64.inSignedRange x.ny := inSignedRange_of_bounds x.ny (by have := hv.hny; omega) (by have := hv.hny; omega)
  have hnzr : I64.inSignedRange x.nz := inSignedRange_of_bounds x.nz (by have := hv.hnz; omega) (by have := hv.hnz; omega)
  have hlxr : I64.inSignedRange x.lx := inSignedRange_of_bounds x.lx (by have := hv.hlx; omega) (by have := hv.hlx; omega)
  have hlyr : I64.inSignedRange x.ly := inSignedRange_of_bounds x.ly (by have := hv.hly; omega) (by have := hv.hly; omega)
  have hlzr : I64.inSignedRange x.lz := inSignedRange_of_bounds x.lz (by have := hv.hlz; omega) (by have := hv.hlz; omega)
  have hmx := mul_bound_65536 x.nx x.lx hv.hnx hv.hlx
  have hmy := mul_bound_65536 x.ny x.ly hv.hny hv.hly
  have hmz := mul_bound_65536 x.nz x.lz hv.hnz hv.hlz
  have hmxr : I64.inSignedRange (x.nx * x.lx) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hmyr : I64.inSignedRange (x.ny * x.ly) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hmzr : I64.inSignedRange (x.nz * x.lz) := inSignedRange_of_bounds _ (by omega) (by omega)
  have htx := tdiv_65536_bound x.nx x.lx hv.hnx hv.hlx
  have hty := tdiv_65536_bound x.ny x.ly hv.hny hv.hly
  have htz := tdiv_65536_bound x.nz x.lz hv.hnz hv.hlz
  have htxr : I64.inSignedRange ((x.nx * x.lx).tdiv 65536) := inSignedRange_of_bounds _ (by omega) (by omega)
  have htyr : I64.inSignedRange ((x.ny * x.ly).tdiv 65536) := inSignedRange_of_bounds _ (by omega) (by omega)
  have htzr : I64.inSignedRange ((x.nz * x.lz).tdiv 65536) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hsum12r : I64.inSignedRange ((x.nx * x.lx).tdiv 65536 + (x.ny * x.ly).tdiv 65536) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hndb := optics_ndotl_bounds x hv
  have hndr : I64.inSignedRange x.ndotl := inSignedRange_of_bounds _ (by omega) (by omega)
  -- 0: LUI x31, 16
  have h0 : StepRegC s0 .x31 (I64.ofSignedInt 65536) (CODE_BASE + BitVec.ofNat 64 (4 * 1)) { alu := 1 } := by
    apply mk_step_reg hcode0 (by decide)
    have hs := step_LUI s0 .x31 16#20 (fetch_at s0 0 (.LUI .x31 16#20) hcode0 hpc0 rfl (by decide))
    have hu : immU64 16#20 = I64.ofSignedInt 65536 := by decide
    rw [hu, hpc0, pc_inc 0 (by decide)] at hs; exact hs
  rcases h0 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
  -- 1: ADDI x30, x0, 625
  have h1 : StepRegC s1 .x30 (BitVec.signExtend 64 625#12) (CODE_BASE + BitVec.ofNat 64 (4 * 2)) { alu := 1 } := by
    apply mk_step_reg hcode1 (by decide)
    have hs := step_ADDI s1 .x30 .x0 625#12 (fetch_at s1 1 (.ADDI .x30 .x0 625#12) hcode1 hpc1 rfl (by decide))
    rw [MachineState.getReg_x0, BitVec.zero_add, hpc1, pc_inc 1 (by decide)] at hs; exact hs
  rcases h1 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
  -- 2: SLLI x30, x30, 4
  have h2 : StepRegC s2 .x30 (I64.ofSignedInt 10000) (CODE_BASE + BitVec.ofNat 64 (4 * 3)) { alu := 1 } := by
    apply mk_step_reg hcode2 (by decide)
    have hs := step_SLLI s2 .x30 .x30 4#6 (fetch_at s2 2 (.SLLI .x30 .x30 4#6) hcode2 hpc2 rfl (by decide))
    rw [hreg2, if_t rfl, hpc2, pc_inc 2 (by decide)] at hs
    have hv10 : BitVec.signExtend 64 625#12 <<< (4#6 : BitVec 6).toNat = I64.ofSignedInt 10000 := by decide
    rw [hv10] at hs; exact hs
  rcases h2 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
  have hx10_3 : s3.getReg .x10 = IN_BASE := by rw [hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx10]
  have hmem3_eq : s3.mem = s0.mem := hmem3.trans (hmem2.trans hmem1)
  -- 3..8: LD nx, ny, nz, lx, ly, lz
  have h3 : StepRegC s3 .x5 (I64.ofSignedInt x.nx) (CODE_BASE + BitVec.ofNat 64 (4 * 4)) { mem := 1 } := by
    apply mk_step_reg hcode3 (by decide)
    have hs := step_LD s3 .x5 .x10 24#12 (fetch_at s3 3 (.LD .x5 .x10 24#12) hcode3 hpc3 rfl (by decide))
      (by rw [hx10_3]; exact in_valid_dword 3 (by decide))
    have ha : BitVec.signExtend 64 24#12 = BitVec.ofNat 64 (8 * 3) := rfl
    rw [hx10_3, ha, hmem3_eq, hmemIn 3 (by decide), hpc3, pc_inc 3 (by decide)] at hs; exact hs
  rcases h3 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
  have h4 : StepRegC s4 .x6 (I64.ofSignedInt x.ny) (CODE_BASE + BitVec.ofNat 64 (4 * 5)) { mem := 1 } := by
    apply mk_step_reg hcode4 (by decide)
    have hs := step_LD s4 .x6 .x10 32#12 (fetch_at s4 4 (.LD .x6 .x10 32#12) hcode4 hpc4 rfl (by decide))
      (by rw [hreg4, if_f (by decide), hx10_3]; exact in_valid_dword 4 (by decide))
    have ha : BitVec.signExtend 64 32#12 = BitVec.ofNat 64 (8 * 4) := rfl
    rw [hreg4, if_f (by decide), hx10_3, ha, hmem4, hmem3_eq, hmemIn 4 (by decide), hpc4, pc_inc 4 (by decide)] at hs; exact hs
  rcases h4 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
  have h5 : StepRegC s5 .x7 (I64.ofSignedInt x.nz) (CODE_BASE + BitVec.ofNat 64 (4 * 6)) { mem := 1 } := by
    apply mk_step_reg hcode5 (by decide)
    have hs := step_LD s5 .x7 .x10 40#12 (fetch_at s5 5 (.LD .x7 .x10 40#12) hcode5 hpc5 rfl (by decide))
      (by rw [hreg5, if_f (by decide), hreg4, if_f (by decide), hx10_3]; exact in_valid_dword 5 (by decide))
    have ha : BitVec.signExtend 64 40#12 = BitVec.ofNat 64 (8 * 5) := rfl
    rw [hreg5, if_f (by decide), hreg4, if_f (by decide), hx10_3, ha, hmem5, hmem4, hmem3_eq, hmemIn 5 (by decide), hpc5, pc_inc 5 (by decide)] at hs; exact hs
  rcases h5 with ⟨s6, hs6, hpc6, hcode6, hmem6, hcost6, hreg6⟩
  have hx10_6 : s6.getReg .x10 = IN_BASE := by rw [hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hx10_3]
  have hmem6_eq : s6.mem = s0.mem := hmem6.trans (hmem5.trans (hmem4.trans hmem3_eq))
  have h6 : StepRegC s6 .x28 (I64.ofSignedInt x.lx) (CODE_BASE + BitVec.ofNat 64 (4 * 7)) { mem := 1 } := by
    apply mk_step_reg hcode6 (by decide)
    have hs := step_LD s6 .x28 .x10 72#12 (fetch_at s6 6 (.LD .x28 .x10 72#12) hcode6 hpc6 rfl (by decide))
      (by rw [hx10_6]; exact in_valid_dword 9 (by decide))
    have ha : BitVec.signExtend 64 72#12 = BitVec.ofNat 64 (8 * 9) := rfl
    rw [hx10_6, ha, hmem6_eq, hmemIn 9 (by decide), hpc6, pc_inc 6 (by decide)] at hs; exact hs
  rcases h6 with ⟨s7, hs7, hpc7, hcode7, hmem7, hcost7, hreg7⟩
  have h7 : StepRegC s7 .x29 (I64.ofSignedInt x.ly) (CODE_BASE + BitVec.ofNat 64 (4 * 8)) { mem := 1 } := by
    apply mk_step_reg hcode7 (by decide)
    have hs := step_LD s7 .x29 .x10 80#12 (fetch_at s7 7 (.LD .x29 .x10 80#12) hcode7 hpc7 rfl (by decide))
      (by rw [hreg7, if_f (by decide), hx10_6]; exact in_valid_dword 10 (by decide))
    have ha : BitVec.signExtend 64 80#12 = BitVec.ofNat 64 (8 * 10) := rfl
    rw [hreg7, if_f (by decide), hx10_6, ha, hmem7, hmem6_eq, hmemIn 10 (by decide), hpc7, pc_inc 7 (by decide)] at hs; exact hs
  rcases h7 with ⟨s8, hs8, hpc8, hcode8, hmem8, hcost8, hreg8⟩
  have h8 : StepRegC s8 .x11 (I64.ofSignedInt x.lz) (CODE_BASE + BitVec.ofNat 64 (4 * 9)) { mem := 1 } := by
    apply mk_step_reg hcode8 (by decide)
    have hs := step_LD s8 .x11 .x10 88#12 (fetch_at s8 8 (.LD .x11 .x10 88#12) hcode8 hpc8 rfl (by decide))
      (by rw [hreg8, if_f (by decide), hreg7, if_f (by decide), hx10_6]; exact in_valid_dword 11 (by decide))
    have ha : BitVec.signExtend 64 88#12 = BitVec.ofNat 64 (8 * 11) := rfl
    rw [hreg8, if_f (by decide), hreg7, if_f (by decide), hx10_6, ha, hmem8, hmem7, hmem6_eq, hmemIn 11 (by decide), hpc8, pc_inc 8 (by decide)] at hs; exact hs
  rcases h8 with ⟨s9, hs9, hpc9, hcode9, hmem9, hcost9, hreg9⟩
  have hx5_9 : s9.getReg .x5 = I64.ofSignedInt x.nx := by rw [hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_t rfl]
  have hx6_9 : s9.getReg .x6 = I64.ofSignedInt x.ny := by rw [hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_t rfl]
  have hx7_9 : s9.getReg .x7 = I64.ofSignedInt x.nz := by rw [hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_t rfl]
  have hx31_9 : s9.getReg .x31 = I64.ofSignedInt 65536 := by
    rw [hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide),
        hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_t rfl]
  -- 9..14: MUL/DIV x28, x29, x11
  have h9 : StepRegC s9 .x28 (I64.ofSignedInt (x.nx * x.lx)) (CODE_BASE + BitVec.ofNat 64 (4 * 10)) { mulDiv := 1 } := by
    apply mk_step_reg hcode9 (by decide)
    have hs := step_MUL s9 .x28 .x5 .x28 (fetch_at s9 9 (.MUL .x28 .x5 .x28) hcode9 hpc9 rfl (by decide))
    rw [hx5_9, hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_t rfl, ofInt_mul _ _ hnxr hlxr hmxr, hpc9, pc_inc 9 (by decide)] at hs; exact hs
  rcases h9 with ⟨s10, hs10, hpc10, hcode10, hmem10, hcost10, hreg10⟩
  have h10 : StepRegC s10 .x28 (I64.ofSignedInt ((x.nx * x.lx).tdiv 65536)) (CODE_BASE + BitVec.ofNat 64 (4 * 11)) { mulDiv := 1 } := by
    apply mk_step_reg hcode10 (by decide)
    have hs := step_DIV s10 .x28 .x28 .x31 (fetch_at s10 10 (.DIV .x28 .x28 .x31) hcode10 hpc10 rfl (by decide))
    rw [hreg10, if_t rfl, hreg10, if_f (by decide), hx31_9, ofInt_div_pos _ _ hmxr hr65 (by decide), hpc10, pc_inc 10 (by decide)] at hs; exact hs
  rcases h10 with ⟨s11, hs11, hpc11, hcode11, hmem11, hcost11, hreg11⟩
  have h11 : StepRegC s11 .x29 (I64.ofSignedInt (x.ny * x.ly)) (CODE_BASE + BitVec.ofNat 64 (4 * 12)) { mulDiv := 1 } := by
    apply mk_step_reg hcode11 (by decide)
    have hs := step_MUL s11 .x29 .x6 .x29 (fetch_at s11 11 (.MUL .x29 .x6 .x29) hcode11 hpc11 rfl (by decide))
    rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hx6_9,
        hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_t rfl,
        ofInt_mul _ _ hnyr hlyr hmyr, hpc11, pc_inc 11 (by decide)] at hs; exact hs
  rcases h11 with ⟨s12, hs12, hpc12, hcode12, hmem12, hcost12, hreg12⟩
  have h12 : StepRegC s12 .x29 (I64.ofSignedInt ((x.ny * x.ly).tdiv 65536)) (CODE_BASE + BitVec.ofNat 64 (4 * 13)) { mulDiv := 1 } := by
    apply mk_step_reg hcode12 (by decide)
    have hs := step_DIV s12 .x29 .x29 .x31 (fetch_at s12 12 (.DIV .x29 .x29 .x31) hcode12 hpc12 rfl (by decide))
    rw [hreg12, if_t rfl, hreg12, if_f (by decide), hreg11, if_f (by decide), hreg10, if_f (by decide), hx31_9,
        ofInt_div_pos _ _ hmyr hr65 (by decide), hpc12, pc_inc 12 (by decide)] at hs; exact hs
  rcases h12 with ⟨s13, hs13, hpc13, hcode13, hmem13, hcost13, hreg13⟩
  have h13 : StepRegC s13 .x11 (I64.ofSignedInt (x.nz * x.lz)) (CODE_BASE + BitVec.ofNat 64 (4 * 14)) { mulDiv := 1 } := by
    apply mk_step_reg hcode13 (by decide)
    have hs := step_MUL s13 .x11 .x7 .x11 (fetch_at s13 13 (.MUL .x11 .x7 .x11) hcode13 hpc13 rfl (by decide))
    rw [hreg13, if_f (by decide), hreg12, if_f (by decide), hreg11, if_f (by decide), hreg10, if_f (by decide), hx7_9,
        hreg13, if_f (by decide), hreg12, if_f (by decide), hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_t rfl,
        ofInt_mul _ _ hnzr hlzr hmzr, hpc13, pc_inc 13 (by decide)] at hs; exact hs
  rcases h13 with ⟨s14, hs14, hpc14, hcode14, hmem14, hcost14, hreg14⟩
  have h14 : StepRegC s14 .x11 (I64.ofSignedInt ((x.nz * x.lz).tdiv 65536)) (CODE_BASE + BitVec.ofNat 64 (4 * 15)) { mulDiv := 1 } := by
    apply mk_step_reg hcode14 (by decide)
    have hs := step_DIV s14 .x11 .x11 .x31 (fetch_at s14 14 (.DIV .x11 .x11 .x31) hcode14 hpc14 rfl (by decide))
    rw [hreg14, if_t rfl, hreg14, if_f (by decide), hreg13, if_f (by decide), hreg12, if_f (by decide),
        hreg11, if_f (by decide), hreg10, if_f (by decide), hx31_9,
        ofInt_div_pos _ _ hmzr hr65 (by decide), hpc14, pc_inc 14 (by decide)] at hs; exact hs
  rcases h14 with ⟨s15, hs15, hpc15, hcode15, hmem15, hcost15, hreg15⟩
  -- 15..16: ADD x12
  have h15 : StepRegC s15 .x12 (I64.ofSignedInt ((x.nx * x.lx).tdiv 65536 + (x.ny * x.ly).tdiv 65536)) (CODE_BASE + BitVec.ofNat 64 (4 * 16)) { alu := 1 } := by
    apply mk_step_reg hcode15 (by decide)
    have hs := step_ADD s15 .x12 .x28 .x29 (fetch_at s15 15 (.ADD .x12 .x28 .x29) hcode15 hpc15 rfl (by decide))
    rw [hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, if_f (by decide), hreg12, if_f (by decide), hreg11, if_t rfl,
        hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, if_t rfl,
        ofInt_add _ _ htxr htyr hsum12r, hpc15, pc_inc 15 (by decide)] at hs; exact hs
  rcases h15 with ⟨s16, hs16, hpc16, hcode16, hmem16, hcost16, hreg16⟩
  have h16 : StepRegC s16 .x12 (I64.ofSignedInt x.ndotl) (CODE_BASE + BitVec.ofNat 64 (4 * 17)) { alu := 1 } := by
    apply mk_step_reg hcode16 (by decide)
    have hs := step_ADD s16 .x12 .x12 .x11 (fetch_at s16 16 (.ADD .x12 .x12 .x11) hcode16 hpc16 rfl (by decide))
    rw [hreg16, if_t rfl, hreg16, if_f (by decide), hreg15, if_t rfl,
        ofInt_add _ _ hsum12r htzr hndr, hpc16, pc_inc 16 (by decide)] at hs; exact hs
  rcases h16 with ⟨s17, hs17, hpc17, hcode17, hmem17, hcost17, hreg17⟩
  -- 17..19: clamp ndotl to cosPos
  have h17 : StepRegC s17 .x28 (if decide (x.ndotl < 0) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 18)) { alu := 1 } := by
    apply mk_step_reg hcode17 (by decide)
    have hs := step_SLT s17 .x28 .x12 .x0 (fetch_at s17 17 (.SLT .x28 .x12 .x0) hcode17 hpc17 rfl (by decide))
    rw [hreg17, if_t rfl, MachineState.getReg_x0, ← ofInt_zero,
        ofInt_slt x.ndotl 0 hndr (inSignedRange_of_bounds 0 (by decide) (by decide)), hpc17, pc_inc 17 (by decide)] at hs; exact hs
  rcases h17 with ⟨s18, hs18, hpc18, hcode18, hmem18, hcost18, hreg18⟩
  have h18 : StepRegC s18 .x28 ((if decide (x.ndotl < 0) then 1#64 else 0#64) + BitVec.signExtend 64 (BitVec.ofInt 12 (-1))) (CODE_BASE + BitVec.ofNat 64 (4 * 19)) { alu := 1 } := by
    apply mk_step_reg hcode18 (by decide)
    have hs := step_ADDI s18 .x28 .x28 (BitVec.ofInt 12 (-1)) (fetch_at s18 18 (.ADDI .x28 .x28 (BitVec.ofInt 12 (-1))) hcode18 hpc18 rfl (by decide))
    rw [hreg18, if_t rfl, hpc18, pc_inc 18 (by decide)] at hs; exact hs
  rcases h18 with ⟨s19, hs19, hpc19, hcode19, hmem19, hcost19, hreg19⟩
  have h19 : StepRegC s19 .x12 (I64.ofSignedInt x.cosPos) (CODE_BASE + BitVec.ofNat 64 (4 * 20)) { alu := 1 } := by
    apply mk_step_reg hcode19 (by decide)
    have hs := step_AND s19 .x12 .x12 .x28 (fetch_at s19 19 (.AND .x12 .x12 .x28) hcode19 hpc19 rfl (by decide))
    rw [hreg19, if_f (by decide), hreg18, if_f (by decide), hreg17, if_t rfl,
        hreg19, if_t rfl, clamp_nonneg_mask x.ndotl hndr, hpc19, pc_inc 19 (by decide)] at hs; exact hs
  rcases h19 with ⟨s20, hs20, hpc20, hcode20, hmem20, hcost20, hreg20⟩
  have hpres : ∀ r, r ≠ .x31 → r ≠ .x30 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x11 → r ≠ .x12 →
      s20.getReg r = s0.getReg r := by
    intro r h31 h30 h5' h6' h7' h28 h29 h11 h12
    rw [hreg20, if_f h12, hreg19, if_f h28, hreg18, if_f h28, hreg17, if_f h12, hreg16, if_f h12,
        hreg15, if_f h11, hreg14, if_f h11, hreg13, if_f h29, hreg12, if_f h29, hreg11, if_f h28,
        hreg10, if_f h28, hreg9, if_f h11, hreg8, if_f h29, hreg7, if_f h28, hreg6, if_f h7',
        hreg5, if_f h6', hreg4, if_f h5', hreg3, if_f h30, hreg2, if_f h30, hreg1, if_f h31]
  refine ⟨s20, ?_, hpc20, hcode20, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact stepN_cons hs1 (stepN_cons hs2 (stepN_cons hs3 (stepN_cons hs4 (stepN_cons hs5
      (stepN_cons hs6 (stepN_cons hs7 (stepN_cons hs8 (stepN_cons hs9 (stepN_cons hs10
      (stepN_cons hs11 (stepN_cons hs12 (stepN_cons hs13 (stepN_cons hs14 (stepN_cons hs15
      (stepN_cons hs16 (stepN_cons hs17 (stepN_cons hs18 (stepN_cons hs19 (by rw [stepN_one, hs20])))))))))))))))))))
  · rw [hmem20, hmem19, hmem18, hmem17, hmem16, hmem15, hmem14, hmem13, hmem12, hmem11, hmem10, hmem9, hmem8, hmem7, hmem6_eq]
  · rw [hcost20, hcost19, hcost18, hcost17, hcost16, hcost15, hcost14, hcost13, hcost12, hcost11,
        hcost10, hcost9, hcost8, hcost7, hcost6, hcost5, hcost4, hcost3, hcost2, hcost1]
    have hca : ∀ a b : CostVec, a + b = ⟨a.alu + b.alu, a.mem + b.mem, a.branch + b.branch, a.mulDiv + b.mulDiv⟩ := fun _ _ => rfl
    simp only [hca]; try (congr 1 <;> omega)
  · rw [hreg20, if_f (by decide), hreg19, if_f (by decide), hreg18, if_f (by decide), hreg17, if_f (by decide),
        hreg16, if_f (by decide), hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, if_f (by decide),
        hreg12, if_f (by decide), hreg11, if_f (by decide), hreg10, if_f (by decide), hx31_9]
  · rw [hreg20, if_f (by decide), hreg19, if_f (by decide), hreg18, if_f (by decide), hreg17, if_f (by decide),
        hreg16, if_f (by decide), hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, if_f (by decide),
        hreg12, if_f (by decide), hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide),
        hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide),
        hreg4, if_f (by decide), hreg3, if_t rfl]
  · rw [hreg20, if_f (by decide), hreg19, if_f (by decide), hreg18, if_f (by decide), hreg17, if_f (by decide),
        hreg16, if_f (by decide), hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, if_f (by decide),
        hreg12, if_f (by decide), hreg11, if_f (by decide), hreg10, if_f (by decide), hx5_9]
  · rw [hreg20, if_f (by decide), hreg19, if_f (by decide), hreg18, if_f (by decide), hreg17, if_f (by decide),
        hreg16, if_f (by decide), hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, if_f (by decide),
        hreg12, if_f (by decide), hreg11, if_f (by decide), hreg10, if_f (by decide), hx6_9]
  · rw [hreg20, if_f (by decide), hreg19, if_f (by decide), hreg18, if_f (by decide), hreg17, if_f (by decide),
        hreg16, if_f (by decide), hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, if_f (by decide),
        hreg12, if_f (by decide), hreg11, if_f (by decide), hreg10, if_f (by decide), hx7_9]
  · rw [hreg20, if_t rfl]
  · exact hpres .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [hpres .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx10]
  · exact hpres .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem phase2_ndotv (x : OpticsIn) (hv : x.Valid) (s0 : MachineState)
    (hcode0 : s0.code = loadWords CODE_BASE candidateWords)
    (hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 20))
    (hx5 : s0.getReg .x5 = I64.ofSignedInt x.nx)
    (hx6 : s0.getReg .x6 = I64.ofSignedInt x.ny)
    (hx7 : s0.getReg .x7 = I64.ofSignedInt x.nz)
    (hx10 : s0.getReg .x10 = IN_BASE)
    (hx31 : s0.getReg .x31 = I64.ofSignedInt 65536)
    (hmemIn : ∀ k (hk : k < 39), readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = x.encodeWords[k]'(by rw [x.encodeWords_length]; exact hk)) :
    ∃ s',
      stepN 16 s0 = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * 36) ∧
      s'.code = loadWords CODE_BASE candidateWords ∧
      s'.mem = s0.mem ∧
      s'.cost = s0.cost + { alu := 6, mem := 4, branch := 0, mulDiv := 6 } ∧
      s'.getReg .x17 = (0#64 - (if (!x.isSil) then 1#64 else 0#64)) ∧
      (∀ r, r ≠ .x28 → r ≠ .x29 → r ≠ .x11 → r ≠ .x13 → r ≠ .x17 → s'.getReg r = s0.getReg r) := by
  have hr65 : I64.inSignedRange 65536 := inSignedRange_of_bounds 65536 (by decide) (by decide)
  have hnxr : I64.inSignedRange x.nx := inSignedRange_of_bounds x.nx (by have := hv.hnx; omega) (by have := hv.hnx; omega)
  have hnyr : I64.inSignedRange x.ny := inSignedRange_of_bounds x.ny (by have := hv.hny; omega) (by have := hv.hny; omega)
  have hnzr : I64.inSignedRange x.nz := inSignedRange_of_bounds x.nz (by have := hv.hnz; omega) (by have := hv.hnz; omega)
  have hvxr : I64.inSignedRange x.vx := inSignedRange_of_bounds x.vx (by have := hv.hvx; omega) (by have := hv.hvx; omega)
  have hvyr : I64.inSignedRange x.vy := inSignedRange_of_bounds x.vy (by have := hv.hvy; omega) (by have := hv.hvy; omega)
  have hvzr : I64.inSignedRange x.vz := inSignedRange_of_bounds x.vz (by have := hv.hvz; omega) (by have := hv.hvz; omega)
  have hmx := mul_bound_65536 x.nx x.vx hv.hnx hv.hvx
  have hmy := mul_bound_65536 x.ny x.vy hv.hny hv.hvy
  have hmz := mul_bound_65536 x.nz x.vz hv.hnz hv.hvz
  have hmxr : I64.inSignedRange (x.nx * x.vx) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hmyr : I64.inSignedRange (x.ny * x.vy) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hmzr : I64.inSignedRange (x.nz * x.vz) := inSignedRange_of_bounds _ (by omega) (by omega)
  have htx := tdiv_65536_bound x.nx x.vx hv.hnx hv.hvx
  have hty := tdiv_65536_bound x.ny x.vy hv.hny hv.hvy
  have htz := tdiv_65536_bound x.nz x.vz hv.hnz hv.hvz
  have htxr : I64.inSignedRange ((x.nx * x.vx).tdiv 65536) := inSignedRange_of_bounds _ (by omega) (by omega)
  have htyr : I64.inSignedRange ((x.ny * x.vy).tdiv 65536) := inSignedRange_of_bounds _ (by omega) (by omega)
  have htzr : I64.inSignedRange ((x.nz * x.vz).tdiv 65536) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hsum12r : I64.inSignedRange ((x.nx * x.vx).tdiv 65536 + (x.ny * x.vy).tdiv 65536) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hndb := optics_ndotv_bounds x hv
  have hndr : I64.inSignedRange x.ndotv := inSignedRange_of_bounds _ (by omega) (by omega)
  have hrimr : I64.inSignedRange x.rim := inSignedRange_of_bounds _ (by have := hv.hrim; omega) (by have := hv.hrim; omega)
  -- 20..22: LD vx, vy, vz
  have h20 : StepRegC s0 .x28 (I64.ofSignedInt x.vx) (CODE_BASE + BitVec.ofNat 64 (4 * 21)) { mem := 1 } := by
    apply mk_step_reg hcode0 (by decide)
    have hs := step_LD s0 .x28 .x10 48#12 (fetch_at s0 20 (.LD .x28 .x10 48#12) hcode0 hpc0 rfl (by decide))
      (by rw [hx10]; exact in_valid_dword 6 (by decide))
    have ha : BitVec.signExtend 64 48#12 = BitVec.ofNat 64 (8 * 6) := rfl
    rw [hx10, ha, hmemIn 6 (by decide), hpc0, pc_inc 20 (by decide)] at hs; exact hs
  rcases h20 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
  have h21 : StepRegC s1 .x29 (I64.ofSignedInt x.vy) (CODE_BASE + BitVec.ofNat 64 (4 * 22)) { mem := 1 } := by
    apply mk_step_reg hcode1 (by decide)
    have hs := step_LD s1 .x29 .x10 56#12 (fetch_at s1 21 (.LD .x29 .x10 56#12) hcode1 hpc1 rfl (by decide))
      (by rw [hreg1, if_f (by decide), hx10]; exact in_valid_dword 7 (by decide))
    have ha : BitVec.signExtend 64 56#12 = BitVec.ofNat 64 (8 * 7) := rfl
    rw [hreg1, if_f (by decide), hx10, ha, hmem1, hmemIn 7 (by decide), hpc1, pc_inc 21 (by decide)] at hs; exact hs
  rcases h21 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
  have h22 : StepRegC s2 .x11 (I64.ofSignedInt x.vz) (CODE_BASE + BitVec.ofNat 64 (4 * 23)) { mem := 1 } := by
    apply mk_step_reg hcode2 (by decide)
    have hs := step_LD s2 .x11 .x10 64#12 (fetch_at s2 22 (.LD .x11 .x10 64#12) hcode2 hpc2 rfl (by decide))
      (by rw [hreg2, if_f (by decide), hreg1, if_f (by decide), hx10]; exact in_valid_dword 8 (by decide))
    have ha : BitVec.signExtend 64 64#12 = BitVec.ofNat 64 (8 * 8) := rfl
    rw [hreg2, if_f (by decide), hreg1, if_f (by decide), hx10, ha, hmem2, hmem1, hmemIn 8 (by decide), hpc2, pc_inc 22 (by decide)] at hs; exact hs
  rcases h22 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
  -- 23..28: MUL/DIV
  have h23 : StepRegC s3 .x28 (I64.ofSignedInt (x.nx * x.vx)) (CODE_BASE + BitVec.ofNat 64 (4 * 24)) { mulDiv := 1 } := by
    apply mk_step_reg hcode3 (by decide)
    have hs := step_MUL s3 .x28 .x5 .x28 (fetch_at s3 23 (.MUL .x28 .x5 .x28) hcode3 hpc3 rfl (by decide))
    rw [hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx5,
        hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_t rfl,
        ofInt_mul _ _ hnxr hvxr hmxr, hpc3, pc_inc 23 (by decide)] at hs; exact hs
  rcases h23 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
  have h24 : StepRegC s4 .x28 (I64.ofSignedInt ((x.nx * x.vx).tdiv 65536)) (CODE_BASE + BitVec.ofNat 64 (4 * 25)) { mulDiv := 1 } := by
    apply mk_step_reg hcode4 (by decide)
    have hs := step_DIV s4 .x28 .x28 .x31 (fetch_at s4 24 (.DIV .x28 .x28 .x31) hcode4 hpc4 rfl (by decide))
    rw [hreg4, if_t rfl, hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx31,
        ofInt_div_pos _ _ hmxr hr65 (by decide), hpc4, pc_inc 24 (by decide)] at hs; exact hs
  rcases h24 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
  have h25 : StepRegC s5 .x29 (I64.ofSignedInt (x.ny * x.vy)) (CODE_BASE + BitVec.ofNat 64 (4 * 26)) { mulDiv := 1 } := by
    apply mk_step_reg hcode5 (by decide)
    have hs := step_MUL s5 .x29 .x6 .x29 (fetch_at s5 25 (.MUL .x29 .x6 .x29) hcode5 hpc5 rfl (by decide))
    rw [hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx6,
        hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_t rfl,
        ofInt_mul _ _ hnyr hvyr hmyr, hpc5, pc_inc 25 (by decide)] at hs; exact hs
  rcases h25 with ⟨s6, hs6, hpc6, hcode6, hmem6, hcost6, hreg6⟩
  have h26 : StepRegC s6 .x29 (I64.ofSignedInt ((x.ny * x.vy).tdiv 65536)) (CODE_BASE + BitVec.ofNat 64 (4 * 27)) { mulDiv := 1 } := by
    apply mk_step_reg hcode6 (by decide)
    have hs := step_DIV s6 .x29 .x29 .x31 (fetch_at s6 26 (.DIV .x29 .x29 .x31) hcode6 hpc6 rfl (by decide))
    rw [hreg6, if_t rfl, hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide),
        hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx31,
        ofInt_div_pos _ _ hmyr hr65 (by decide), hpc6, pc_inc 26 (by decide)] at hs; exact hs
  rcases h26 with ⟨s7, hs7, hpc7, hcode7, hmem7, hcost7, hreg7⟩
  have h27 : StepRegC s7 .x11 (I64.ofSignedInt (x.nz * x.vz)) (CODE_BASE + BitVec.ofNat 64 (4 * 28)) { mulDiv := 1 } := by
    apply mk_step_reg hcode7 (by decide)
    have hs := step_MUL s7 .x11 .x7 .x11 (fetch_at s7 27 (.MUL .x11 .x7 .x11) hcode7 hpc7 rfl (by decide))
    rw [hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide),
        hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx7,
        hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_t rfl,
        ofInt_mul _ _ hnzr hvzr hmzr, hpc7, pc_inc 27 (by decide)] at hs; exact hs
  rcases h27 with ⟨s8, hs8, hpc8, hcode8, hmem8, hcost8, hreg8⟩
  have h28 : StepRegC s8 .x11 (I64.ofSignedInt ((x.nz * x.vz).tdiv 65536)) (CODE_BASE + BitVec.ofNat 64 (4 * 29)) { mulDiv := 1 } := by
    apply mk_step_reg hcode8 (by decide)
    have hs := step_DIV s8 .x11 .x11 .x31 (fetch_at s8 28 (.DIV .x11 .x11 .x31) hcode8 hpc8 rfl (by decide))
    rw [hreg8, if_t rfl, hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide),
        hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx31,
        ofInt_div_pos _ _ hmzr hr65 (by decide), hpc8, pc_inc 28 (by decide)] at hs; exact hs
  rcases h28 with ⟨s9, hs9, hpc9, hcode9, hmem9, hcost9, hreg9⟩
  -- 29..30: ADD x13 = ndotv
  have h29 : StepRegC s9 .x13 (I64.ofSignedInt ((x.nx * x.vx).tdiv 65536 + (x.ny * x.vy).tdiv 65536)) (CODE_BASE + BitVec.ofNat 64 (4 * 30)) { alu := 1 } := by
    apply mk_step_reg hcode9 (by decide)
    have hs := step_ADD s9 .x13 .x28 .x29 (fetch_at s9 29 (.ADD .x13 .x28 .x29) hcode9 hpc9 rfl (by decide))
    rw [hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_t rfl,
        hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_t rfl,
        ofInt_add _ _ htxr htyr hsum12r, hpc9, pc_inc 29 (by decide)] at hs; exact hs
  rcases h29 with ⟨s10, hs10, hpc10, hcode10, hmem10, hcost10, hreg10⟩
  have h30 : StepRegC s10 .x13 (I64.ofSignedInt x.ndotv) (CODE_BASE + BitVec.ofNat 64 (4 * 31)) { alu := 1 } := by
    apply mk_step_reg hcode10 (by decide)
    have hs := step_ADD s10 .x13 .x13 .x11 (fetch_at s10 30 (.ADD .x13 .x13 .x11) hcode10 hpc10 rfl (by decide))
    rw [hreg10, if_t rfl, hreg10, if_f (by decide), hreg9, if_t rfl,
        ofInt_add _ _ hsum12r htzr hndr, hpc10, pc_inc 30 (by decide)] at hs; exact hs
  rcases h30 with ⟨s11, hs11, hpc11, hcode11, hmem11, hcost11, hreg11⟩
  have hx10_11 : s11.getReg .x10 = IN_BASE := by
    rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide),
        hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide),
        hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx10]
  have hmem11_eq : s11.mem = s0.mem := by
    rw [hmem11, hmem10, hmem9, hmem8, hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]
  -- 31..35: LD rim, SLT ndotv < 0, SLT rim < ndotv, OR, SUB mask
  have h31 : StepRegC s11 .x28 (I64.ofSignedInt x.rim) (CODE_BASE + BitVec.ofNat 64 (4 * 32)) { mem := 1 } := by
    apply mk_step_reg hcode11 (by decide)
    have hs := step_LD s11 .x28 .x10 296#12 (fetch_at s11 31 (.LD .x28 .x10 296#12) hcode11 hpc11 rfl (by decide))
      (by rw [hx10_11]; exact in_valid_dword 37 (by decide))
    have ha : BitVec.signExtend 64 296#12 = BitVec.ofNat 64 (8 * 37) := rfl
    rw [hx10_11, ha, hmem11_eq, hmemIn 37 (by decide), hpc11, pc_inc 31 (by decide)] at hs; exact hs
  rcases h31 with ⟨s12, hs12, hpc12, hcode12, hmem12, hcost12, hreg12⟩
  have h32 : StepRegC s12 .x29 (if decide (x.ndotv < 0) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 33)) { alu := 1 } := by
    apply mk_step_reg hcode12 (by decide)
    have hr1 : s12.getReg .x13 = I64.ofSignedInt x.ndotv := by rw [hreg12, if_f (by decide), hreg11, if_t rfl]
    have hs := step_SLT s12 .x29 .x13 .x0 (fetch_at s12 32 (.SLT .x29 .x13 .x0) hcode12 hpc12 rfl (by decide))
    rw [hr1, MachineState.getReg_x0, ← ofInt_zero,
        ofInt_slt x.ndotv 0 hndr (inSignedRange_of_bounds 0 (by decide) (by decide)), hpc12, pc_inc 32 (by decide)] at hs; exact hs
  rcases h32 with ⟨s13, hs13, hpc13, hcode13, hmem13, hcost13, hreg13⟩
  have h33 : StepRegC s13 .x28 (if decide (x.rim < x.ndotv) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 34)) { alu := 1 } := by
    apply mk_step_reg hcode13 (by decide)
    have hr1 : s13.getReg .x28 = I64.ofSignedInt x.rim := by rw [hreg13, if_f (by decide), hreg12, if_t rfl]
    have hr2 : s13.getReg .x13 = I64.ofSignedInt x.ndotv := by rw [hreg13, if_f (by decide), hreg12, if_f (by decide), hreg11, if_t rfl]
    have hs := step_SLT s13 .x28 .x28 .x13 (fetch_at s13 33 (.SLT .x28 .x28 .x13) hcode13 hpc13 rfl (by decide))
    rw [hr1, hr2, ofInt_slt x.rim x.ndotv hrimr hndr, hpc13, pc_inc 33 (by decide)] at hs; exact hs
  rcases h33 with ⟨s14, hs14, hpc14, hcode14, hmem14, hcost14, hreg14⟩
  have hnotSil : (decide (x.ndotv < 0) || decide (x.rim < x.ndotv)) = !x.isSil := by
    unfold OpticsIn.isSil
    by_cases h1 : x.ndotv < 0 <;> by_cases h2 : x.rim < x.ndotv <;> simp [h1, h2] <;> omega
  have h34 : StepRegC s14 .x28 (if (!x.isSil) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 35)) { alu := 1 } := by
    apply mk_step_reg hcode14 (by decide)
    have hs := step_OR s14 .x28 .x29 .x28 (fetch_at s14 34 (.OR .x28 .x29 .x28) hcode14 hpc14 rfl (by decide))
    rw [hreg14, if_f (by decide), hreg13, if_t rfl, hreg14, if_t rfl, or_bool_word, hnotSil, hpc14, pc_inc 34 (by decide)] at hs; exact hs
  rcases h34 with ⟨s15, hs15, hpc15, hcode15, hmem15, hcost15, hreg15⟩
  have h35 : StepRegC s15 .x17 (0#64 - (if (!x.isSil) then 1#64 else 0#64)) (CODE_BASE + BitVec.ofNat 64 (4 * 36)) { alu := 1 } := by
    apply mk_step_reg hcode15 (by decide)
    have hs := step_SUB s15 .x17 .x0 .x28 (fetch_at s15 35 (.SUB .x17 .x0 .x28) hcode15 hpc15 rfl (by decide))
    rw [MachineState.getReg_x0, hreg15, if_t rfl, hpc15, pc_inc 35 (by decide)] at hs; exact hs
  rcases h35 with ⟨s16, hs16, hpc16, hcode16, hmem16, hcost16, hreg16⟩
  refine ⟨s16, ?_, hpc16, hcode16, ?_, ?_, by rw [hreg16, if_t rfl], ?_⟩
  · exact stepN_cons hs1 (stepN_cons hs2 (stepN_cons hs3 (stepN_cons hs4 (stepN_cons hs5
      (stepN_cons hs6 (stepN_cons hs7 (stepN_cons hs8 (stepN_cons hs9 (stepN_cons hs10
      (stepN_cons hs11 (stepN_cons hs12 (stepN_cons hs13 (stepN_cons hs14 (stepN_cons hs15 (by rw [stepN_one, hs16])))))))))))))))
  · rw [hmem16, hmem15, hmem14, hmem13, hmem12, hmem11_eq]
  · rw [hcost16, hcost15, hcost14, hcost13, hcost12, hcost11, hcost10, hcost9,
        hcost8, hcost7, hcost6, hcost5, hcost4, hcost3, hcost2, hcost1]
    have hca : ∀ a b : CostVec, a + b = ⟨a.alu + b.alu, a.mem + b.mem, a.branch + b.branch, a.mulDiv + b.mulDiv⟩ := fun _ _ => rfl
    simp only [hca]; try (congr 1 <;> omega)
  · intro r h28 h29 h11 h13 h17
    rw [hreg16, if_f h17, hreg15, if_f h28, hreg14, if_f h28, hreg13, if_f h29, hreg12, if_f h28,
        hreg11, if_f h13, hreg10, if_f h13, hreg9, if_f h11, hreg8, if_f h11, hreg7, if_f h29,
        hreg6, if_f h29, hreg5, if_f h28, hreg4, if_f h28, hreg3, if_f h11, hreg2, if_f h29, hreg1, if_f h28]

private theorem phase3_channel (pc0 inA inL outOff : Nat) (rd : Reg) (a l cp : Int) (s0 : MachineState)
    (hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * pc0))
    (hcode0 : s0.code = loadWords CODE_BASE candidateWords)
    (hx10 : s0.getReg .x10 = IN_BASE) (hx16 : s0.getReg .x16 = OUT_BASE)
    (hx12 : s0.getReg .x12 = I64.ofSignedInt cp) (hx31 : s0.getReg .x31 = I64.ofSignedInt 65536)
    (ha : 0 ≤ a ∧ a ≤ 65536) (hl : 0 ≤ l ∧ l ≤ 65536) (hc : 0 ≤ cp ∧ cp ≤ 196608)
    (hrd : rd ≠ .x0 ∧ rd ≠ .x28 ∧ rd ≠ .x10 ∧ rd ≠ .x16 ∧ rd ≠ .x12 ∧ rd ≠ .x31)
    (hinA : inA < 39) (hinL : inL < 39) (hout : outOff < 12) (hpcB : pc0 + 7 ≤ 129)
    (hmemA : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * inA)) = I64.ofSignedInt a)
    (hmemL : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * inL)) = I64.ofSignedInt l)
    (hw0 : candidateWords[pc0]? = some (encode (.LD rd .x10 (BitVec.ofNat 12 (8 * inA)))))
    (hw1 : candidateWords[pc0 + 1]? = some (encode (.LD .x28 .x10 (BitVec.ofNat 12 (8 * inL)))))
    (hw2 : candidateWords[pc0 + 2]? = some (encode (.MUL rd rd .x28)))
    (hw3 : candidateWords[pc0 + 3]? = some (encode (.DIV rd rd .x31)))
    (hw4 : candidateWords[pc0 + 4]? = some (encode (.MUL rd rd .x12)))
    (hw5 : candidateWords[pc0 + 5]? = some (encode (.DIV rd rd .x31)))
    (hw6 : candidateWords[pc0 + 6]? = some (encode (.SD .x16 rd (BitVec.ofNat 12 (8 * outOff))))) :
    let res := (((a * l).tdiv 65536) * cp).tdiv 65536
    ∃ s',
      stepN 7 s0 = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pc0 + 7)) ∧
      s'.code = loadWords CODE_BASE candidateWords ∧
      s'.mem = writeDword s0.mem (OUT_BASE + BitVec.ofNat 64 (8 * outOff)) (I64.ofSignedInt res) ∧
      s'.cost = s0.cost + { alu := 0, mem := 3, branch := 0, mulDiv := 4 } ∧
      s'.getReg rd = I64.ofSignedInt res ∧
      (∀ r, r ≠ rd → r ≠ .x28 → s'.getReg r = s0.getReg r) := by
  dsimp only
  have hr65 : I64.inSignedRange 65536 := inSignedRange_of_bounds 65536 (by decide) (by decide)
  have har : I64.inSignedRange a := inSignedRange_of_bounds a (by omega) (by omega)
  have hlr : I64.inSignedRange l := inSignedRange_of_bounds l (by omega) (by omega)
  have hcr : I64.inSignedRange cp := inSignedRange_of_bounds cp (by omega) (by omega)
  have hm1 := mul_nonneg_bound a l 65536 65536 ha hl
  have hm1r : I64.inSignedRange (a * l) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hcb := optics_rad_ch_bounds a l cp ha hl hc
  have hd1r : I64.inSignedRange ((a * l).tdiv 65536) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hm2 := mul_nonneg_bound ((a * l).tdiv 65536) cp 65536 196608 ⟨hcb.1, hcb.2.1⟩ hc
  have hm2r : I64.inSignedRange (((a * l).tdiv 65536) * cp) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hsext : ∀ n : Nat, n < 2048 → BitVec.signExtend 64 (BitVec.ofNat 12 n) = BitVec.ofNat 64 n := by
    intro n hn
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend, show min 64 12 = 12 by rfl]
    have h1 : (BitVec.ofNat 12 n).toInt = (n : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]; split <;> omega
    have h2 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]; split <;> omega
    rw [h1, h2]
    unfold Int.bmod; dsimp only
    have hm : (n : Int) % ((2 ^ 12 : Nat) : Int) = (n : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hm]; split <;> omega
  have hsA := hsext (8 * inA) (by omega)
  have hsL := hsext (8 * inL) (by omega)
  have hsO := hsext (8 * outOff) (by omega)
  -- 0: LD rd, x10, 8*inA
  have h0 : StepRegC s0 rd (I64.ofSignedInt a) (CODE_BASE + BitVec.ofNat 64 (4 * (pc0 + 1))) { mem := 1 } := by
    apply mk_step_reg hcode0 hrd.1
    have hs := step_LD s0 rd .x10 (BitVec.ofNat 12 (8 * inA)) (fetch_at s0 pc0 _ hcode0 hpc0 hw0 (by omega))
      (by rw [hx10, hsA]; exact in_valid_dword inA hinA)
    rw [hx10, hsA, hmemA, hpc0, pc_inc pc0 (by omega)] at hs; exact hs
  rcases h0 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
  -- 1: LD x28, x10, 8*inL
  have h1 : StepRegC s1 .x28 (I64.ofSignedInt l) (CODE_BASE + BitVec.ofNat 64 (4 * (pc0 + 2))) { mem := 1 } := by
    apply mk_step_reg hcode1 (by decide)
    have hs := step_LD s1 .x28 .x10 (BitVec.ofNat 12 (8 * inL)) (fetch_at s1 (pc0 + 1) _ hcode1 hpc1 hw1 (by omega))
      (by rw [hreg1, if_f hrd.2.2.1.symm, hx10, hsL]; exact in_valid_dword inL hinL)
    rw [hreg1, if_f hrd.2.2.1.symm, hx10, hsL, hmem1, hmemL, hpc1, pc_inc (pc0 + 1) (by omega)] at hs; exact hs
  rcases h1 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
  -- 2: MUL rd, rd, x28
  have h2 : StepRegC s2 rd (I64.ofSignedInt (a * l)) (CODE_BASE + BitVec.ofNat 64 (4 * (pc0 + 3))) { mulDiv := 1 } := by
    apply mk_step_reg hcode2 hrd.1
    have hs := step_MUL s2 rd rd .x28 (fetch_at s2 (pc0 + 2) _ hcode2 hpc2 hw2 (by omega))
    rw [hreg2, if_f hrd.2.1, hreg1, if_t rfl, hreg2, if_t rfl, ofInt_mul _ _ har hlr hm1r, hpc2, pc_inc (pc0 + 2) (by omega)] at hs; exact hs
  rcases h2 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
  -- 3: DIV rd, rd, x31
  have h3 : StepRegC s3 rd (I64.ofSignedInt ((a * l).tdiv 65536)) (CODE_BASE + BitVec.ofNat 64 (4 * (pc0 + 4))) { mulDiv := 1 } := by
    apply mk_step_reg hcode3 hrd.1
    have hs := step_DIV s3 rd rd .x31 (fetch_at s3 (pc0 + 3) _ hcode3 hpc3 hw3 (by omega))
    rw [hreg3, if_t rfl, hreg3, if_f hrd.2.2.2.2.2.symm, hreg2, if_f (by decide), hreg1, if_f hrd.2.2.2.2.2.symm, hx31,
        ofInt_div_pos _ _ hm1r hr65 (by decide), hpc3, pc_inc (pc0 + 3) (by omega)] at hs; exact hs
  rcases h3 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
  -- 4: MUL rd, rd, x12
  have h4 : StepRegC s4 rd (I64.ofSignedInt (((a * l).tdiv 65536) * cp)) (CODE_BASE + BitVec.ofNat 64 (4 * (pc0 + 5))) { mulDiv := 1 } := by
    apply mk_step_reg hcode4 hrd.1
    have hs := step_MUL s4 rd rd .x12 (fetch_at s4 (pc0 + 4) _ hcode4 hpc4 hw4 (by omega))
    rw [hreg4, if_t rfl, hreg4, if_f hrd.2.2.2.2.1.symm, hreg3, if_f hrd.2.2.2.2.1.symm, hreg2, if_f (by decide),
        hreg1, if_f hrd.2.2.2.2.1.symm, hx12, ofInt_mul _ _ hd1r hcr hm2r, hpc4, pc_inc (pc0 + 4) (by omega)] at hs; exact hs
  rcases h4 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
  -- 5: DIV rd, rd, x31
  have h5 : StepRegC s5 rd (I64.ofSignedInt ((((a * l).tdiv 65536) * cp).tdiv 65536)) (CODE_BASE + BitVec.ofNat 64 (4 * (pc0 + 6))) { mulDiv := 1 } := by
    apply mk_step_reg hcode5 hrd.1
    have hs := step_DIV s5 rd rd .x31 (fetch_at s5 (pc0 + 5) _ hcode5 hpc5 hw5 (by omega))
    rw [hreg5, if_t rfl, hreg5, if_f hrd.2.2.2.2.2.symm, hreg4, if_f hrd.2.2.2.2.2.symm, hreg3, if_f hrd.2.2.2.2.2.symm,
        hreg2, if_f (by decide), hreg1, if_f hrd.2.2.2.2.2.symm, hx31,
        ofInt_div_pos _ _ hm2r hr65 (by decide), hpc5, pc_inc (pc0 + 5) (by omega)] at hs; exact hs
  rcases h5 with ⟨s6, hs6, hpc6, hcode6, hmem6, hcost6, hreg6⟩
  -- 6: SD x16, rd, 8*outOff
  have h6 : StepMemC s6 (writeDword s0.mem (OUT_BASE + BitVec.ofNat 64 (8 * outOff)) (I64.ofSignedInt ((((a * l).tdiv 65536) * cp).tdiv 65536)))
      (CODE_BASE + BitVec.ofNat 64 (4 * (pc0 + 7))) { mem := 1 } := by
    apply mk_step_mem hcode6
    have hs := step_SD s6 .x16 rd (BitVec.ofNat 12 (8 * outOff)) (fetch_at s6 (pc0 + 6) _ hcode6 hpc6 hw6 (by omega))
      (by rw [hreg6, if_f hrd.2.2.2.1.symm, hreg5, if_f hrd.2.2.2.1.symm, hreg4, if_f hrd.2.2.2.1.symm,
              hreg3, if_f hrd.2.2.2.1.symm, hreg2, if_f (by decide), hreg1, if_f hrd.2.2.2.1.symm, hx16, hsO]
          exact out_valid_dword outOff hout)
    rw [hreg6, if_f hrd.2.2.2.1.symm, hreg5, if_f hrd.2.2.2.1.symm, hreg4, if_f hrd.2.2.2.1.symm,
        hreg3, if_f hrd.2.2.2.1.symm, hreg2, if_f (by decide), hreg1, if_f hrd.2.2.2.1.symm, hx16, hsO,
        hreg6, if_t rfl, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1, hpc6, pc_inc (pc0 + 6) (by omega)] at hs; exact hs
  rcases h6 with ⟨s7, hs7, hpc7, hcode7, hmem7, hcost7, hreg7⟩
  refine ⟨s7, stepN_cons hs1 (stepN_cons hs2 (stepN_cons hs3 (stepN_cons hs4 (stepN_cons hs5 (stepN_cons hs6 (by rw [stepN_one, hs7])))))),
          hpc7, hcode7, hmem7, ?_, by rw [hreg7, hreg6, if_t rfl], ?_⟩
  · rw [hcost7, hcost6, hcost5, hcost4, hcost3, hcost2, hcost1]
    have hca : ∀ x y : CostVec, x + y = ⟨x.alu + y.alu, x.mem + y.mem, x.branch + y.branch, x.mulDiv + y.mulDiv⟩ := fun _ _ => rfl
    simp only [hca]; try (congr 1 <;> omega)
  · intro r h1 h2
    rw [hreg7, hreg6, if_f h1, hreg5, if_f h1, hreg4, if_f h1, hreg3, if_f h1, hreg2, if_f h2, hreg1, if_f h1]

private theorem phase3_lambert (x : OpticsIn) (hv : x.Valid) (s0 : MachineState)
    (hcode0 : s0.code = loadWords CODE_BASE candidateWords)
    (hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 36))
    (hx10 : s0.getReg .x10 = IN_BASE) (hx16 : s0.getReg .x16 = OUT_BASE)
    (hx12 : s0.getReg .x12 = I64.ofSignedInt x.cosPos) (hx31 : s0.getReg .x31 = I64.ofSignedInt 65536)
    (hmemIn : ∀ k (hk : k < 39), readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = x.encodeWords[k]'(by rw [x.encodeWords_length]; exact hk)) :
    ∃ s',
      stepN 21 s0 = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * 57) ∧
      s'.code = loadWords CODE_BASE candidateWords ∧
      s'.cost = s0.cost + { alu := 0, mem := 9, branch := 0, mulDiv := 12 } ∧
      s'.getReg .x5 = I64.ofSignedInt x.radR ∧
      s'.getReg .x6 = I64.ofSignedInt x.radG ∧
      s'.getReg .x7 = I64.ofSignedInt x.radB ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → s'.getReg r = s0.getReg r) ∧
      (∀ k (hk : k < 39), readDword s'.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = x.encodeWords[k]'(by rw [x.encodeWords_length]; exact hk)) ∧
      readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 3)) = I64.ofSignedInt x.radR ∧
      readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 4)) = I64.ofSignedInt x.radG ∧
      readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 5)) = I64.ofSignedInt x.radB := by
  have hc := optics_cosPos_bounds x hv
  obtain ⟨s1, hr1, hpc1, hcode1, hmem1, hcost1, hx5_1, hreg1⟩ :=
    phase3_channel 36 15 12 3 .x5 x.ar x.lr x.cosPos s0 hpc0 hcode0 hx10 hx16 hx12 hx31
      hv.har hv.hlr hc ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      (by decide) (by decide) (by decide) (by decide) (hmemIn 15 (by decide)) (hmemIn 12 (by decide))
      rfl rfl rfl rfl rfl rfl rfl
  have hmemIn1 : ∀ k (hk : k < 39), readDword s1.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = x.encodeWords[k]'(by rw [x.encodeWords_length]; exact hk) := by
    intro k hk; rw [hmem1, readDword_writeDword_disj _ _ _ _ (out_in_disj 3 k (by decide) hk)]; exact hmemIn k hk
  obtain ⟨s2, hr2, hpc2, hcode2, hmem2, hcost2, hx6_2, hreg2⟩ :=
    phase3_channel 43 16 13 4 .x6 x.ag x.lg x.cosPos s1 hpc1 hcode1
      (by rw [hreg1 .x10 (by decide) (by decide), hx10]) (by rw [hreg1 .x16 (by decide) (by decide), hx16])
      (by rw [hreg1 .x12 (by decide) (by decide), hx12]) (by rw [hreg1 .x31 (by decide) (by decide), hx31])
      hv.hag hv.hlg hc ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      (by decide) (by decide) (by decide) (by decide) (hmemIn1 16 (by decide)) (hmemIn1 13 (by decide))
      rfl rfl rfl rfl rfl rfl rfl
  have hmemIn2 : ∀ k (hk : k < 39), readDword s2.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = x.encodeWords[k]'(by rw [x.encodeWords_length]; exact hk) := by
    intro k hk; rw [hmem2, readDword_writeDword_disj _ _ _ _ (out_in_disj 4 k (by decide) hk)]; exact hmemIn1 k hk
  obtain ⟨s3, hr3, hpc3, hcode3, hmem3, hcost3, hx7_3, hreg3⟩ :=
    phase3_channel 50 17 14 5 .x7 x.ab x.lb x.cosPos s2 hpc2 hcode2
      (by rw [hreg2 .x10 (by decide) (by decide), hreg1 .x10 (by decide) (by decide), hx10])
      (by rw [hreg2 .x16 (by decide) (by decide), hreg1 .x16 (by decide) (by decide), hx16])
      (by rw [hreg2 .x12 (by decide) (by decide), hreg1 .x12 (by decide) (by decide), hx12])
      (by rw [hreg2 .x31 (by decide) (by decide), hreg1 .x31 (by decide) (by decide), hx31])
      hv.hab hv.hlb hc ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      (by decide) (by decide) (by decide) (by decide) (hmemIn2 17 (by decide)) (hmemIn2 14 (by decide))
      rfl rfl rfl rfl rfl rfl rfl
  refine ⟨s3, stepN_add (stepN_add hr1 hr2) hr3, hpc3, hcode3, ?_,
          by rw [hreg3 .x5 (by decide) (by decide), hreg2 .x5 (by decide) (by decide), hx5_1]; rfl,
          by rw [hreg3 .x6 (by decide) (by decide), hx6_2]; rfl,
          hx7_3,
          fun r h5 h6 h7 h28 => by rw [hreg3 r h7 h28, hreg2 r h6 h28, hreg1 r h5 h28],
          fun k hk => by rw [hmem3, readDword_writeDword_disj _ _ _ _ (out_in_disj 5 k (by decide) hk)]; exact hmemIn2 k hk,
          ?_, ?_, ?_⟩
  · rw [hcost3, hcost2, hcost1]
    have hca : ∀ a b : CostVec, a + b = ⟨a.alu + b.alu, a.mem + b.mem, a.branch + b.branch, a.mulDiv + b.mulDiv⟩ := fun _ _ => rfl
    simp only [hca]; try (congr 1 <;> omega)
  · rw [hmem3, readDword_writeDword_disj _ _ _ _ (out_out_disj 5 3 (by decide) (by decide) (by decide)),
        hmem2, readDword_writeDword_disj _ _ _ _ (out_out_disj 4 3 (by decide) (by decide) (by decide)),
        hmem1, readDword_writeDword_same]; rfl
  · rw [hmem3, readDword_writeDword_disj _ _ _ _ (out_out_disj 5 4 (by decide) (by decide) (by decide)),
        hmem2, readDword_writeDword_same]; rfl
  · rw [hmem3, readDword_writeDword_same]; rfl

private theorem phase4_lum (x : OpticsIn) (hv : x.Valid) (s0 : MachineState)
    (hcode0 : s0.code = loadWords CODE_BASE candidateWords)
    (hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 57))
    (hx5 : s0.getReg .x5 = I64.ofSignedInt x.radR)
    (hx6 : s0.getReg .x6 = I64.ofSignedInt x.radG)
    (hx7 : s0.getReg .x7 = I64.ofSignedInt x.radB)
    (hx16 : s0.getReg .x16 = OUT_BASE)
    (hx30 : s0.getReg .x30 = I64.ofSignedInt 10000)
    (hx31 : s0.getReg .x31 = I64.ofSignedInt 65536) :
    ∃ s',
      stepN 14 s0 = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * 71) ∧
      s'.code = loadWords CODE_BASE candidateWords ∧
      s'.cost = s0.cost + { alu := 7, mem := 3, branch := 0, mulDiv := 4 } ∧
      s'.getReg .x18 = I64.ofSignedInt x.lum ∧
      (∀ r, r ≠ .x28 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x18 → s'.getReg r = s0.getReg r) ∧
      (∀ k (_hk : k < 39), readDword s'.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * k))) ∧
      (∀ j (_hj : j < 12), j ≠ 1 → j ≠ 10 → j ≠ 11 → readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = readDword s0.mem (OUT_BASE + BitVec.ofNat 64 (8 * j))) ∧
      readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 1)) = I64.ofSignedInt x.lum ∧
      readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 10)) = I64.ofSignedInt x.lum ∧
      readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 11)) = I64.ofSignedInt 65536 := by
  obtain ⟨hr, hg, hb⟩ := optics_rad_bounds x hv
  have hrr : I64.inSignedRange x.radR := inSignedRange_of_bounds _ (by omega) (by omega)
  have hgr : I64.inSignedRange x.radG := inSignedRange_of_bounds _ (by omega) (by omega)
  have hbr : I64.inSignedRange x.radB := inSignedRange_of_bounds _ (by omega) (by omega)
  have hr2126 : I64.inSignedRange 2126 := inSignedRange_of_bounds 2126 (by decide) (by decide)
  have hr7152 : I64.inSignedRange 7152 := inSignedRange_of_bounds 7152 (by decide) (by decide)
  have hr722 : I64.inSignedRange 722 := inSignedRange_of_bounds 722 (by decide) (by decide)
  have hr10000 : I64.inSignedRange 10000 := inSignedRange_of_bounds 10000 (by decide) (by decide)
  have hmr : I64.inSignedRange (x.radR * 2126) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hmg : I64.inSignedRange (x.radG * 7152) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hmb : I64.inSignedRange (x.radB * 722) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hrg : I64.inSignedRange (x.radR * 2126 + x.radG * 7152) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hrgb : I64.inSignedRange (x.radR * 2126 + x.radG * 7152 + x.radB * 722) := inSignedRange_of_bounds _ (by omega) (by omega)
  -- 57..59: 2126, MUL x5
  have h57 : StepRegC s0 .x28 (BitVec.signExtend 64 1063#12) (CODE_BASE + BitVec.ofNat 64 (4 * 58)) { alu := 1 } := by
    apply mk_step_reg hcode0 (by decide)
    have hs := step_ADDI s0 .x28 .x0 1063#12 (fetch_at s0 57 (.ADDI .x28 .x0 1063#12) hcode0 hpc0 rfl (by decide))
    rw [MachineState.getReg_x0, BitVec.zero_add, hpc0, pc_inc 57 (by decide)] at hs; exact hs
  rcases h57 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
  have h58 : StepRegC s1 .x28 (I64.ofSignedInt 2126) (CODE_BASE + BitVec.ofNat 64 (4 * 59)) { alu := 1 } := by
    apply mk_step_reg hcode1 (by decide)
    have hs := step_SLLI s1 .x28 .x28 1#6 (fetch_at s1 58 (.SLLI .x28 .x28 1#6) hcode1 hpc1 rfl (by decide))
    have hc : BitVec.signExtend 64 1063#12 <<< (1#6 : BitVec 6).toNat = I64.ofSignedInt 2126 := by decide
    rw [hreg1, if_t rfl, hc, hpc1, pc_inc 58 (by decide)] at hs; exact hs
  rcases h58 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
  have h59 : StepRegC s2 .x5 (I64.ofSignedInt (x.radR * 2126)) (CODE_BASE + BitVec.ofNat 64 (4 * 60)) { mulDiv := 1 } := by
    apply mk_step_reg hcode2 (by decide)
    have hs := step_MUL s2 .x5 .x5 .x28 (fetch_at s2 59 (.MUL .x5 .x5 .x28) hcode2 hpc2 rfl (by decide))
    rw [hreg2, if_f (by decide), hreg1, if_f (by decide), hx5, hreg2, if_t rfl, ofInt_mul _ _ hrr hr2126 hmr, hpc2, pc_inc 59 (by decide)] at hs; exact hs
  rcases h59 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
  -- 60..62: 7152, MUL x6
  have h60 : StepRegC s3 .x28 (BitVec.signExtend 64 447#12) (CODE_BASE + BitVec.ofNat 64 (4 * 61)) { alu := 1 } := by
    apply mk_step_reg hcode3 (by decide)
    have hs := step_ADDI s3 .x28 .x0 447#12 (fetch_at s3 60 (.ADDI .x28 .x0 447#12) hcode3 hpc3 rfl (by decide))
    rw [MachineState.getReg_x0, BitVec.zero_add, hpc3, pc_inc 60 (by decide)] at hs; exact hs
  rcases h60 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
  have h61 : StepRegC s4 .x28 (I64.ofSignedInt 7152) (CODE_BASE + BitVec.ofNat 64 (4 * 62)) { alu := 1 } := by
    apply mk_step_reg hcode4 (by decide)
    have hs := step_SLLI s4 .x28 .x28 4#6 (fetch_at s4 61 (.SLLI .x28 .x28 4#6) hcode4 hpc4 rfl (by decide))
    have hc : BitVec.signExtend 64 447#12 <<< (4#6 : BitVec 6).toNat = I64.ofSignedInt 7152 := by decide
    rw [hreg4, if_t rfl, hc, hpc4, pc_inc 61 (by decide)] at hs; exact hs
  rcases h61 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
  have h62 : StepRegC s5 .x6 (I64.ofSignedInt (x.radG * 7152)) (CODE_BASE + BitVec.ofNat 64 (4 * 63)) { mulDiv := 1 } := by
    apply mk_step_reg hcode5 (by decide)
    have hs := step_MUL s5 .x6 .x6 .x28 (fetch_at s5 62 (.MUL .x6 .x6 .x28) hcode5 hpc5 rfl (by decide))
    rw [hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx6,
        hreg5, if_t rfl, ofInt_mul _ _ hgr hr7152 hmg, hpc5, pc_inc 62 (by decide)] at hs; exact hs
  rcases h62 with ⟨s6, hs6, hpc6, hcode6, hmem6, hcost6, hreg6⟩
  -- 63..64: 722, MUL x7
  have h63 : StepRegC s6 .x28 (I64.ofSignedInt 722) (CODE_BASE + BitVec.ofNat 64 (4 * 64)) { alu := 1 } := by
    apply mk_step_reg hcode6 (by decide)
    have hs := step_ADDI s6 .x28 .x0 722#12 (fetch_at s6 63 (.ADDI .x28 .x0 722#12) hcode6 hpc6 rfl (by decide))
    have hc : BitVec.signExtend 64 722#12 = I64.ofSignedInt 722 := by decide
    rw [MachineState.getReg_x0, BitVec.zero_add, hc, hpc6, pc_inc 63 (by decide)] at hs; exact hs
  rcases h63 with ⟨s7, hs7, hpc7, hcode7, hmem7, hcost7, hreg7⟩
  have h64 : StepRegC s7 .x7 (I64.ofSignedInt (x.radB * 722)) (CODE_BASE + BitVec.ofNat 64 (4 * 65)) { mulDiv := 1 } := by
    apply mk_step_reg hcode7 (by decide)
    have hs := step_MUL s7 .x7 .x7 .x28 (fetch_at s7 64 (.MUL .x7 .x7 .x28) hcode7 hpc7 rfl (by decide))
    rw [hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide),
        hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx7,
        hreg7, if_t rfl, ofInt_mul _ _ hbr hr722 hmb, hpc7, pc_inc 64 (by decide)] at hs; exact hs
  rcases h64 with ⟨s8, hs8, hpc8, hcode8, hmem8, hcost8, hreg8⟩
  -- 65..67: ADD, ADD, DIV x18 = lum
  have h65 : StepRegC s8 .x18 (I64.ofSignedInt (x.radR * 2126 + x.radG * 7152)) (CODE_BASE + BitVec.ofNat 64 (4 * 66)) { alu := 1 } := by
    apply mk_step_reg hcode8 (by decide)
    have hs := step_ADD s8 .x18 .x5 .x6 (fetch_at s8 65 (.ADD .x18 .x5 .x6) hcode8 hpc8 rfl (by decide))
    rw [hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_t rfl,
        hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_t rfl,
        ofInt_add _ _ hmr hmg hrg, hpc8, pc_inc 65 (by decide)] at hs; exact hs
  rcases h65 with ⟨s9, hs9, hpc9, hcode9, hmem9, hcost9, hreg9⟩
  have h66 : StepRegC s9 .x18 (I64.ofSignedInt (x.radR * 2126 + x.radG * 7152 + x.radB * 722)) (CODE_BASE + BitVec.ofNat 64 (4 * 67)) { alu := 1 } := by
    apply mk_step_reg hcode9 (by decide)
    have hs := step_ADD s9 .x18 .x18 .x7 (fetch_at s9 66 (.ADD .x18 .x18 .x7) hcode9 hpc9 rfl (by decide))
    rw [hreg9, if_t rfl, hreg9, if_f (by decide), hreg8, if_t rfl,
        ofInt_add _ _ hrg hmb hrgb, hpc9, pc_inc 66 (by decide)] at hs; exact hs
  rcases h66 with ⟨s10, hs10, hpc10, hcode10, hmem10, hcost10, hreg10⟩
  have h67 : StepRegC s10 .x18 (I64.ofSignedInt x.lum) (CODE_BASE + BitVec.ofNat 64 (4 * 68)) { mulDiv := 1 } := by
    apply mk_step_reg hcode10 (by decide)
    have hs := step_DIV s10 .x18 .x18 .x30 (fetch_at s10 67 (.DIV .x18 .x18 .x30) hcode10 hpc10 rfl (by decide))
    rw [hreg10, if_t rfl, hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide),
        hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide),
        hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx30,
        ofInt_div_pos _ _ hrgb hr10000 (by decide), hpc10, pc_inc 67 (by decide)] at hs; exact hs
  rcases h67 with ⟨s11, hs11, hpc11, hcode11, hmem11, hcost11, hreg11⟩
  have hpres11 : ∀ r, r ≠ .x28 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x18 → s11.getReg r = s0.getReg r := by
    intro r h28 h5 h6 h7 h18
    rw [hreg11, if_f h18, hreg10, if_f h18, hreg9, if_f h18, hreg8, if_f h7, hreg7, if_f h28,
        hreg6, if_f h6, hreg5, if_f h28, hreg4, if_f h28, hreg3, if_f h5, hreg2, if_f h28, hreg1, if_f h28]
  have hmem11_eq : s11.mem = s0.mem := by
    rw [hmem11, hmem10, hmem9, hmem8, hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]
  have hx16_11 : s11.getReg .x16 = OUT_BASE := by rw [hpres11 .x16 (by decide) (by decide) (by decide) (by decide) (by decide), hx16]
  have hx31_11 : s11.getReg .x31 = I64.ofSignedInt 65536 := by rw [hpres11 .x31 (by decide) (by decide) (by decide) (by decide) (by decide), hx31]
  -- 68..70: SD OUT+8, OUT+80, OUT+88
  have h68 : StepMemC s11 (writeDword s0.mem (OUT_BASE + BitVec.ofNat 64 (8 * 1)) (I64.ofSignedInt x.lum))
      (CODE_BASE + BitVec.ofNat 64 (4 * 69)) { mem := 1 } := by
    apply mk_step_mem hcode11
    have hs := step_SD s11 .x16 .x18 8#12 (fetch_at s11 68 (.SD .x16 .x18 8#12) hcode11 hpc11 rfl (by decide))
      (by rw [hx16_11]; exact out_valid_dword 1 (by decide))
    have ha : BitVec.signExtend 64 8#12 = BitVec.ofNat 64 (8 * 1) := rfl
    rw [hx16_11, ha, hreg11, if_t rfl, hmem11_eq, hpc11, pc_inc 68 (by decide)] at hs; exact hs
  rcases h68 with ⟨s12, hs12, hpc12, hcode12, hmem12, hcost12, hreg12⟩
  have h69 : StepMemC s12 (writeDword s12.mem (OUT_BASE + BitVec.ofNat 64 (8 * 10)) (I64.ofSignedInt x.lum))
      (CODE_BASE + BitVec.ofNat 64 (4 * 70)) { mem := 1 } := by
    apply mk_step_mem hcode12
    have hs := step_SD s12 .x16 .x18 80#12 (fetch_at s12 69 (.SD .x16 .x18 80#12) hcode12 hpc12 rfl (by decide))
      (by rw [hreg12, hx16_11]; exact out_valid_dword 10 (by decide))
    have ha : BitVec.signExtend 64 80#12 = BitVec.ofNat 64 (8 * 10) := rfl
    rw [hreg12, hx16_11, ha, hreg12, hreg11, if_t rfl, hpc12, pc_inc 69 (by decide)] at hs; exact hs
  rcases h69 with ⟨s13, hs13, hpc13, hcode13, hmem13, hcost13, hreg13⟩
  have h70 : StepMemC s13 (writeDword s13.mem (OUT_BASE + BitVec.ofNat 64 (8 * 11)) (I64.ofSignedInt 65536))
      (CODE_BASE + BitVec.ofNat 64 (4 * 71)) { mem := 1 } := by
    apply mk_step_mem hcode13
    have hs := step_SD s13 .x16 .x31 88#12 (fetch_at s13 70 (.SD .x16 .x31 88#12) hcode13 hpc13 rfl (by decide))
      (by rw [hreg13, hreg12, hx16_11]; exact out_valid_dword 11 (by decide))
    have ha : BitVec.signExtend 64 88#12 = BitVec.ofNat 64 (8 * 11) := rfl
    rw [hreg13, hreg12, hx16_11, ha, hreg13, hreg12, hx31_11, hpc13, pc_inc 70 (by decide)] at hs; exact hs
  rcases h70 with ⟨s14, hs14, hpc14, hcode14, hmem14, hcost14, hreg14⟩
  refine ⟨s14,
          stepN_cons hs1 (stepN_cons hs2 (stepN_cons hs3 (stepN_cons hs4 (stepN_cons hs5
          (stepN_cons hs6 (stepN_cons hs7 (stepN_cons hs8 (stepN_cons hs9 (stepN_cons hs10
          (stepN_cons hs11 (stepN_cons hs12 (stepN_cons hs13 (by rw [stepN_one, hs14]))))))))))))),
          hpc14, hcode14, ?_, by rw [hreg14, hreg13, hreg12, hreg11, if_t rfl],
          fun r h28 h5 h6 h7 h18 => by rw [hreg14, hreg13, hreg12, hpres11 r h28 h5 h6 h7 h18],
          ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcost14, hcost13, hcost12, hcost11, hcost10, hcost9, hcost8, hcost7, hcost6, hcost5, hcost4, hcost3, hcost2, hcost1]
    have hca : ∀ a b : CostVec, a + b = ⟨a.alu + b.alu, a.mem + b.mem, a.branch + b.branch, a.mulDiv + b.mulDiv⟩ := fun _ _ => rfl
    simp only [hca]; try (congr 1 <;> omega)
  · intro k _hk
    rw [hmem14, readDword_writeDword_disj _ _ _ _ (out_in_disj 11 k (by decide) _hk),
        hmem13, readDword_writeDword_disj _ _ _ _ (out_in_disj 10 k (by decide) _hk),
        hmem12, readDword_writeDword_disj _ _ _ _ (out_in_disj 1 k (by decide) _hk)]
  · intro j _hj h1 h10 h11
    rw [hmem14, readDword_writeDword_disj _ _ _ _ (out_out_disj 11 j (by decide) _hj h11.symm),
        hmem13, readDword_writeDword_disj _ _ _ _ (out_out_disj 10 j (by decide) _hj h10.symm),
        hmem12, readDword_writeDword_disj _ _ _ _ (out_out_disj 1 j (by decide) _hj h1.symm)]
  · rw [hmem14, readDword_writeDword_disj _ _ _ _ (out_out_disj 11 1 (by decide) (by decide) (by decide)),
        hmem13, readDword_writeDword_disj _ _ _ _ (out_out_disj 10 1 (by decide) (by decide) (by decide)),
        hmem12, readDword_writeDword_same]
  · rw [hmem14, readDword_writeDword_disj _ _ _ _ (out_out_disj 11 10 (by decide) (by decide) (by decide)),
        hmem13, readDword_writeDword_same]
  · rw [hmem14, readDword_writeDword_same]

private theorem phase5_quantize (x : OpticsIn) (hv : x.Valid) (s0 : MachineState)
    (hcode0 : s0.code = loadWords CODE_BASE candidateWords)
    (hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 71))
    (hx10 : s0.getReg .x10 = IN_BASE)
    (hx18 : s0.getReg .x18 = I64.ofSignedInt x.lum)
    (hmemIn : ∀ k (hk : k < 39), readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = x.encodeWords[k]'(by rw [x.encodeWords_length]; exact hk)) :
    ∃ s',
      stepN 25 s0 = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * 96) ∧
      s'.code = loadWords CODE_BASE candidateWords ∧
      s'.mem = s0.mem ∧
      s'.cost = s0.cost + { alu := 20, mem := 5, branch := 0, mulDiv := 0 } ∧
      s'.getReg .x19 = BitVec.ofNat 64 x.clampedBand ∧
      (∀ r, r ≠ .x14 → r ≠ .x19 → r ≠ .x28 → r ≠ .x29 → s'.getReg r = s0.getReg r) := by
  have hlumb := optics_lum_bounds x hv
  have hlumr : I64.inSignedRange x.lum := inSignedRange_of_bounds _ (by omega) (by omega)
  have hge_iff : ∀ t : Int, (!decide (x.lum < t)) = decide (t ≤ x.lum) := fun t => by
    by_cases h : x.lum < t <;> simp [h] <;> omega
  have hult_nat : ∀ (a : Nat) (b : Word), a < 10 →
      BitVec.ult (BitVec.ofNat 64 a) b = decide (a < b.toNat) := by
    intro a b ha; unfold BitVec.ult; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
  have hadd_nat : ∀ a b : Nat, BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := fun a b => by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- 71: LD x14 = bc
  have h71 : StepRegC s0 .x14 x.bc (CODE_BASE + BitVec.ofNat 64 (4 * 72)) { mem := 1 } := by
    apply mk_step_reg hcode0 (by decide)
    have hs := step_LD s0 .x14 .x10 160#12 (fetch_at s0 71 (.LD .x14 .x10 160#12) hcode0 hpc0 rfl (by decide))
      (by rw [hx10]; exact in_valid_dword 20 (by decide))
    have ha : BitVec.signExtend 64 160#12 = BitVec.ofNat 64 (8 * 20) := rfl
    rw [hx10, ha, hmemIn 20 (by decide), hpc0, pc_inc 71 (by decide)] at hs; exact hs
  rcases h71 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
  -- 72..74: th0 -> x19 = g0
  let g0 : Nat := if x.t0 ≤ x.lum then 1 else 0
  let g1 : Nat := if x.t1 ≤ x.lum then 1 else 0
  let g2 : Nat := if x.t2 ≤ x.lum ∧ 2 < x.bc.toNat then 1 else 0
  let g3 : Nat := if x.t3 ≤ x.lum ∧ 3 < x.bc.toNat then 1 else 0
  have h72 : StepRegC s1 .x28 (I64.ofSignedInt x.t0) (CODE_BASE + BitVec.ofNat 64 (4 * 73)) { mem := 1 } := by
    apply mk_step_reg hcode1 (by decide)
    have hs := step_LD s1 .x28 .x10 168#12 (fetch_at s1 72 (.LD .x28 .x10 168#12) hcode1 hpc1 rfl (by decide))
      (by rw [hreg1, if_f (by decide), hx10]; exact in_valid_dword 21 (by decide))
    have ha : BitVec.signExtend 64 168#12 = BitVec.ofNat 64 (8 * 21) := rfl
    rw [hreg1, if_f (by decide), hx10, ha, hmem1, hmemIn 21 (by decide), hpc1, pc_inc 72 (by decide)] at hs; exact hs
  rcases h72 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
  have h73 : StepRegC s2 .x28 (if decide (x.lum < x.t0) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 74)) { alu := 1 } := by
    apply mk_step_reg hcode2 (by decide)
    have hr1 : s2.getReg .x18 = I64.ofSignedInt x.lum := by rw [hreg2, if_f (by decide), hreg1, if_f (by decide), hx18]
    have hr2 : s2.getReg .x28 = I64.ofSignedInt x.t0 := by rw [hreg2, if_t rfl]
    have hs := step_SLT s2 .x28 .x18 .x28 (fetch_at s2 73 (.SLT .x28 .x18 .x28) hcode2 hpc2 rfl (by decide))
    rw [hr1, hr2, ofInt_slt x.lum x.t0 hlumr hv.ht0, hpc2, pc_inc 73 (by decide)] at hs; exact hs
  rcases h73 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
  have h74 : StepRegC s3 .x19 (BitVec.ofNat 64 g0) (CODE_BASE + BitVec.ofNat 64 (4 * 75)) { alu := 1 } := by
    apply mk_step_reg hcode3 (by decide)
    have hs := step_XORI s3 .x19 .x28 1#12 (fetch_at s3 74 (.XORI .x19 .x28 1#12) hcode3 hpc3 rfl (by decide))
    rw [hreg3, if_t rfl, xori_one_bool, hge_iff, hpc3, pc_inc 74 (by decide)] at hs
    have hv0 : (if decide (x.t0 ≤ x.lum) then 1#64 else 0#64) = BitVec.ofNat 64 g0 := by
      dsimp [g0]; by_cases h : x.t0 ≤ x.lum <;> simp [h]
    rw [hv0] at hs; exact hs
  rcases h74 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
  have hx10_4 : s4.getReg .x10 = IN_BASE := by rw [hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx10]
  have hx18_4 : s4.getReg .x18 = I64.ofSignedInt x.lum := by rw [hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx18]
  have hx14_4 : s4.getReg .x14 = x.bc := by rw [hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_t rfl]
  have hmem4_eq : s4.mem = s0.mem := by rw [hmem4, hmem3, hmem2, hmem1]
  -- 75..78: th1 -> x19 = g0 + g1
  have h75 : StepRegC s4 .x28 (I64.ofSignedInt x.t1) (CODE_BASE + BitVec.ofNat 64 (4 * 76)) { mem := 1 } := by
    apply mk_step_reg hcode4 (by decide)
    have hs := step_LD s4 .x28 .x10 176#12 (fetch_at s4 75 (.LD .x28 .x10 176#12) hcode4 hpc4 rfl (by decide))
      (by rw [hx10_4]; exact in_valid_dword 22 (by decide))
    have ha : BitVec.signExtend 64 176#12 = BitVec.ofNat 64 (8 * 22) := rfl
    rw [hx10_4, ha, hmem4_eq, hmemIn 22 (by decide), hpc4, pc_inc 75 (by decide)] at hs; exact hs
  rcases h75 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
  have h76 : StepRegC s5 .x28 (if decide (x.lum < x.t1) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 77)) { alu := 1 } := by
    apply mk_step_reg hcode5 (by decide)
    have hr1 : s5.getReg .x18 = I64.ofSignedInt x.lum := by rw [hreg5, if_f (by decide), hx18_4]
    have hr2 : s5.getReg .x28 = I64.ofSignedInt x.t1 := by rw [hreg5, if_t rfl]
    have hs := step_SLT s5 .x28 .x18 .x28 (fetch_at s5 76 (.SLT .x28 .x18 .x28) hcode5 hpc5 rfl (by decide))
    rw [hr1, hr2, ofInt_slt x.lum x.t1 hlumr hv.ht1, hpc5, pc_inc 76 (by decide)] at hs; exact hs
  rcases h76 with ⟨s6, hs6, hpc6, hcode6, hmem6, hcost6, hreg6⟩
  have h77 : StepRegC s6 .x28 (BitVec.ofNat 64 g1) (CODE_BASE + BitVec.ofNat 64 (4 * 78)) { alu := 1 } := by
    apply mk_step_reg hcode6 (by decide)
    have hs := step_XORI s6 .x28 .x28 1#12 (fetch_at s6 77 (.XORI .x28 .x28 1#12) hcode6 hpc6 rfl (by decide))
    rw [hreg6, if_t rfl, xori_one_bool, hge_iff, hpc6, pc_inc 77 (by decide)] at hs
    have hv1 : (if decide (x.t1 ≤ x.lum) then 1#64 else 0#64) = BitVec.ofNat 64 g1 := by
      dsimp [g1]; by_cases h : x.t1 ≤ x.lum <;> simp [h]
    rw [hv1] at hs; exact hs
  rcases h77 with ⟨s7, hs7, hpc7, hcode7, hmem7, hcost7, hreg7⟩
  have h78 : StepRegC s7 .x19 (BitVec.ofNat 64 (g0 + g1)) (CODE_BASE + BitVec.ofNat 64 (4 * 79)) { alu := 1 } := by
    apply mk_step_reg hcode7 (by decide)
    have hs := step_ADD s7 .x19 .x19 .x28 (fetch_at s7 78 (.ADD .x19 .x19 .x28) hcode7 hpc7 rfl (by decide))
    rw [hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_t rfl,
        hreg7, if_t rfl, hadd_nat, hpc7, pc_inc 78 (by decide)] at hs; exact hs
  rcases h78 with ⟨s8, hs8, hpc8, hcode8, hmem8, hcost8, hreg8⟩
  have hx10_8 : s8.getReg .x10 = IN_BASE := by rw [hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hx10_4]
  have hx18_8 : s8.getReg .x18 = I64.ofSignedInt x.lum := by rw [hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hx18_4]
  have hx14_8 : s8.getReg .x14 = x.bc := by rw [hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hx14_4]
  have hmem8_eq : s8.mem = s0.mem := by rw [hmem8, hmem7, hmem6, hmem5, hmem4_eq]
  -- 79..85: th2 -> x19 = g0 + g1 + g2
  have h79 : StepRegC s8 .x28 (I64.ofSignedInt x.t2) (CODE_BASE + BitVec.ofNat 64 (4 * 80)) { mem := 1 } := by
    apply mk_step_reg hcode8 (by decide)
    have hs := step_LD s8 .x28 .x10 184#12 (fetch_at s8 79 (.LD .x28 .x10 184#12) hcode8 hpc8 rfl (by decide))
      (by rw [hx10_8]; exact in_valid_dword 23 (by decide))
    have ha : BitVec.signExtend 64 184#12 = BitVec.ofNat 64 (8 * 23) := rfl
    rw [hx10_8, ha, hmem8_eq, hmemIn 23 (by decide), hpc8, pc_inc 79 (by decide)] at hs; exact hs
  rcases h79 with ⟨s9, hs9, hpc9, hcode9, hmem9, hcost9, hreg9⟩
  have h80 : StepRegC s9 .x28 (if decide (x.lum < x.t2) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 81)) { alu := 1 } := by
    apply mk_step_reg hcode9 (by decide)
    have hr1 : s9.getReg .x18 = I64.ofSignedInt x.lum := by rw [hreg9, if_f (by decide), hx18_8]
    have hr2 : s9.getReg .x28 = I64.ofSignedInt x.t2 := by rw [hreg9, if_t rfl]
    have hs := step_SLT s9 .x28 .x18 .x28 (fetch_at s9 80 (.SLT .x28 .x18 .x28) hcode9 hpc9 rfl (by decide))
    rw [hr1, hr2, ofInt_slt x.lum x.t2 hlumr hv.ht2, hpc9, pc_inc 80 (by decide)] at hs; exact hs
  rcases h80 with ⟨s10, hs10, hpc10, hcode10, hmem10, hcost10, hreg10⟩
  have h81 : StepRegC s10 .x28 (if decide (x.t2 ≤ x.lum) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 82)) { alu := 1 } := by
    apply mk_step_reg hcode10 (by decide)
    have hs := step_XORI s10 .x28 .x28 1#12 (fetch_at s10 81 (.XORI .x28 .x28 1#12) hcode10 hpc10 rfl (by decide))
    rw [hreg10, if_t rfl, xori_one_bool, hge_iff, hpc10, pc_inc 81 (by decide)] at hs; exact hs
  rcases h81 with ⟨s11, hs11, hpc11, hcode11, hmem11, hcost11, hreg11⟩
  have h82 : StepRegC s11 .x29 (BitVec.ofNat 64 2) (CODE_BASE + BitVec.ofNat 64 (4 * 83)) { alu := 1 } := by
    apply mk_step_reg hcode11 (by decide)
    have hs := step_ADDI s11 .x29 .x0 2#12 (fetch_at s11 82 (.ADDI .x29 .x0 2#12) hcode11 hpc11 rfl (by decide))
    have h2v : BitVec.signExtend 64 2#12 = BitVec.ofNat 64 2 := rfl
    rw [MachineState.getReg_x0, BitVec.zero_add, h2v, hpc11, pc_inc 82 (by decide)] at hs; exact hs
  rcases h82 with ⟨s12, hs12, hpc12, hcode12, hmem12, hcost12, hreg12⟩
  have h83 : StepRegC s12 .x29 (if decide (2 < x.bc.toNat) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 84)) { alu := 1 } := by
    apply mk_step_reg hcode12 (by decide)
    have hr1 : s12.getReg .x29 = BitVec.ofNat 64 2 := by rw [hreg12, if_t rfl]
    have hr2 : s12.getReg .x14 = x.bc := by rw [hreg12, if_f (by decide), hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hx14_8]
    have hs := step_SLTU s12 .x29 .x29 .x14 (fetch_at s12 83 (.SLTU .x29 .x29 .x14) hcode12 hpc12 rfl (by decide))
    rw [hr1, hr2, hult_nat 2 x.bc (by decide), hpc12, pc_inc 83 (by decide)] at hs; exact hs
  rcases h83 with ⟨s13, hs13, hpc13, hcode13, hmem13, hcost13, hreg13⟩
  have h84 : StepRegC s13 .x28 (BitVec.ofNat 64 g2) (CODE_BASE + BitVec.ofNat 64 (4 * 85)) { alu := 1 } := by
    apply mk_step_reg hcode13 (by decide)
    have hs := step_AND s13 .x28 .x28 .x29 (fetch_at s13 84 (.AND .x28 .x28 .x29) hcode13 hpc13 rfl (by decide))
    rw [hreg13, if_f (by decide), hreg12, if_f (by decide), hreg11, if_t rfl, hreg13, if_t rfl, and_bool_word, hpc13, pc_inc 84 (by decide)] at hs
    have hv2 : (if (decide (x.t2 ≤ x.lum) && decide (2 < x.bc.toNat)) then 1#64 else 0#64) = BitVec.ofNat 64 g2 := by
      dsimp [g2]; by_cases ha : x.t2 ≤ x.lum <;> by_cases hb : 2 < x.bc.toNat <;> simp [ha, hb]
    rw [hv2] at hs; exact hs
  rcases h84 with ⟨s14, hs14, hpc14, hcode14, hmem14, hcost14, hreg14⟩
  have h85 : StepRegC s14 .x19 (BitVec.ofNat 64 (g0 + g1 + g2)) (CODE_BASE + BitVec.ofNat 64 (4 * 86)) { alu := 1 } := by
    apply mk_step_reg hcode14 (by decide)
    have hs := step_ADD s14 .x19 .x19 .x28 (fetch_at s14 85 (.ADD .x19 .x19 .x28) hcode14 hpc14 rfl (by decide))
    rw [hreg14, if_f (by decide), hreg13, if_f (by decide), hreg12, if_f (by decide), hreg11, if_f (by decide),
        hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_t rfl,
        hreg14, if_t rfl, hadd_nat, hpc14, pc_inc 85 (by decide)] at hs; exact hs
  rcases h85 with ⟨s15, hs15, hpc15, hcode15, hmem15, hcost15, hreg15⟩
  have hx10_15 : s15.getReg .x10 = IN_BASE := by
    rw [hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, if_f (by decide), hreg12, if_f (by decide),
        hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hx10_8]
  have hx18_15 : s15.getReg .x18 = I64.ofSignedInt x.lum := by
    rw [hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, if_f (by decide), hreg12, if_f (by decide),
        hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hx18_8]
  have hx14_15 : s15.getReg .x14 = x.bc := by
    rw [hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, if_f (by decide), hreg12, if_f (by decide),
        hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hx14_8]
  have hmem15_eq : s15.mem = s0.mem := by rw [hmem15, hmem14, hmem13, hmem12, hmem11, hmem10, hmem9, hmem8_eq]
  -- 86..92: th3 -> x19 = rawBand
  have h86 : StepRegC s15 .x28 (I64.ofSignedInt x.t3) (CODE_BASE + BitVec.ofNat 64 (4 * 87)) { mem := 1 } := by
    apply mk_step_reg hcode15 (by decide)
    have hs := step_LD s15 .x28 .x10 192#12 (fetch_at s15 86 (.LD .x28 .x10 192#12) hcode15 hpc15 rfl (by decide))
      (by rw [hx10_15]; exact in_valid_dword 24 (by decide))
    have ha : BitVec.signExtend 64 192#12 = BitVec.ofNat 64 (8 * 24) := rfl
    rw [hx10_15, ha, hmem15_eq, hmemIn 24 (by decide), hpc15, pc_inc 86 (by decide)] at hs; exact hs
  rcases h86 with ⟨s16, hs16, hpc16, hcode16, hmem16, hcost16, hreg16⟩
  have h87 : StepRegC s16 .x28 (if decide (x.lum < x.t3) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 88)) { alu := 1 } := by
    apply mk_step_reg hcode16 (by decide)
    have hr1 : s16.getReg .x18 = I64.ofSignedInt x.lum := by rw [hreg16, if_f (by decide), hx18_15]
    have hr2 : s16.getReg .x28 = I64.ofSignedInt x.t3 := by rw [hreg16, if_t rfl]
    have hs := step_SLT s16 .x28 .x18 .x28 (fetch_at s16 87 (.SLT .x28 .x18 .x28) hcode16 hpc16 rfl (by decide))
    rw [hr1, hr2, ofInt_slt x.lum x.t3 hlumr hv.ht3, hpc16, pc_inc 87 (by decide)] at hs; exact hs
  rcases h87 with ⟨s17, hs17, hpc17, hcode17, hmem17, hcost17, hreg17⟩
  have h88 : StepRegC s17 .x28 (if decide (x.t3 ≤ x.lum) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 89)) { alu := 1 } := by
    apply mk_step_reg hcode17 (by decide)
    have hs := step_XORI s17 .x28 .x28 1#12 (fetch_at s17 88 (.XORI .x28 .x28 1#12) hcode17 hpc17 rfl (by decide))
    rw [hreg17, if_t rfl, xori_one_bool, hge_iff, hpc17, pc_inc 88 (by decide)] at hs; exact hs
  rcases h88 with ⟨s18, hs18, hpc18, hcode18, hmem18, hcost18, hreg18⟩
  have h89 : StepRegC s18 .x29 (BitVec.ofNat 64 3) (CODE_BASE + BitVec.ofNat 64 (4 * 90)) { alu := 1 } := by
    apply mk_step_reg hcode18 (by decide)
    have hs := step_ADDI s18 .x29 .x0 3#12 (fetch_at s18 89 (.ADDI .x29 .x0 3#12) hcode18 hpc18 rfl (by decide))
    have h3v : BitVec.signExtend 64 3#12 = BitVec.ofNat 64 3 := rfl
    rw [MachineState.getReg_x0, BitVec.zero_add, h3v, hpc18, pc_inc 89 (by decide)] at hs; exact hs
  rcases h89 with ⟨s19, hs19, hpc19, hcode19, hmem19, hcost19, hreg19⟩
  have h90 : StepRegC s19 .x29 (if decide (3 < x.bc.toNat) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 91)) { alu := 1 } := by
    apply mk_step_reg hcode19 (by decide)
    have hr1 : s19.getReg .x29 = BitVec.ofNat 64 3 := by rw [hreg19, if_t rfl]
    have hr2 : s19.getReg .x14 = x.bc := by rw [hreg19, if_f (by decide), hreg18, if_f (by decide), hreg17, if_f (by decide), hreg16, if_f (by decide), hx14_15]
    have hs := step_SLTU s19 .x29 .x29 .x14 (fetch_at s19 90 (.SLTU .x29 .x29 .x14) hcode19 hpc19 rfl (by decide))
    rw [hr1, hr2, hult_nat 3 x.bc (by decide), hpc19, pc_inc 90 (by decide)] at hs; exact hs
  rcases h90 with ⟨s20, hs20, hpc20, hcode20, hmem20, hcost20, hreg20⟩
  have h91 : StepRegC s20 .x28 (BitVec.ofNat 64 g3) (CODE_BASE + BitVec.ofNat 64 (4 * 92)) { alu := 1 } := by
    apply mk_step_reg hcode20 (by decide)
    have hs := step_AND s20 .x28 .x28 .x29 (fetch_at s20 91 (.AND .x28 .x28 .x29) hcode20 hpc20 rfl (by decide))
    rw [hreg20, if_f (by decide), hreg19, if_f (by decide), hreg18, if_t rfl, hreg20, if_t rfl, and_bool_word, hpc20, pc_inc 91 (by decide)] at hs
    have hv3 : (if (decide (x.t3 ≤ x.lum) && decide (3 < x.bc.toNat)) then 1#64 else 0#64) = BitVec.ofNat 64 g3 := by
      dsimp [g3]; by_cases ha : x.t3 ≤ x.lum <;> by_cases hb : 3 < x.bc.toNat <;> simp [ha, hb]
    rw [hv3] at hs; exact hs
  rcases h91 with ⟨s21, hs21, hpc21, hcode21, hmem21, hcost21, hreg21⟩
  have h92 : StepRegC s21 .x19 (BitVec.ofNat 64 x.rawBand) (CODE_BASE + BitVec.ofNat 64 (4 * 93)) { alu := 1 } := by
    apply mk_step_reg hcode21 (by decide)
    have hs := step_ADD s21 .x19 .x19 .x28 (fetch_at s21 92 (.ADD .x19 .x19 .x28) hcode21 hpc21 rfl (by decide))
    rw [hreg21, if_f (by decide), hreg20, if_f (by decide), hreg19, if_f (by decide), hreg18, if_f (by decide),
        hreg17, if_f (by decide), hreg16, if_f (by decide), hreg15, if_t rfl,
        hreg21, if_t rfl, hadd_nat, hpc21, pc_inc 92 (by decide)] at hs; exact hs
  rcases h92 with ⟨s22, hs22, hpc22, hcode22, hmem22, hcost22, hreg22⟩
  -- 93..95: clamp rawBand to clampedBand
  have hrawLe := optics_rawBand_le_bc x hv
  have hbcB := hv.hbc
  have h93 : StepRegC s22 .x28 (if decide (x.rawBand < x.bc.toNat) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 94)) { alu := 1 } := by
    apply mk_step_reg hcode22 (by decide)
    have hr1 : s22.getReg .x19 = BitVec.ofNat 64 x.rawBand := by rw [hreg22, if_t rfl]
    have hr2 : s22.getReg .x14 = x.bc := by
      rw [hreg22, if_f (by decide), hreg21, if_f (by decide), hreg20, if_f (by decide),
          hreg19, if_f (by decide), hreg18, if_f (by decide), hreg17, if_f (by decide), hreg16, if_f (by decide), hx14_15]
    have hs := step_SLTU s22 .x28 .x19 .x14 (fetch_at s22 93 (.SLTU .x28 .x19 .x14) hcode22 hpc22 rfl (by decide))
    rw [hr1, hr2, hult_nat x.rawBand x.bc (by omega), hpc22, pc_inc 93 (by decide)] at hs; exact hs
  rcases h93 with ⟨s23, hs23, hpc23, hcode23, hmem23, hcost23, hreg23⟩
  have h94 : StepRegC s23 .x28 (if decide (x.bc.toNat ≤ x.rawBand) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 95)) { alu := 1 } := by
    apply mk_step_reg hcode23 (by decide)
    have hs := step_XORI s23 .x28 .x28 1#12 (fetch_at s23 94 (.XORI .x28 .x28 1#12) hcode23 hpc23 rfl (by decide))
    have hnot : (!decide (x.rawBand < x.bc.toNat)) = decide (x.bc.toNat ≤ x.rawBand) := by
      by_cases h : x.rawBand < x.bc.toNat <;> simp [h] <;> omega
    rw [hreg23, if_t rfl, xori_one_bool, hnot, hpc23, pc_inc 94 (by decide)] at hs; exact hs
  rcases h94 with ⟨s24, hs24, hpc24, hcode24, hmem24, hcost24, hreg24⟩
  have h95 : StepRegC s24 .x19 (BitVec.ofNat 64 x.clampedBand) (CODE_BASE + BitVec.ofNat 64 (4 * 96)) { alu := 1 } := by
    apply mk_step_reg hcode24 (by decide)
    have hs := step_SUB s24 .x19 .x19 .x28 (fetch_at s24 95 (.SUB .x19 .x19 .x28) hcode24 hpc24 rfl (by decide))
    rw [hreg24, if_f (by decide), hreg23, if_f (by decide), hreg22, if_t rfl, hreg24, if_t rfl, hpc24, pc_inc 95 (by decide)] at hs
    have hsub : BitVec.ofNat 64 x.rawBand - (if decide (x.bc.toNat ≤ x.rawBand) then 1#64 else 0#64) = BitVec.ofNat 64 x.clampedBand := by
      unfold OpticsIn.clampedBand
      by_cases hge : x.bc.toNat ≤ x.rawBand
      · have heq : x.rawBand = x.bc.toNat := by omega
        simp only [hge, decide_true, ↓reduceIte]
        rw [heq]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
    rw [hsub] at hs; exact hs
  rcases h95 with ⟨s25, hs25, hpc25, hcode25, hmem25, hcost25, hreg25⟩
  refine ⟨s25,
          stepN_cons hs1 (stepN_cons hs2 (stepN_cons hs3 (stepN_cons hs4 (stepN_cons hs5
          (stepN_cons hs6 (stepN_cons hs7 (stepN_cons hs8 (stepN_cons hs9 (stepN_cons hs10
          (stepN_cons hs11 (stepN_cons hs12 (stepN_cons hs13 (stepN_cons hs14 (stepN_cons hs15
          (stepN_cons hs16 (stepN_cons hs17 (stepN_cons hs18 (stepN_cons hs19 (stepN_cons hs20
          (stepN_cons hs21 (stepN_cons hs22 (stepN_cons hs23 (stepN_cons hs24 (by rw [stepN_one, hs25])))))))))))))))))))))))),
          hpc25, hcode25,
          by rw [hmem25, hmem24, hmem23, hmem22, hmem21, hmem20, hmem19, hmem18, hmem17, hmem16, hmem15_eq],
          ?_, by rw [hreg25, if_t rfl], ?_⟩
  · rw [hcost25, hcost24, hcost23, hcost22, hcost21, hcost20, hcost19, hcost18, hcost17, hcost16,
        hcost15, hcost14, hcost13, hcost12, hcost11, hcost10, hcost9, hcost8, hcost7, hcost6,
        hcost5, hcost4, hcost3, hcost2, hcost1]
    have hca : ∀ a b : CostVec, a + b = ⟨a.alu + b.alu, a.mem + b.mem, a.branch + b.branch, a.mulDiv + b.mulDiv⟩ := fun _ _ => rfl
    simp only [hca]; try (congr 1 <;> omega)
  · intro r h14 h19 h28 h29
    rw [hreg25, if_f h19, hreg24, if_f h28, hreg23, if_f h28, hreg22, if_f h19, hreg21, if_f h28,
        hreg20, if_f h29, hreg19, if_f h29, hreg18, if_f h28, hreg17, if_f h28, hreg16, if_f h28,
        hreg15, if_f h19, hreg14, if_f h28, hreg13, if_f h29, hreg12, if_f h29, hreg11, if_f h28,
        hreg10, if_f h28, hreg9, if_f h28, hreg8, if_f h19, hreg7, if_f h28, hreg6, if_f h28,
        hreg5, if_f h28, hreg4, if_f h19, hreg3, if_f h28, hreg2, if_f h28, hreg1, if_f h14]

private theorem phase6_hyst (x : OpticsIn) (hv : x.Valid) (s0 : MachineState)
    (hcode0 : s0.code = loadWords CODE_BASE candidateWords)
    (hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 96))
    (hx10 : s0.getReg .x10 = IN_BASE) (hx16 : s0.getReg .x16 = OUT_BASE)
    (hx18 : s0.getReg .x18 = I64.ofSignedInt x.lum)
    (hx19 : s0.getReg .x19 = BitVec.ofNat 64 x.clampedBand)
    (hmemIn : ∀ k (hk : k < 39), readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = x.encodeWords[k]'(by rw [x.encodeWords_length]; exact hk)) :
    ∃ s',
      stepN 15 s0 = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * 111) ∧
      s'.code = loadWords CODE_BASE candidateWords ∧
      s'.cost = s0.cost + { alu := 10, mem := 5, branch := 0, mulDiv := 0 } ∧
      s'.getReg .x21 = BitVec.ofNat 64 x.band ∧
      (∀ r, r ≠ .x20 → r ≠ .x21 → r ≠ .x28 → r ≠ .x29 → s'.getReg r = s0.getReg r) ∧
      (∀ k (_hk : k < 39), readDword s'.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * k))) ∧
      (∀ j (hj : j < 12), j ≠ 0 → j ≠ 9 → readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = readDword s0.mem (OUT_BASE + BitVec.ofNat 64 (8 * j))) ∧
      readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) = BitVec.ofNat 64 x.band ∧
      readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 9)) = BitVec.ofNat 64 x.band := by
  have hlumb := optics_lum_bounds x hv
  have hplb := hv.hpl
  have hhystb := hv.hhyst
  have hlumr : I64.inSignedRange x.lum := inSignedRange_of_bounds _ (by omega) (by omega)
  have hplr : I64.inSignedRange x.pl := inSignedRange_of_bounds _ (by omega) (by omega)
  have hdelr : I64.inSignedRange (x.lum - x.pl) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hndelr : I64.inSignedRange (-(x.lum - x.pl)) := inSignedRange_of_bounds _ (by omega) (by omega)
  have habsB : 0 ≤ Int.ofNat (x.lum - x.pl).natAbs ∧ Int.ofNat (x.lum - x.pl).natAbs ≤ 1048576 := by
    cases hd : x.lum - x.pl with
    | ofNat n =>
      dsimp [Int.natAbs]; change 0 ≤ (n : Int) ∧ (n : Int) ≤ 1048576
      have h' : x.lum - x.pl = (n : Int) := hd; omega
    | negSucc n =>
      dsimp [Int.natAbs]; change 0 ≤ ((n + 1 : Nat) : Int) ∧ ((n + 1 : Nat) : Int) ≤ 1048576
      have h' : x.lum - x.pl = -((n + 1 : Nat) : Int) := hd; omega
  have habsr : I64.inSignedRange (Int.ofNat (x.lum - x.pl).natAbs) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hhystr : I64.inSignedRange x.hyst := inSignedRange_of_bounds _ (by omega) (by omega)
  -- 96: LD x20, x10, 0 (prev_band)
  have h96 : StepRegC s0 .x20 x.pb (CODE_BASE + BitVec.ofNat 64 (4 * 97)) { mem := 1 } := by
    apply mk_step_reg hcode0 (by decide)
    have hs := step_LD s0 .x20 .x10 0#12 (fetch_at s0 96 (.LD .x20 .x10 0#12) hcode0 hpc0 rfl (by decide))
      (by rw [hx10]; exact in_valid_dword 0 (by decide))
    have ha : BitVec.signExtend 64 0#12 = BitVec.ofNat 64 (8 * 0) := rfl
    rw [hx10, ha, hmemIn 0 (by decide), hpc0, pc_inc 96 (by decide)] at hs; exact hs
  rcases h96 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
  -- 97: LD x28, x10, 8 (prev_lum)
  have h97 : StepRegC s1 .x28 (I64.ofSignedInt x.pl) (CODE_BASE + BitVec.ofNat 64 (4 * 98)) { mem := 1 } := by
    apply mk_step_reg hcode1 (by decide)
    have hs := step_LD s1 .x28 .x10 8#12 (fetch_at s1 97 (.LD .x28 .x10 8#12) hcode1 hpc1 rfl (by decide))
      (by rw [hreg1, if_f (by decide), hx10]; exact in_valid_dword 1 (by decide))
    have ha : BitVec.signExtend 64 8#12 = BitVec.ofNat 64 (8 * 1) := rfl
    rw [hreg1, if_f (by decide), hx10, ha, hmem1, hmemIn 1 (by decide), hpc1, pc_inc 97 (by decide)] at hs; exact hs
  rcases h97 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
  -- 98: SUB x28, x18, x28 (delta)
  have h98 : StepRegC s2 .x28 (I64.ofSignedInt (x.lum - x.pl)) (CODE_BASE + BitVec.ofNat 64 (4 * 99)) { alu := 1 } := by
    apply mk_step_reg hcode2 (by decide)
    have hs := step_SUB s2 .x28 .x18 .x28 (fetch_at s2 98 (.SUB .x28 .x18 .x28) hcode2 hpc2 rfl (by decide))
    rw [hreg2, if_f (by decide), hreg1, if_f (by decide), hx18, hreg2, if_t rfl,
        ofInt_sub _ _ hlumr hplr hdelr, hpc2, pc_inc 98 (by decide)] at hs; exact hs
  rcases h98 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
  -- 99..102: abs_delta
  have h99 : StepRegC s3 .x29 (if decide (x.lum - x.pl < 0) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 100)) { alu := 1 } := by
    apply mk_step_reg hcode3 (by decide)
    have hs := step_SLT s3 .x29 .x28 .x0 (fetch_at s3 99 (.SLT .x29 .x28 .x0) hcode3 hpc3 rfl (by decide))
    rw [hreg3, if_t rfl, MachineState.getReg_x0, ← ofInt_zero,
        ofInt_slt (x.lum - x.pl) 0 hdelr (inSignedRange_of_bounds 0 (by decide) (by decide)), hpc3, pc_inc 99 (by decide)] at hs; exact hs
  rcases h99 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
  have h100 : StepRegC s4 .x29 (0#64 - (if decide (x.lum - x.pl < 0) then 1#64 else 0#64)) (CODE_BASE + BitVec.ofNat 64 (4 * 101)) { alu := 1 } := by
    apply mk_step_reg hcode4 (by decide)
    have hs := step_SUB s4 .x29 .x0 .x29 (fetch_at s4 100 (.SUB .x29 .x0 .x29) hcode4 hpc4 rfl (by decide))
    rw [MachineState.getReg_x0, hreg4, if_t rfl, hpc4, pc_inc 100 (by decide)] at hs; exact hs
  rcases h100 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
  have h101 : StepRegC s5 .x28 (I64.ofSignedInt (x.lum - x.pl) ^^^ (0#64 - (if decide (x.lum - x.pl < 0) then 1#64 else 0#64))) (CODE_BASE + BitVec.ofNat 64 (4 * 102)) { alu := 1 } := by
    apply mk_step_reg hcode5 (by decide)
    have hr1 : s5.getReg .x28 = I64.ofSignedInt (x.lum - x.pl) := by rw [hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_t rfl]
    have hr2 : s5.getReg .x29 = 0#64 - (if decide (x.lum - x.pl < 0) then 1#64 else 0#64) := by rw [hreg5, if_t rfl]
    have hs := step_XOR s5 .x28 .x28 .x29 (fetch_at s5 101 (.XOR .x28 .x28 .x29) hcode5 hpc5 rfl (by decide))
    rw [hr1, hr2, hpc5, pc_inc 101 (by decide)] at hs; exact hs
  rcases h101 with ⟨s6, hs6, hpc6, hcode6, hmem6, hcost6, hreg6⟩
  have h102 : StepRegC s6 .x28 (I64.ofSignedInt (Int.ofNat (x.lum - x.pl).natAbs)) (CODE_BASE + BitVec.ofNat 64 (4 * 103)) { alu := 1 } := by
    apply mk_step_reg hcode6 (by decide)
    have hr1 : s6.getReg .x28 = I64.ofSignedInt (x.lum - x.pl) ^^^ (0#64 - (if decide (x.lum - x.pl < 0) then 1#64 else 0#64)) := by rw [hreg6, if_t rfl]
    have hr2 : s6.getReg .x29 = 0#64 - (if decide (x.lum - x.pl < 0) then 1#64 else 0#64) := by rw [hreg6, if_f (by decide), hreg5, if_t rfl]
    have hs := step_SUB s6 .x28 .x28 .x29 (fetch_at s6 102 (.SUB .x28 .x28 .x29) hcode6 hpc6 rfl (by decide))
    rw [hr1, hr2, abs_mask (x.lum - x.pl) hdelr hndelr, hpc6, pc_inc 102 (by decide)] at hs; exact hs
  rcases h102 with ⟨s7, hs7, hpc7, hcode7, hmem7, hcost7, hreg7⟩
  have hx10_7 : s7.getReg .x10 = IN_BASE := by
    rw [hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide),
        hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx10]
  have hmem7_eq : s7.mem = s0.mem := by rw [hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]
  -- 103..108: LD hyst, SLT, mask, branchless select x21 = band
  have h103 : StepRegC s7 .x29 (I64.ofSignedInt x.hyst) (CODE_BASE + BitVec.ofNat 64 (4 * 104)) { mem := 1 } := by
    apply mk_step_reg hcode7 (by decide)
    have hs := step_LD s7 .x29 .x10 304#12 (fetch_at s7 103 (.LD .x29 .x10 304#12) hcode7 hpc7 rfl (by decide))
      (by rw [hx10_7]; exact in_valid_dword 38 (by decide))
    have ha : BitVec.signExtend 64 304#12 = BitVec.ofNat 64 (8 * 38) := rfl
    rw [hx10_7, ha, hmem7_eq, hmemIn 38 (by decide), hpc7, pc_inc 103 (by decide)] at hs; exact hs
  rcases h103 with ⟨s8, hs8, hpc8, hcode8, hmem8, hcost8, hreg8⟩
  have h104 : StepRegC s8 .x28 (if decide (Int.ofNat (x.lum - x.pl).natAbs < x.hyst) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 105)) { alu := 1 } := by
    apply mk_step_reg hcode8 (by decide)
    have hr1 : s8.getReg .x28 = I64.ofSignedInt (Int.ofNat (x.lum - x.pl).natAbs) := by rw [hreg8, if_f (by decide), hreg7, if_t rfl]
    have hr2 : s8.getReg .x29 = I64.ofSignedInt x.hyst := by rw [hreg8, if_t rfl]
    have hs := step_SLT s8 .x28 .x28 .x29 (fetch_at s8 104 (.SLT .x28 .x28 .x29) hcode8 hpc8 rfl (by decide))
    rw [hr1, hr2, ofInt_slt _ _ habsr hhystr, hpc8, pc_inc 104 (by decide)] at hs; exact hs
  rcases h104 with ⟨s9, hs9, hpc9, hcode9, hmem9, hcost9, hreg9⟩
  have h105 : StepRegC s9 .x28 (0#64 - (if decide (Int.ofNat (x.lum - x.pl).natAbs < x.hyst) then 1#64 else 0#64)) (CODE_BASE + BitVec.ofNat 64 (4 * 106)) { alu := 1 } := by
    apply mk_step_reg hcode9 (by decide)
    have hs := step_SUB s9 .x28 .x0 .x28 (fetch_at s9 105 (.SUB .x28 .x0 .x28) hcode9 hpc9 rfl (by decide))
    rw [MachineState.getReg_x0, hreg9, if_t rfl, hpc9, pc_inc 105 (by decide)] at hs; exact hs
  rcases h105 with ⟨s10, hs10, hpc10, hcode10, hmem10, hcost10, hreg10⟩
  have hx19_10 : s10.getReg .x19 = BitVec.ofNat 64 x.clampedBand := by
    rw [hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide),
        hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_f (by decide),
        hreg2, if_f (by decide), hreg1, if_f (by decide), hx19]
  have hx20_10 : s10.getReg .x20 = x.pb := by
    rw [hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide),
        hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_f (by decide),
        hreg2, if_f (by decide), hreg1, if_t rfl]
  have h106 : StepRegC s10 .x21 (x.pb ^^^ BitVec.ofNat 64 x.clampedBand) (CODE_BASE + BitVec.ofNat 64 (4 * 107)) { alu := 1 } := by
    apply mk_step_reg hcode10 (by decide)
    have hs := step_XOR s10 .x21 .x20 .x19 (fetch_at s10 106 (.XOR .x21 .x20 .x19) hcode10 hpc10 rfl (by decide))
    rw [hx20_10, hx19_10, hpc10, pc_inc 106 (by decide)] at hs; exact hs
  rcases h106 with ⟨s11, hs11, hpc11, hcode11, hmem11, hcost11, hreg11⟩
  have h107 : StepRegC s11 .x21 ((x.pb ^^^ BitVec.ofNat 64 x.clampedBand) &&& (0#64 - (if decide (Int.ofNat (x.lum - x.pl).natAbs < x.hyst) then 1#64 else 0#64)))
      (CODE_BASE + BitVec.ofNat 64 (4 * 108)) { alu := 1 } := by
    apply mk_step_reg hcode11 (by decide)
    have hs := step_AND s11 .x21 .x21 .x28 (fetch_at s11 107 (.AND .x21 .x21 .x28) hcode11 hpc11 rfl (by decide))
    rw [hreg11, if_t rfl, hreg11, if_f (by decide), hreg10, if_t rfl, hpc11, pc_inc 107 (by decide)] at hs; exact hs
  rcases h107 with ⟨s12, hs12, hpc12, hcode12, hmem12, hcost12, hreg12⟩
  have h108 : StepRegC s12 .x21 (BitVec.ofNat 64 x.band) (CODE_BASE + BitVec.ofNat 64 (4 * 109)) { alu := 1 } := by
    apply mk_step_reg hcode12 (by decide)
    have hs := step_XOR s12 .x21 .x19 .x21 (fetch_at s12 108 (.XOR .x21 .x19 .x21) hcode12 hpc12 rfl (by decide))
    rw [hreg12, if_f (by decide), hreg11, if_f (by decide), hx19_10, hreg12, if_t rfl,
        select_mask x.pb (BitVec.ofNat 64 x.clampedBand), hpc12, pc_inc 108 (by decide)] at hs
    have hpbEq : BitVec.ofNat 64 x.pb.toNat = x.pb := by simp
    have hbandEq : (if decide (Int.ofNat (x.lum - x.pl).natAbs < x.hyst) = true then x.pb else BitVec.ofNat 64 x.clampedBand) =
        BitVec.ofNat 64 x.band := by
      unfold OpticsIn.band
      by_cases hk : Int.ofNat (x.lum - x.pl).natAbs < x.hyst
      · simp only [hk, decide_true, ↓reduceIte, hpbEq]
      · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hbandEq] at hs; exact hs
  rcases h108 with ⟨s13, hs13, hpc13, hcode13, hmem13, hcost13, hreg13⟩
  have hpres13 : ∀ r, r ≠ .x20 → r ≠ .x21 → r ≠ .x28 → r ≠ .x29 → s13.getReg r = s0.getReg r := by
    intro r h20 h21 h28 h29
    rw [hreg13, if_f h21, hreg12, if_f h21, hreg11, if_f h21, hreg10, if_f h28, hreg9, if_f h28,
        hreg8, if_f h29, hreg7, if_f h28, hreg6, if_f h28, hreg5, if_f h29, hreg4, if_f h29,
        hreg3, if_f h28, hreg2, if_f h28, hreg1, if_f h20]
  have hmem13_eq : s13.mem = s0.mem := by rw [hmem13, hmem12, hmem11, hmem10, hmem9, hmem8, hmem7_eq]
  have hx16_13 : s13.getReg .x16 = OUT_BASE := by rw [hpres13 .x16 (by decide) (by decide) (by decide) (by decide), hx16]
  -- 109..110: SD OUT+0, OUT+72
  have h109 : StepMemC s13 (writeDword s0.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) (BitVec.ofNat 64 x.band))
      (CODE_BASE + BitVec.ofNat 64 (4 * 110)) { mem := 1 } := by
    apply mk_step_mem hcode13
    have hs := step_SD s13 .x16 .x21 0#12 (fetch_at s13 109 (.SD .x16 .x21 0#12) hcode13 hpc13 rfl (by decide))
      (by rw [hx16_13]; exact out_valid_dword 0 (by decide))
    have ha : BitVec.signExtend 64 0#12 = BitVec.ofNat 64 (8 * 0) := rfl
    rw [hx16_13, ha, hreg13, if_t rfl, hmem13_eq, hpc13, pc_inc 109 (by decide)] at hs; exact hs
  rcases h109 with ⟨s14, hs14, hpc14, hcode14, hmem14, hcost14, hreg14⟩
  have h110 : StepMemC s14 (writeDword s14.mem (OUT_BASE + BitVec.ofNat 64 (8 * 9)) (BitVec.ofNat 64 x.band))
      (CODE_BASE + BitVec.ofNat 64 (4 * 111)) { mem := 1 } := by
    apply mk_step_mem hcode14
    have hs := step_SD s14 .x16 .x21 72#12 (fetch_at s14 110 (.SD .x16 .x21 72#12) hcode14 hpc14 rfl (by decide))
      (by rw [hreg14, hx16_13]; exact out_valid_dword 9 (by decide))
    have ha : BitVec.signExtend 64 72#12 = BitVec.ofNat 64 (8 * 9) := rfl
    rw [hreg14, hx16_13, ha, hreg14, hreg13, if_t rfl, hpc14, pc_inc 110 (by decide)] at hs; exact hs
  rcases h110 with ⟨s15, hs15, hpc15, hcode15, hmem15, hcost15, hreg15⟩
  refine ⟨s15,
          stepN_cons hs1 (stepN_cons hs2 (stepN_cons hs3 (stepN_cons hs4 (stepN_cons hs5
          (stepN_cons hs6 (stepN_cons hs7 (stepN_cons hs8 (stepN_cons hs9 (stepN_cons hs10
          (stepN_cons hs11 (stepN_cons hs12 (stepN_cons hs13 (stepN_cons hs14 (by rw [stepN_one, hs15])))))))))))))),
          hpc15, hcode15, ?_, by rw [hreg15, hreg14, hreg13, if_t rfl],
          fun r h20 h21 h28 h29 => by rw [hreg15, hreg14, hpres13 r h20 h21 h28 h29],
          ?_, ?_, ?_, ?_⟩
  · rw [hcost15, hcost14, hcost13, hcost12, hcost11, hcost10, hcost9, hcost8, hcost7, hcost6,
        hcost5, hcost4, hcost3, hcost2, hcost1]
    have hca : ∀ a b : CostVec, a + b = ⟨a.alu + b.alu, a.mem + b.mem, a.branch + b.branch, a.mulDiv + b.mulDiv⟩ := fun _ _ => rfl
    simp only [hca]; try (congr 1 <;> omega)
  · intro k _hk
    rw [hmem15, readDword_writeDword_disj _ _ _ _ (out_in_disj 9 k (by decide) _hk),
        hmem14, readDword_writeDword_disj _ _ _ _ (out_in_disj 0 k (by decide) _hk)]
  · intro j hj h0 h9
    rw [hmem15, readDword_writeDword_disj _ _ _ _ (out_out_disj 9 j (by decide) hj h9.symm),
        hmem14, readDword_writeDword_disj _ _ _ _ (out_out_disj 0 j (by decide) hj h0.symm)]
  · rw [hmem15, readDword_writeDword_disj _ _ _ _ (out_out_disj 9 0 (by decide) (by decide) (by decide)),
        hmem14, readDword_writeDword_same]
  · rw [hmem15, readDword_writeDword_same]

private theorem phase7_pixel_ret (x : OpticsIn) (hv : x.Valid) (s0 : MachineState)
    (hcode0 : s0.code = loadWords CODE_BASE candidateWords)
    (hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 111))
    (hx1 : s0.getReg .x1 = HALT_ADDR) (hx10 : s0.getReg .x10 = IN_BASE) (hx16 : s0.getReg .x16 = OUT_BASE)
    (hx17 : s0.getReg .x17 = (0#64 - (if (!x.isSil) then 1#64 else 0#64)))
    (hx21 : s0.getReg .x21 = BitVec.ofNat 64 x.band)
    (hmemIn : ∀ k (hk : k < 39), readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = x.encodeWords[k]'(by rw [x.encodeWords_length]; exact hk)) :
    ∃ s',
      stepN 19 s0 = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost = s0.cost + { alu := 10, mem := 8, branch := 1, mulDiv := 0 } ∧
      s'.getReg .x12 = 0#64 ∧
      (∀ j (hj : j < 12), j ≠ 2 → j ≠ 6 → j ≠ 7 → j ≠ 8 →
        readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = readDword s0.mem (OUT_BASE + BitVec.ofNat 64 (8 * j))) ∧
      readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 2)) = x.fi + 1#64 ∧
      readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 6)) = I64.ofSignedInt x.pixR ∧
      readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 7)) = I64.ofSignedInt x.pixG ∧
      readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 8)) = I64.ofSignedInt x.pixB := by
  have hblt := (optics_band_lt x hv).2
  -- 111..114: addr = IN_BASE + 24 * band
  have h111 : StepRegC s0 .x28 (BitVec.ofNat 64 (16 * x.band)) (CODE_BASE + BitVec.ofNat 64 (4 * 112)) { alu := 1 } := by
    apply mk_step_reg hcode0 (by decide)
    have hs := step_SLLI s0 .x28 .x21 4#6 (fetch_at s0 111 (.SLLI .x28 .x21 4#6) hcode0 hpc0 rfl (by decide))
    rw [hx21, hpc0, pc_inc 111 (by decide)] at hs
    have hv1 : BitVec.ofNat 64 x.band <<< (4#6 : BitVec 6).toNat = BitVec.ofNat 64 (16 * x.band) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      have hsh : (2 ^ (4 % 2 ^ 6) : Nat) = 16 := rfl
      rw [hsh, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hv1] at hs; exact hs
  rcases h111 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
  have h112 : StepRegC s1 .x29 (BitVec.ofNat 64 (8 * x.band)) (CODE_BASE + BitVec.ofNat 64 (4 * 113)) { alu := 1 } := by
    apply mk_step_reg hcode1 (by decide)
    have hs := step_SLLI s1 .x29 .x21 3#6 (fetch_at s1 112 (.SLLI .x29 .x21 3#6) hcode1 hpc1 rfl (by decide))
    rw [hreg1, if_f (by decide), hx21, hpc1, pc_inc 112 (by decide)] at hs
    have hv1 : BitVec.ofNat 64 x.band <<< (3#6 : BitVec 6).toNat = BitVec.ofNat 64 (8 * x.band) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      have hsh : (2 ^ (3 % 2 ^ 6) : Nat) = 8 := rfl
      rw [hsh, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hv1] at hs; exact hs
  rcases h112 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
  have h113 : StepRegC s2 .x28 (BitVec.ofNat 64 (24 * x.band)) (CODE_BASE + BitVec.ofNat 64 (4 * 114)) { alu := 1 } := by
    apply mk_step_reg hcode2 (by decide)
    have hs := step_ADD s2 .x28 .x28 .x29 (fetch_at s2 113 (.ADD .x28 .x28 .x29) hcode2 hpc2 rfl (by decide))
    rw [hreg2, if_f (by decide), hreg1, if_t rfl, hreg2, if_t rfl, hpc2, pc_inc 113 (by decide)] at hs
    have hv1 : BitVec.ofNat 64 (16 * x.band) + BitVec.ofNat 64 (8 * x.band) = BitVec.ofNat 64 (24 * x.band) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hv1] at hs; exact hs
  rcases h113 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
  have h114 : StepRegC s3 .x28 (IN_BASE + BitVec.ofNat 64 (24 * x.band)) (CODE_BASE + BitVec.ofNat 64 (4 * 115)) { alu := 1 } := by
    apply mk_step_reg hcode3 (by decide)
    have hs := step_ADD s3 .x28 .x10 .x28 (fetch_at s3 114 (.ADD .x28 .x10 .x28) hcode3 hpc3 rfl (by decide))
    rw [hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx10, hreg3, if_t rfl, hpc3, pc_inc 114 (by decide)] at hs; exact hs
  rcases h114 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
  have hpalAddr : ∀ c (imm : BitVec 12), c < 3 → imm.toNat = 200 + 8 * c →
      IN_BASE + BitVec.ofNat 64 (24 * x.band) + BitVec.signExtend 64 imm =
      IN_BASE + BitVec.ofNat 64 (8 * (25 + 3 * x.band + c)) := by
    intro c imm hc himm
    have hs : BitVec.signExtend 64 imm = BitVec.ofNat 64 (200 + 8 * c) := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_signExtend, show min 64 12 = 12 by rfl]
      have h1 : imm.toInt = (200 + 8 * c : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
      have h2 : (BitVec.ofNat 64 (200 + 8 * c)).toInt = (200 + 8 * c : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]; split <;> omega
      rw [h1, h2]
      unfold Int.bmod; dsimp only
      have : ((200 + 8 * c : Nat) : Int) % ((2 ^ 12 : Nat) : Int) = (200 + 8 * c : Int) := by
        have hlt : (200 + 8 * c : Int) < ((2 ^ 12 : Nat) : Int) := by omega
        have hge : 0 ≤ (200 + 8 * c : Int) := by omega
        have heq : ((200 + 8 * c : Nat) : Int) = (200 + 8 * c : Int) := by omega
        rw [heq]; exact Int.emod_eq_of_lt hge hlt
      have heq2 : ((200 + 8 * c : Nat) : Int) = (200 + 8 * c : Int) := by omega
      rw [heq2] at this
      rw [this]; split <;> omega
    rw [hs, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hpalRd : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * (25 + 3 * x.band + 0))) = I64.ofSignedInt (x.palR x.band) ∧
      readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * (25 + 3 * x.band + 1))) = I64.ofSignedInt (x.palG x.band) ∧
      readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * (25 + 3 * x.band + 2))) = I64.ofSignedInt (x.palB x.band) := by
    have hb : x.band = 0 ∨ x.band = 1 ∨ x.band = 2 ∨ x.band = 3 := by omega
    rcases hb with h | h | h | h <;> rw [h]
    · exact ⟨hmemIn 25 (by decide), hmemIn 26 (by decide), hmemIn 27 (by decide)⟩
    · exact ⟨hmemIn 28 (by decide), hmemIn 29 (by decide), hmemIn 30 (by decide)⟩
    · exact ⟨hmemIn 31 (by decide), hmemIn 32 (by decide), hmemIn 33 (by decide)⟩
    · exact ⟨hmemIn 34 (by decide), hmemIn 35 (by decide), hmemIn 36 (by decide)⟩
  have hmem4_eq : s4.mem = s0.mem := by rw [hmem4, hmem3, hmem2, hmem1]
  -- 115..117: LD pal[band].(r,g,b)
  have h115 : StepRegC s4 .x5 (I64.ofSignedInt (x.palR x.band)) (CODE_BASE + BitVec.ofNat 64 (4 * 116)) { mem := 1 } := by
    apply mk_step_reg hcode4 (by decide)
    have hs := step_LD s4 .x5 .x28 200#12 (fetch_at s4 115 (.LD .x5 .x28 200#12) hcode4 hpc4 rfl (by decide))
      (by rw [hreg4, if_t rfl, hpalAddr 0 200#12 (by decide) rfl]; exact in_valid_dword (25 + 3 * x.band + 0) (by omega))
    rw [hreg4, if_t rfl, hpalAddr 0 200#12 (by decide) rfl, hmem4_eq, hpalRd.1, hpc4, pc_inc 115 (by decide)] at hs; exact hs
  rcases h115 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
  have h116 : StepRegC s5 .x6 (I64.ofSignedInt (x.palG x.band)) (CODE_BASE + BitVec.ofNat 64 (4 * 117)) { mem := 1 } := by
    apply mk_step_reg hcode5 (by decide)
    have hs := step_LD s5 .x6 .x28 208#12 (fetch_at s5 116 (.LD .x6 .x28 208#12) hcode5 hpc5 rfl (by decide))
      (by rw [hreg5, if_f (by decide), hreg4, if_t rfl, hpalAddr 1 208#12 (by decide) rfl]; exact in_valid_dword (25 + 3 * x.band + 1) (by omega))
    rw [hreg5, if_f (by decide), hreg4, if_t rfl, hpalAddr 1 208#12 (by decide) rfl, hmem5, hmem4_eq, hpalRd.2.1, hpc5, pc_inc 116 (by decide)] at hs; exact hs
  rcases h116 with ⟨s6, hs6, hpc6, hcode6, hmem6, hcost6, hreg6⟩
  have h117 : StepRegC s6 .x7 (I64.ofSignedInt (x.palB x.band)) (CODE_BASE + BitVec.ofNat 64 (4 * 118)) { mem := 1 } := by
    apply mk_step_reg hcode6 (by decide)
    have hs := step_LD s6 .x7 .x28 216#12 (fetch_at s6 117 (.LD .x7 .x28 216#12) hcode6 hpc6 rfl (by decide))
      (by rw [hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_t rfl, hpalAddr 2 216#12 (by decide) rfl]; exact in_valid_dword (25 + 3 * x.band + 2) (by omega))
    rw [hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_t rfl, hpalAddr 2 216#12 (by decide) rfl, hmem6, hmem5, hmem4_eq, hpalRd.2.2, hpc6, pc_inc 117 (by decide)] at hs; exact hs
  rcases h117 with ⟨s7, hs7, hpc7, hcode7, hmem7, hcost7, hreg7⟩
  have hx17_7 : s7.getReg .x17 = 0#64 - (if (!x.isSil) then 1#64 else 0#64) := by
    rw [hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide),
        hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx17]
  have hpixEq : ∀ v : Int, (if (!x.isSil) = true then I64.ofSignedInt v else 0#64) = I64.ofSignedInt (if x.isSil then 0 else v) := by
    intro v; cases x.isSil <;> rfl
  -- 118..120: AND with mask_not_sil
  have h118 : StepRegC s7 .x5 (I64.ofSignedInt x.pixR) (CODE_BASE + BitVec.ofNat 64 (4 * 119)) { alu := 1 } := by
    apply mk_step_reg hcode7 (by decide)
    have hs := step_AND s7 .x5 .x5 .x17 (fetch_at s7 118 (.AND .x5 .x5 .x17) hcode7 hpc7 rfl (by decide))
    rw [hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_t rfl, hx17_7, and_not_sil_mask, hpixEq, hpc7, pc_inc 118 (by decide)] at hs; exact hs
  rcases h118 with ⟨s8, hs8, hpc8, hcode8, hmem8, hcost8, hreg8⟩
  have h119 : StepRegC s8 .x6 (I64.ofSignedInt x.pixG) (CODE_BASE + BitVec.ofNat 64 (4 * 120)) { alu := 1 } := by
    apply mk_step_reg hcode8 (by decide)
    have hs := step_AND s8 .x6 .x6 .x17 (fetch_at s8 119 (.AND .x6 .x6 .x17) hcode8 hpc8 rfl (by decide))
    rw [hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_t rfl, hreg8, if_f (by decide), hx17_7, and_not_sil_mask, hpixEq, hpc8, pc_inc 119 (by decide)] at hs; exact hs
  rcases h119 with ⟨s9, hs9, hpc9, hcode9, hmem9, hcost9, hreg9⟩
  have h120 : StepRegC s9 .x7 (I64.ofSignedInt x.pixB) (CODE_BASE + BitVec.ofNat 64 (4 * 121)) { alu := 1 } := by
    apply mk_step_reg hcode9 (by decide)
    have hs := step_AND s9 .x7 .x7 .x17 (fetch_at s9 120 (.AND .x7 .x7 .x17) hcode9 hpc9 rfl (by decide))
    rw [hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_t rfl, hreg9, if_f (by decide), hreg8, if_f (by decide), hx17_7, and_not_sil_mask, hpixEq, hpc9, pc_inc 120 (by decide)] at hs; exact hs
  rcases h120 with ⟨s10, hs10, hpc10, hcode10, hmem10, hcost10, hreg10⟩
  have hpres10 : ∀ r, r ≠ .x28 → r ≠ .x29 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s10.getReg r = s0.getReg r := by
    intro r h28 h29 h5 h6 h7
    rw [hreg10, if_f h7, hreg9, if_f h6, hreg8, if_f h5, hreg7, if_f h7, hreg6, if_f h6,
        hreg5, if_f h5, hreg4, if_f h28, hreg3, if_f h28, hreg2, if_f h29, hreg1, if_f h28]
  have hmem10_eq : s10.mem = s0.mem := by rw [hmem10, hmem9, hmem8, hmem7, hmem6, hmem5, hmem4_eq]
  have hx16_10 : s10.getReg .x16 = OUT_BASE := by rw [hpres10 .x16 (by decide) (by decide) (by decide) (by decide) (by decide), hx16]
  have hx10_10 : s10.getReg .x10 = IN_BASE := by rw [hpres10 .x10 (by decide) (by decide) (by decide) (by decide) (by decide), hx10]
  have hx1_10 : s10.getReg .x1 = HALT_ADDR := by rw [hpres10 .x1 (by decide) (by decide) (by decide) (by decide) (by decide), hx1]
  -- 121..123: SD OUT+48, 56, 64
  have h121 : StepMemC s10 (writeDword s0.mem (OUT_BASE + BitVec.ofNat 64 (8 * 6)) (I64.ofSignedInt x.pixR))
      (CODE_BASE + BitVec.ofNat 64 (4 * 122)) { mem := 1 } := by
    apply mk_step_mem hcode10
    have hs := step_SD s10 .x16 .x5 48#12 (fetch_at s10 121 (.SD .x16 .x5 48#12) hcode10 hpc10 rfl (by decide))
      (by rw [hx16_10]; exact out_valid_dword 6 (by decide))
    have ha : BitVec.signExtend 64 48#12 = BitVec.ofNat 64 (8 * 6) := rfl
    rw [hx16_10, ha, hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_t rfl, hmem10_eq, hpc10, pc_inc 121 (by decide)] at hs; exact hs
  rcases h121 with ⟨s11, hs11, hpc11, hcode11, hmem11, hcost11, hreg11⟩
  have h122 : StepMemC s11 (writeDword s11.mem (OUT_BASE + BitVec.ofNat 64 (8 * 7)) (I64.ofSignedInt x.pixG))
      (CODE_BASE + BitVec.ofNat 64 (4 * 123)) { mem := 1 } := by
    apply mk_step_mem hcode11
    have hs := step_SD s11 .x16 .x6 56#12 (fetch_at s11 122 (.SD .x16 .x6 56#12) hcode11 hpc11 rfl (by decide))
      (by rw [hreg11, hx16_10]; exact out_valid_dword 7 (by decide))
    have ha : BitVec.signExtend 64 56#12 = BitVec.ofNat 64 (8 * 7) := rfl
    rw [hreg11, hx16_10, ha, hreg11, hreg10, if_f (by decide), hreg9, if_t rfl, hpc11, pc_inc 122 (by decide)] at hs; exact hs
  rcases h122 with ⟨s12, hs12, hpc12, hcode12, hmem12, hcost12, hreg12⟩
  have h123 : StepMemC s12 (writeDword s12.mem (OUT_BASE + BitVec.ofNat 64 (8 * 8)) (I64.ofSignedInt x.pixB))
      (CODE_BASE + BitVec.ofNat 64 (4 * 124)) { mem := 1 } := by
    apply mk_step_mem hcode12
    have hs := step_SD s12 .x16 .x7 64#12 (fetch_at s12 123 (.SD .x16 .x7 64#12) hcode12 hpc12 rfl (by decide))
      (by rw [hreg12, hreg11, hx16_10]; exact out_valid_dword 8 (by decide))
    have ha : BitVec.signExtend 64 64#12 = BitVec.ofNat 64 (8 * 8) := rfl
    rw [hreg12, hreg11, hx16_10, ha, hreg12, hreg11, hreg10, if_t rfl, hpc12, pc_inc 123 (by decide)] at hs; exact hs
  rcases h123 with ⟨s13, hs13, hpc13, hcode13, hmem13, hcost13, hreg13⟩
  -- 124..126: LD frame_index, ADDI +1, SD OUT+16
  have h124 : StepRegC s13 .x28 x.fi (CODE_BASE + BitVec.ofNat 64 (4 * 125)) { mem := 1 } := by
    apply mk_step_reg hcode13 (by decide)
    have hs := step_LD s13 .x28 .x10 16#12 (fetch_at s13 124 (.LD .x28 .x10 16#12) hcode13 hpc13 rfl (by decide))
      (by rw [hreg13, hreg12, hreg11, hx10_10]; exact in_valid_dword 2 (by decide))
    have ha : BitVec.signExtend 64 16#12 = BitVec.ofNat 64 (8 * 2) := rfl
    rw [hreg13, hreg12, hreg11, hx10_10, ha, hmem13, readDword_writeDword_disj _ _ _ _ (out_in_disj 8 2 (by decide) (by decide)),
        hmem12, readDword_writeDword_disj _ _ _ _ (out_in_disj 7 2 (by decide) (by decide)),
        hmem11, readDword_writeDword_disj _ _ _ _ (out_in_disj 6 2 (by decide) (by decide)),
        hmemIn 2 (by decide), hpc13, pc_inc 124 (by decide)] at hs; exact hs
  rcases h124 with ⟨s14, hs14, hpc14, hcode14, hmem14, hcost14, hreg14⟩
  have h125 : StepRegC s14 .x28 (x.fi + 1#64) (CODE_BASE + BitVec.ofNat 64 (4 * 126)) { alu := 1 } := by
    apply mk_step_reg hcode14 (by decide)
    have hs := step_ADDI s14 .x28 .x28 1#12 (fetch_at s14 125 (.ADDI .x28 .x28 1#12) hcode14 hpc14 rfl (by decide))
    have h1v : BitVec.signExtend 64 1#12 = 1#64 := rfl
    rw [hreg14, if_t rfl, h1v, hpc14, pc_inc 125 (by decide)] at hs; exact hs
  rcases h125 with ⟨s15, hs15, hpc15, hcode15, hmem15, hcost15, hreg15⟩
  have h126 : StepMemC s15 (writeDword s15.mem (OUT_BASE + BitVec.ofNat 64 (8 * 2)) (x.fi + 1#64))
      (CODE_BASE + BitVec.ofNat 64 (4 * 127)) { mem := 1 } := by
    apply mk_step_mem hcode15
    have hs := step_SD s15 .x16 .x28 16#12 (fetch_at s15 126 (.SD .x16 .x28 16#12) hcode15 hpc15 rfl (by decide))
      (by rw [hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, hreg12, hreg11, hx16_10]; exact out_valid_dword 2 (by decide))
    have ha : BitVec.signExtend 64 16#12 = BitVec.ofNat 64 (8 * 2) := rfl
    rw [hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, hreg12, hreg11, hx16_10, ha, hreg15, if_t rfl, hpc15, pc_inc 126 (by decide)] at hs; exact hs
  rcases h126 with ⟨s16, hs16, hpc16, hcode16, hmem16, hcost16, hreg16⟩
  -- 127..129: ADDI x10, x0, 0; ADDI x12, x0, 0; JALR x0, x1, 0
  have h127 : StepRegC s16 .x10 0#64 (CODE_BASE + BitVec.ofNat 64 (4 * 128)) { alu := 1 } := by
    apply mk_step_reg hcode16 (by decide)
    have hs := step_ADDI s16 .x10 .x0 0#12 (fetch_at s16 127 (.ADDI .x10 .x0 0#12) hcode16 hpc16 rfl (by decide))
    rw [MachineState.getReg_x0, BitVec.zero_add, hpc16, pc_inc 127 (by decide)] at hs; exact hs
  rcases h127 with ⟨s17, hs17, hpc17, hcode17, hmem17, hcost17, hreg17⟩
  have h128 : StepRegC s17 .x12 0#64 (CODE_BASE + BitVec.ofNat 64 (4 * 129)) { alu := 1 } := by
    apply mk_step_reg hcode17 (by decide)
    have hs := step_ADDI s17 .x12 .x0 0#12 (fetch_at s17 128 (.ADDI .x12 .x0 0#12) hcode17 hpc17 rfl (by decide))
    rw [MachineState.getReg_x0, BitVec.zero_add, hpc17, pc_inc 128 (by decide)] at hs; exact hs
  rcases h128 with ⟨s18, hs18, hpc18, hcode18, hmem18, hcost18, hreg18⟩
  have hx1_18 : s18.getReg .x1 = HALT_ADDR := by
    rw [hreg18, if_f (by decide), hreg17, if_f (by decide), hreg16, hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, hreg12, hreg11, hx1_10]
  have h129 : StepPCC s18 HALT_ADDR { branch := 1 } := by
    apply mk_step_pc hcode18
    have hs := step_JALR s18 .x0 .x1 0#12 (fetch_at s18 129 (.JALR .x0 .x1 0#12) hcode18 hpc18 rfl (by decide))
      (by rw [hx1_18]; decide)
    rw [hx1_18, MachineState.setReg_x0] at hs
    have htgt : (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR := by decide
    rw [htgt] at hs; exact hs
  rcases h129 with ⟨s19, hs19, hpc19, _, hmem19, hcost19, hreg19⟩
  have hmem19_eq : s19.mem = writeDword s13.mem (OUT_BASE + BitVec.ofNat 64 (8 * 2)) (x.fi + 1#64) := by
    rw [hmem19, hmem18, hmem17, hmem16, hmem15, hmem14]
  refine ⟨s19,
          stepN_cons hs1 (stepN_cons hs2 (stepN_cons hs3 (stepN_cons hs4 (stepN_cons hs5
          (stepN_cons hs6 (stepN_cons hs7 (stepN_cons hs8 (stepN_cons hs9 (stepN_cons hs10
          (stepN_cons hs11 (stepN_cons hs12 (stepN_cons hs13 (stepN_cons hs14 (stepN_cons hs15
          (stepN_cons hs16 (stepN_cons hs17 (stepN_cons hs18 (by rw [stepN_one, hs19])))))))))))))))))),
          hpc19, ?_, (by rw [hreg19, hreg18, if_t rfl]), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcost19, hcost18, hcost17, hcost16, hcost15, hcost14, hcost13, hcost12, hcost11, hcost10, hcost9,
        hcost8, hcost7, hcost6, hcost5, hcost4, hcost3, hcost2, hcost1]
    have hca : ∀ a b : CostVec, a + b = ⟨a.alu + b.alu, a.mem + b.mem, a.branch + b.branch, a.mulDiv + b.mulDiv⟩ := fun _ _ => rfl
    simp only [hca]; try (congr 1 <;> omega)
  · intro j hj h2 h6 h7 h8
    rw [hmem19_eq, readDword_writeDword_disj _ _ _ _ (out_out_disj 2 j (by decide) hj h2.symm),
        hmem13, readDword_writeDword_disj _ _ _ _ (out_out_disj 8 j (by decide) hj h8.symm),
        hmem12, readDword_writeDword_disj _ _ _ _ (out_out_disj 7 j (by decide) hj h7.symm),
        hmem11, readDword_writeDword_disj _ _ _ _ (out_out_disj 6 j (by decide) hj h6.symm)]
  · rw [hmem19_eq, readDword_writeDword_same]
  · rw [hmem19_eq, readDword_writeDword_disj _ _ _ _ (out_out_disj 2 6 (by decide) (by decide) (by decide)),
        hmem13, readDword_writeDword_disj _ _ _ _ (out_out_disj 8 6 (by decide) (by decide) (by decide)),
        hmem12, readDword_writeDword_disj _ _ _ _ (out_out_disj 7 6 (by decide) (by decide) (by decide)),
        hmem11, readDword_writeDword_same]
  · rw [hmem19_eq, readDword_writeDword_disj _ _ _ _ (out_out_disj 2 7 (by decide) (by decide) (by decide)),
        hmem13, readDword_writeDword_disj _ _ _ _ (out_out_disj 8 7 (by decide) (by decide) (by decide)),
        hmem12, readDword_writeDword_same]
  · rw [hmem19_eq, readDword_writeDword_disj _ _ _ _ (out_out_disj 2 8 (by decide) (by decide) (by decide)),
        hmem13, readDword_writeDword_same]

/-! ## 4. Output Decoding (`decodeExtStreamOut`) & Full RV64IM Execution -/

private theorem decMem_u64_gen (fuel : Nat) (m : Word → BitVec 8) (off : Nat)
    (hoff : off < EXT_STREAM_OUT_MAX_WORDS) :
    decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS (fuel + 1) .u64 off =
      some (.u64 (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * off))), off + 1) := by
  unfold decodeExtValFromMemAux
  have h1 : decide (off < EXT_STREAM_OUT_MAX_WORDS) = true := decide_eq_true hoff
  change (if true && decide (off < EXT_STREAM_OUT_MAX_WORDS) then
    some (ExtVal.u64 (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * off))), off + 1) else none) = _
  rw [h1]; rfl

private theorem decMem_fixed65536_gen (fuel : Nat) (m : Word → BitVec 8) (off : Nat)
    (hoff : off < EXT_STREAM_OUT_MAX_WORDS) :
    decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS (fuel + 1) (.fixed 65536) off =
      some (.fixed 65536 (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * off)))), off + 1) := by
  unfold decodeExtValFromMemAux
  have h1 : decide (off < EXT_STREAM_OUT_MAX_WORDS) = true := decide_eq_true hoff
  change (if true && decide (off < EXT_STREAM_OUT_MAX_WORDS) && true then
    some (ExtVal.fixed 65536 (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * off)))), off + 1) else none) = _
  rw [h1]; rfl

private theorem decMem_realEps_gen (fuel : Nat) (m : Word → BitVec 8) (off : Nat)
    (hoff : off + 2 ≤ EXT_STREAM_OUT_MAX_WORDS)
    (hden : 0 < (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 1)))).toNat) :
    decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS (fuel + 1) (.realEps 1 256) off =
      some (.rat (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * off))))
                 (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 1)))).toNat, off + 2) := by
  unfold decodeExtValFromMemAux
  have h1 : decide (off + 2 ≤ EXT_STREAM_OUT_MAX_WORDS) = true := decide_eq_true hoff
  have h2 : decide (0 < (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 1)))).toNat) = true :=
    decide_eq_true hden
  change (if true && decide (off + 2 ≤ EXT_STREAM_OUT_MAX_WORDS) then
    if true && decide (0 < (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 1)))).toNat) then
      some (ExtVal.rat (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * off))))
                      (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 1)))).toNat, off + 2)
    else none else none) = _
  rw [h1, h2]; rfl

private theorem decMem_rgb_gen (fuel : Nat) (m : Word → BitVec 8) (off : Nat)
    (hoff : off + 2 < EXT_STREAM_OUT_MAX_WORDS) :
    decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS (fuel + 2) (.named "SpectrumRGB") off =
      some (rgbVal (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * off))))
                   (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 1)))))
                   (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 2))))),
            off + 3) := by
  change decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS ((fuel + 1) + 1) (.named "SpectrumRGB") off = _
  unfold decodeExtValFromMemAux
  dsimp only [rgbVal]
  have d1 := decMem_fixed65536_gen fuel m off (by omega)
  have d2 := decMem_fixed65536_gen fuel m (off + 1) (by omega)
  have d3 := decMem_fixed65536_gen fuel m (off + 2) (by omega)
  change Option.map (fun (p : List (String × ExtVal) × Nat) => (ExtVal.structVal "SpectrumRGB" p.1, p.2)) _ = _
  apply Option.map_eq_some_iff.mpr
  refine ⟨([("r", .fixed 65536 (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * off))))),
            ("g", .fixed 65536 (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 1)))))),
            ("b", .fixed 65536 (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 2))))))],
           off + 3), ?_, rfl⟩
  generalize decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS (fuel + 1) = f at d1 d2 d3 ⊢
  revert f d1 d2 d3
  refine (fun h => h) (by
    intro f d1 d2 d3
    conv => lhs; whnf
    rw [d1]; dsimp only
    split
    next heq =>
      conv at heq => lhs; whnf
      rw [d2] at heq; dsimp only at heq
      split at heq
      next heq2 =>
        conv at heq2 => lhs; whnf
        rw [d3] at heq2; dsimp only at heq2
        cases heq2
      next _ _ heq2 => cases heq
    next fvs1 fin1 heq =>
      conv at heq => lhs; whnf
      rw [d2] at heq; dsimp only at heq
      split at heq
      next heq2 =>
        conv at heq2 => lhs; whnf
        rw [d3] at heq2; dsimp only at heq2
        cases heq2
      next fvs2 fin2 heq2 =>
        conv at heq2 => lhs; whnf
        rw [d3] at heq2; dsimp only at heq2
        cases heq2; cases heq
        rfl)

private theorem decodeV3ValsFromMem_cons (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (base : Word) (m : Word → BitVec 8) (maxW : Nat) (ty : ExtType) (rest : List ExtType) (off off1 off2 : Nat)
    (v : ExtVal) (vs : List ExtVal)
    (h1 : decodeExtValFromMemAux structs enums base m maxW EXT_TYPE_FUEL ty off = some (v, off1))
    (h2 : decodeExtValsFromMem structs enums base m rest off1 maxW = some (vs, off2)) :
    decodeExtValsFromMem structs enums base m (ty :: rest) off maxW = some (v :: vs, off2) := by
  unfold decodeExtValsFromMem at h2 ⊢
  unfold decodeExtValsFromMem.go
  rw [h1]; dsimp only; rw [h2]

private theorem decodeV3ValsFromMem_nil (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (base : Word) (m : Word → BitVec 8) (maxW : Nat) (off : Nat) :
    decodeExtValsFromMem structs enums base m [] off maxW = some ([], off) := rfl

private theorem decodeV3StreamOut_eq (d : ExtStreamSpec) (s' : MachineState)
    (postSt outs : List ExtVal) (n1 n2 : Nat)
    (h1 : decodeExtValsFromMem d.structs d.enums OUT_BASE s'.mem (d.states.map (·.ty)) 0 EXT_STREAM_OUT_MAX_WORDS = some (postSt, n1))
    (h2 : decodeExtValsFromMem d.structs d.enums OUT_BASE s'.mem (d.outputs.map (·.ty)) n1 EXT_STREAM_OUT_MAX_WORDS = some (outs, n2)) :
    decodeExtStreamOut d s' = some (postSt, outs) := by
  unfold decodeExtStreamOut decodeExtStateFromMem; rw [h1]; dsimp only; rw [h2]

private theorem decodeV3StreamOut_optics (x : OpticsIn) (hv : x.Valid) (s' : MachineState)
    (h0 : readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) = BitVec.ofNat 64 x.band)
    (h1 : readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 1)) = I64.ofSignedInt x.lum)
    (h2 : readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 2)) = x.fi + 1#64)
    (h3 : readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 3)) = I64.ofSignedInt x.radR)
    (h4 : readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 4)) = I64.ofSignedInt x.radG)
    (h5 : readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 5)) = I64.ofSignedInt x.radB)
    (h6 : readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 6)) = I64.ofSignedInt x.pixR)
    (h7 : readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 7)) = I64.ofSignedInt x.pixG)
    (h8 : readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 8)) = I64.ofSignedInt x.pixB)
    (h9 : readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 9)) = BitVec.ofNat 64 x.band)
    (h10 : readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 10)) = I64.ofSignedInt x.lum)
    (h11 : readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 11)) = I64.ofSignedInt 65536) :
    decodeExtStreamOut opticsStreamSpec s' = some (x.postStVals, x.outVals) := by
  obtain ⟨hr, hg, hb⟩ := optics_rad_bounds x hv
  have hl := optics_lum_bounds x hv
  obtain ⟨hpr, hpg, hpb⟩ := optics_pix_bounds x hv
  have tLum : I64.toSignedInt (I64.ofSignedInt x.lum) = x.lum := I64.toSignedInt_ofSignedInt _ (inSignedRange_of_bounds _ (by omega) (by omega))
  have tRadR : I64.toSignedInt (I64.ofSignedInt x.radR) = x.radR := I64.toSignedInt_ofSignedInt _ (inSignedRange_of_bounds _ (by omega) (by omega))
  have tRadG : I64.toSignedInt (I64.ofSignedInt x.radG) = x.radG := I64.toSignedInt_ofSignedInt _ (inSignedRange_of_bounds _ (by omega) (by omega))
  have tRadB : I64.toSignedInt (I64.ofSignedInt x.radB) = x.radB := I64.toSignedInt_ofSignedInt _ (inSignedRange_of_bounds _ (by omega) (by omega))
  have tPixR : I64.toSignedInt (I64.ofSignedInt x.pixR) = x.pixR := I64.toSignedInt_ofSignedInt _ (inSignedRange_of_bounds _ (by omega) (by omega))
  have tPixG : I64.toSignedInt (I64.ofSignedInt x.pixG) = x.pixG := I64.toSignedInt_ofSignedInt _ (inSignedRange_of_bounds _ (by omega) (by omega))
  have tPixB : I64.toSignedInt (I64.ofSignedInt x.pixB) = x.pixB := I64.toSignedInt_ofSignedInt _ (inSignedRange_of_bounds _ (by omega) (by omega))
  have hden : (I64.ofSignedInt 65536).toNat = 65536 := by decide
  have hstTys : opticsStreamSpec.states.map (·.ty) = [.u64, .fixed 65536, .u64] := rfl
  have houtTys : opticsStreamSpec.outputs.map (·.ty) = [.named "SpectrumRGB", .named "SpectrumRGB", .u64, .realEps 1 256] := rfl
  have he : opticsStreamSpec.enums = [] := rfl
  have hfuel1 : EXT_TYPE_FUEL = 31 + 1 := rfl
  have hfuel2 : EXT_TYPE_FUEL = 30 + 2 := rfl
  have hd0 : decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE s'.mem EXT_STREAM_OUT_MAX_WORDS EXT_TYPE_FUEL .u64 0 =
      some (.u64 (BitVec.ofNat 64 x.band), 1) := by
    rw [hfuel1, decMem_u64_gen 31 s'.mem 0 (by decide), h0]
  have hd1 : decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE s'.mem EXT_STREAM_OUT_MAX_WORDS EXT_TYPE_FUEL (.fixed 65536) 1 =
      some (.fixed 65536 x.lum, 2) := by
    rw [hfuel1, decMem_fixed65536_gen 31 s'.mem 1 (by decide), h1, tLum]
  have hd2 : decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE s'.mem EXT_STREAM_OUT_MAX_WORDS EXT_TYPE_FUEL .u64 2 =
      some (.u64 (x.fi + 1#64), 3) := by
    rw [hfuel1, decMem_u64_gen 31 s'.mem 2 (by decide), h2]
  have hdSt : decodeExtValsFromMem opticsStreamSpec.structs [] OUT_BASE s'.mem [.u64, .fixed 65536, .u64] 0 EXT_STREAM_OUT_MAX_WORDS =
      some (x.postStVals, 3) :=
    decodeV3ValsFromMem_cons _ _ _ _ _ _ _ _ _ _ _ _ hd0
      (decodeV3ValsFromMem_cons _ _ _ _ _ _ _ _ _ _ _ _ hd1
        (decodeV3ValsFromMem_cons _ _ _ _ _ _ _ _ _ _ _ _ hd2 (decodeV3ValsFromMem_nil _ _ _ _ _ 3)))
  have hdRad : decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE s'.mem EXT_STREAM_OUT_MAX_WORDS EXT_TYPE_FUEL (.named "SpectrumRGB") 3 =
      some (rgbVal x.radR x.radG x.radB, 6) := by
    rw [hfuel2, decMem_rgb_gen 30 s'.mem 3 (by decide)]
    have e1 : 3 + 1 = 4 := rfl
    have e2 : 3 + 2 = 5 := rfl
    rw [e1, e2, h3, h4, h5, tRadR, tRadG, tRadB]
  have hdPix : decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE s'.mem EXT_STREAM_OUT_MAX_WORDS EXT_TYPE_FUEL (.named "SpectrumRGB") 6 =
      some (rgbVal x.pixR x.pixG x.pixB, 9) := by
    rw [hfuel2, decMem_rgb_gen 30 s'.mem 6 (by decide)]
    have e1 : 6 + 1 = 7 := rfl
    have e2 : 6 + 2 = 8 := rfl
    rw [e1, e2, h6, h7, h8, tPixR, tPixG, tPixB]
  have hdBand : decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE s'.mem EXT_STREAM_OUT_MAX_WORDS EXT_TYPE_FUEL .u64 9 =
      some (.u64 (BitVec.ofNat 64 x.band), 10) := by
    rw [hfuel1, decMem_u64_gen 31 s'.mem 9 (by decide), h9]
  have hdReal : decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE s'.mem EXT_STREAM_OUT_MAX_WORDS EXT_TYPE_FUEL (.realEps 1 256) 10 =
      some (.rat x.lum 65536, 12) := by
    rw [hfuel1]
    have e1 : 10 + 1 = 11 := rfl
    rw [decMem_realEps_gen 31 s'.mem 10 (by decide) (by rw [e1, h11, hden]; decide), e1, h10, h11, tLum, hden]
  have hdOut : decodeExtValsFromMem opticsStreamSpec.structs [] OUT_BASE s'.mem
      [.named "SpectrumRGB", .named "SpectrumRGB", .u64, .realEps 1 256] 3 EXT_STREAM_OUT_MAX_WORDS = some (x.outVals, 12) :=
    decodeV3ValsFromMem_cons _ _ _ _ _ _ _ _ _ _ _ _ hdRad
      (decodeV3ValsFromMem_cons _ _ _ _ _ _ _ _ _ _ _ _ hdPix
        (decodeV3ValsFromMem_cons _ _ _ _ _ _ _ _ _ _ _ _ hdBand
          (decodeV3ValsFromMem_cons _ _ _ _ _ _ _ _ _ _ _ _ hdReal (decodeV3ValsFromMem_nil _ _ _ _ _ 12))))
  exact decodeV3StreamOut_eq opticsStreamSpec s' x.postStVals x.outVals 3 12
    (by rw [hstTys, he]; exact hdSt)
    (by rw [houtTys, he]; exact hdOut)

private theorem readDword_writeEntropyWords_in (tape : EntropyTape) (m : Word → BitVec 8)
    (k : Nat) (hk : k < 39) :
    readDword (SpecBridge.writeEntropyWords SpecBridge.ENTROPY_BASE tape 16 m)
      (IN_BASE + BitVec.ofNat 64 (8 * k)) =
    readDword m (IN_BASE + BitVec.ofNat 64 (8 * k)) := by
  have hbyte : ∀ j : Nat, j < 8 →
      SpecBridge.writeEntropyWords SpecBridge.ENTROPY_BASE tape 16 m
        (IN_BASE + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j) =
      m (IN_BASE + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j) := by
    intro j hj
    apply SpecBridge.writeEntropyWords_preserves_outside
    unfold inAddrRange
    have hi : IN_BASE.toNat = 0x40000000 := rfl
    have he : SpecBridge.ENTROPY_BASE.toNat = 0x40014000 := rfl
    simp only [decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat, hi, he]
    omega
  have h0 : SpecBridge.writeEntropyWords SpecBridge.ENTROPY_BASE tape 16 m (IN_BASE + BitVec.ofNat 64 (8 * k)) =
      m (IN_BASE + BitVec.ofNat 64 (8 * k)) := by
    have hb := hbyte 0 (by decide)
    simpa using hb
  unfold readDword
  rw [h0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
      hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]

private theorem optics_rv64_exec (x : OpticsIn) (hv : x.Valid) (tape : EntropyTape) :
    ∃ s',
      stepN 130 (initExtStreamState opticsStreamSpec candidateWords x.stVals x.inVals (some tape)) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval (extStreamInputSize opticsStreamSpec x.inVals)) ∧
      s'.getReg .x12 = 0#64 ∧
      decodeExtStreamOut opticsStreamSpec s' = some (x.postStVals, x.outVals) := by
  let s0 := initExtStreamState opticsStreamSpec candidateWords x.stVals x.inVals (some tape)
  have hcode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
  have hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 0) := rfl
  have hx1_0 : s0.getReg .x1 = HALT_ADDR := rfl
  have hx10_0 : s0.getReg .x10 = IN_BASE := rfl
  have hx16_0 : s0.getReg .x16 = OUT_BASE := rfl
  have hmem0 : ∀ k (hk : k < 39), readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = x.encodeWords[k]'(by rw [x.encodeWords_length]; exact hk) := by
    intro k hk
    change readDword (SpecBridge.writeEntropyWords SpecBridge.ENTROPY_BASE tape 16 (initMemWords IN_BASE x.encodeWords))
      (IN_BASE + BitVec.ofNat 64 (8 * k)) = _
    rw [readDword_writeEntropyWords_in tape _ k hk]
    exact readDword_initMemWords_in x.encodeWords x.encodeWords_length k hk
  have hcost0 : s0.cost = CostVec.zero := rfl
  obtain ⟨s1, hr1, hpc1, hcode1, hmem1, hcost1, hx31_1, hx30_1, hx5_1, hx6_1, hx7_1, hx12_1, hx1_1, hx10_1, hx16_1⟩ :=
    phase1_ndotl x hv s0 hcode0 hpc0 hx10_0 hmem0
  obtain ⟨s2, hr2, hpc2, hcode2, hmem2, hcost2, hx17_2, hreg2⟩ :=
    phase2_ndotv x hv s1 hcode1 hpc1 hx5_1 hx6_1 hx7_1 hx10_1 hx31_1 (by intro k hk; rw [hmem1]; exact hmem0 k hk)
  obtain ⟨s3, hr3, hpc3, hcode3, hcost3, hx5_3, hx6_3, hx7_3, hreg3, hmemIn3, hradR3, hradG3, hradB3⟩ :=
    phase3_lambert x hv s2 hcode2 hpc2
      (by rw [hreg2 .x10 (by decide) (by decide) (by decide) (by decide) (by decide), hx10_1])
      (by rw [hreg2 .x16 (by decide) (by decide) (by decide) (by decide) (by decide), hx16_1, hx16_0])
      (by rw [hreg2 .x12 (by decide) (by decide) (by decide) (by decide) (by decide), hx12_1])
      (by rw [hreg2 .x31 (by decide) (by decide) (by decide) (by decide) (by decide), hx31_1])
      (by intro k hk; rw [hmem2, hmem1]; exact hmem0 k hk)
  obtain ⟨s4, hr4, hpc4, hcode4, hcost4, hx18_4, hreg4, hmemIn4, hmemOut4, hlum4, hlumN4, hlumD4⟩ :=
    phase4_lum x hv s3 hcode3 hpc3 hx5_3 hx6_3 hx7_3
      (by rw [hreg3 .x16 (by decide) (by decide) (by decide) (by decide), hreg2 .x16 (by decide) (by decide) (by decide) (by decide) (by decide), hx16_1, hx16_0])
      (by rw [hreg3 .x30 (by decide) (by decide) (by decide) (by decide), hreg2 .x30 (by decide) (by decide) (by decide) (by decide) (by decide), hx30_1])
      (by rw [hreg3 .x31 (by decide) (by decide) (by decide) (by decide), hreg2 .x31 (by decide) (by decide) (by decide) (by decide) (by decide), hx31_1])
  have hmemIn4' : ∀ k (hk : k < 39), readDword s4.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = x.encodeWords[k]'(by rw [x.encodeWords_length]; exact hk) :=
    fun k hk => (hmemIn4 k hk).trans (hmemIn3 k hk)
  obtain ⟨s5, hr5, hpc5, hcode5, hmem5, hcost5, hx19_5, hreg5⟩ :=
    phase5_quantize x hv s4 hcode4 hpc4
      (by rw [hreg4 .x10 (by decide) (by decide) (by decide) (by decide) (by decide), hreg3 .x10 (by decide) (by decide) (by decide) (by decide), hreg2 .x10 (by decide) (by decide) (by decide) (by decide) (by decide), hx10_1])
      hx18_4 hmemIn4'
  obtain ⟨s6, hr6, hpc6, hcode6, hcost6, hx21_6, hreg6, hmemIn6, hmemOut6, hpb6, hband6⟩ :=
    phase6_hyst x hv s5 hcode5 hpc5
      (by rw [hreg5 .x10 (by decide) (by decide) (by decide) (by decide), hreg4 .x10 (by decide) (by decide) (by decide) (by decide) (by decide), hreg3 .x10 (by decide) (by decide) (by decide) (by decide), hreg2 .x10 (by decide) (by decide) (by decide) (by decide) (by decide), hx10_1])
      (by rw [hreg5 .x16 (by decide) (by decide) (by decide) (by decide), hreg4 .x16 (by decide) (by decide) (by decide) (by decide) (by decide), hreg3 .x16 (by decide) (by decide) (by decide) (by decide), hreg2 .x16 (by decide) (by decide) (by decide) (by decide) (by decide), hx16_1, hx16_0])
      (by rw [hreg5 .x18 (by decide) (by decide) (by decide) (by decide), hx18_4])
      hx19_5 (fun k hk => by rw [hmem5]; exact hmemIn4' k hk)
  obtain ⟨s7, hr7, hpc7, hcost7, hx12_7, hmemOut7, hfi7, hpixR7, hpixG7, hpixB7⟩ :=
    phase7_pixel_ret x hv s6 hcode6 hpc6
      (by rw [hreg6 .x1 (by decide) (by decide) (by decide) (by decide), hreg5 .x1 (by decide) (by decide) (by decide) (by decide), hreg4 .x1 (by decide) (by decide) (by decide) (by decide) (by decide), hreg3 .x1 (by decide) (by decide) (by decide) (by decide), hreg2 .x1 (by decide) (by decide) (by decide) (by decide) (by decide), hx1_1, hx1_0])
      (by rw [hreg6 .x10 (by decide) (by decide) (by decide) (by decide), hreg5 .x10 (by decide) (by decide) (by decide) (by decide), hreg4 .x10 (by decide) (by decide) (by decide) (by decide) (by decide), hreg3 .x10 (by decide) (by decide) (by decide) (by decide), hreg2 .x10 (by decide) (by decide) (by decide) (by decide) (by decide), hx10_1])
      (by rw [hreg6 .x16 (by decide) (by decide) (by decide) (by decide), hreg5 .x16 (by decide) (by decide) (by decide) (by decide), hreg4 .x16 (by decide) (by decide) (by decide) (by decide) (by decide), hreg3 .x16 (by decide) (by decide) (by decide) (by decide), hreg2 .x16 (by decide) (by decide) (by decide) (by decide) (by decide), hx16_1, hx16_0])
      (by rw [hreg6 .x17 (by decide) (by decide) (by decide) (by decide), hreg5 .x17 (by decide) (by decide) (by decide) (by decide), hreg4 .x17 (by decide) (by decide) (by decide) (by decide) (by decide), hreg3 .x17 (by decide) (by decide) (by decide) (by decide), hx17_2])
      hx21_6 (fun k hk => by rw [hmemIn6 k hk, hmem5]; exact hmemIn4' k hk)
  refine ⟨s7, ?_, hpc7, ?_, hx12_7, ?_⟩
  · exact stepN_add (stepN_add (stepN_add (stepN_add (stepN_add (stepN_add hr1 hr2) hr3) hr4) hr5) hr6) hr7
  · rw [hcost7, hcost6, hcost5, hcost4, hcost3, hcost2, hcost1, hcost0]
    have hsz : extStreamInputSize opticsStreamSpec x.inVals = 1 := rfl
    rw [hsz]
    unfold CostVec.le
    exact ⟨by decide, by decide, by decide, by decide⟩
  · apply decodeV3StreamOut_optics x hv s7
    · rw [hmemOut7 0 (by decide) (by decide) (by decide) (by decide) (by decide), hpb6]
    · rw [hmemOut7 1 (by decide) (by decide) (by decide) (by decide) (by decide), hmemOut6 1 (by decide) (by decide) (by decide), hmem5, hlum4]
    · exact hfi7
    · rw [hmemOut7 3 (by decide) (by decide) (by decide) (by decide) (by decide), hmemOut6 3 (by decide) (by decide) (by decide), hmem5, hmemOut4 3 (by decide) (by decide) (by decide) (by decide), hradR3]
    · rw [hmemOut7 4 (by decide) (by decide) (by decide) (by decide) (by decide), hmemOut6 4 (by decide) (by decide) (by decide), hmem5, hmemOut4 4 (by decide) (by decide) (by decide) (by decide), hradG3]
    · rw [hmemOut7 5 (by decide) (by decide) (by decide) (by decide) (by decide), hmemOut6 5 (by decide) (by decide) (by decide), hmem5, hmemOut4 5 (by decide) (by decide) (by decide) (by decide), hradB3]
    · exact hpixR7
    · exact hpixG7
    · exact hpixB7
    · rw [hmemOut7 9 (by decide) (by decide) (by decide) (by decide) (by decide), hband6]
    · rw [hmemOut7 10 (by decide) (by decide) (by decide) (by decide) (by decide), hmemOut6 10 (by decide) (by decide) (by decide), hmem5, hlumN4]
    · rw [hmemOut7 11 (by decide) (by decide) (by decide) (by decide) (by decide), hmemOut6 11 (by decide) (by decide) (by decide), hmem5, hlumD4]

/-! ## 5. Domain Unpacking, Stream Step Validity, & Top-Level Theorems -/

private theorem evalV3Expr_letIn (f : Nat) (env : ExtEnv) (name : String) (e1 e2 : ExtExpr) (v1 v2 : ExtVal)
    (hne : v1 ≠ .err) (h1 : evalExtExpr f env e1 = v1) (h2 : evalExtExpr f (env.bind name v1) e2 = v2) :
    evalExtExpr (f + 1) env (.letIn name e1 e2) = v2 := by
  unfold evalExtExpr; rw [h1]
  cases v1 with
  | err => exact False.elim (hne rfl)
  | _ => exact h2

private theorem evalV3Expr_and (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr) (b1 b2 : Bool)
    (h1 : evalExtExpr f env e1 = .bool b1) (h2 : evalExtExpr f env e2 = .bool b2) :
    evalExtExpr (f + 1) env (.binOp .and e1 e2) = .bool (b1 && b2) := by
  unfold evalExtExpr; rw [h1]
  cases b1 with
  | false => rfl
  | true => rw [h2]; rfl

private theorem evalV3Expr_and_false_l (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr)
    (h1 : evalExtExpr f env e1 = .bool false) :
    evalExtExpr (f + 1) env (.binOp .and e1 e2) = .bool false := by
  unfold evalExtExpr; rw [h1]

private theorem evalV3Expr_ite (f : Nat) (env : ExtEnv) (c t e : ExtExpr) (b : Bool)
    (hc : evalExtExpr f env c = .bool b) :
    evalExtExpr (f + 1) env (.ite c t e) = if b then evalExtExpr f env t else evalExtExpr f env e := by
  cases b <;>
    (change (match evalExtExpr f env c with
      | ExtVal.bool true => evalExtExpr f env t
      | ExtVal.bool false => evalExtExpr f env e
      | _ => ExtVal.err) = _; rw [hc]; rfl)

private theorem evalV3Expr_eq_u64 (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr) (a b : Word)
    (h1 : evalExtExpr f env e1 = .u64 a) (h2 : evalExtExpr f env e2 = .u64 b) :
    evalExtExpr (f + 1) env (.binOp .eq e1 e2) = .bool (a == b) := by
  change (match extValEqAux 32 (evalExtExpr f env e1) (evalExtExpr f env e2) with
    | some x => ExtVal.bool x | none => ExtVal.err) = _
  rw [h1, h2]; simp only [extValEqAux]

private theorem evalV3Expr_eq_fixed65536 (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr) (a b : Int) (s2 : Nat)
    (hs : s2 = 65536 ∨ s2 = 0)
    (h1 : evalExtExpr f env e1 = .fixed 65536 a) (h2 : evalExtExpr f env e2 = .fixed s2 b) :
    evalExtExpr (f + 1) env (.binOp .eq e1 e2) = .bool (a == b) := by
  change (match extValEqAux 32 (evalExtExpr f env e1) (evalExtExpr f env e2) with
    | some x => ExtVal.bool x | none => ExtVal.err) = _
  rw [h1, h2]; rcases hs with rfl | rfl <;> (simp only [extValEqAux]; rfl)

private theorem evalV3Expr_implies_true (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr) (b1 : Bool)
    (h1 : evalExtExpr f env e1 = .bool b1) (h2 : b1 = true → evalExtExpr f env e2 = .bool true) :
    evalExtExpr (f + 1) env (.binOp .implies e1 e2) = .bool true := by
  unfold evalExtExpr; rw [h1]
  cases b1 with
  | false => rfl
  | true => rw [h2 rfl]

private theorem evalV3Expr_and_eq_true (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr)
    (h : evalExtExpr (f + 1) env (.binOp .and e1 e2) = .bool true) :
    evalExtExpr f env e1 = .bool true ∧ evalExtExpr f env e2 = .bool true := by
  unfold evalExtExpr at h
  cases h1 : evalExtExpr f env e1 with
  | bool b1 =>
    rw [h1] at h
    cases b1 with
    | false => cases h
    | true =>
      dsimp only at h
      cases h2 : evalExtExpr f env e2 with
      | bool b2 => rw [h2] at h; cases h; exact ⟨rfl, rfl⟩
      | _ => rw [h2] at h; cases h
  | _ => rw [h1] at h; cases h

private theorem ofNat_lt_ofNat (a b : Nat) : Int.ofNat a < Int.ofNat b ↔ a < b := Int.ofNat_lt
private theorem ofNat_le_ofNat (a b : Nat) : Int.ofNat a ≤ Int.ofNat b ↔ a ≤ b := Int.ofNat_le

private theorem evalV3Expr_forall4_bool (f : Nat) (env : ExtEnv) (v : String) (body : ExtExpr)
    (b0 b1 b2 b3 : Bool)
    (h0 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 0))) body = .bool b0)
    (h1 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 1))) body = .bool b1)
    (h2 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 2))) body = .bool b2)
    (h3 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 3))) body = .bool b3) :
    evalExtExpr (f + 2) env (.forallRange v (.u64Lit 0#64) (.u64Lit 4#64) body) =
      .bool (b0 && b1 && b2 && b3) := by
  change evalExtExpr ((f + 1) + 1) env (.forallRange v (.u64Lit 0#64) (.u64Lit 4#64) body) = _
  unfold evalExtExpr
  have hlo : evalExtExpr (f + 1) env (.u64Lit 0#64) = .u64 0#64 := rfl
  have hhi : evalExtExpr (f + 1) env (.u64Lit 4#64) = .u64 4#64 := rfl
  rw [hlo, hhi]
  have hn0 : extValToNat? (.u64 0#64) = some 0 := rfl
  have hn4 : extValToNat? (.u64 4#64) = some 4 := rfl
  rw [hn0, hn4]; dsimp only
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 0 = .bool b0 at h0
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 1 = .bool b1 at h1
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 2 = .bool b2 at h2
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 3 = .bool b3 at h3
  generalize (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) = g at h0 h1 h2 h3 ⊢
  clear hlo hhi hn0 hn4
  revert h0 h1 h2 h3
  revert g
  refine (fun h => h) (by
    intro g h0 h1 h2 h3
    conv => lhs; whnf
    rw [h0]; cases b0
    · rfl
    · dsimp only; conv => lhs; whnf
      rw [h1]; cases b1
      · rfl
      · dsimp only; conv => lhs; whnf
        rw [h2]; cases b2
        · rfl
        · dsimp only; conv => lhs; whnf
          rw [h3]; cases b3
          · rfl
          · dsimp only; conv => lhs; whnf
            rfl)

private theorem evalV3Expr_implies_bool (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr) (b1 b2 : Bool)
    (h1 : evalExtExpr f env e1 = .bool b1) (h2 : b1 = true → evalExtExpr f env e2 = .bool b2) :
    evalExtExpr (f + 1) env (.binOp .implies e1 e2) = .bool (!b1 || b2) := by
  unfold evalExtExpr; rw [h1]
  cases b1 with
  | false => rfl
  | true => rw [h2 rfl]; rfl

private theorem eval_dot3 (f : Nat) (env : ExtEnv) (ea eb : ExtExpr) (ax ay az bx by_ bz : Int)
    (hdefs : env.defs = opticsStreamSpec.defs)
    (hstructs : env.structs = opticsStreamSpec.structs)
    (henums : env.enums = [])
    (ha : evalExtExpr (f + 5) env ea = vec3Val ax ay az)
    (hb : evalExtExpr (f + 5) env eb = vec3Val bx by_ bz) :
    evalExtExpr (f + 6) env (.call "dot3" [ea, eb]) =
      .fixed 65536 ((ax * bx).tdiv 65536 + (ay * by_).tdiv 65536 + (az * bz).tdiv 65536) := by
  rcases env with ⟨locs, vars, oldVars, defs, structs, enums, te, cr, rf, ri, hk⟩
  dsimp only at hdefs hstructs henums; subst hdefs; subst hstructs; subst henums
  change evalExtExpr ((f + 5) + 1) _ (.call "dot3" [ea, eb]) = _
  conv => lhs; whnf
  conv => lhs; arg 2; whnf; dsimp only
  rw [ha]; dsimp only
  conv => lhs; arg 2; whnf; arg 2; whnf; dsimp only
  rw [hb]; dsimp only
  conv => lhs; arg 2; arg 2; whnf; dsimp only
  conv => lhs; arg 2; whnf; dsimp only
  rfl

private theorem eval_clamp_nonneg (f : Nat) (env : ExtEnv) (ev : ExtExpr) (r : Int)
    (hdefs : env.defs = opticsStreamSpec.defs)
    (hstructs : env.structs = opticsStreamSpec.structs)
    (henums : env.enums = [])
    (hv : evalExtExpr (f + 4) env ev = .fixed 65536 r) :
    evalExtExpr (f + 5) env (.call "clamp_nonneg" [ev]) =
      .fixed 65536 (if r < 0 then 0 else r) := by
  rcases env with ⟨locs, vars, oldVars, defs, structs, enums, te, cr, rf, ri, hk⟩
  dsimp only at hdefs hstructs henums; subst hdefs; subst hstructs; subst henums
  change evalExtExpr ((f + 4) + 1) _ (.call "clamp_nonneg" [ev]) = _
  conv => lhs; whnf
  conv => lhs; arg 2; whnf; dsimp only
  rw [hv]; dsimp only
  conv => lhs; arg 2; whnf; dsimp only
  by_cases hlt : r < 0
  · change coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL
      (match ExtVal.bool (decide (r < 0)) with | .bool true => .fixed 0 0 | .bool false => .fixed 65536 r | _ => .err)
      (.fixed 65536) = _
    simp only [hlt, decide_true, ↓reduceIte]; rfl
  · change coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL
      (match ExtVal.bool (decide (r < 0)) with | .bool true => .fixed 0 0 | .bool false => .fixed 65536 r | _ => .err)
      (.fixed 65536) = _
    simp only [hlt, decide_false, ↓reduceIte]; rfl

private theorem eval_unit_channel (f : Nat) (env : ExtEnv) (ec : ExtExpr) (r : Int)
    (hdefs : env.defs = opticsStreamSpec.defs)
    (hstructs : env.structs = opticsStreamSpec.structs)
    (henums : env.enums = [])
    (hunit : lookupStr env.vars "UNIT_ONE" = some (.fixed 65536 65536))
    (hc : evalExtExpr (f + 4) env ec = .fixed 65536 r) :
    evalExtExpr (f + 5) env (.call "unit_channel" [ec]) =
      .bool (decide (0 ≤ r ∧ r ≤ 65536)) := by
  rcases env with ⟨locs, vars, oldVars, defs, structs, enums, te, cr, rf, ri, hk⟩
  dsimp only at hdefs hstructs henums hunit; subst hdefs; subst hstructs; subst henums
  change evalExtExpr ((f + 4) + 1) _ (.call "unit_channel" [ec]) = _
  conv => lhs; whnf
  conv => lhs; arg 2; whnf; dsimp only
  rw [hc]; dsimp only
  conv => lhs; arg 2; whnf; dsimp only
  let envB : ExtEnv := { locals := [("c", .fixed 65536 r)], vars := vars, oldVars := oldVars,
                         defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs,
                         enums := [], traceEffects := te, crnRules := cr, relateFwd := rf, relateInv := ri, hooks := hk }
  have h1 : evalExtExpr (f + 3) envB (.binOp .ge (.var "c") (.call "fixed_raw" [.u64Lit 0#64])) =
      .bool (decide (0 ≤ r)) := rfl
  have h2 : evalExtExpr (f + 3) envB (.binOp .le (.var "c") (.var "UNIT_ONE")) =
      .bool (decide (r ≤ 65536)) := by
    change extValOrd .le (.fixed 65536 r)
      (match ExtEnv.lookup envB "UNIT_ONE" with | some v => v | none => .err) = _
    have hlk : ExtEnv.lookup envB "UNIT_ONE" = some (.fixed 65536 65536) := by
      unfold ExtEnv.lookup; dsimp only [envB, lookupStr]; exact hunit
    rw [hlk]; rfl
  have hand := evalV3Expr_and (f + 3) envB _ _ _ _ h1 h2
  change coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL
    (evalExtExpr (f + 4) envB (.binOp .and (.binOp .ge (.var "c") (.call "fixed_raw" [.u64Lit 0#64]))
      (.binOp .le (.var "c") (.var "UNIT_ONE")))) .bool = _
  rw [hand]; rfl

private theorem eval_energy_conserving_brdf (f : Nat) (env : ExtEnv) (em : ExtExpr)
    (ar ag ab rough met : Int)
    (hdefs : env.defs = opticsStreamSpec.defs)
    (hstructs : env.structs = opticsStreamSpec.structs)
    (henums : env.enums = [])
    (hunit : lookupStr env.vars "UNIT_ONE" = some (.fixed 65536 65536))
    (hm : evalExtExpr (f + 11) env em = matVal ar ag ab rough met) :
    evalExtExpr (f + 12) env (.call "energy_conserving_brdf" [em]) =
      .bool (decide (0 ≤ ar ∧ ar ≤ 65536) && decide (0 ≤ ag ∧ ag ≤ 65536) &&
             decide (0 ≤ ab ∧ ab ≤ 65536) && decide (1024 ≤ rough) &&
             decide (rough ≤ 65536) && decide (0 ≤ met ∧ met ≤ 65536)) := by
  rcases env with ⟨locs, vars, oldVars, defs, structs, enums, te, cr, rf, ri, hk⟩
  dsimp only at hdefs hstructs henums hunit; subst hdefs; subst hstructs; subst henums
  change evalExtExpr ((f + 11) + 1) _ (.call "energy_conserving_brdf" [em]) = _
  conv => lhs; whnf
  conv => lhs; arg 2; whnf; dsimp only
  rw [hm]; dsimp only
  conv => lhs; arg 2; whnf; dsimp only
  let envB : ExtEnv := { locals := [("mat", matVal ar ag ab rough met)], vars := vars, oldVars := oldVars,
                         defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs,
                         enums := [], traceEffects := te, crnRules := cr, relateFwd := rf, relateInv := ri, hooks := hk }
  have hc1 : evalExtExpr (f + 6) envB (.call "unit_channel" [.field (.field (.var "mat") "albedo") "r"]) =
      .bool (decide (0 ≤ ar ∧ ar ≤ 65536)) :=
    eval_unit_channel (f + 1) envB _ ar rfl rfl rfl hunit rfl
  have hc2 : evalExtExpr (f + 6) envB (.call "unit_channel" [.field (.field (.var "mat") "albedo") "g"]) =
      .bool (decide (0 ≤ ag ∧ ag ≤ 65536)) :=
    eval_unit_channel (f + 1) envB _ ag rfl rfl rfl hunit rfl
  have hc3 : evalExtExpr (f + 7) envB (.call "unit_channel" [.field (.field (.var "mat") "albedo") "b"]) =
      .bool (decide (0 ≤ ab ∧ ab ≤ 65536)) :=
    eval_unit_channel (f + 2) envB _ ab rfl rfl rfl hunit rfl
  have hc4 : evalExtExpr (f + 8) envB (.binOp .ge (.field (.var "mat") "roughness") (.call "fixed_raw" [.u64Lit 1024#64])) =
      .bool (decide (1024 ≤ rough)) := rfl
  have hc5 : evalExtExpr (f + 9) envB (.binOp .le (.field (.var "mat") "roughness") (.var "UNIT_ONE")) =
      .bool (decide (rough ≤ 65536)) := by
    change extValOrd .le (.fixed 65536 rough)
      (match ExtEnv.lookup envB "UNIT_ONE" with | some v => v | none => .err) = _
    have hlk : ExtEnv.lookup envB "UNIT_ONE" = some (.fixed 65536 65536) := by
      unfold ExtEnv.lookup; dsimp only [envB, lookupStr]; exact hunit
    rw [hlk]; rfl
  have hc6 : evalExtExpr (f + 10) envB (.call "unit_channel" [.field (.var "mat") "metallic"]) =
      .bool (decide (0 ≤ met ∧ met ≤ 65536)) :=
    eval_unit_channel (f + 5) envB _ met rfl rfl rfl hunit rfl
  have hall := evalV3Expr_and (f + 10) envB _ _ _ _
    (evalV3Expr_and (f + 9) envB _ _ _ _
      (evalV3Expr_and (f + 8) envB _ _ _ _
        (evalV3Expr_and (f + 7) envB _ _ _ _
          (evalV3Expr_and (f + 6) envB _ _ _ _ hc1 hc2) hc3) hc4) hc5) hc6
  change coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL (evalExtExpr (f + 11) envB _) .bool = _
  rw [hall]; rfl

private theorem eval_lambert_radiance (f : Nat) (env : ExtEnv) (ea ei en : ExtExpr)
    (ar ag ab ir ig ib ndotl : Int)
    (hdefs : env.defs = opticsStreamSpec.defs)
    (hstructs : env.structs = opticsStreamSpec.structs)
    (henums : env.enums = [])
    (ha : evalExtExpr (f + 6) env ea = rgbVal ar ag ab)
    (hi : evalExtExpr (f + 6) env ei = rgbVal ir ig ib)
    (hn : evalExtExpr (f + 6) env en = .fixed 65536 ndotl) :
    let cp := if ndotl < 0 then 0 else ndotl
    evalExtExpr (f + 7) env (.call "lambert_radiance" [ea, ei, en]) =
      rgbVal (((ar * ir).tdiv 65536 * cp).tdiv 65536)
             (((ag * ig).tdiv 65536 * cp).tdiv 65536)
             (((ab * ib).tdiv 65536 * cp).tdiv 65536) := by
  dsimp only
  rcases env with ⟨locs, vars, oldVars, defs, structs, enums, te, cr, rf, ri, hk⟩
  dsimp only at hdefs hstructs henums; subst hdefs; subst hstructs; subst henums
  change evalExtExpr ((f + 6) + 1) _ (.call "lambert_radiance" [ea, ei, en]) = _
  conv => lhs; whnf
  conv => lhs; arg 2; whnf; dsimp only
  rw [ha]; dsimp only
  conv => lhs; arg 2; whnf; arg 2; whnf; dsimp only
  rw [hi]; dsimp only
  conv => lhs; arg 2; arg 2; whnf; arg 2; whnf; dsimp only
  rw [hn]; dsimp only
  conv => lhs; arg 2; arg 2; arg 2; whnf; dsimp only
  conv => lhs; arg 2; arg 2; whnf; dsimp only
  conv => lhs; arg 2; whnf; dsimp only
  let envB : ExtEnv := { locals := [("albedo", rgbVal ar ag ab), ("incident", rgbVal ir ig ib), ("ndotl", .fixed 65536 ndotl)],
                         vars := vars, oldVars := oldVars,
                         defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs,
                         enums := [], traceEffects := te, crnRules := cr, relateFwd := rf, relateInv := ri, hooks := hk }
  have hcp : evalExtExpr (f + 5) envB (.call "clamp_nonneg" [.var "ndotl"]) =
      .fixed 65536 (if ndotl < 0 then 0 else ndotl) :=
    eval_clamp_nonneg f envB (.var "ndotl") ndotl rfl rfl rfl rfl
  change coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL
    (evalExtExpr (f + 6) envB (.letIn "cos_pos" (.call "clamp_nonneg" [.var "ndotl"]) _)) (.named "SpectrumRGB") = _
  rw [evalV3Expr_letIn (f + 5) envB "cos_pos" _ _ _ _ (by intro h; cases h) hcp rfl]; rfl

private theorem eval_kajiya_radiance_bound_refl (f : Nat) (env : ExtEnv) (eo ex eeps : ExtExpr)
    (r g b : Int)
    (hdefs : env.defs = opticsStreamSpec.defs)
    (hstructs : env.structs = opticsStreamSpec.structs)
    (henums : env.enums = [])
    (ho : evalExtExpr (f + 8) env eo = rgbVal r g b)
    (hx : evalExtExpr (f + 8) env ex = rgbVal r g b)
    (he : evalExtExpr (f + 8) env eeps = .rat 1 256) :
    evalExtExpr (f + 9) env (.call "kajiya_radiance_bound" [eo, ex, eeps]) = .bool true := by
  rcases env with ⟨locs, vars, oldVars, defs, structs, enums, te, cr, rf, ri, hk⟩
  dsimp only at hdefs hstructs henums; subst hdefs; subst hstructs; subst henums
  change evalExtExpr ((f + 8) + 1) _ (.call "kajiya_radiance_bound" [eo, ex, eeps]) = _
  conv => lhs; whnf
  conv => lhs; arg 2; whnf; dsimp only
  rw [ho]; dsimp only
  conv => lhs; arg 2; whnf; arg 2; whnf; dsimp only
  rw [hx]; dsimp only
  conv => lhs; arg 2; arg 2; whnf; arg 2; whnf; dsimp only
  rw [he]; dsimp only
  conv => lhs; arg 2; arg 2; arg 2; whnf; dsimp only
  conv => lhs; arg 2; arg 2; whnf; dsimp only
  conv => lhs; arg 2; whnf; dsimp only
  let envB : ExtEnv := { locals := [("out_rad", rgbVal r g b), ("exact_rad", rgbVal r g b), ("eps", .rat 1 256)],
                         vars := vars, oldVars := oldVars,
                         defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs,
                         enums := [], traceEffects := te, crnRules := cr, relateFwd := rf, relateInv := ri, hooks := hk }
  have h0 : ∀ z : Int, z * (65536 : Int) + -z * (65536 : Int) = 0 := fun z => by omega
  have hr : evalExtExpr (f + 6) envB (.binOp .le (.call "abs" [.binOp .sub (.call "to_real" [.field (.var "out_rad") "r"]) (.call "to_real" [.field (.var "exact_rad") "r"])]) (.var "eps")) = .bool true := by
    change ExtVal.bool (decide (Int.ofNat (r * 65536 + -r * 65536).natAbs * 256 ≤ 1 * (65536 * 65536))) = .bool true
    rw [h0 r]; rfl
  have hg : evalExtExpr (f + 6) envB (.binOp .le (.call "abs" [.binOp .sub (.call "to_real" [.field (.var "out_rad") "g"]) (.call "to_real" [.field (.var "exact_rad") "g"])]) (.var "eps")) = .bool true := by
    change ExtVal.bool (decide (Int.ofNat (g * 65536 + -g * 65536).natAbs * 256 ≤ 1 * (65536 * 65536))) = .bool true
    rw [h0 g]; rfl
  have hb : evalExtExpr (f + 7) envB (.binOp .le (.call "abs" [.binOp .sub (.call "to_real" [.field (.var "out_rad") "b"]) (.call "to_real" [.field (.var "exact_rad") "b"])]) (.var "eps")) = .bool true := by
    change ExtVal.bool (decide (Int.ofNat (b * 65536 + -b * 65536).natAbs * 256 ≤ 1 * (65536 * 65536))) = .bool true
    rw [h0 b]; rfl
  have hall := evalV3Expr_and (f + 7) envB _ _ true true (evalV3Expr_and (f + 6) envB _ _ true true hr hg) hb
  change coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL (evalExtExpr (f + 8) envB _) .bool = _
  rw [hall]; rfl

private theorem eval_luminance (f : Nat) (env : ExtEnv) (ec : ExtExpr) (r g b : Int)
    (hdefs : env.defs = opticsStreamSpec.defs)
    (hstructs : env.structs = opticsStreamSpec.structs)
    (henums : env.enums = [])
    (hc : evalExtExpr (f + 6) env ec = rgbVal r g b) :
    evalExtExpr (f + 7) env (.call "luminance" [ec]) =
      .fixed 65536 ((r * 2126 + g * 7152 + b * 722).tdiv 10000) := by
  rcases env with ⟨locs, vars, oldVars, defs, structs, enums, te, cr, rf, ri, hk⟩
  dsimp only at hdefs hstructs henums; subst hdefs; subst hstructs; subst henums
  change evalExtExpr ((f + 6) + 1) _ (.call "luminance" [ec]) = _
  conv => lhs; whnf
  conv => lhs; arg 2; whnf; dsimp only
  rw [hc]; dsimp only
  conv => lhs; arg 2; whnf; dsimp only
  rfl

private theorem evalV3Expr_forall2_bool (f : Nat) (env : ExtEnv) (v : String) (hiE body : ExtExpr)
    (b0 b1 : Bool)
    (hhi : evalExtExpr (f + 1) env hiE = .u64 2#64)
    (h0 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 0))) body = .bool b0)
    (h1 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 1))) body = .bool b1) :
    evalExtExpr (f + 2) env (.forallRange v (.u64Lit 0#64) hiE body) = .bool (b0 && b1) := by
  change evalExtExpr ((f + 1) + 1) env (.forallRange v (.u64Lit 0#64) hiE body) = _
  unfold evalExtExpr
  have hlo : evalExtExpr (f + 1) env (.u64Lit 0#64) = .u64 0#64 := rfl
  rw [hlo, hhi]
  have hn0 : extValToNat? (.u64 0#64) = some 0 := rfl
  have hn2 : extValToNat? (.u64 2#64) = some 2 := rfl
  rw [hn0, hn2]; dsimp only
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 0 = .bool b0 at h0
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 1 = .bool b1 at h1
  generalize (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) = g at h0 h1 ⊢
  clear hlo hhi hn0 hn2
  revert h0 h1; revert g
  refine (fun h => h) (by
    intro g h0 h1
    conv => lhs; whnf
    rw [h0]; cases b0
    · rfl
    · dsimp only; conv => lhs; whnf
      rw [h1]; cases b1
      · rfl
      · dsimp only; conv => lhs; whnf
        rfl)

private theorem evalV3Expr_forall3_bool (f : Nat) (env : ExtEnv) (v : String) (hiE body : ExtExpr)
    (b0 b1 b2 : Bool)
    (hhi : evalExtExpr (f + 1) env hiE = .u64 3#64)
    (h0 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 0))) body = .bool b0)
    (h1 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 1))) body = .bool b1)
    (h2 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 2))) body = .bool b2) :
    evalExtExpr (f + 2) env (.forallRange v (.u64Lit 0#64) hiE body) = .bool (b0 && b1 && b2) := by
  change evalExtExpr ((f + 1) + 1) env (.forallRange v (.u64Lit 0#64) hiE body) = _
  unfold evalExtExpr
  have hlo : evalExtExpr (f + 1) env (.u64Lit 0#64) = .u64 0#64 := rfl
  rw [hlo, hhi]
  have hn0 : extValToNat? (.u64 0#64) = some 0 := rfl
  have hn3 : extValToNat? (.u64 3#64) = some 3 := rfl
  rw [hn0, hn3]; dsimp only
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 0 = .bool b0 at h0
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 1 = .bool b1 at h1
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 2 = .bool b2 at h2
  generalize (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) = g at h0 h1 h2 ⊢
  clear hlo hhi hn0 hn3
  revert h0 h1 h2; revert g
  refine (fun h => h) (by
    intro g h0 h1 h2
    conv => lhs; whnf
    rw [h0]; cases b0
    · rfl
    · dsimp only; conv => lhs; whnf
      rw [h1]; cases b1
      · rfl
      · dsimp only; conv => lhs; whnf
        rw [h2]; cases b2
        · rfl
        · dsimp only; conv => lhs; whnf
          rfl)

private theorem evalV3Expr_forall4_hi_bool (f : Nat) (env : ExtEnv) (v : String) (hiE body : ExtExpr)
    (b0 b1 b2 b3 : Bool)
    (hhi : evalExtExpr (f + 1) env hiE = .u64 4#64)
    (h0 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 0))) body = .bool b0)
    (h1 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 1))) body = .bool b1)
    (h2 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 2))) body = .bool b2)
    (h3 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 3))) body = .bool b3) :
    evalExtExpr (f + 2) env (.forallRange v (.u64Lit 0#64) hiE body) = .bool (b0 && b1 && b2 && b3) := by
  change evalExtExpr ((f + 1) + 1) env (.forallRange v (.u64Lit 0#64) hiE body) = _
  unfold evalExtExpr
  have hlo : evalExtExpr (f + 1) env (.u64Lit 0#64) = .u64 0#64 := rfl
  rw [hlo, hhi]
  have hn0 : extValToNat? (.u64 0#64) = some 0 := rfl
  have hn4 : extValToNat? (.u64 4#64) = some 4 := rfl
  rw [hn0, hn4]; dsimp only
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 0 = .bool b0 at h0
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 1 = .bool b1 at h1
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 2 = .bool b2 at h2
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 3 = .bool b3 at h3
  generalize (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) = g at h0 h1 h2 h3 ⊢
  clear hlo hhi hn0 hn4
  revert h0 h1 h2 h3; revert g
  refine (fun h => h) (by
    intro g h0 h1 h2 h3
    conv => lhs; whnf
    rw [h0]; cases b0
    · rfl
    · dsimp only; conv => lhs; whnf
      rw [h1]; cases b1
      · rfl
      · dsimp only; conv => lhs; whnf
        rw [h2]; cases b2
        · rfl
        · dsimp only; conv => lhs; whnf
          rw [h3]; cases b3
          · rfl
          · dsimp only; conv => lhs; whnf
            rfl)

private theorem evalV3Expr_count2 (f : Nat) (env : ExtEnv) (v : String) (hiE body : ExtExpr)
    (b0 b1 : Bool)
    (hhi : evalExtExpr (f + 1) env hiE = .u64 2#64)
    (h0 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 0))) body = .bool b0)
    (h1 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 1))) body = .bool b1) :
    evalExtExpr (f + 2) env (.countRange v (.u64Lit 0#64) hiE body) =
      .u64 (BitVec.ofNat 64 ((if b0 then 1 else 0) + (if b1 then 1 else 0))) := by
  change evalExtExpr ((f + 1) + 1) env (.countRange v (.u64Lit 0#64) hiE body) = _
  unfold evalExtExpr
  have hlo : evalExtExpr (f + 1) env (.u64Lit 0#64) = .u64 0#64 := rfl
  rw [hlo, hhi]
  have hn0 : extValToNat? (.u64 0#64) = some 0 := rfl
  have hn2 : extValToNat? (.u64 2#64) = some 2 := rfl
  rw [hn0, hn2]; dsimp only
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 0 = .bool b0 at h0
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 1 = .bool b1 at h1
  generalize (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) = g at h0 h1 ⊢
  clear hlo hhi hn0 hn2
  revert h0 h1; revert g
  refine (fun h => h) (by
    intro g h0 h1
    conv => lhs; whnf
    rw [h0]; cases b0 <;> (dsimp only; (conv => lhs; whnf); rw [h1]; cases b1 <;> (dsimp only; (conv => lhs; whnf); rfl)))

private theorem evalV3Expr_count3 (f : Nat) (env : ExtEnv) (v : String) (hiE body : ExtExpr)
    (b0 b1 b2 : Bool)
    (hhi : evalExtExpr (f + 1) env hiE = .u64 3#64)
    (h0 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 0))) body = .bool b0)
    (h1 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 1))) body = .bool b1)
    (h2 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 2))) body = .bool b2) :
    evalExtExpr (f + 2) env (.countRange v (.u64Lit 0#64) hiE body) =
      .u64 (BitVec.ofNat 64 ((if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0))) := by
  change evalExtExpr ((f + 1) + 1) env (.countRange v (.u64Lit 0#64) hiE body) = _
  unfold evalExtExpr
  have hlo : evalExtExpr (f + 1) env (.u64Lit 0#64) = .u64 0#64 := rfl
  rw [hlo, hhi]
  have hn0 : extValToNat? (.u64 0#64) = some 0 := rfl
  have hn3 : extValToNat? (.u64 3#64) = some 3 := rfl
  rw [hn0, hn3]; dsimp only
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 0 = .bool b0 at h0
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 1 = .bool b1 at h1
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 2 = .bool b2 at h2
  generalize (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) = g at h0 h1 h2 ⊢
  clear hlo hhi hn0 hn3
  revert h0 h1 h2; revert g
  refine (fun h => h) (by
    intro g h0 h1 h2
    conv => lhs; whnf
    rw [h0]; cases b0 <;>
      (dsimp only; (conv => lhs; whnf); rw [h1]; cases b1 <;>
        (dsimp only; (conv => lhs; whnf); rw [h2]; cases b2 <;> (dsimp only; (conv => lhs; whnf); rfl))))

private theorem evalV3Expr_count4 (f : Nat) (env : ExtEnv) (v : String) (hiE body : ExtExpr)
    (b0 b1 b2 b3 : Bool)
    (hhi : evalExtExpr (f + 1) env hiE = .u64 4#64)
    (h0 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 0))) body = .bool b0)
    (h1 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 1))) body = .bool b1)
    (h2 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 2))) body = .bool b2)
    (h3 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 3))) body = .bool b3) :
    evalExtExpr (f + 2) env (.countRange v (.u64Lit 0#64) hiE body) =
      .u64 (BitVec.ofNat 64 ((if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0))) := by
  change evalExtExpr ((f + 1) + 1) env (.countRange v (.u64Lit 0#64) hiE body) = _
  unfold evalExtExpr
  have hlo : evalExtExpr (f + 1) env (.u64Lit 0#64) = .u64 0#64 := rfl
  rw [hlo, hhi]
  have hn0 : extValToNat? (.u64 0#64) = some 0 := rfl
  have hn4 : extValToNat? (.u64 4#64) = some 4 := rfl
  rw [hn0, hn4]; dsimp only
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 0 = .bool b0 at h0
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 1 = .bool b1 at h1
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 2 = .bool b2 at h2
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 3 = .bool b3 at h3
  generalize (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) = g at h0 h1 h2 h3 ⊢
  clear hlo hhi hn0 hn4
  revert h0 h1 h2 h3; revert g
  refine (fun h => h) (by
    intro g h0 h1 h2 h3
    conv => lhs; whnf
    rw [h0]; cases b0 <;>
      (dsimp only; (conv => lhs; whnf); rw [h1]; cases b1 <;>
        (dsimp only; (conv => lhs; whnf); rw [h2]; cases b2 <;>
          (dsimp only; (conv => lhs; whnf); rw [h3]; cases b3 <;> (dsimp only; (conv => lhs; whnf); rfl)))))

private theorem eval_valid_cel_palette_bool (f : Nat) (env : ExtEnv) (epal : ExtExpr) (x : OpticsIn)
    (hdefs : env.defs = opticsStreamSpec.defs)
    (hstructs : env.structs = opticsStreamSpec.structs)
    (henums : env.enums = [])
    (hunit : lookupStr env.vars "UNIT_ONE" = some (.fixed 65536 65536))
    (hpal : evalExtExpr (f + 12) env epal = x.paletteVal) :
    ∃ b : Bool,
      evalExtExpr (f + 13) env (.call "valid_cel_palette" [epal]) = .bool b ∧
      (b = true → (2 ≤ x.bc.toNat ∧ x.bc.toNat ≤ 4) ∧ (0 < x.rim ∧ x.rim < 32768) ∧ (0 ≤ x.hyst ∧ x.hyst ≤ 4096)) := by
  rcases env with ⟨locs, vars, oldVars, defs, structs, enums, te, cr, rf, ri, hk⟩
  dsimp only at hdefs hstructs henums hunit; subst hdefs; subst hstructs; subst henums
  change ∃ b, evalExtExpr ((f + 12) + 1) _ (.call "valid_cel_palette" [epal]) = .bool b ∧ _
  let envB : ExtEnv := { locals := [("pal", x.paletteVal)], vars := vars, oldVars := oldVars,
                         defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs,
                         enums := [], traceEffects := te, crnRules := cr, relateFwd := rf, relateInv := ri, hooks := hk }
  let palLoopBody : ExtExpr :=
    .binOp .and
      (.binOp .and
        (.call "unit_channel" [.field (.index (.field (.var "pal") "palette") (.var "i")) "r"])
        (.call "unit_channel" [.field (.index (.field (.var "pal") "palette") (.var "i")) "g"]))
      (.call "unit_channel" [.field (.index (.field (.var "pal") "palette") (.var "i")) "b"])
  let loopBody : ExtExpr :=
    .binOp .implies
      (.binOp .lt (.binOp .add (.var "i") (.u64Lit 1#64)) (.field (.var "pal") "band_count"))
      (.binOp .lt
        (.index (.field (.var "pal") "thresholds") (.var "i"))
        (.index (.field (.var "pal") "thresholds") (.binOp .add (.var "i") (.u64Lit 1#64))))
  let body7 : ExtExpr :=
    .binOp .and
      (.binOp .and
        (.binOp .and
          (.binOp .and
            (.binOp .and
              (.binOp .and
                (.binOp .and
                  (.binOp .ge (.field (.var "pal") "band_count") (.u64Lit 2#64))
                  (.binOp .le (.field (.var "pal") "band_count") (.u64Lit 4#64)))
                (.binOp .gt (.field (.var "pal") "rim_edge_cutoff") (.call "fixed_raw" [.u64Lit 0#64])))
              (.binOp .lt (.field (.var "pal") "rim_edge_cutoff") (.call "fixed_raw" [.u64Lit 32768#64])))
            (.binOp .ge (.field (.var "pal") "hysteresis") (.call "fixed_raw" [.u64Lit 0#64])))
          (.binOp .le (.field (.var "pal") "hysteresis") (.call "fixed_raw" [.u64Lit 4096#64])))
        (.forallRange "i" (.u64Lit 0#64) (.field (.var "pal") "band_count") palLoopBody))
      (.forallRange "i" (.u64Lit 0#64) (.field (.var "pal") "band_count") loopBody)
  have hdef7 : (opticsStreamSpec.defs[7]'(by decide)).body = body7 := rfl
  have hcall : evalExtExpr ((f + 12) + 1)
      { locals := locs, vars := vars, oldVars := oldVars,
        defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs,
        enums := [], traceEffects := te, crnRules := cr, relateFwd := rf, relateInv := ri, hooks := hk }
      (.call "valid_cel_palette" [epal]) =
      coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL
        (evalExtExpr (f + 12) envB body7) .bool := by
    rw [← hdef7]
    conv => lhs; whnf
    conv => lhs; arg 2; whnf; dsimp only
    rw [hpal]; dsimp only
    conv => lhs; arg 2; whnf; dsimp only
    rfl
  have hc0 : evalExtExpr (f + 5) envB (.binOp .ge (.field (.var "pal") "band_count") (.u64Lit 2#64)) =
      .bool (decide (2 ≤ x.bc.toNat)) := by
    change ExtVal.bool (decide (Int.ofNat (2#64 : Word).toNat ≤ Int.ofNat x.bc.toNat)) = _
    congr 1; exact decide_eq_decide.mpr (ofNat_le_ofNat _ _)
  have hc1 : evalExtExpr (f + 5) envB (.binOp .le (.field (.var "pal") "band_count") (.u64Lit 4#64)) =
      .bool (decide (x.bc.toNat ≤ 4)) := by
    change ExtVal.bool (decide (Int.ofNat x.bc.toNat ≤ Int.ofNat (4#64 : Word).toNat)) = _
    congr 1; exact decide_eq_decide.mpr (ofNat_le_ofNat _ _)
  have hc01 := evalV3Expr_and (f + 5) envB _ _ _ _ hc0 hc1
  by_cases hbc : 2 ≤ x.bc.toNat ∧ x.bc.toNat ≤ 4
  · have hc2 : evalExtExpr (f + 6) envB (.binOp .gt (.field (.var "pal") "rim_edge_cutoff") (.call "fixed_raw" [.u64Lit 0#64])) =
        .bool (decide (0 < x.rim)) := rfl
    have hc3 : evalExtExpr (f + 7) envB (.binOp .lt (.field (.var "pal") "rim_edge_cutoff") (.call "fixed_raw" [.u64Lit 32768#64])) =
        .bool (decide (x.rim < 32768)) := rfl
    have hc4 : evalExtExpr (f + 8) envB (.binOp .ge (.field (.var "pal") "hysteresis") (.call "fixed_raw" [.u64Lit 0#64])) =
        .bool (decide (0 ≤ x.hyst)) := rfl
    have hc5 : evalExtExpr (f + 9) envB (.binOp .le (.field (.var "pal") "hysteresis") (.call "fixed_raw" [.u64Lit 4096#64])) =
        .bool (decide (x.hyst ≤ 4096)) := rfl
    have hbc3 : x.bc = 2#64 ∨ x.bc = 3#64 ∨ x.bc = 4#64 := by
      have : x.bc.toNat = 2 ∨ x.bc.toNat = 3 ∨ x.bc.toNat = 4 := by omega
      rcases this with h | h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
      · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))
    have hPalLoop : ∃ bp : Bool,
        evalExtExpr (f + 10) envB (.forallRange "i" (.u64Lit 0#64) (.field (.var "pal") "band_count") palLoopBody) = .bool bp := by
      have hPalStep : ∀ (k : Nat) (hk : k < 4),
          ∃ bk : Bool, evalExtExpr (f + 9) (envB.bind "i" (.u64 (BitVec.ofNat 64 k))) palLoopBody = .bool bk := by
        intro k hk
        have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk4 with rfl | rfl | rfl | rfl
        · exact ⟨_, evalV3Expr_and (f + 8) _ _ _ _ _
            (evalV3Expr_and (f + 7) _ _ _ _ _
              (eval_unit_channel (f + 2) _ _ x.p0r rfl rfl rfl hunit rfl)
              (eval_unit_channel (f + 2) _ _ x.p0g rfl rfl rfl hunit rfl))
            (eval_unit_channel (f + 3) _ _ x.p0b rfl rfl rfl hunit rfl)⟩
        · exact ⟨_, evalV3Expr_and (f + 8) _ _ _ _ _
            (evalV3Expr_and (f + 7) _ _ _ _ _
              (eval_unit_channel (f + 2) _ _ x.p1r rfl rfl rfl hunit rfl)
              (eval_unit_channel (f + 2) _ _ x.p1g rfl rfl rfl hunit rfl))
            (eval_unit_channel (f + 3) _ _ x.p1b rfl rfl rfl hunit rfl)⟩
        · exact ⟨_, evalV3Expr_and (f + 8) _ _ _ _ _
            (evalV3Expr_and (f + 7) _ _ _ _ _
              (eval_unit_channel (f + 2) _ _ x.p2r rfl rfl rfl hunit rfl)
              (eval_unit_channel (f + 2) _ _ x.p2g rfl rfl rfl hunit rfl))
            (eval_unit_channel (f + 3) _ _ x.p2b rfl rfl rfl hunit rfl)⟩
        · exact ⟨_, evalV3Expr_and (f + 8) _ _ _ _ _
            (evalV3Expr_and (f + 7) _ _ _ _ _
              (eval_unit_channel (f + 2) _ _ x.p3r rfl rfl rfl hunit rfl)
              (eval_unit_channel (f + 2) _ _ x.p3g rfl rfl rfl hunit rfl))
            (eval_unit_channel (f + 3) _ _ x.p3b rfl rfl rfl hunit rfl)⟩
      rcases hbc3 with hbcE | hbcE | hbcE
      · obtain ⟨b0, hb0⟩ := hPalStep 0 (by omega)
        obtain ⟨b1, hb1⟩ := hPalStep 1 (by omega)
        exact ⟨b0 && b1, evalV3Expr_forall2_bool (f + 8) envB "i" (.field (.var "pal") "band_count") palLoopBody b0 b1
          (by change ExtVal.u64 x.bc = .u64 2#64; rw [hbcE]) hb0 hb1⟩
      · obtain ⟨b0, hb0⟩ := hPalStep 0 (by omega)
        obtain ⟨b1, hb1⟩ := hPalStep 1 (by omega)
        obtain ⟨b2, hb2⟩ := hPalStep 2 (by omega)
        exact ⟨b0 && b1 && b2, evalV3Expr_forall3_bool (f + 8) envB "i" (.field (.var "pal") "band_count") palLoopBody b0 b1 b2
          (by change ExtVal.u64 x.bc = .u64 3#64; rw [hbcE]) hb0 hb1 hb2⟩
      · obtain ⟨b0, hb0⟩ := hPalStep 0 (by omega)
        obtain ⟨b1, hb1⟩ := hPalStep 1 (by omega)
        obtain ⟨b2, hb2⟩ := hPalStep 2 (by omega)
        obtain ⟨b3, hb3⟩ := hPalStep 3 (by omega)
        exact ⟨b0 && b1 && b2 && b3, evalV3Expr_forall4_hi_bool (f + 8) envB "i" (.field (.var "pal") "band_count") palLoopBody b0 b1 b2 b3
          (by change ExtVal.u64 x.bc = .u64 4#64; rw [hbcE]) hb0 hb1 hb2 hb3⟩
    have hloop : ∃ bm : Bool,
        evalExtExpr (f + 11) envB (.forallRange "i" (.u64Lit 0#64) (.field (.var "pal") "band_count") loopBody) = .bool bm := by
      have hStep : ∀ (k : Nat) (hk : k < x.bc.toNat),
          ∃ bk : Bool, evalExtExpr (f + 10) (envB.bind "i" (.u64 (BitVec.ofNat 64 k))) loopBody = .bool bk := by
        intro k hk
        by_cases hk1 : k + 1 < x.bc.toNat
        · have hguard : evalExtExpr (f + 9) (envB.bind "i" (.u64 (BitVec.ofNat 64 k)))
              (.binOp .lt (.binOp .add (.var "i") (.u64Lit 1#64)) (.field (.var "pal") "band_count")) = .bool true := by
            change ExtVal.bool (decide (Int.ofNat (BitVec.ofNat 64 k + 1#64).toNat < Int.ofNat x.bc.toNat)) = .bool true
            have ha : (BitVec.ofNat 64 k + 1#64).toNat = k + 1 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            rw [ha]; exact congrArg ExtVal.bool (decide_eq_true ((ofNat_lt_ofNat _ _).mpr hk1))
          have hidx : ∃ bt : Bool, evalExtExpr (f + 9) (envB.bind "i" (.u64 (BitVec.ofNat 64 k)))
              (.binOp .lt
                (.index (.field (.var "pal") "thresholds") (.var "i"))
                (.index (.field (.var "pal") "thresholds") (.binOp .add (.var "i") (.u64Lit 1#64)))) = .bool bt := by
            have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
            rcases hk3 with rfl | rfl | rfl
            · exact ⟨decide (x.t0 < x.t1), rfl⟩
            · exact ⟨decide (x.t1 < x.t2), rfl⟩
            · exact ⟨decide (x.t2 < x.t3), rfl⟩
          obtain ⟨bt, hbt⟩ := hidx
          exact ⟨!true || bt, evalV3Expr_implies_bool (f + 9) _ _ _ true bt hguard (fun _ => hbt)⟩
        · have hguard : evalExtExpr (f + 9) (envB.bind "i" (.u64 (BitVec.ofNat 64 k)))
              (.binOp .lt (.binOp .add (.var "i") (.u64Lit 1#64)) (.field (.var "pal") "band_count")) = .bool false := by
            change ExtVal.bool (decide (Int.ofNat (BitVec.ofNat 64 k + 1#64).toNat < Int.ofNat x.bc.toNat)) = .bool false
            have ha : (BitVec.ofNat 64 k + 1#64).toNat = k + 1 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            rw [ha]; exact congrArg ExtVal.bool (decide_eq_false (fun hlt => hk1 ((ofNat_lt_ofNat _ _).mp hlt)))
          exact ⟨true, evalV3Expr_implies_bool (f + 9) _ _ _ false true hguard (fun h => by cases h)⟩
      rcases hbc3 with hbcE | hbcE | hbcE
      · have hbcN : x.bc.toNat = 2 := by rw [hbcE]; rfl
        obtain ⟨b0, hb0⟩ := hStep 0 (by omega)
        obtain ⟨b1, hb1⟩ := hStep 1 (by omega)
        exact ⟨b0 && b1, evalV3Expr_forall2_bool (f + 9) envB "i" (.field (.var "pal") "band_count") loopBody b0 b1
          (by change ExtVal.u64 x.bc = .u64 2#64; rw [hbcE]) hb0 hb1⟩
      · have hbcN : x.bc.toNat = 3 := by rw [hbcE]; rfl
        obtain ⟨b0, hb0⟩ := hStep 0 (by omega)
        obtain ⟨b1, hb1⟩ := hStep 1 (by omega)
        obtain ⟨b2, hb2⟩ := hStep 2 (by omega)
        exact ⟨b0 && b1 && b2, evalV3Expr_forall3_bool (f + 9) envB "i" (.field (.var "pal") "band_count") loopBody b0 b1 b2
          (by change ExtVal.u64 x.bc = .u64 3#64; rw [hbcE]) hb0 hb1 hb2⟩
      · have hbcN : x.bc.toNat = 4 := by rw [hbcE]; rfl
        obtain ⟨b0, hb0⟩ := hStep 0 (by omega)
        obtain ⟨b1, hb1⟩ := hStep 1 (by omega)
        obtain ⟨b2, hb2⟩ := hStep 2 (by omega)
        obtain ⟨b3, hb3⟩ := hStep 3 (by omega)
        exact ⟨b0 && b1 && b2 && b3, evalV3Expr_forall4_hi_bool (f + 9) envB "i" (.field (.var "pal") "band_count") loopBody b0 b1 b2 b3
          (by change ExtVal.u64 x.bc = .u64 4#64; rw [hbcE]) hb0 hb1 hb2 hb3⟩
    obtain ⟨bp, hbp⟩ := hPalLoop
    obtain ⟨bm, hbm⟩ := hloop
    have hbody := evalV3Expr_and (f + 11) envB _ _ _ _
      (evalV3Expr_and (f + 10) envB _ _ _ _
        (evalV3Expr_and (f + 9) envB _ _ _ _
          (evalV3Expr_and (f + 8) envB _ _ _ _
            (evalV3Expr_and (f + 7) envB _ _ _ _
              (evalV3Expr_and (f + 6) envB _ _ _ _ hc01 hc2) hc3) hc4) hc5) hbp) hbm
    refine ⟨decide (2 ≤ x.bc.toNat) && decide (x.bc.toNat ≤ 4) && decide (0 < x.rim) &&
            decide (x.rim < 32768) && decide (0 ≤ x.hyst) && decide (x.hyst ≤ 4096) && bp && bm, ?_, ?_⟩
    · rw [hcall]
      change coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL (evalExtExpr (f + 11 + 1) envB body7) .bool = _
      rw [hbody]; rfl
    · intro ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      exact ⟨hbc, ⟨ht.1.1.1.1.1.2, ht.1.1.1.1.2⟩, ⟨ht.1.1.1.2, ht.1.1.2⟩⟩
  · have hc01F : (decide (2 ≤ x.bc.toNat) && decide (x.bc.toNat ≤ 4)) = false := by
      apply Bool.eq_false_iff.mpr; intro ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; exact hbc ht
    rw [hc01F] at hc01
    have hbody : evalExtExpr (f + 12) envB body7 = .bool false :=
      evalV3Expr_and_false_l (f + 11) envB _ _
        (evalV3Expr_and_false_l (f + 10) envB _ _
          (evalV3Expr_and_false_l (f + 9) envB _ _
            (evalV3Expr_and_false_l (f + 8) envB _ _
              (evalV3Expr_and_false_l (f + 7) envB _ _
                (evalV3Expr_and_false_l (f + 6) envB _ _ hc01)))))
    refine ⟨false, ?_, fun h => by cases h⟩
    rw [hcall, hbody]; rfl

private theorem eval_quantize_band (f : Nat) (env : ExtEnv) (elum epal : ExtExpr) (x : OpticsIn)
    (hv : x.Valid)
    (hdefs : env.defs = opticsStreamSpec.defs)
    (hstructs : env.structs = opticsStreamSpec.structs)
    (henums : env.enums = [])
    (hlum : evalExtExpr (f + 5) env elum = .fixed 65536 x.lum)
    (hpal : evalExtExpr (f + 5) env epal = x.paletteVal) :
    evalExtExpr (f + 6) env (.call "quantize_band" [elum, epal]) = .u64 (BitVec.ofNat 64 x.rawBand) := by
  rcases env with ⟨locs, vars, oldVars, defs, structs, enums, te, cr, rf, ri, hk⟩
  dsimp only at hdefs hstructs henums; subst hdefs; subst hstructs; subst henums
  change evalExtExpr ((f + 5) + 1) _ (.call "quantize_band" [elum, epal]) = _
  let envB : ExtEnv := { locals := [("lum", .fixed 65536 x.lum), ("pal", x.paletteVal)],
                         vars := vars, oldVars := oldVars,
                         defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs,
                         enums := [], traceEffects := te, crnRules := cr, relateFwd := rf, relateInv := ri, hooks := hk }
  have hcall : evalExtExpr ((f + 5) + 1)
      { locals := locs, vars := vars, oldVars := oldVars,
        defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs,
        enums := [], traceEffects := te, crnRules := cr, relateFwd := rf, relateInv := ri, hooks := hk }
      (.call "quantize_band" [elum, epal]) =
      coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL
        (evalExtExpr (f + 5) envB (opticsStreamSpec.defs[8]'(by decide)).body) .u64 := by
    conv => lhs; whnf
    conv => lhs; arg 2; whnf; dsimp only
    rw [hlum]; dsimp only
    conv => lhs; arg 2; whnf; arg 2; whnf; dsimp only
    rw [hpal]; dsimp only
    conv => lhs; arg 2; arg 2; whnf; dsimp only
    conv => lhs; arg 2; whnf; dsimp only
    rfl
  rw [hcall]
  have hbc : x.bc.toNat = 2 ∨ x.bc.toNat = 3 ∨ x.bc.toNat = 4 := by have := hv.hbc; omega
  let body : ExtExpr := .binOp .ge (.var "lum") (.index (.field (.var "pal") "thresholds") (.var "i"))
  have hstep0 : evalExtExpr (f + 4) (envB.bind "i" (.u64 (BitVec.ofNat 64 0))) body = .bool (decide (x.t0 ≤ x.lum)) := rfl
  have hstep1 : evalExtExpr (f + 4) (envB.bind "i" (.u64 (BitVec.ofNat 64 1))) body = .bool (decide (x.t1 ≤ x.lum)) := rfl
  have hstep2 : evalExtExpr (f + 4) (envB.bind "i" (.u64 (BitVec.ofNat 64 2))) body = .bool (decide (x.t2 ≤ x.lum)) := rfl
  have hstep3 : evalExtExpr (f + 4) (envB.bind "i" (.u64 (BitVec.ofNat 64 3))) body = .bool (decide (x.t3 ≤ x.lum)) := rfl
  unfold OpticsIn.rawBand
  rcases hbc with h | h | h
  · have hbcEq : x.bc = 2#64 := BitVec.eq_of_toNat_eq h
    have hcnt := evalV3Expr_count2 (f + 3) envB "i" (.field (.var "pal") "band_count") body
      (decide (x.t0 ≤ x.lum)) (decide (x.t1 ≤ x.lum))
      (by change ExtVal.u64 x.bc = .u64 2#64; rw [hbcEq]) hstep0 hstep1
    change coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL
      (evalExtExpr (f + 5) envB (.countRange "i" (.u64Lit 0#64) (.field (.var "pal") "band_count") body)) .u64 = _
    rw [hcnt]; change ExtVal.u64 _ = ExtVal.u64 _; congr 2; simp only [h]
    by_cases h0 : x.t0 ≤ x.lum <;> by_cases h1 : x.t1 ≤ x.lum <;> simp [h0, h1]
  · have hbcEq : x.bc = 3#64 := BitVec.eq_of_toNat_eq h
    have hcnt := evalV3Expr_count3 (f + 3) envB "i" (.field (.var "pal") "band_count") body
      (decide (x.t0 ≤ x.lum)) (decide (x.t1 ≤ x.lum)) (decide (x.t2 ≤ x.lum))
      (by change ExtVal.u64 x.bc = .u64 3#64; rw [hbcEq]) hstep0 hstep1 hstep2
    change coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL
      (evalExtExpr (f + 5) envB (.countRange "i" (.u64Lit 0#64) (.field (.var "pal") "band_count") body)) .u64 = _
    rw [hcnt]; change ExtVal.u64 _ = ExtVal.u64 _; congr 2; simp only [h]
    by_cases h0 : x.t0 ≤ x.lum <;> by_cases h1 : x.t1 ≤ x.lum <;> by_cases h2 : x.t2 ≤ x.lum <;> simp [h0, h1, h2]
  · have hbcEq : x.bc = 4#64 := BitVec.eq_of_toNat_eq h
    have hcnt := evalV3Expr_count4 (f + 3) envB "i" (.field (.var "pal") "band_count") body
      (decide (x.t0 ≤ x.lum)) (decide (x.t1 ≤ x.lum)) (decide (x.t2 ≤ x.lum)) (decide (x.t3 ≤ x.lum))
      (by change ExtVal.u64 x.bc = .u64 4#64; rw [hbcEq]) hstep0 hstep1 hstep2 hstep3
    change coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL
      (evalExtExpr (f + 5) envB (.countRange "i" (.u64Lit 0#64) (.field (.var "pal") "band_count") body)) .u64 = _
    rw [hcnt]; change ExtVal.u64 _ = ExtVal.u64 _; congr 2; simp only [h]
    by_cases h0 : x.t0 ≤ x.lum <;> by_cases h1 : x.t1 ≤ x.lum <;> by_cases h2 : x.t2 ≤ x.lum <;> by_cases h3 : x.t3 ≤ x.lum <;> simp [h0, h1, h2, h3]

private theorem eval_is_silhouette_edge (f : Nat) (env : ExtEnv) (endotv epal : ExtExpr) (x : OpticsIn)
    (hdefs : env.defs = opticsStreamSpec.defs)
    (hstructs : env.structs = opticsStreamSpec.structs)
    (henums : env.enums = [])
    (hnd : evalExtExpr (f + 4) env endotv = .fixed 65536 x.ndotv)
    (hpal : evalExtExpr (f + 4) env epal = x.paletteVal) :
    evalExtExpr (f + 5) env (.call "is_silhouette_edge" [endotv, epal]) = .bool x.isSil := by
  rcases env with ⟨locs, vars, oldVars, defs, structs, enums, te, cr, rf, ri, hk⟩
  dsimp only at hdefs hstructs henums; subst hdefs; subst hstructs; subst henums
  change evalExtExpr ((f + 4) + 1) _ (.call "is_silhouette_edge" [endotv, epal]) = _
  conv => lhs; whnf
  conv => lhs; arg 2; whnf; dsimp only
  rw [hnd]; dsimp only
  conv => lhs; arg 2; whnf; arg 2; whnf; dsimp only
  rw [hpal]; dsimp only
  conv => lhs; arg 2; arg 2; whnf; dsimp only
  conv => lhs; arg 2; whnf; dsimp only
  let envB : ExtEnv := { locals := [("ndotv", .fixed 65536 x.ndotv), ("pal", x.paletteVal)],
                         vars := vars, oldVars := oldVars,
                         defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs,
                         enums := [], traceEffects := te, crnRules := cr, relateFwd := rf, relateInv := ri, hooks := hk }
  have h1 : evalExtExpr (f + 3) envB (.binOp .ge (.var "ndotv") (.call "fixed_raw" [.u64Lit 0#64])) =
      .bool (decide (0 ≤ x.ndotv)) := rfl
  have h2 : evalExtExpr (f + 3) envB (.binOp .le (.var "ndotv") (.field (.var "pal") "rim_edge_cutoff")) =
      .bool (decide (x.ndotv ≤ x.rim)) := rfl
  have hand := evalV3Expr_and (f + 3) envB _ _ _ _ h1 h2
  change coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL
    (evalExtExpr (f + 4) envB (.binOp .and (.binOp .ge (.var "ndotv") (.call "fixed_raw" [.u64Lit 0#64]))
      (.binOp .le (.var "ndotv") (.field (.var "pal") "rim_edge_cutoff")))) .bool = _
  rw [hand]; rfl

private theorem eval_temporally_coherent_true (f : Nat) (env : ExtEnv)
    (epb enb edel epal : ExtExpr) (x : OpticsIn)
    (hdefs : env.defs = opticsStreamSpec.defs)
    (hstructs : env.structs = opticsStreamSpec.structs)
    (henums : env.enums = [])
    (hpb : evalExtExpr (f + 4) env epb = .u64 x.pb)
    (hnb : evalExtExpr (f + 4) env enb = .u64 (BitVec.ofNat 64 x.band))
    (hdel : evalExtExpr (f + 4) env edel = .fixed 65536 (x.lum - x.pl))
    (hpal : evalExtExpr (f + 4) env epal = x.paletteVal) :
    evalExtExpr (f + 5) env (.call "temporally_coherent" [epb, enb, edel, epal]) = .bool true := by
  rcases env with ⟨locs, vars, oldVars, defs, structs, enums, te, cr, rf, ri, hk⟩
  dsimp only at hdefs hstructs henums; subst hdefs; subst hstructs; subst henums
  change evalExtExpr ((f + 4) + 1) _ (.call "temporally_coherent" [epb, enb, edel, epal]) = _
  conv => lhs; whnf
  conv => lhs; arg 2; whnf; dsimp only
  rw [hpb]; dsimp only
  conv => lhs; arg 2; whnf; arg 2; whnf; dsimp only
  rw [hnb]; dsimp only
  conv => lhs; arg 2; arg 2; whnf; arg 2; whnf; dsimp only
  rw [hdel]; dsimp only
  conv => lhs; arg 2; arg 2; arg 2; whnf; arg 2; whnf; dsimp only
  rw [hpal]; dsimp only
  conv => lhs; arg 2; arg 2; arg 2; arg 2; whnf; dsimp only
  conv => lhs; arg 2; arg 2; arg 2; whnf; dsimp only
  conv => lhs; arg 2; arg 2; whnf; dsimp only
  conv => lhs; arg 2; whnf; dsimp only
  let envB : ExtEnv := { locals := [("prev_band", .u64 x.pb), ("next_band", .u64 (BitVec.ofNat 64 x.band)),
                                   ("lum_delta", .fixed 65536 (x.lum - x.pl)), ("pal", x.paletteVal)],
                         vars := vars, oldVars := oldVars,
                         defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs,
                         enums := [], traceEffects := te, crnRules := cr, relateFwd := rf, relateInv := ri, hooks := hk }
  have himp : evalExtExpr (f + 4) envB
      (.binOp .implies
        (.binOp .lt (.call "abs" [.var "lum_delta"]) (.field (.var "pal") "hysteresis"))
        (.binOp .eq (.var "next_band") (.var "prev_band"))) = .bool true := by
    refine evalV3Expr_implies_true (f + 3) envB _ _ (decide (Int.ofNat (x.lum - x.pl).natAbs < x.hyst)) rfl (fun hk => ?_)
    have hk' : Int.ofNat (x.lum - x.pl).natAbs < x.hyst := of_decide_eq_true hk
    have hband : x.band = x.pb.toNat := by unfold OpticsIn.band; rw [if_t hk']
    rw [evalV3Expr_eq_u64 (f + 2) envB (.var "next_band") (.var "prev_band") (BitVec.ofNat 64 x.band) x.pb rfl rfl]
    rw [hband, show BitVec.ofNat 64 x.pb.toNat = x.pb by simp, beq_self_eq_true]
  change coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL (evalExtExpr (f + 4) envB _) .bool = _
  rw [himp]; rfl

private theorem hasType_fixed65536_iff (fuel : Nat) (v : ExtVal) :
    ExtVal.hasTypeBool opticsStreamSpec.structs [] (fuel + 1) v (.fixed 65536) = true ↔
      ∃ r : Int, v = .fixed 65536 r ∧ I64.inSignedRange r := by
  cases v with
  | fixed s r =>
    unfold ExtVal.hasTypeBool
    simp only [Bool.and_eq_true, decide_eq_true_eq, inI64RangeBool_eq_true_iff]
    constructor
    · rintro ⟨⟨_, rfl⟩, hlo, hhi⟩
      exact ⟨r, rfl, by unfold I64.inSignedRange I64.MIN_INT I64.MAX_INT; omega⟩
    · rintro ⟨r', h, hr⟩; cases h
      unfold I64.inSignedRange I64.MIN_INT I64.MAX_INT at hr
      exact ⟨⟨by decide, rfl⟩, by omega, by omega⟩
  | _ =>
    constructor
    · intro h; unfold ExtVal.hasTypeBool at h; cases h
    · rintro ⟨_, h, _⟩; cases h

private theorem hasType_vec3_iff (fuel : Nat) (v : ExtVal) :
    ExtVal.hasTypeBool opticsStreamSpec.structs [] (fuel + 2) v (.named "Vec3") = true ↔
      ∃ x y z : Int, v = vec3Val x y z ∧ I64.inSignedRange x ∧ I64.inSignedRange y ∧ I64.inSignedRange z := by
  cases v with
  | structVal sn fs =>
    change ExtVal.hasTypeBool opticsStreamSpec.structs [] ((fuel + 1) + 1) (.structVal sn fs) (.named "Vec3") = true ↔ _
    unfold ExtVal.hasTypeBool
    have hf : opticsStreamSpec.structs.find? (fun s => s.name == "Vec3") =
        some { name := "Vec3", isLinear := false, fields := [("x", .fixed 65536), ("y", .fixed 65536), ("z", .fixed 65536)] } := rfl
    rw [hf]; dsimp only
    constructor
    · intro h
      rcases fs with _ | ⟨⟨k1, v1⟩, _ | ⟨⟨k2, v2⟩, _ | ⟨⟨k3, v3⟩, _ | _⟩⟩⟩
      all_goals simp only [allZip2, Bool.and_eq_true, beq_iff_eq, Bool.and_true, Bool.and_false] at h
      all_goals try (exact absurd h Bool.false_ne_true)
      obtain ⟨rfl, ⟨rfl, h1⟩, ⟨rfl, h2⟩, rfl, h3⟩ := h
      obtain ⟨x, rfl, hx⟩ := (hasType_fixed65536_iff fuel v1).mp h1
      obtain ⟨y, rfl, hy⟩ := (hasType_fixed65536_iff fuel v2).mp h2
      obtain ⟨z, rfl, hz⟩ := (hasType_fixed65536_iff fuel v3).mp h3
      exact ⟨x, y, z, rfl, hx, hy, hz⟩
    · rintro ⟨x, y, z, h, hx, hy, hz⟩; cases h
      simp only [allZip2, beq_self_eq_true, Bool.true_and, Bool.and_true, Bool.and_eq_true]
      exact ⟨(hasType_fixed65536_iff fuel _).mpr ⟨x, rfl, hx⟩,
             (hasType_fixed65536_iff fuel _).mpr ⟨y, rfl, hy⟩,
             (hasType_fixed65536_iff fuel _).mpr ⟨z, rfl, hz⟩⟩
  | _ =>
    constructor
    · intro h; change ExtVal.hasTypeBool opticsStreamSpec.structs [] ((fuel + 1) + 1) _ (.named "Vec3") = true at h
      unfold ExtVal.hasTypeBool at h; cases h
    · rintro ⟨_, _, _, h, _⟩; cases h

private theorem hasType_rgb_iff (fuel : Nat) (v : ExtVal) :
    ExtVal.hasTypeBool opticsStreamSpec.structs [] (fuel + 2) v (.named "SpectrumRGB") = true ↔
      ∃ r g b : Int, v = rgbVal r g b ∧ I64.inSignedRange r ∧ I64.inSignedRange g ∧ I64.inSignedRange b := by
  cases v with
  | structVal sn fs =>
    change ExtVal.hasTypeBool opticsStreamSpec.structs [] ((fuel + 1) + 1) (.structVal sn fs) (.named "SpectrumRGB") = true ↔ _
    unfold ExtVal.hasTypeBool
    have hf : opticsStreamSpec.structs.find? (fun s => s.name == "SpectrumRGB") =
        some { name := "SpectrumRGB", isLinear := false, fields := [("r", .fixed 65536), ("g", .fixed 65536), ("b", .fixed 65536)] } := rfl
    rw [hf]; dsimp only
    constructor
    · intro h
      rcases fs with _ | ⟨⟨k1, v1⟩, _ | ⟨⟨k2, v2⟩, _ | ⟨⟨k3, v3⟩, _ | _⟩⟩⟩
      all_goals simp only [allZip2, Bool.and_eq_true, beq_iff_eq, Bool.and_true, Bool.and_false] at h
      all_goals try (exact absurd h Bool.false_ne_true)
      obtain ⟨rfl, ⟨rfl, h1⟩, ⟨rfl, h2⟩, rfl, h3⟩ := h
      obtain ⟨r, rfl, hr⟩ := (hasType_fixed65536_iff fuel v1).mp h1
      obtain ⟨g, rfl, hg⟩ := (hasType_fixed65536_iff fuel v2).mp h2
      obtain ⟨b, rfl, hb⟩ := (hasType_fixed65536_iff fuel v3).mp h3
      exact ⟨r, g, b, rfl, hr, hg, hb⟩
    · rintro ⟨r, g, b, h, hr, hg, hb⟩; cases h
      simp only [allZip2, beq_self_eq_true, Bool.true_and, Bool.and_true, Bool.and_eq_true]
      exact ⟨(hasType_fixed65536_iff fuel _).mpr ⟨r, rfl, hr⟩,
             (hasType_fixed65536_iff fuel _).mpr ⟨g, rfl, hg⟩,
             (hasType_fixed65536_iff fuel _).mpr ⟨b, rfl, hb⟩⟩
  | _ =>
    constructor
    · intro h; change ExtVal.hasTypeBool opticsStreamSpec.structs [] ((fuel + 1) + 1) _ (.named "SpectrumRGB") = true at h
      unfold ExtVal.hasTypeBool at h; cases h
    · rintro ⟨_, _, _, h, _⟩; cases h

private theorem hasType_mat_iff (fuel : Nat) (v : ExtVal) :
    ExtVal.hasTypeBool opticsStreamSpec.structs [] (fuel + 3) v (.named "MaterialPBR") = true ↔
      ∃ ar ag ab rough met : Int, v = matVal ar ag ab rough met ∧
        I64.inSignedRange ar ∧ I64.inSignedRange ag ∧ I64.inSignedRange ab ∧
        I64.inSignedRange rough ∧ I64.inSignedRange met := by
  cases v with
  | structVal sn fs =>
    change ExtVal.hasTypeBool opticsStreamSpec.structs [] ((fuel + 2) + 1) (.structVal sn fs) (.named "MaterialPBR") = true ↔ _
    unfold ExtVal.hasTypeBool
    have hf : opticsStreamSpec.structs.find? (fun s => s.name == "MaterialPBR") =
        some { name := "MaterialPBR", isLinear := false,
               fields := [("albedo", .named "SpectrumRGB"), ("roughness", .fixed 65536), ("metallic", .fixed 65536)] } := rfl
    rw [hf]; dsimp only
    constructor
    · intro h
      rcases fs with _ | ⟨⟨k1, v1⟩, _ | ⟨⟨k2, v2⟩, _ | ⟨⟨k3, v3⟩, _ | _⟩⟩⟩
      all_goals simp only [allZip2, Bool.and_eq_true, beq_iff_eq, Bool.and_true, Bool.and_false] at h
      all_goals try (exact absurd h Bool.false_ne_true)
      obtain ⟨rfl, ⟨rfl, h1⟩, ⟨rfl, h2⟩, rfl, h3⟩ := h
      obtain ⟨ar, ag, ab, rfl, har, hag, hab⟩ := (hasType_rgb_iff fuel v1).mp h1
      obtain ⟨rough, rfl, hro⟩ := (hasType_fixed65536_iff (fuel + 1) v2).mp h2
      obtain ⟨met, rfl, hme⟩ := (hasType_fixed65536_iff (fuel + 1) v3).mp h3
      exact ⟨ar, ag, ab, rough, met, rfl, har, hag, hab, hro, hme⟩
    · rintro ⟨ar, ag, ab, rough, met, h, har, hag, hab, hro, hme⟩; cases h
      simp only [allZip2, beq_self_eq_true, Bool.true_and, Bool.and_true, Bool.and_eq_true]
      exact ⟨(hasType_rgb_iff fuel _).mpr ⟨ar, ag, ab, rfl, har, hag, hab⟩,
             (hasType_fixed65536_iff (fuel + 1) _).mpr ⟨rough, rfl, hro⟩,
             (hasType_fixed65536_iff (fuel + 1) _).mpr ⟨met, rfl, hme⟩⟩
  | _ =>
    constructor
    · intro h; change ExtVal.hasTypeBool opticsStreamSpec.structs [] ((fuel + 2) + 1) _ (.named "MaterialPBR") = true at h
      unfold ExtVal.hasTypeBool at h; cases h
    · rintro ⟨_, _, _, _, _, h, _⟩; cases h

private theorem unpack_optics_types (st inp : List ExtVal)
    (hst : extStatesMatchVals opticsStreamSpec.structs [] opticsStreamSpec.states st)
    (hin : extDeclsMatchVals opticsStreamSpec.structs [] opticsStreamSpec.inputs inp) :
    ∃ x : OpticsIn, st = x.stVals ∧ inp = x.inVals ∧
      I64.inSignedRange x.pl ∧
      I64.inSignedRange x.t0 ∧ I64.inSignedRange x.t1 ∧ I64.inSignedRange x.t2 ∧ I64.inSignedRange x.t3 := by
  obtain ⟨hstLen, hstTy⟩ := hst
  obtain ⟨hinLen, hinTy⟩ := hin
  rcases st with _ | ⟨vpb, _ | ⟨vpl, _ | ⟨vfi, _ | _⟩⟩⟩
  all_goals try (simp [opticsStreamSpec] at hstLen)
  rcases inp with _ | ⟨vsamp, _ | ⟨vpal, _ | _⟩⟩
  all_goals try (simp [opticsStreamSpec] at hinLen)
  have hpbTy := hstTy 0 (by decide) (by simp)
  have hplTy := hstTy 1 (by decide) (by simp)
  have hfiTy := hstTy 2 (by decide) (by simp)
  cases vpb with | u64 pb => _ | _ => cases hpbTy
  obtain ⟨pl, rfl, hplR⟩ := (hasType_fixed65536_iff 31 vpl).mp hplTy
  cases vfi with | u64 fi => _ | _ => cases hfiTy
  have hsampTy := hinTy 0 (by decide) (by simp)
  cases vsamp with
  | structVal snS fsS =>
    change ExtVal.hasTypeBool opticsStreamSpec.structs [] 32 (.structVal snS fsS) (.named "SurfaceSample") = true at hsampTy
    unfold ExtVal.hasTypeBool at hsampTy
    have hfS : opticsStreamSpec.structs.find? (fun s => s.name == "SurfaceSample") =
        some { name := "SurfaceSample", isLinear := false,
               fields := [("normal", .named "Vec3"), ("view_dir", .named "Vec3"), ("light_dir", .named "Vec3"),
                          ("light_rad", .named "SpectrumRGB"), ("mat", .named "MaterialPBR")] } := rfl
    rw [hfS] at hsampTy; dsimp only at hsampTy
    rcases fsS with _ | ⟨⟨kn, vn⟩, _ | ⟨⟨kv, vv⟩, _ | ⟨⟨kl, vl⟩, _ | ⟨⟨klr, vlr⟩, _ | ⟨⟨km, vm⟩, _ | _⟩⟩⟩⟩⟩
    all_goals simp only [allZip2, Bool.and_eq_true, beq_iff_eq, Bool.and_true, Bool.and_false] at hsampTy
    all_goals try (exact absurd hsampTy Bool.false_ne_true)
    obtain ⟨rfl, ⟨rfl, htn⟩, ⟨rfl, htv⟩, ⟨rfl, htl⟩, ⟨rfl, htlr⟩, rfl, htm⟩ := hsampTy
    obtain ⟨nx, ny, nz, rfl, _, _, _⟩ := (hasType_vec3_iff 29 vn).mp htn
    obtain ⟨vx, vy, vz, rfl, _, _, _⟩ := (hasType_vec3_iff 29 vv).mp htv
    obtain ⟨lx, ly, lz, rfl, _, _, _⟩ := (hasType_vec3_iff 29 vl).mp htl
    obtain ⟨lr, lg, lb, rfl, _, _, _⟩ := (hasType_rgb_iff 29 vlr).mp htlr
    obtain ⟨ar, ag, ab, rough, met, rfl, _, _, _, _, _⟩ := (hasType_mat_iff 28 vm).mp htm
    have hpalTy := hinTy 1 (by decide) (by simp)
    cases vpal with
    | structVal snP fsP =>
      change ExtVal.hasTypeBool opticsStreamSpec.structs [] 32 (.structVal snP fsP) (.named "CelPalette") = true at hpalTy
      unfold ExtVal.hasTypeBool at hpalTy
      have hfP : opticsStreamSpec.structs.find? (fun s => s.name == "CelPalette") =
          some { name := "CelPalette", isLinear := false,
                 fields := [("band_count", .u64), ("thresholds", .array (.fixed 65536) 4 4),
                            ("palette", .array (.named "SpectrumRGB") 4 4),
                            ("rim_edge_cutoff", .fixed 65536), ("hysteresis", .fixed 65536)] } := rfl
      rw [hfP] at hpalTy; dsimp only at hpalTy
      rcases fsP with _ | ⟨⟨kbc, vbc⟩, _ | ⟨⟨kth, vth⟩, _ | ⟨⟨kpl, vpalArr⟩, _ | ⟨⟨krim, vrim⟩, _ | ⟨⟨khyst, vhyst⟩, _ | _⟩⟩⟩⟩⟩
      all_goals simp only [allZip2, Bool.and_eq_true, beq_iff_eq, Bool.and_true, Bool.and_false] at hpalTy
      all_goals try (exact absurd hpalTy Bool.false_ne_true)
      obtain ⟨rfl, ⟨rfl, htbc⟩, ⟨rfl, htth⟩, ⟨rfl, htpal⟩, ⟨rfl, htrim⟩, rfl, hthyst⟩ := hpalTy
      cases vbc with | u64 bc => _ | _ => cases htbc
      obtain ⟨rim, rfl, _⟩ := (hasType_fixed65536_iff 30 vrim).mp htrim
      obtain ⟨hyst, rfl, _⟩ := (hasType_fixed65536_iff 30 vhyst).mp hthyst
      cases vth with | arr ths => _ | _ => cases htth
      unfold ExtVal.hasTypeBool at htth
      rcases ths with _ | ⟨vt0, _ | ⟨vt1, _ | ⟨vt2, _ | ⟨vt3, _ | _⟩⟩⟩⟩
      all_goals simp only [List.length_nil, List.length_cons, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at htth
      all_goals try (omega)
      obtain ⟨_, ht0b, ht1b, ht2b, ht3b⟩ := htth
      obtain ⟨t0, rfl, ht0⟩ := (hasType_fixed65536_iff 29 vt0).mp ht0b
      obtain ⟨t1, rfl, ht1⟩ := (hasType_fixed65536_iff 29 vt1).mp ht1b
      obtain ⟨t2, rfl, ht2⟩ := (hasType_fixed65536_iff 29 vt2).mp ht2b
      obtain ⟨t3, rfl, ht3⟩ := (hasType_fixed65536_iff 29 vt3).mp ht3b
      cases vpalArr with | arr pals => _ | _ => cases htpal
      unfold ExtVal.hasTypeBool at htpal
      rcases pals with _ | ⟨vp0, _ | ⟨vp1, _ | ⟨vp2, _ | ⟨vp3, _ | _⟩⟩⟩⟩
      all_goals simp only [List.length_nil, List.length_cons, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at htpal
      all_goals try (omega)
      obtain ⟨_, hp0b, hp1b, hp2b, hp3b⟩ := htpal
      obtain ⟨p0r, p0g, p0b, rfl, _, _, _⟩ := (hasType_rgb_iff 28 vp0).mp hp0b
      obtain ⟨p1r, p1g, p1b, rfl, _, _, _⟩ := (hasType_rgb_iff 28 vp1).mp hp1b
      obtain ⟨p2r, p2g, p2b, rfl, _, _, _⟩ := (hasType_rgb_iff 28 vp2).mp hp2b
      obtain ⟨p3r, p3g, p3b, rfl, _, _, _⟩ := (hasType_rgb_iff 28 vp3).mp hp3b
      let x : OpticsIn :=
        { pb := pb, pl := pl, fi := fi, nx := nx, ny := ny, nz := nz, vx := vx, vy := vy, vz := vz,
          lx := lx, ly := ly, lz := lz, lr := lr, lg := lg, lb := lb, ar := ar, ag := ag, ab := ab,
          rough := rough, met := met, bc := bc, t0 := t0, t1 := t1, t2 := t2, t3 := t3,
          p0r := p0r, p0g := p0g, p0b := p0b, p1r := p1r, p1g := p1g, p1b := p1b,
          p2r := p2r, p2g := p2g, p2b := p2b, p3r := p3r, p3g := p3g, p3b := p3b, rim := rim, hyst := hyst }
      exact ⟨x, rfl, rfl, hplR, ht0, ht1, ht2, ht3⟩
    | _ => cases hpalTy
  | _ => cases hsampTy

private theorem optics_params_valid :
    extParamsValid opticsStreamSpec.structs [] opticsStreamSpec.defs opticsStreamSpec.params physicsDomainHooks := by
  intro p hp
  simp only [opticsStreamSpec, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨.fixed 65536 65536, rfl, rfl⟩
  · exact ⟨.rat 1 256, rfl, rfl⟩

private theorem unpack_optics_domain (st inp : List ExtVal) (tape : EntropyTape)
    (hdom : extStreamDomain opticsStreamSpec st physicsDomainHooks)
    (hadm : extStreamInputsAdmissible opticsStreamSpec st inp (some tape) physicsDomainHooks) :
    ∃ x : OpticsIn, st = x.stVals ∧ inp = x.inVals ∧ x.Valid := by
  obtain ⟨_, hstM, hinv⟩ := hdom
  obtain ⟨hinM, hreq, _⟩ := hadm
  obtain ⟨x, rfl, rfl, _, ht0, ht1, ht2, ht3⟩ := unpack_optics_types st inp hstM hinM
  have hinv0 := hinv (opticsStreamSpec.invariants[0]'(by decide)) (List.getElem_mem _)
  have hinv1 := hinv (opticsStreamSpec.invariants[1]'(by decide)) (List.getElem_mem _)
  have hreq0 := hreq (opticsStreamSpec.requires[0]'(by decide)) (List.getElem_mem _)
  have hreq1 := hreq (opticsStreamSpec.requires[1]'(by decide)) (List.getElem_mem _)
  have hreq2 := hreq (opticsStreamSpec.requires[2]'(by decide)) (List.getElem_mem _)
  have hreq3 := hreq (opticsStreamSpec.requires[3]'(by decide)) (List.getElem_mem _)
  have hreq4 := hreq (opticsStreamSpec.requires[4]'(by decide)) (List.getElem_mem _)
  have hreq5 := hreq (opticsStreamSpec.requires[5]'(by decide)) (List.getElem_mem _)
  have hreq6 := hreq (opticsStreamSpec.requires[6]'(by decide)) (List.getElem_mem _)
  have hreq7 := hreq (opticsStreamSpec.requires[7]'(by decide)) (List.getElem_mem _)
  have hpb4 : x.pb.toNat < 4 := by
    change ExtVal.bool (decide (Int.ofNat x.pb.toNat < Int.ofNat (4#64 : Word).toNat)) = ExtVal.bool true at hinv0
    rw [ExtVal.bool.injEq, decide_eq_true_eq, ofNat_lt_ofNat] at hinv0
    have h4 : (4#64 : Word).toNat = 4 := rfl; omega
  have hplB : 0 ≤ x.pl ∧ x.pl ≤ 1048576 := by
    change evalExtExpr 256 (extStreamStateEnv opticsStreamSpec x.stVals none physicsDomainHooks)
      (.binOp .and
        (.binOp .ge (.var "prev_lum") (.call "fixed_raw" [.u64Lit 0#64]))
        (.binOp .le (.var "prev_lum") (.call "fixed_raw" [.u64Lit 1048576#64]))) = ExtVal.bool true at hinv1
    obtain ⟨h1, h2⟩ := evalV3Expr_and_eq_true 255 _ _ _ hinv1
    change ExtVal.bool (decide (0 ≤ x.pl)) = ExtVal.bool true at h1
    change ExtVal.bool (decide (x.pl ≤ 1048576)) = ExtVal.bool true at h2
    rw [ExtVal.bool.injEq, decide_eq_true_eq] at h1 h2
    exact ⟨h1, h2⟩
  let entBs := extEntropyBindings opticsStreamSpec.entropies (some tape)
  let paramBs := evalExtParams opticsStreamSpec.structs [] opticsStreamSpec.defs opticsStreamSpec.params physicsDomainHooks
  let stBs := opticsStreamSpec.states.zipWith (fun sd v => (sd.name, v)) x.stVals
  let inBs := opticsStreamSpec.inputs.zipWith (fun p v => (p.name, v)) x.inVals
  let envReq : ExtEnv :=
    { locals := inBs, vars := stBs ++ entBs ++ paramBs, oldVars := stBs ++ entBs ++ paramBs,
       defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs, enums := [], hooks := physicsDomainHooks }
  have hunitReq : lookupStr envReq.vars "UNIT_ONE" = some (.fixed 65536 65536) := rfl
  have hpalReq : (2 ≤ x.bc.toNat ∧ x.bc.toNat ≤ 4) ∧ (0 < x.rim ∧ x.rim < 32768) ∧ (0 ≤ x.hyst ∧ x.hyst ≤ 4096) := by
    change evalExtExpr 256 envReq (.call "valid_cel_palette" [.var "palette"]) = .bool true at hreq0
    obtain ⟨b, hb, hbt⟩ := eval_valid_cel_palette_bool 243 envReq (.var "palette") x rfl rfl rfl hunitReq rfl
    rw [hb, ExtVal.bool.injEq] at hreq0
    exact hbt hreq0
  have hmatReq : (0 ≤ x.ar ∧ x.ar ≤ 65536) ∧ (0 ≤ x.ag ∧ x.ag ≤ 65536) ∧ (0 ≤ x.ab ∧ x.ab ≤ 65536) ∧
      (1024 ≤ x.rough ∧ x.rough ≤ 65536) ∧ (0 ≤ x.met ∧ x.met ≤ 65536) := by
    change evalExtExpr 256 envReq (.call "energy_conserving_brdf" [.field (.var "sample") "mat"]) = .bool true at hreq1
    rw [eval_energy_conserving_brdf 244 envReq _ x.ar x.ag x.ab x.rough x.met rfl rfl rfl hunitReq rfl] at hreq1
    simp only [ExtVal.bool.injEq, Bool.and_eq_true, decide_eq_true_eq] at hreq1
    exact ⟨hreq1.1.1.1.1.1, hreq1.1.1.1.1.2, hreq1.1.1.1.2, ⟨hreq1.1.1.2, hreq1.1.2⟩, hreq1.2⟩
  have hpbBc : x.pb.toNat < x.bc.toNat := by
    change ExtVal.bool (decide (Int.ofNat x.pb.toNat < Int.ofNat x.bc.toNat)) = ExtVal.bool true at hreq2
    rw [ExtVal.bool.injEq, decide_eq_true_eq, ofNat_lt_ofNat] at hreq2; exact hreq2
  have habs65 : ∀ z : Int, Int.ofNat z.natAbs ≤ 65536 → -65536 ≤ z ∧ z ≤ 65536 := by
    intro z hz
    cases z with
    | ofNat n =>
      change (n : Int) ≤ 65536 at hz
      change -65536 ≤ (n : Int) ∧ (n : Int) ≤ 65536; omega
    | negSucc n =>
      change ((n + 1 : Nat) : Int) ≤ 65536 at hz
      change -65536 ≤ -((n + 1 : Nat) : Int) ∧ -((n + 1 : Nat) : Int) ≤ 65536; omega
  have hnormReq : (-65536 ≤ x.nx ∧ x.nx ≤ 65536) ∧ (-65536 ≤ x.ny ∧ x.ny ≤ 65536) ∧ (-65536 ≤ x.nz ∧ x.nz ≤ 65536) := by
    change evalExtExpr 256 envReq
      (.binOp .and (.binOp .and
        (.binOp .le (.call "abs" [.field (.field (.var "sample") "normal") "x"]) (.call "fixed_raw" [.u64Lit 65536#64]))
        (.binOp .le (.call "abs" [.field (.field (.var "sample") "normal") "y"]) (.call "fixed_raw" [.u64Lit 65536#64])))
        (.binOp .le (.call "abs" [.field (.field (.var "sample") "normal") "z"]) (.call "fixed_raw" [.u64Lit 65536#64]))) = ExtVal.bool true at hreq3
    obtain ⟨h12, hz⟩ := evalV3Expr_and_eq_true 255 _ _ _ hreq3
    obtain ⟨hx, hy⟩ := evalV3Expr_and_eq_true 254 _ _ _ h12
    change ExtVal.bool (decide (Int.ofNat x.nx.natAbs ≤ 65536)) = ExtVal.bool true at hx
    change ExtVal.bool (decide (Int.ofNat x.ny.natAbs ≤ 65536)) = ExtVal.bool true at hy
    change ExtVal.bool (decide (Int.ofNat x.nz.natAbs ≤ 65536)) = ExtVal.bool true at hz
    rw [ExtVal.bool.injEq, decide_eq_true_eq] at hx hy hz
    exact ⟨habs65 x.nx hx, habs65 x.ny hy, habs65 x.nz hz⟩
  have hviewReq : (-65536 ≤ x.vx ∧ x.vx ≤ 65536) ∧ (-65536 ≤ x.vy ∧ x.vy ≤ 65536) ∧ (-65536 ≤ x.vz ∧ x.vz ≤ 65536) := by
    change evalExtExpr 256 envReq
      (.binOp .and (.binOp .and
        (.binOp .le (.call "abs" [.field (.field (.var "sample") "view_dir") "x"]) (.call "fixed_raw" [.u64Lit 65536#64]))
        (.binOp .le (.call "abs" [.field (.field (.var "sample") "view_dir") "y"]) (.call "fixed_raw" [.u64Lit 65536#64])))
        (.binOp .le (.call "abs" [.field (.field (.var "sample") "view_dir") "z"]) (.call "fixed_raw" [.u64Lit 65536#64]))) = ExtVal.bool true at hreq4
    obtain ⟨h12, hz⟩ := evalV3Expr_and_eq_true 255 _ _ _ hreq4
    obtain ⟨hx, hy⟩ := evalV3Expr_and_eq_true 254 _ _ _ h12
    change ExtVal.bool (decide (Int.ofNat x.vx.natAbs ≤ 65536)) = ExtVal.bool true at hx
    change ExtVal.bool (decide (Int.ofNat x.vy.natAbs ≤ 65536)) = ExtVal.bool true at hy
    change ExtVal.bool (decide (Int.ofNat x.vz.natAbs ≤ 65536)) = ExtVal.bool true at hz
    rw [ExtVal.bool.injEq, decide_eq_true_eq] at hx hy hz
    exact ⟨habs65 x.vx hx, habs65 x.vy hy, habs65 x.vz hz⟩
  have hlightReq : (-65536 ≤ x.lx ∧ x.lx ≤ 65536) ∧ (-65536 ≤ x.ly ∧ x.ly ≤ 65536) ∧ (-65536 ≤ x.lz ∧ x.lz ≤ 65536) := by
    change evalExtExpr 256 envReq
      (.binOp .and (.binOp .and
        (.binOp .le (.call "abs" [.field (.field (.var "sample") "light_dir") "x"]) (.call "fixed_raw" [.u64Lit 65536#64]))
        (.binOp .le (.call "abs" [.field (.field (.var "sample") "light_dir") "y"]) (.call "fixed_raw" [.u64Lit 65536#64])))
        (.binOp .le (.call "abs" [.field (.field (.var "sample") "light_dir") "z"]) (.call "fixed_raw" [.u64Lit 65536#64]))) = ExtVal.bool true at hreq5
    obtain ⟨h12, hz⟩ := evalV3Expr_and_eq_true 255 _ _ _ hreq5
    obtain ⟨hx, hy⟩ := evalV3Expr_and_eq_true 254 _ _ _ h12
    change ExtVal.bool (decide (Int.ofNat x.lx.natAbs ≤ 65536)) = ExtVal.bool true at hx
    change ExtVal.bool (decide (Int.ofNat x.ly.natAbs ≤ 65536)) = ExtVal.bool true at hy
    change ExtVal.bool (decide (Int.ofNat x.lz.natAbs ≤ 65536)) = ExtVal.bool true at hz
    rw [ExtVal.bool.injEq, decide_eq_true_eq] at hx hy hz
    exact ⟨habs65 x.lx hx, habs65 x.ly hy, habs65 x.lz hz⟩
  have hlrReq : (0 ≤ x.lr ∧ x.lr ≤ 65536) ∧ (0 ≤ x.lg ∧ x.lg ≤ 65536) ∧ (0 ≤ x.lb ∧ x.lb ≤ 65536) := by
    change evalExtExpr 256 envReq
      (.binOp .and (.binOp .and
        (.call "unit_channel" [.field (.field (.var "sample") "light_rad") "r"])
        (.call "unit_channel" [.field (.field (.var "sample") "light_rad") "g"]))
        (.call "unit_channel" [.field (.field (.var "sample") "light_rad") "b"])) = ExtVal.bool true at hreq6
    obtain ⟨h12, hb⟩ := evalV3Expr_and_eq_true 255 _ _ _ hreq6
    obtain ⟨hr, hg⟩ := evalV3Expr_and_eq_true 254 _ _ _ h12
    rw [eval_unit_channel 249 envReq _ x.lr rfl rfl rfl hunitReq rfl] at hr
    rw [eval_unit_channel 249 envReq _ x.lg rfl rfl rfl hunitReq rfl] at hg
    rw [eval_unit_channel 250 envReq _ x.lb rfl rfl rfl hunitReq rfl] at hb
    rw [ExtVal.bool.injEq, decide_eq_true_eq] at hr hg hb
    exact ⟨hr, hg, hb⟩
  have hpalCols :
      (0 ≤ x.p0r ∧ x.p0r ≤ 65536) ∧ (0 ≤ x.p0g ∧ x.p0g ≤ 65536) ∧ (0 ≤ x.p0b ∧ x.p0b ≤ 65536) ∧
      (0 ≤ x.p1r ∧ x.p1r ≤ 65536) ∧ (0 ≤ x.p1g ∧ x.p1g ≤ 65536) ∧ (0 ≤ x.p1b ∧ x.p1b ≤ 65536) ∧
      (0 ≤ x.p2r ∧ x.p2r ≤ 65536) ∧ (0 ≤ x.p2g ∧ x.p2g ≤ 65536) ∧ (0 ≤ x.p2b ∧ x.p2b ≤ 65536) ∧
      (0 ≤ x.p3r ∧ x.p3r ≤ 65536) ∧ (0 ≤ x.p3g ∧ x.p3g ≤ 65536) ∧ (0 ≤ x.p3b ∧ x.p3b ≤ 65536) := by
    let bodyR : ExtExpr :=
      .binOp .and (.binOp .and
        (.call "unit_channel" [.field (.index (.field (.var "palette") "palette") (.var "b")) "r"])
        (.call "unit_channel" [.field (.index (.field (.var "palette") "palette") (.var "b")) "g"]))
        (.call "unit_channel" [.field (.index (.field (.var "palette") "palette") (.var "b")) "b"])
    have hreq7' : evalExtExpr (254 + 2) envReq (.forallRange "b" (.u64Lit 0#64) (.u64Lit 4#64) bodyR) = ExtVal.bool true := hreq7
    have h0 : evalExtExpr (254 + 1) (envReq.bind "b" (.u64 (BitVec.ofNat 64 0))) bodyR =
        .bool (decide (0 ≤ x.p0r ∧ x.p0r ≤ 65536) && decide (0 ≤ x.p0g ∧ x.p0g ≤ 65536) && decide (0 ≤ x.p0b ∧ x.p0b ≤ 65536)) :=
      evalV3Expr_and 254 _ _ _ _ _
        (evalV3Expr_and 253 _ _ _ _ _
          (eval_unit_channel 248 _ _ x.p0r rfl rfl rfl hunitReq rfl)
          (eval_unit_channel 248 _ _ x.p0g rfl rfl rfl hunitReq rfl))
        (eval_unit_channel 249 _ _ x.p0b rfl rfl rfl hunitReq rfl)
    have h1 : evalExtExpr (254 + 1) (envReq.bind "b" (.u64 (BitVec.ofNat 64 1))) bodyR =
        .bool (decide (0 ≤ x.p1r ∧ x.p1r ≤ 65536) && decide (0 ≤ x.p1g ∧ x.p1g ≤ 65536) && decide (0 ≤ x.p1b ∧ x.p1b ≤ 65536)) :=
      evalV3Expr_and 254 _ _ _ _ _
        (evalV3Expr_and 253 _ _ _ _ _
          (eval_unit_channel 248 _ _ x.p1r rfl rfl rfl hunitReq rfl)
          (eval_unit_channel 248 _ _ x.p1g rfl rfl rfl hunitReq rfl))
        (eval_unit_channel 249 _ _ x.p1b rfl rfl rfl hunitReq rfl)
    have h2 : evalExtExpr (254 + 1) (envReq.bind "b" (.u64 (BitVec.ofNat 64 2))) bodyR =
        .bool (decide (0 ≤ x.p2r ∧ x.p2r ≤ 65536) && decide (0 ≤ x.p2g ∧ x.p2g ≤ 65536) && decide (0 ≤ x.p2b ∧ x.p2b ≤ 65536)) :=
      evalV3Expr_and 254 _ _ _ _ _
        (evalV3Expr_and 253 _ _ _ _ _
          (eval_unit_channel 248 _ _ x.p2r rfl rfl rfl hunitReq rfl)
          (eval_unit_channel 248 _ _ x.p2g rfl rfl rfl hunitReq rfl))
        (eval_unit_channel 249 _ _ x.p2b rfl rfl rfl hunitReq rfl)
    have h3 : evalExtExpr (254 + 1) (envReq.bind "b" (.u64 (BitVec.ofNat 64 3))) bodyR =
        .bool (decide (0 ≤ x.p3r ∧ x.p3r ≤ 65536) && decide (0 ≤ x.p3g ∧ x.p3g ≤ 65536) && decide (0 ≤ x.p3b ∧ x.p3b ≤ 65536)) :=
      evalV3Expr_and 254 _ _ _ _ _
        (evalV3Expr_and 253 _ _ _ _ _
          (eval_unit_channel 248 _ _ x.p3r rfl rfl rfl hunitReq rfl)
          (eval_unit_channel 248 _ _ x.p3g rfl rfl rfl hunitReq rfl))
        (eval_unit_channel 249 _ _ x.p3b rfl rfl rfl hunitReq rfl)
    rw [evalV3Expr_forall4_bool 254 envReq "b" bodyR _ _ _ _ h0 h1 h2 h3] at hreq7'
    simp only [ExtVal.bool.injEq, Bool.and_eq_true, decide_eq_true_eq] at hreq7'
    exact ⟨hreq7'.1.1.1.1.1, hreq7'.1.1.1.1.2, hreq7'.1.1.1.2,
           hreq7'.1.1.2.1.1, hreq7'.1.1.2.1.2, hreq7'.1.1.2.2,
           hreq7'.1.2.1.1, hreq7'.1.2.1.2, hreq7'.1.2.2,
           hreq7'.2.1.1, hreq7'.2.1.2, hreq7'.2.2⟩
  exact ⟨x, rfl, rfl,
    { hpb4 := hpb4, hpbBc := hpbBc, hpl := hplB,
      hnx := hnormReq.1, hny := hnormReq.2.1, hnz := hnormReq.2.2,
      hvx := hviewReq.1, hvy := hviewReq.2.1, hvz := hviewReq.2.2,
      hlx := hlightReq.1, hly := hlightReq.2.1, hlz := hlightReq.2.2,
      hlr := hlrReq.1, hlg := hlrReq.2.1, hlb := hlrReq.2.2,
      har := hmatReq.1, hag := hmatReq.2.1, hab := hmatReq.2.2.1,
      hrough := hmatReq.2.2.2.1, hmet := hmatReq.2.2.2.2,
      hbc := hpalReq.1, ht0 := ht0, ht1 := ht1, ht2 := ht2, ht3 := ht3,
      hp0r := hpalCols.1, hp0g := hpalCols.2.1, hp0b := hpalCols.2.2.1,
      hp1r := hpalCols.2.2.2.1, hp1g := hpalCols.2.2.2.2.1, hp1b := hpalCols.2.2.2.2.2.1,
      hp2r := hpalCols.2.2.2.2.2.2.1, hp2g := hpalCols.2.2.2.2.2.2.2.1, hp2b := hpalCols.2.2.2.2.2.2.2.2.1,
      hp3r := hpalCols.2.2.2.2.2.2.2.2.2.1, hp3g := hpalCols.2.2.2.2.2.2.2.2.2.2.1, hp3b := hpalCols.2.2.2.2.2.2.2.2.2.2.2,
      hrim := hpalReq.2.1, hhyst := hpalReq.2.2 }⟩

private theorem postSt_domain (x : OpticsIn) (hv : x.Valid) :
    extStreamDomain opticsStreamSpec x.postStVals physicsDomainHooks := by
  have hb := (optics_band_lt x hv).2
  have hl := optics_lum_bounds x hv
  have hbt : (BitVec.ofNat 64 x.band).toNat = x.band := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨optics_params_valid, ⟨rfl, fun i hi _ => ?_⟩, fun inv hinv => ?_⟩
  · have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp [opticsStreamSpec] at hi; omega
    rcases hi3 with rfl | rfl | rfl
    · rfl
    · exact (hasType_fixed65536_iff 31 _).mpr ⟨x.lum, rfl, inSignedRange_of_bounds _ (by omega) (by omega)⟩
    · rfl
  · simp only [opticsStreamSpec, List.mem_cons, List.not_mem_nil, or_false] at hinv
    rcases hinv with rfl | rfl
    · change evalExtExpr 256 (extStreamStateEnv opticsStreamSpec x.postStVals none physicsDomainHooks) (.binOp .lt (.var "prev_band") (.u64Lit 4#64)) = .bool true
      have hev : evalExtExpr 256 (extStreamStateEnv opticsStreamSpec x.postStVals none physicsDomainHooks) (.binOp .lt (.var "prev_band") (.u64Lit 4#64)) =
          .bool (decide (Int.ofNat (BitVec.ofNat 64 x.band).toNat < Int.ofNat (4#64 : Word).toNat)) := rfl
      rw [hev, ExtVal.bool.injEq, decide_eq_true_eq, ofNat_lt_ofNat, hbt]
      have h4 : (4#64 : Word).toNat = 4 := rfl
      omega
    · change evalExtExpr 256 (extStreamStateEnv opticsStreamSpec x.postStVals none physicsDomainHooks)
        (.binOp .and
          (.binOp .ge (.var "prev_lum") (.call "fixed_raw" [.u64Lit 0#64]))
          (.binOp .le (.var "prev_lum") (.call "fixed_raw" [.u64Lit 1048576#64]))) = .bool true
      have hge : evalExtExpr 255 (extStreamStateEnv opticsStreamSpec x.postStVals none physicsDomainHooks)
          (.binOp .ge (.var "prev_lum") (.call "fixed_raw" [.u64Lit 0#64])) = .bool (decide (0 ≤ x.lum)) := rfl
      have hle : evalExtExpr 255 (extStreamStateEnv opticsStreamSpec x.postStVals none physicsDomainHooks)
          (.binOp .le (.var "prev_lum") (.call "fixed_raw" [.u64Lit 1048576#64])) = .bool (decide (x.lum ≤ 1048576)) := rfl
      rw [evalV3Expr_and 255 _ _ _ _ _ hge hle, ExtVal.bool.injEq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      omega

private theorem v3ValEqAux_rgb_refl (r g b : Int) :
    extValEqAux 32 (rgbVal r g b) (rgbVal r g b) = some true := by
  have h1 : ∀ z : Int, extValEqAux 31 (.fixed 65536 z) (.fixed 65536 z) = some true := fun z => by
    unfold extValEqAux; simp
  unfold rgbVal; unfold extValEqAux; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  unfold extValEqAux.extFieldListEqAux; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h1]
  unfold extValEqAux.extFieldListEqAux; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h1]
  unfold extValEqAux.extFieldListEqAux; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h1]
  unfold extValEqAux.extFieldListEqAux; rfl

private theorem optics_step_valid (x : OpticsIn) (hv : x.Valid) (tape : EntropyTape) :
    extStreamStepValid opticsStreamSpec x.stVals x.inVals x.postStVals x.outVals (some tape) [] physicsDomainHooks := by
  obtain ⟨hrr, hrg, hrb⟩ := optics_rad_bounds x hv
  have hl := optics_lum_bounds x hv
  obtain ⟨hpr, hpg, hpb⟩ := optics_pix_bounds x hv
  have hblt := optics_band_lt x hv
  have hclt := optics_clampedBand_lt x hv
  have hrawLe := optics_rawBand_le_bc x hv
  have hbcB := hv.hbc
  have hbt : (BitVec.ofNat 64 x.band).toNat = x.band := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hrawt : (BitVec.ofNat 64 x.rawBand).toNat = x.rawBand := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨(postSt_domain x hv).2.1, ⟨rfl, fun i hi _ => ?_⟩, fun ens hens => by simp [opticsStreamSpec] at hens, Or.inr ?_⟩
  · have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [opticsStreamSpec] at hi; omega
    rcases hi4 with rfl | rfl | rfl | rfl
    · exact (hasType_rgb_iff 30 _).mpr ⟨x.radR, x.radG, x.radB, rfl,
        inSignedRange_of_bounds _ (by omega) (by omega), inSignedRange_of_bounds _ (by omega) (by omega),
        inSignedRange_of_bounds _ (by omega) (by omega)⟩
    · exact (hasType_rgb_iff 30 _).mpr ⟨x.pixR, x.pixG, x.pixB, rfl,
        inSignedRange_of_bounds _ (by omega) (by omega), inSignedRange_of_bounds _ (by omega) (by omega),
        inSignedRange_of_bounds _ (by omega) (by omega)⟩
    · rfl
    · change (inI64RangeBool x.lum && decide (0 < 65536 ∧ 65536 < 2 ^ 64 ∧ 0 < 256)) = true
      rw [(inI64RangeBool_eq_true_iff x.lum).mpr ⟨by omega, by omega⟩]; rfl
  · let paramBs := evalExtParams opticsStreamSpec.structs [] opticsStreamSpec.defs opticsStreamSpec.params physicsDomainHooks
    let entBs := extEntropyBindings opticsStreamSpec.entropies (some tape)
    let oldStBs := opticsStreamSpec.states.zipWith (fun sd v => (sd.name, v)) x.stVals
    let newStBs := opticsStreamSpec.states.zipWith (fun sd v => (sd.name, v)) x.postStVals
    let inBs := opticsStreamSpec.inputs.zipWith (fun p v => (p.name, v)) x.inVals
    let outBs := opticsStreamSpec.outputs.zipWith (fun p v => (p.name, v)) x.outVals
    let envPre : ExtEnv :=
      { locals := outBs ++ inBs, vars := oldStBs ++ entBs ++ paramBs, oldVars := oldStBs ++ entBs ++ paramBs,
         defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs, enums := [], hooks := physicsDomainHooks }
    let env1 : ExtEnv := { envPre with vars := updateStr envPre.vars "prev_band" (.u64 (BitVec.ofNat 64 x.band)) }
    let env2 : ExtEnv := { env1 with vars := updateStr env1.vars "prev_lum" (.fixed 65536 x.lum) }
    let envFinal : ExtEnv := { env2 with vars := updateStr env2.vars "frame_index" (.u64 (x.fi + 1#64)) }
    let envPost : ExtEnv :=
      { envFinal with vars := newStBs ++ entBs ++ paramBs, oldVars := oldStBs ++ entBs ++ paramBs }
    have hunitPost : lookupStr envPost.vars "UNIT_ONE" = some (.fixed 65536 65536) := rfl
    refine ⟨.cont envFinal [] [] false, ?_, ?_, ?_, ⟨rfl, fun _ h => nomatch h⟩⟩
    · -- Execute the 3 imperative nextAssign statements from envPre
      have hband0 : evalExtExpr EXT_EVAL_FUEL envPre (.var "band") = .u64 (BitVec.ofNat 64 x.band) := rfl
      have hlum1 : evalExtExpr EXT_EVAL_FUEL env1 (.call "luminance" [.var "radiance"]) = .fixed 65536 x.lum :=
        eval_luminance 249 env1 (.var "radiance") x.radR x.radG x.radB rfl rfl rfl rfl
      have hfi2 : evalExtExpr EXT_EVAL_FUEL env2 (.binOp .add (.old (.var "frame_index")) (.u64Lit 1#64)) = .u64 (x.fi + 1#64) := rfl
      change ExecExtStmtsAux 256 envPre [] [] false
        [.nextAssign (.var "prev_band") (.var "band"),
         .nextAssign (.var "prev_lum") (.call "luminance" [.var "radiance"]),
         .nextAssign (.var "frame_index") (.binOp .add (.old (.var "frame_index")) (.u64Lit 1#64))]
        (.cont envFinal [] [] false)
      unfold ExecExtStmtsAux; dsimp only
      rw [hband0]; refine ⟨ExtVal.noConfusion, ?_⟩
      dsimp only [applyExtLValueUpdate]
      change ExecExtStmtsAux 255 env1 [] [] false
        [.nextAssign (.var "prev_lum") (.call "luminance" [.var "radiance"]),
         .nextAssign (.var "frame_index") (.binOp .add (.old (.var "frame_index")) (.u64Lit 1#64))]
        (.cont envFinal [] [] false)
      unfold ExecExtStmtsAux; dsimp only
      rw [hlum1]; refine ⟨ExtVal.noConfusion, ?_⟩
      dsimp only [applyExtLValueUpdate]
      change ExecExtStmtsAux 254 env2 [] [] false
        [.nextAssign (.var "frame_index") (.binOp .add (.old (.var "frame_index")) (.u64Lit 1#64))]
        (.cont envFinal [] [] false)
      unfold ExecExtStmtsAux; dsimp only
      rw [hfi2]; refine ⟨ExtVal.noConfusion, ?_⟩
      dsimp only [applyExtLValueUpdate]
      rfl
    · -- Verify all 3 declarative `.ens` clauses in `envPost`
      intro ens hens
      dsimp only [opticsStreamSpec, extStreamSplitLeadingReqs, extStreamTopEns] at hens
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hens
      rcases hens with rfl | rfl | rfl
      · -- ens0: 6 letIn bindings + 7-way conjunction
        change evalExtExpr 256 envPost _ = .bool true
        have hdotL : evalExtExpr 255 envPost (.call "dot3" [.field (.var "sample") "normal", .field (.var "sample") "light_dir"]) =
            .fixed 65536 x.ndotl :=
          eval_dot3 249 envPost _ _ x.nx x.ny x.nz x.lx x.ly x.lz rfl rfl rfl rfl rfl
        let e1 := envPost.bind "ndotl" (.fixed 65536 x.ndotl)
        have hdotV : evalExtExpr 254 e1 (.call "dot3" [.field (.var "sample") "normal", .field (.var "sample") "view_dir"]) =
            .fixed 65536 x.ndotv :=
          eval_dot3 248 e1 _ _ x.nx x.ny x.nz x.vx x.vy x.vz rfl rfl rfl rfl rfl
        let e2 := e1.bind "ndotv" (.fixed 65536 x.ndotv)
        have hlam : evalExtExpr 253 e2 (.call "lambert_radiance" [.field (.field (.var "sample") "mat") "albedo", .field (.var "sample") "light_rad", .var "ndotl"]) =
            rgbVal x.radR x.radG x.radB :=
          eval_lambert_radiance 246 e2 _ _ _ x.ar x.ag x.ab x.lr x.lg x.lb x.ndotl rfl rfl rfl rfl rfl rfl
        let e3 := e2.bind "exact_rad" (rgbVal x.radR x.radG x.radB)
        have hlumE : evalExtExpr 252 e3 (.call "luminance" [.var "radiance"]) = .fixed 65536 x.lum :=
          eval_luminance 245 e3 (.var "radiance") x.radR x.radG x.radB rfl rfl rfl rfl
        let e4 := e3.bind "lum" (.fixed 65536 x.lum)
        have hqbE : evalExtExpr 251 e4 (.call "quantize_band" [.var "lum", .var "palette"]) = .u64 (BitVec.ofNat 64 x.rawBand) :=
          eval_quantize_band 245 e4 (.var "lum") (.var "palette") x hv rfl rfl rfl rfl rfl
        let e5 := e4.bind "raw_band" (.u64 (BitVec.ofNat 64 x.rawBand))
        have hcbE : evalExtExpr 250 e5
            (.ite (.binOp .ge (.var "raw_band") (.field (.var "palette") "band_count"))
              (.binOp .sub (.field (.var "palette") "band_count") (.u64Lit 1#64))
              (.var "raw_band")) = .u64 (BitVec.ofNat 64 x.clampedBand) := by
          have hcond : evalExtExpr 249 e5 (.binOp .ge (.var "raw_band") (.field (.var "palette") "band_count")) =
              .bool (decide (x.bc.toNat ≤ x.rawBand)) := by
            change ExtVal.bool (decide (Int.ofNat x.bc.toNat ≤ Int.ofNat (BitVec.ofNat 64 x.rawBand).toNat)) = _
            rw [hrawt]; congr 1; exact decide_eq_decide.mpr (ofNat_le_ofNat _ _)
          rw [evalV3Expr_ite 249 e5 _ _ _ _ hcond]
          unfold OpticsIn.clampedBand
          by_cases hge : x.bc.toNat ≤ x.rawBand
          · simp only [hge, decide_true, ↓reduceIte]
            change ExtVal.u64 (x.bc - 1#64) = ExtVal.u64 (BitVec.ofNat 64 (x.bc.toNat - 1))
            congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
          · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
        let e6 := e5.bind "clamped_band" (.u64 (BitVec.ofNat 64 x.clampedBand))
        have hC1 : evalExtExpr 244 e6 (.call "kajiya_radiance_bound" [.var "radiance", .var "exact_rad", .var "RADIANCE_EPS"]) = .bool true :=
          eval_kajiya_radiance_bound_refl 235 e6 _ _ _ x.radR x.radG x.radB rfl rfl rfl rfl rfl rfl
        have hC2 : evalExtExpr 244 e6 (.binOp .lt (.var "band") (.field (.var "palette") "band_count")) = .bool true := by
          change ExtVal.bool (decide (Int.ofNat (BitVec.ofNat 64 x.band).toNat < Int.ofNat x.bc.toNat)) = .bool true
          rw [hbt]; congr 1; exact decide_eq_true ((ofNat_lt_ofNat _ _).mpr hblt.1)
        have hC3 : evalExtExpr 245 e6 (.call "temporally_coherent"
            [.old (.var "prev_band"), .var "band", .binOp .sub (.var "lum") (.old (.var "prev_lum")), .var "palette"]) = .bool true :=
          eval_temporally_coherent_true 240 e6 _ _ _ _ x rfl rfl rfl rfl rfl rfl rfl
        have hC4 : evalExtExpr 246 e6 (.binOp .implies
            (.binOp .ge (.call "abs" [.binOp .sub (.var "lum") (.old (.var "prev_lum"))]) (.field (.var "palette") "hysteresis"))
            (.binOp .eq (.var "band") (.var "clamped_band"))) = .bool true := by
          refine evalV3Expr_implies_true 245 e6 _ _ (decide (x.hyst ≤ Int.ofNat (x.lum - x.pl).natAbs)) rfl (fun hk => ?_)
          have hk' : x.hyst ≤ Int.ofNat (x.lum - x.pl).natAbs := of_decide_eq_true hk
          have hband : x.band = x.clampedBand := by
            unfold OpticsIn.band; exact if_f (by omega)
          rw [evalV3Expr_eq_u64 244 e6 (.var "band") (.var "clamped_band") (BitVec.ofNat 64 x.band) (BitVec.ofNat 64 x.clampedBand) rfl rfl]
          rw [hband, beq_self_eq_true]
        have hC5 : evalExtExpr 247 e6 (.binOp .implies
            (.call "is_silhouette_edge" [.var "ndotv", .var "palette"])
            (.binOp .and (.binOp .and
              (.binOp .eq (.field (.var "pixel") "r") (.call "fixed_raw" [.u64Lit 0#64]))
              (.binOp .eq (.field (.var "pixel") "g") (.call "fixed_raw" [.u64Lit 0#64])))
              (.binOp .eq (.field (.var "pixel") "b") (.call "fixed_raw" [.u64Lit 0#64])))) = .bool true := by
          refine evalV3Expr_implies_true 246 e6 _ _ x.isSil (eval_is_silhouette_edge 241 e6 _ _ x rfl rfl rfl rfl rfl) (fun hs => ?_)
          have hpr0 : x.pixR = 0 := by unfold OpticsIn.pixR; rw [hs]; rfl
          have hpg0 : x.pixG = 0 := by unfold OpticsIn.pixG; rw [hs]; rfl
          have hpb0 : x.pixB = 0 := by unfold OpticsIn.pixB; rw [hs]; rfl
          have hr1 : evalExtExpr 244 e6 (.binOp .eq (.field (.var "pixel") "r") (.call "fixed_raw" [.u64Lit 0#64])) = .bool true := by
            rw [evalV3Expr_eq_fixed65536 243 e6 _ _ x.pixR 0 0 (Or.inr rfl) rfl rfl, hpr0]; rfl
          have hg1 : evalExtExpr 244 e6 (.binOp .eq (.field (.var "pixel") "g") (.call "fixed_raw" [.u64Lit 0#64])) = .bool true := by
            rw [evalV3Expr_eq_fixed65536 243 e6 _ _ x.pixG 0 0 (Or.inr rfl) rfl rfl, hpg0]; rfl
          have hb1 : evalExtExpr 245 e6 (.binOp .eq (.field (.var "pixel") "b") (.call "fixed_raw" [.u64Lit 0#64])) = .bool true := by
            rw [evalV3Expr_eq_fixed65536 244 e6 _ _ x.pixB 0 0 (Or.inr rfl) rfl rfl, hpb0]; rfl
          exact evalV3Expr_and 245 e6 _ _ true true (evalV3Expr_and 244 e6 _ _ true true hr1 hg1) hb1
        have hC6 : evalExtExpr 248 e6 (.binOp .implies
            (.unOp .not (.call "is_silhouette_edge" [.var "ndotv", .var "palette"]))
            (.binOp .eq (.var "pixel") (.index (.field (.var "palette") "palette") (.var "band")))) = .bool true := by
          have hnotSil : evalExtExpr 247 e6 (.unOp .not (.call "is_silhouette_edge" [.var "ndotv", .var "palette"])) = .bool (!x.isSil) := by
            unfold evalExtExpr
            rw [eval_is_silhouette_edge 241 e6 _ _ x rfl rfl rfl rfl rfl]
          refine evalV3Expr_implies_true 247 e6 _ _ (!x.isSil) hnotSil (fun hns => ?_)
          have hs : x.isSil = false := by cases h : x.isSil <;> simp [h] at hns ⊢
          have hpalIdx : evalExtExpr 246 e6 (.index (.field (.var "palette") "palette") (.var "band")) =
              rgbVal (x.palR x.band) (x.palG x.band) (x.palB x.band) := by
            change (match [rgbVal x.p0r x.p0g x.p0b, rgbVal x.p1r x.p1g x.p1b, rgbVal x.p2r x.p2g x.p2b, rgbVal x.p3r x.p3g x.p3b][(BitVec.ofNat 64 x.band).toNat]? with
              | some v => v | none => ExtVal.err) = _
            rw [hbt]
            have hb : x.band = 0 ∨ x.band = 1 ∨ x.band = 2 ∨ x.band = 3 := by omega
            rcases hb with h | h | h | h <;> rw [h] <;> rfl
          have hpixE : evalExtExpr 246 e6 (.var "pixel") = rgbVal (x.palR x.band) (x.palG x.band) (x.palB x.band) := by
            change rgbVal x.pixR x.pixG x.pixB = _
            unfold OpticsIn.pixR OpticsIn.pixG OpticsIn.pixB; rw [hs]; rfl
          change (match extValEqAux 32 (evalExtExpr 246 e6 (.var "pixel")) (evalExtExpr 246 e6 (.index (.field (.var "palette") "palette") (.var "band"))) with
            | some b => ExtVal.bool b | none => ExtVal.err) = ExtVal.bool true
          rw [hpixE, hpalIdx, v3ValEqAux_rgb_refl]
        have hC7 : evalExtExpr 249 e6 (.binOp .le (.call "abs" [.binOp .sub (.var "lum_real") (.call "to_real" [.var "lum"])]) (.var "RADIANCE_EPS")) = .bool true := by
          change ExtVal.bool (decide (Int.ofNat (x.lum * 65536 + -x.lum * 65536).natAbs * 256 ≤ 1 * (65536 * 65536))) = .bool true
          have h0 : x.lum * (65536 : Int) + -x.lum * (65536 : Int) = 0 := by omega
          rw [h0]; rfl
        exact evalV3Expr_letIn 255 envPost _ _ _ _ _ (by intro h; cases h) hdotL
          (evalV3Expr_letIn 254 e1 _ _ _ _ _ (by intro h; cases h) hdotV
            (evalV3Expr_letIn 253 e2 _ _ _ _ _ (by intro h; cases h) hlam
              (evalV3Expr_letIn 252 e3 _ _ _ _ _ (by intro h; cases h) hlumE
                (evalV3Expr_letIn 251 e4 _ _ _ _ _ (by intro h; cases h) hqbE
                  (evalV3Expr_letIn 250 e5 _ _ _ _ _ (by intro h; cases h) hcbE
                    (evalV3Expr_and 249 e6 _ _ true true
                      (evalV3Expr_and 248 e6 _ _ true true
                        (evalV3Expr_and 247 e6 _ _ true true
                          (evalV3Expr_and 246 e6 _ _ true true
                            (evalV3Expr_and 245 e6 _ _ true true
                              (evalV3Expr_and 244 e6 _ _ true true hC1 hC2) hC3) hC4) hC5) hC6) hC7))))))
      · -- ens1: unit_channel(pixel.r/g/b)
        change evalExtExpr 256 envPost _ = .bool true
        have hr1 : evalExtExpr 254 envPost (.call "unit_channel" [.field (.var "pixel") "r"]) = .bool true := by
          rw [eval_unit_channel 249 envPost _ x.pixR rfl rfl rfl hunitPost rfl, decide_eq_true hpr]
        have hg1 : evalExtExpr 254 envPost (.call "unit_channel" [.field (.var "pixel") "g"]) = .bool true := by
          rw [eval_unit_channel 249 envPost _ x.pixG rfl rfl rfl hunitPost rfl, decide_eq_true hpg]
        have hb1 : evalExtExpr 255 envPost (.call "unit_channel" [.field (.var "pixel") "b"]) = .bool true := by
          rw [eval_unit_channel 250 envPost _ x.pixB rfl rfl rfl hunitPost rfl, decide_eq_true hpb]
        exact evalV3Expr_and 255 envPost _ _ true true (evalV3Expr_and 254 envPost _ _ true true hr1 hg1) hb1
      · -- ens2: prev_lum == luminance(radiance)
        change evalExtExpr 256 envPost (.binOp .eq (.var "prev_lum") (.call "luminance" [.var "radiance"])) = .bool true
        rw [evalV3Expr_eq_fixed65536 255 envPost (.var "prev_lum") (.call "luminance" [.var "radiance"]) x.lum x.lum 65536 (Or.inl rfl) rfl
            (eval_luminance 248 envPost (.var "radiance") x.radR x.radG x.radB rfl rfl rfl rfl)]
        rw [beq_self_eq_true]
    · -- extStreamPostStateMatches
      exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, trivial⟩

private def sampleWitness : OpticsIn :=
  { pb := 0#64, pl := 0, fi := 0#64,
    nx := 0, ny := 0, nz := 65536, vx := 0, vy := 0, vz := 65536, lx := 0, ly := 0, lz := 65536,
    lr := 65536, lg := 65536, lb := 65536, ar := 65536, ag := 65536, ab := 65536,
    rough := 1024, met := 0, bc := 2#64, t0 := 0, t1 := 32768, t2 := 49152, t3 := 65536,
    p0r := 0, p0g := 0, p0b := 0, p1r := 65536, p1g := 65536, p1b := 65536,
    p2r := 65536, p2g := 65536, p2b := 65536, p3r := 65536, p3g := 65536, p3b := 65536,
    rim := 1000, hyst := 100 }

private theorem sampleWitness_valid : sampleWitness.Valid :=
  { hpb4 := by decide, hpbBc := by decide, hpl := by decide,
    hnx := by decide, hny := by decide, hnz := by decide,
    hvx := by decide, hvy := by decide, hvz := by decide,
    hlx := by decide, hly := by decide, hlz := by decide,
    hlr := by decide, hlg := by decide, hlb := by decide,
    har := by decide, hag := by decide, hab := by decide,
    hrough := by decide, hmet := by decide, hbc := by decide,
    ht0 := inSignedRange_of_bounds 0 (by decide) (by decide),
    ht1 := inSignedRange_of_bounds 32768 (by decide) (by decide),
    ht2 := inSignedRange_of_bounds 49152 (by decide) (by decide),
    ht3 := inSignedRange_of_bounds 65536 (by decide) (by decide),
    hp0r := by decide, hp0g := by decide, hp0b := by decide,
    hp1r := by decide, hp1g := by decide, hp1b := by decide,
    hp2r := by decide, hp2g := by decide, hp2b := by decide,
    hp3r := by decide, hp3g := by decide, hp3b := by decide,
    hrim := by decide, hhyst := by decide }

private theorem sampleWitness_init :
    extStreamInitState opticsStreamSpec physicsDomainHooks = some sampleWitness.stVals := rfl

private theorem sampleWitness_domain :
    extStreamDomain opticsStreamSpec sampleWitness.stVals physicsDomainHooks := by
  refine ⟨optics_params_valid, ⟨rfl, fun i hi _ => ?_⟩, fun inv hinv => ?_⟩
  · have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp [opticsStreamSpec] at hi; omega
    rcases hi3 with rfl | rfl | rfl <;> rfl
  · simp only [opticsStreamSpec, List.mem_cons, List.not_mem_nil, or_false] at hinv
    rcases hinv with rfl | rfl <;> (change evalExtExpr 256 _ _ = .bool true; rfl)

private theorem sampleWitness_admissible (tape : EntropyTape) :
    extStreamInputsAdmissible opticsStreamSpec sampleWitness.stVals sampleWitness.inVals (some tape) physicsDomainHooks := by
  refine ⟨⟨rfl, fun i hi _ => ?_⟩, fun req hreq => ?_, fun req hreq => by cases hreq⟩
  · have hi2 : i = 0 ∨ i = 1 := by simp [opticsStreamSpec] at hi; omega
    rcases hi2 with rfl | rfl <;> rfl
  · simp only [opticsStreamSpec, List.mem_cons, List.not_mem_nil, or_false] at hreq
    rcases hreq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (change evalExtExpr 256 _ _ = .bool true; rfl)

private theorem decodeExt_ne_seed (w : InstWord) (rd : Reg)
    (h57 : (w.toNat % 128 == 0x57) = false)
    (h07 : (w.toNat % 128 == 0x07) = false)
    (h27 : (w.toNat % 128 == 0x27) = false)
    (h2f : (w.toNat % 128 == 0x2f) = false)
    (h0f : (w.toNat % 128 == 0x0f) = false)
    (h73 : (w.toNat % 128 == 0x73) = false) :
    decodeExt w ≠ some (.seed rd) := by
  unfold decodeExt
  have h7 : (w.extractLsb' 0 7).toNat = w.toNat % 128 := by simp [BitVec.extractLsb'_toNat]
  dsimp only; rw [h7]
  intro h
  simp only [h57, h07, h27, h2f, h0f, h73, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h <;> cases h
    · cases h
  · split at h
    · split at h
      · split at h
        · cases h
        · split at h <;> cases h
      · cases h
    · cases h

private theorem isSeedWord_of_base_op (w : InstWord)
    (h57 : (w.toNat % 128 == 0x57) = false)
    (h07 : (w.toNat % 128 == 0x07) = false)
    (h27 : (w.toNat % 128 == 0x27) = false)
    (h2f : (w.toNat % 128 == 0x2f) = false)
    (h0f : (w.toNat % 128 == 0x0f) = false)
    (h73 : (w.toNat % 128 == 0x73) = false) :
    isSeedWord w = false := by
  unfold isSeedWord
  cases decode w with
  | some _ => rfl
  | none =>
    cases hx : decodeExt w with
    | none => rfl
    | some e =>
      cases e with
      | seed rd => exact absurd hx (decodeExt_ne_seed w rd h57 h07 h27 h2f h0f h73)
      | _ => rfl

private theorem candidateWords_noSeed : ∀ w ∈ candidateWords, isSeedWord w = false := by
  have hall : candidateWords.all (fun w =>
      !(w.toNat % 128 == 0x57) && !(w.toNat % 128 == 0x07) && !(w.toNat % 128 == 0x27) &&
      !(w.toNat % 128 == 0x2f) && !(w.toNat % 128 == 0x0f) && !(w.toNat % 128 == 0x73)) = true := by decide
  intro w hw
  have h1 := List.all_eq_true.mp hall w hw
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  exact isSeedWord_of_base_op w h1.1.1.1.1.1 h1.1.1.1.1.2 h1.1.1.1.2 h1.1.1.2 h1.1.2 h1.2

private theorem optics_total_correct :
    TotalCorrectExtSpec (.stream opticsStreamSpec) candidateWords candidateCostBound physicsDomainHooks := by
  have hcodeLen : candidateWords.length ≤ MAX_CODE_WORDS := by
    have h : candidateWords.length = 130 := rfl
    rw [h]; decide
  have hhyp : extStreamHyperObligation opticsStreamSpec candidateWords physicsDomainHooks := by
    refine ⟨?_, fun hc hmem => by simp [opticsStreamSpec] at hmem⟩
    have hskip : (!extStreamHasSecret opticsStreamSpec && opticsStreamSpec.hypers.isEmpty) = true := rfl
    simp only [hskip, ↓reduceIte]
  refine totalCorrectExtSpec_stream_of_noSeed (by decide) hcodeLen rfl rfl
    ⟨sampleWitness.stVals, sampleWitness_init, sampleWitness_domain⟩
    candidateWords_noSeed hhyp ?_
  intro st inp hdom
  have hent : opticsStreamSpec.entropies.isEmpty = false := rfl
  simp only [hent, Bool.false_eq_true, ↓reduceIte]
  intro tape hadm
  obtain ⟨x, rfl, rfl, hv⟩ := unpack_optics_domain st inp tape hdom hadm
  obtain ⟨s', hrun, hpc, hcost, hx12, hdec⟩ := optics_rv64_exec x hv tape
  exact ⟨130, s', x.postStVals, x.outVals, hrun, hpc, hcost, (by rw [hx12]; decide), (fun _ => hx12),
    hdec, postSt_domain x hv, by rw [hx12]; exact optics_step_valid x hv tape⟩

private theorem optics_budget_ok :
    WithinBudgetExtSpec (.stream opticsStreamSpec) opticsDeploy candidateCostBound physicsDomainHooks := by
  have hsr : extSpecSizeRange (.stream opticsStreamSpec) = (1, 1) := rfl
  unfold WithinBudgetExtSpec; rw [hsr]; dsimp only
  refine ⟨by decide, by decide, by decide, ?_, ⟨by decide, ?_⟩, trivial, trivial, trivial, trivial, trivial⟩
  all_goals
    intro n hlo hhi
    have hn1 : n = 1 := by omega
    subst hn1
    decide

private theorem evalV3PredTotal_of_bool (env : ExtEnv) (e : ExtExpr) (b : Bool)
    (hnoq : extExprHasTypedQuantIn env.defs EXT_QUANT_SCAN_FUEL e = false)
    (hev : evalExtExpr EXT_EVAL_FUEL env e = .bool b) :
    evalExtPredTotal env e := by
  cases b with
  | true =>
    left; unfold evalExtPred EXT_EVAL_FUEL evalExtPredValAux
    simp only [hnoq, Bool.not_false, ↓reduceIte]; exact hev
  | false =>
    right; unfold evalExtPredFalse EXT_EVAL_FUEL evalExtPredValAux
    simp only [hnoq, Bool.not_false, ↓reduceIte]; exact hev

private theorem optics_non_vacuous :
    NonVacuousExt (.stream opticsStreamSpec) physicsDomainHooks := by
  refine ⟨rfl, by decide, ?_, ?_,
          ⟨sampleWitness.stVals, sampleWitness_init, sampleWitness_domain⟩,
          ⟨sampleWitness.stVals, sampleWitness.inVals, some (fun _ => 0#64),
           sampleWitness.postStVals, sampleWitness.outVals, rfl,
           .init sampleWitness_init sampleWitness_domain,
           sampleWitness_admissible (fun _ => 0#64),
           ⟨[], by decide, optics_step_valid sampleWitness sampleWitness_valid (fun _ => 0#64)⟩,
           postSt_domain sampleWitness sampleWitness_valid⟩,
          ⟨sampleWitness.stVals, sampleWitness.inVals, some (fun _ => 0#64),
           sampleWitness.postStVals, [rgbVal 0 0 0, rgbVal 0 0 0, .u64 3#64, .rat 0 65536], rfl,
           .init sampleWitness_init sampleWitness_domain,
           sampleWitness_admissible (fun _ => 0#64),
           postSt_domain sampleWitness sampleWitness_valid,
           ⟨rfl, fun i hi _ => by
             have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [opticsStreamSpec] at hi; omega
             rcases hi4 with rfl | rfl | rfl | rfl <;> rfl⟩,
           fun _ hstep => by
             obtain ⟨_, _, _, hch⟩ := hstep
             rcases hch with ⟨hnil, _⟩ | ⟨res, hex, hres⟩
             · cases hnil
             · unfold ExecExtStmts at hex
               dsimp only [opticsStreamSpec, extStreamSplitLeadingReqs, extStreamImperativeStmts,
                           ExecExtStmtsAux, applyExtLValueUpdate] at hex
               obtain ⟨_, _, _, rfl⟩ := hex
               have hpbEq : ExtVal.u64 3#64 = ExtVal.u64 (BitVec.ofNat 64 sampleWitness.band) :=
                 hres.2.1.1 (by simp [opticsStreamSpec, extStreamSplitLeadingReqs, extStreamTopEns,
                                      extStreamImperativeStmts, extStmtsAssignedVars, extLValueRootName])
               cases hpbEq⟩⟩
  · -- Domain-totality on invariants
    intro st hstM inv hinv
    obtain ⟨hstLen, hstTy⟩ := hstM
    rcases st with _ | ⟨vpb, _ | ⟨vpl, _ | ⟨vfi, _ | _⟩⟩⟩
    all_goals try (simp [opticsStreamSpec] at hstLen)
    have hpbTy := hstTy 0 (by decide) (by simp)
    have hplTy := hstTy 1 (by decide) (by simp)
    have hfiTy := hstTy 2 (by decide) (by simp)
    cases vpb with | u64 pb => _ | _ => cases hpbTy
    obtain ⟨pl, rfl, _⟩ := (hasType_fixed65536_iff 31 vpl).mp hplTy
    cases vfi with | u64 fi => _ | _ => cases hfiTy
    simp only [opticsStreamSpec, List.mem_cons, List.not_mem_nil, or_false] at hinv
    rcases hinv with rfl | rfl
    · exact evalV3PredTotal_of_bool _ _ (decide (Int.ofNat pb.toNat < Int.ofNat (4#64 : Word).toNat)) rfl rfl
    · exact evalV3PredTotal_of_bool _ _ (decide (0 ≤ pl) && decide (pl ≤ 1048576)) rfl
        (evalV3Expr_and 255 _ _ _ _ _ rfl rfl)
  · -- Domain-totality on requires & leading reqs
    intro st inp tape htape hreach hinM
    cases tape with
    | none => cases htape
    | some t =>
      have hdom : extStreamDomain opticsStreamSpec st physicsDomainHooks := by
        cases hreach with
        | init _ hd => exact hd
        | step _ _ _ _ _ hd => exact hd
      obtain ⟨x, rfl, rfl, _, _, _, _, _⟩ := unpack_optics_types st inp hdom.2.1 hinM
      let entBs := extEntropyBindings opticsStreamSpec.entropies (some t)
      let paramBs := evalExtParams opticsStreamSpec.structs [] opticsStreamSpec.defs opticsStreamSpec.params physicsDomainHooks
      let stBs := opticsStreamSpec.states.zipWith (fun sd v => (sd.name, v)) x.stVals
      let inBs := opticsStreamSpec.inputs.zipWith (fun p v => (p.name, v)) x.inVals
      let envReq : ExtEnv :=
        { locals := inBs, vars := stBs ++ entBs ++ paramBs, oldVars := stBs ++ entBs ++ paramBs,
           defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs, enums := [], hooks := physicsDomainHooks }
      have hunitReq : lookupStr envReq.vars "UNIT_ONE" = some (.fixed 65536 65536) := rfl
      refine ⟨fun req hreq => ?_, fun req hreq => by cases hreq⟩
      simp only [opticsStreamSpec, List.mem_cons, List.not_mem_nil, or_false] at hreq
      rcases hreq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨b, hb, _⟩ := eval_valid_cel_palette_bool 243 envReq (.var "palette") x rfl rfl rfl hunitReq rfl
        exact evalV3PredTotal_of_bool envReq _ b rfl hb
      · exact evalV3PredTotal_of_bool envReq _ _ rfl
          (eval_energy_conserving_brdf 244 envReq _ x.ar x.ag x.ab x.rough x.met rfl rfl rfl hunitReq rfl)
      · exact evalV3PredTotal_of_bool envReq _ (decide (Int.ofNat x.pb.toNat < Int.ofNat x.bc.toNat)) rfl rfl
      · exact evalV3PredTotal_of_bool envReq _ _ rfl
          (evalV3Expr_and 255 envReq _ _ _ _ (evalV3Expr_and 254 envReq _ _ _ _ rfl rfl) rfl)
      · exact evalV3PredTotal_of_bool envReq _ _ rfl
          (evalV3Expr_and 255 envReq _ _ _ _ (evalV3Expr_and 254 envReq _ _ _ _ rfl rfl) rfl)
      · exact evalV3PredTotal_of_bool envReq _ _ rfl
          (evalV3Expr_and 255 envReq _ _ _ _ (evalV3Expr_and 254 envReq _ _ _ _ rfl rfl) rfl)
      · exact evalV3PredTotal_of_bool envReq _ _ rfl
          (evalV3Expr_and 255 envReq _ _ _ _
            (evalV3Expr_and 254 envReq _ _ _ _
              (eval_unit_channel 249 envReq _ x.lr rfl rfl rfl hunitReq rfl)
              (eval_unit_channel 249 envReq _ x.lg rfl rfl rfl hunitReq rfl))
            (eval_unit_channel 250 envReq _ x.lb rfl rfl rfl hunitReq rfl))
      · let bodyR : ExtExpr :=
          .binOp .and (.binOp .and
            (.call "unit_channel" [.field (.index (.field (.var "palette") "palette") (.var "b")) "r"])
            (.call "unit_channel" [.field (.index (.field (.var "palette") "palette") (.var "b")) "g"]))
            (.call "unit_channel" [.field (.index (.field (.var "palette") "palette") (.var "b")) "b"])
        have h0 : evalExtExpr (254 + 1) (envReq.bind "b" (.u64 (BitVec.ofNat 64 0))) bodyR =
            .bool (decide (0 ≤ x.p0r ∧ x.p0r ≤ 65536) && decide (0 ≤ x.p0g ∧ x.p0g ≤ 65536) && decide (0 ≤ x.p0b ∧ x.p0b ≤ 65536)) :=
          evalV3Expr_and 254 _ _ _ _ _
            (evalV3Expr_and 253 _ _ _ _ _
              (eval_unit_channel 248 _ _ x.p0r rfl rfl rfl hunitReq rfl)
              (eval_unit_channel 248 _ _ x.p0g rfl rfl rfl hunitReq rfl))
            (eval_unit_channel 249 _ _ x.p0b rfl rfl rfl hunitReq rfl)
        have h1 : evalExtExpr (254 + 1) (envReq.bind "b" (.u64 (BitVec.ofNat 64 1))) bodyR =
            .bool (decide (0 ≤ x.p1r ∧ x.p1r ≤ 65536) && decide (0 ≤ x.p1g ∧ x.p1g ≤ 65536) && decide (0 ≤ x.p1b ∧ x.p1b ≤ 65536)) :=
          evalV3Expr_and 254 _ _ _ _ _
            (evalV3Expr_and 253 _ _ _ _ _
              (eval_unit_channel 248 _ _ x.p1r rfl rfl rfl hunitReq rfl)
              (eval_unit_channel 248 _ _ x.p1g rfl rfl rfl hunitReq rfl))
            (eval_unit_channel 249 _ _ x.p1b rfl rfl rfl hunitReq rfl)
        have h2 : evalExtExpr (254 + 1) (envReq.bind "b" (.u64 (BitVec.ofNat 64 2))) bodyR =
            .bool (decide (0 ≤ x.p2r ∧ x.p2r ≤ 65536) && decide (0 ≤ x.p2g ∧ x.p2g ≤ 65536) && decide (0 ≤ x.p2b ∧ x.p2b ≤ 65536)) :=
          evalV3Expr_and 254 _ _ _ _ _
            (evalV3Expr_and 253 _ _ _ _ _
              (eval_unit_channel 248 _ _ x.p2r rfl rfl rfl hunitReq rfl)
              (eval_unit_channel 248 _ _ x.p2g rfl rfl rfl hunitReq rfl))
            (eval_unit_channel 249 _ _ x.p2b rfl rfl rfl hunitReq rfl)
        have h3 : evalExtExpr (254 + 1) (envReq.bind "b" (.u64 (BitVec.ofNat 64 3))) bodyR =
            .bool (decide (0 ≤ x.p3r ∧ x.p3r ≤ 65536) && decide (0 ≤ x.p3g ∧ x.p3g ≤ 65536) && decide (0 ≤ x.p3b ∧ x.p3b ≤ 65536)) :=
          evalV3Expr_and 254 _ _ _ _ _
            (evalV3Expr_and 253 _ _ _ _ _
              (eval_unit_channel 248 _ _ x.p3r rfl rfl rfl hunitReq rfl)
              (eval_unit_channel 248 _ _ x.p3g rfl rfl rfl hunitReq rfl))
            (eval_unit_channel 249 _ _ x.p3b rfl rfl rfl hunitReq rfl)
        exact evalV3PredTotal_of_bool envReq _ _ rfl
          (evalV3Expr_forall4_bool 254 envReq "b" bodyR _ _ _ _ h0 h1 h2 h3)

theorem candidate_total_correct :
    WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec (WrelaCore.Constitution.ExtendedSpec.ExtSpec.stream { name := "optics_pbr_cel_pixel", params := [{ name := "UNIT_ONE", ty := (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536), val := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]) }, { name := "RADIANCE_EPS", ty := WrelaCore.Constitution.ExtendedSpec.ExtType.rat, val := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ratLit (1 : Int) 256) }], structs := [{ name := "Vec3", isLinear := false, fields := [⟨"x", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"y", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"z", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩] }, { name := "SpectrumRGB", isLinear := false, fields := [⟨"r", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"g", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"b", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩] }, { name := "MaterialPBR", isLinear := false, fields := [⟨"albedo", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"roughness", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"metallic", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩] }, { name := "CelPalette", isLinear := false, fields := [⟨"band_count", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"thresholds", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536) 4 4)⟩, ⟨"palette", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB") 4 4)⟩, ⟨"rim_edge_cutoff", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"hysteresis", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩] }, { name := "SurfaceSample", isLinear := false, fields := [⟨"normal", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "Vec3")⟩, ⟨"view_dir", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "Vec3")⟩, ⟨"light_dir", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "Vec3")⟩, ⟨"light_rad", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"mat", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "MaterialPBR")⟩] }], enums := [], defs := [{ name := "dot3", params := [⟨"a", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "Vec3")⟩, ⟨"b", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "Vec3")⟩], retTy := (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536), body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "a") "x") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b") "x")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "a") "y") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b") "y"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "a") "z") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b") "z"))) }, { name := "clamp_nonneg", params := [⟨"v", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩], retTy := (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536), body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ite (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "v") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "v")) }, { name := "unit_channel", params := [⟨"c", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "c") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "c") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "UNIT_ONE"))) }, { name := "energy_conserving_brdf", params := [⟨"mat", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "MaterialPBR")⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mat") "albedo") "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mat") "albedo") "g")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mat") "albedo") "b")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mat") "roughness") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1024#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mat") "roughness") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "UNIT_ONE"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mat") "metallic")])) }, { name := "lambert_radiance", params := [⟨"albedo", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"incident", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"ndotl", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩], retTy := (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB"), body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "cos_pos" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "clamp_nonneg" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "ndotl")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.structLit "SpectrumRGB" [("r", (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "albedo") "r") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "incident") "r")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "cos_pos"))), ("g", (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "albedo") "g") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "incident") "g")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "cos_pos"))), ("b", (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "albedo") "b") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "incident") "b")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "cos_pos")))])) }, { name := "kajiya_radiance_bound", params := [⟨"out_rad", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"exact_rad", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"eps", WrelaCore.Constitution.ExtendedSpec.ExtType.rat⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out_rad") "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "exact_rad") "r")]))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "eps")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out_rad") "g")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "exact_rad") "g")]))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "eps"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out_rad") "b")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "exact_rad") "b")]))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "eps"))) }, { name := "luminance", params := [⟨"c", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩], retTy := (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536), body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.div (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "c") "r") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 2126#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "c") "g") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 7152#64))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "c") "b") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 722#64))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 10000#64)) }, { name := "valid_cel_palette", params := [⟨"pal", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "CelPalette")⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "band_count") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 2#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "band_count") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 4#64))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.gt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "rim_edge_cutoff") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "rim_edge_cutoff") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 32768#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "hysteresis") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "hysteresis") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 4096#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "band_count") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "g")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "b")])))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "band_count") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "band_count")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "thresholds") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "thresholds") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64))))))) }, { name := "quantize_band", params := [⟨"lum", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"pal", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "CelPalette")⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.countRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "band_count") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "thresholds") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")))) }, { name := "is_silhouette_edge", params := [⟨"ndotv", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"pal", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "CelPalette")⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "ndotv") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "ndotv") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "rim_edge_cutoff"))) }, { name := "temporally_coherent", params := [⟨"prev_band", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"next_band", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"lum_delta", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"pal", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "CelPalette")⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum_delta")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "hysteresis")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "next_band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_band"))) }], vocabs := ["OpticsPBR", "CelStyle"], states := [{ name := "prev_band", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.ephemeral, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }, { name := "prev_lum", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.ephemeral, ty := (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536), init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) }, { name := "frame_index", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.ephemeral, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }], inputs := [⟨"sample", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SurfaceSample")⟩, ⟨"palette", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "CelPalette")⟩], outputs := [⟨"radiance", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"pixel", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"band", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"lum_real", (WrelaCore.Constitution.ExtendedSpec.ExtType.realEps (1 : Int) 256)⟩], entropies := [("path_rng", 16)], invariants := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 4#64)), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1048576#64)])))], chunkStmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.ens (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "ndotl" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "dot3" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "normal"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_dir")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "ndotv" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "dot3" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "normal"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "view_dir")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "exact_rad" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "lambert_radiance" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "mat") "albedo"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_rad"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "ndotl")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "lum" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "luminance" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "radiance")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "raw_band" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "quantize_band" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "clamped_band" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ite (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "raw_band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "band_count")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "band_count") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "raw_band")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "kajiya_radiance_bound" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "radiance"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "exact_rad"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "RADIANCE_EPS")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "band_count"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "temporally_coherent" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_band")), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "band"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_lum"))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_lum")))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "hysteresis")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clamped_band")))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "is_silhouette_edge" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "ndotv"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") "r") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") "g") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") "b") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)]))))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.unOp WrelaCore.Constitution.ExtendedSpec.ExtUnOp.not (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "is_silhouette_edge" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "ndotv"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "band"))))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum_real") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum")]))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "RADIANCE_EPS")))))))))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.ens (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") "g")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") "b")]))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.ens (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "luminance" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "radiance")]))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "prev_band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "band")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "prev_lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "luminance" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "radiance")])), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "frame_index") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "frame_index")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)))], requires := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "valid_cel_palette" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette")]), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "energy_conserving_brdf" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "mat")]), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "band_count")), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "normal") "x")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "normal") "y")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "normal") "z")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "view_dir") "x")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "view_dir") "y")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "view_dir") "z")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_dir") "x")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_dir") "y")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_dir") "z")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_rad") "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_rad") "g")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_rad") "b")])), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "b" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 4#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b")) "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b")) "g")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b")) "b")])))], ensures := [], hypers := [], productive := true }) candidateWords candidateCostBound WrelaTargets.Domains.PhysicsBridge.physicsDomainHooks :=
  optics_total_correct

theorem candidate_budget_ok :
    WrelaCore.Constitution.ExtendedSpec.WithinBudgetExtSpec (WrelaCore.Constitution.ExtendedSpec.ExtSpec.stream { name := "optics_pbr_cel_pixel", params := [{ name := "UNIT_ONE", ty := (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536), val := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]) }, { name := "RADIANCE_EPS", ty := WrelaCore.Constitution.ExtendedSpec.ExtType.rat, val := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ratLit (1 : Int) 256) }], structs := [{ name := "Vec3", isLinear := false, fields := [⟨"x", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"y", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"z", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩] }, { name := "SpectrumRGB", isLinear := false, fields := [⟨"r", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"g", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"b", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩] }, { name := "MaterialPBR", isLinear := false, fields := [⟨"albedo", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"roughness", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"metallic", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩] }, { name := "CelPalette", isLinear := false, fields := [⟨"band_count", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"thresholds", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536) 4 4)⟩, ⟨"palette", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB") 4 4)⟩, ⟨"rim_edge_cutoff", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"hysteresis", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩] }, { name := "SurfaceSample", isLinear := false, fields := [⟨"normal", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "Vec3")⟩, ⟨"view_dir", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "Vec3")⟩, ⟨"light_dir", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "Vec3")⟩, ⟨"light_rad", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"mat", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "MaterialPBR")⟩] }], enums := [], defs := [{ name := "dot3", params := [⟨"a", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "Vec3")⟩, ⟨"b", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "Vec3")⟩], retTy := (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536), body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "a") "x") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b") "x")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "a") "y") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b") "y"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "a") "z") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b") "z"))) }, { name := "clamp_nonneg", params := [⟨"v", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩], retTy := (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536), body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ite (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "v") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "v")) }, { name := "unit_channel", params := [⟨"c", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "c") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "c") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "UNIT_ONE"))) }, { name := "energy_conserving_brdf", params := [⟨"mat", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "MaterialPBR")⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mat") "albedo") "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mat") "albedo") "g")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mat") "albedo") "b")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mat") "roughness") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1024#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mat") "roughness") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "UNIT_ONE"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mat") "metallic")])) }, { name := "lambert_radiance", params := [⟨"albedo", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"incident", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"ndotl", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩], retTy := (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB"), body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "cos_pos" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "clamp_nonneg" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "ndotl")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.structLit "SpectrumRGB" [("r", (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "albedo") "r") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "incident") "r")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "cos_pos"))), ("g", (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "albedo") "g") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "incident") "g")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "cos_pos"))), ("b", (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "albedo") "b") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "incident") "b")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "cos_pos")))])) }, { name := "kajiya_radiance_bound", params := [⟨"out_rad", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"exact_rad", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"eps", WrelaCore.Constitution.ExtendedSpec.ExtType.rat⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out_rad") "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "exact_rad") "r")]))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "eps")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out_rad") "g")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "exact_rad") "g")]))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "eps"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out_rad") "b")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "exact_rad") "b")]))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "eps"))) }, { name := "luminance", params := [⟨"c", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩], retTy := (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536), body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.div (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "c") "r") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 2126#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "c") "g") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 7152#64))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "c") "b") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 722#64))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 10000#64)) }, { name := "valid_cel_palette", params := [⟨"pal", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "CelPalette")⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "band_count") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 2#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "band_count") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 4#64))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.gt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "rim_edge_cutoff") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "rim_edge_cutoff") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 32768#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "hysteresis") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "hysteresis") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 4096#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "band_count") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "g")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "b")])))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "band_count") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "band_count")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "thresholds") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "thresholds") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64))))))) }, { name := "quantize_band", params := [⟨"lum", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"pal", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "CelPalette")⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.countRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "band_count") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "thresholds") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")))) }, { name := "is_silhouette_edge", params := [⟨"ndotv", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"pal", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "CelPalette")⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "ndotv") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "ndotv") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "rim_edge_cutoff"))) }, { name := "temporally_coherent", params := [⟨"prev_band", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"next_band", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"lum_delta", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"pal", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "CelPalette")⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum_delta")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "hysteresis")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "next_band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_band"))) }], vocabs := ["OpticsPBR", "CelStyle"], states := [{ name := "prev_band", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.ephemeral, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }, { name := "prev_lum", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.ephemeral, ty := (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536), init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) }, { name := "frame_index", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.ephemeral, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }], inputs := [⟨"sample", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SurfaceSample")⟩, ⟨"palette", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "CelPalette")⟩], outputs := [⟨"radiance", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"pixel", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"band", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"lum_real", (WrelaCore.Constitution.ExtendedSpec.ExtType.realEps (1 : Int) 256)⟩], entropies := [("path_rng", 16)], invariants := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 4#64)), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1048576#64)])))], chunkStmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.ens (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "ndotl" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "dot3" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "normal"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_dir")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "ndotv" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "dot3" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "normal"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "view_dir")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "exact_rad" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "lambert_radiance" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "mat") "albedo"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_rad"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "ndotl")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "lum" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "luminance" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "radiance")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "raw_band" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "quantize_band" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "clamped_band" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ite (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "raw_band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "band_count")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "band_count") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "raw_band")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "kajiya_radiance_bound" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "radiance"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "exact_rad"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "RADIANCE_EPS")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "band_count"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "temporally_coherent" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_band")), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "band"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_lum"))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_lum")))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "hysteresis")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clamped_band")))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "is_silhouette_edge" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "ndotv"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") "r") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") "g") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") "b") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)]))))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.unOp WrelaCore.Constitution.ExtendedSpec.ExtUnOp.not (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "is_silhouette_edge" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "ndotv"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "band"))))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum_real") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum")]))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "RADIANCE_EPS")))))))))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.ens (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") "g")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") "b")]))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.ens (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "luminance" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "radiance")]))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "prev_band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "band")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "prev_lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "luminance" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "radiance")])), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "frame_index") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "frame_index")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)))], requires := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "valid_cel_palette" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette")]), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "energy_conserving_brdf" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "mat")]), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "band_count")), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "normal") "x")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "normal") "y")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "normal") "z")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "view_dir") "x")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "view_dir") "y")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "view_dir") "z")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_dir") "x")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_dir") "y")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_dir") "z")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_rad") "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_rad") "g")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_rad") "b")])), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "b" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 4#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b")) "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b")) "g")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b")) "b")])))], ensures := [], hypers := [], productive := true }) ({ stepBudget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 512 }, maxEffects := 0, streamWithinSteps := (some { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 512 }), encodeStepBudget := none, decodeStepBudget := none, expectedStepsNum := none, expectedStepsDen := none, expectedStepBudget := none }) candidateCostBound WrelaTargets.Domains.PhysicsBridge.physicsDomainHooks :=
  optics_budget_ok

theorem spec_non_vacuous :
    WrelaCore.Constitution.ExtendedSpec.NonVacuousExt (WrelaCore.Constitution.ExtendedSpec.ExtSpec.stream { name := "optics_pbr_cel_pixel", params := [{ name := "UNIT_ONE", ty := (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536), val := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]) }, { name := "RADIANCE_EPS", ty := WrelaCore.Constitution.ExtendedSpec.ExtType.rat, val := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ratLit (1 : Int) 256) }], structs := [{ name := "Vec3", isLinear := false, fields := [⟨"x", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"y", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"z", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩] }, { name := "SpectrumRGB", isLinear := false, fields := [⟨"r", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"g", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"b", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩] }, { name := "MaterialPBR", isLinear := false, fields := [⟨"albedo", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"roughness", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"metallic", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩] }, { name := "CelPalette", isLinear := false, fields := [⟨"band_count", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"thresholds", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536) 4 4)⟩, ⟨"palette", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB") 4 4)⟩, ⟨"rim_edge_cutoff", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"hysteresis", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩] }, { name := "SurfaceSample", isLinear := false, fields := [⟨"normal", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "Vec3")⟩, ⟨"view_dir", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "Vec3")⟩, ⟨"light_dir", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "Vec3")⟩, ⟨"light_rad", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"mat", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "MaterialPBR")⟩] }], enums := [], defs := [{ name := "dot3", params := [⟨"a", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "Vec3")⟩, ⟨"b", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "Vec3")⟩], retTy := (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536), body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "a") "x") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b") "x")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "a") "y") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b") "y"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "a") "z") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b") "z"))) }, { name := "clamp_nonneg", params := [⟨"v", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩], retTy := (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536), body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ite (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "v") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "v")) }, { name := "unit_channel", params := [⟨"c", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "c") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "c") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "UNIT_ONE"))) }, { name := "energy_conserving_brdf", params := [⟨"mat", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "MaterialPBR")⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mat") "albedo") "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mat") "albedo") "g")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mat") "albedo") "b")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mat") "roughness") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1024#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mat") "roughness") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "UNIT_ONE"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mat") "metallic")])) }, { name := "lambert_radiance", params := [⟨"albedo", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"incident", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"ndotl", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩], retTy := (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB"), body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "cos_pos" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "clamp_nonneg" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "ndotl")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.structLit "SpectrumRGB" [("r", (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "albedo") "r") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "incident") "r")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "cos_pos"))), ("g", (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "albedo") "g") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "incident") "g")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "cos_pos"))), ("b", (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "albedo") "b") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "incident") "b")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "cos_pos")))])) }, { name := "kajiya_radiance_bound", params := [⟨"out_rad", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"exact_rad", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"eps", WrelaCore.Constitution.ExtendedSpec.ExtType.rat⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out_rad") "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "exact_rad") "r")]))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "eps")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out_rad") "g")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "exact_rad") "g")]))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "eps"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out_rad") "b")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "exact_rad") "b")]))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "eps"))) }, { name := "luminance", params := [⟨"c", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩], retTy := (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536), body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.div (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "c") "r") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 2126#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "c") "g") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 7152#64))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "c") "b") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 722#64))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 10000#64)) }, { name := "valid_cel_palette", params := [⟨"pal", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "CelPalette")⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "band_count") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 2#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "band_count") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 4#64))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.gt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "rim_edge_cutoff") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "rim_edge_cutoff") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 32768#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "hysteresis") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "hysteresis") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 4096#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "band_count") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "g")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "b")])))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "band_count") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "band_count")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "thresholds") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "thresholds") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64))))))) }, { name := "quantize_band", params := [⟨"lum", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"pal", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "CelPalette")⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.countRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "band_count") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "thresholds") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")))) }, { name := "is_silhouette_edge", params := [⟨"ndotv", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"pal", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "CelPalette")⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "ndotv") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "ndotv") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "rim_edge_cutoff"))) }, { name := "temporally_coherent", params := [⟨"prev_band", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"next_band", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"lum_delta", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536)⟩, ⟨"pal", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "CelPalette")⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum_delta")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pal") "hysteresis")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "next_band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_band"))) }], vocabs := ["OpticsPBR", "CelStyle"], states := [{ name := "prev_band", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.ephemeral, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }, { name := "prev_lum", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.ephemeral, ty := (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 65536), init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) }, { name := "frame_index", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.ephemeral, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }], inputs := [⟨"sample", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SurfaceSample")⟩, ⟨"palette", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "CelPalette")⟩], outputs := [⟨"radiance", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"pixel", (WrelaCore.Constitution.ExtendedSpec.ExtType.named "SpectrumRGB")⟩, ⟨"band", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"lum_real", (WrelaCore.Constitution.ExtendedSpec.ExtType.realEps (1 : Int) 256)⟩], entropies := [("path_rng", 16)], invariants := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 4#64)), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1048576#64)])))], chunkStmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.ens (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "ndotl" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "dot3" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "normal"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_dir")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "ndotv" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "dot3" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "normal"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "view_dir")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "exact_rad" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "lambert_radiance" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "mat") "albedo"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_rad"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "ndotl")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "lum" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "luminance" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "radiance")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "raw_band" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "quantize_band" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "clamped_band" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ite (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "raw_band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "band_count")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "band_count") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "raw_band")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "kajiya_radiance_bound" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "radiance"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "exact_rad"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "RADIANCE_EPS")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "band_count"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "temporally_coherent" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_band")), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "band"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_lum"))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_lum")))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "hysteresis")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clamped_band")))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "is_silhouette_edge" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "ndotv"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") "r") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") "g") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") "b") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)]))))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.unOp WrelaCore.Constitution.ExtendedSpec.ExtUnOp.not (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "is_silhouette_edge" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "ndotv"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "band"))))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum_real") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "to_real" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "lum")]))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "RADIANCE_EPS")))))))))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.ens (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") "g")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "pixel") "b")]))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.ens (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "luminance" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "radiance")]))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "prev_band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "band")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "prev_lum") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "luminance" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "radiance")])), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "frame_index") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "frame_index")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)))], requires := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "valid_cel_palette" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette")]), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "energy_conserving_brdf" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "mat")]), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "prev_band") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "band_count")), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "normal") "x")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "normal") "y")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "normal") "z")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "view_dir") "x")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "view_dir") "y")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "view_dir") "z")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_dir") "x")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_dir") "y")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_dir") "z")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 65536#64)]))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_rad") "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_rad") "g")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "sample") "light_rad") "b")])), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "b" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 4#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b")) "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b")) "g")])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "unit_channel" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "palette") "palette") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b")) "b")])))], ensures := [], hypers := [], productive := true }) WrelaTargets.Domains.PhysicsBridge.physicsDomainHooks :=
  optics_non_vacuous
