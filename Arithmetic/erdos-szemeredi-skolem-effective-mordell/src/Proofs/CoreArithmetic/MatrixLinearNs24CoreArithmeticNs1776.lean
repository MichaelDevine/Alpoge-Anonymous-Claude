module
public import Proofs.MatrixLinear.MatrixLinearNs24PrimeEqPred8

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

@[ext]
private structure CoreArithmeticNs1776 (p : ℕ) {K : Type} [CommRing K] (ε : K) where
  fst : K
  snd : K

namespace CoreArithmeticNs1776

variable {p : ℕ} {K : Type} [CommRing K] {ε : K}

private instance : Zero (CoreArithmeticNs1776 p ε) := ⟨⟨0, 0⟩⟩

private instance : One (CoreArithmeticNs1776 p ε) := ⟨⟨1, 0⟩⟩

private instance : Add (CoreArithmeticNs1776 p ε) :=
  ⟨fun v w => ⟨v.fst + w.fst, v.snd + w.snd - ε * sumDef_32 p v.fst w.fst⟩⟩

private instance : Neg (CoreArithmeticNs1776 p ε) :=
  ⟨fun v => ⟨-v.fst, -v.snd + ε * sumDef_32 p v.fst (-v.fst)⟩⟩

private instance : Mul (CoreArithmeticNs1776 p ε) :=
  ⟨fun v w => ⟨v.fst * w.fst, v.fst ^ p * w.snd + w.fst ^ p * v.snd⟩⟩

private theorem convex_measure_eq_lem_136 : (0 : CoreArithmeticNs1776 p ε) = ⟨0, 0⟩ := rfl

private theorem core_arithmetic_eq_lem_152 : (1 : CoreArithmeticNs1776 p ε) = ⟨1, 0⟩ := rfl

private theorem core_arithmetic_eq_lem_282 (v w : CoreArithmeticNs1776 p ε) :
    v + w = ⟨v.fst + w.fst, v.snd + w.snd - ε * sumDef_32 p v.fst w.fst⟩ := rfl

private theorem core_arithmetic_eq_lem_28 (v : CoreArithmeticNs1776 p ε) :
    -v = ⟨-v.fst, -v.snd + ε * sumDef_32 p v.fst (-v.fst)⟩ := rfl

private theorem core_arithmetic_eq_lem_98 (v w : CoreArithmeticNs1776 p ε) :
    v * w = ⟨v.fst * w.fst, v.fst ^ p * w.snd + w.fst ^ p * v.snd⟩ := rfl

private abbrev primeDef_6 [hp : Fact p.Prime] [CharP K p] (h : IsPrimeEqPred8) :
    CommRing (CoreArithmeticNs1776 p ε) :=
  CommRing.ofMinimalAxioms
    (fun u v w => by
      ext
      · simp only [core_arithmetic_eq_lem_282]; ring
      · simp only [core_arithmetic_eq_lem_282]
        linear_combination (-ε) * (h p hp.out K u.fst v.fst w.fst).2.1)
    (fun v => by ext <;> simp [convex_measure_eq_lem_136, core_arithmetic_eq_lem_282, core_arithmetic_eq_zero_lem_114])
    (fun v => by
      ext
      · simp [core_arithmetic_eq_lem_28, core_arithmetic_eq_lem_282, convex_measure_eq_lem_136]
      · simp only [core_arithmetic_eq_lem_28, core_arithmetic_eq_lem_282, convex_measure_eq_lem_136]
        rw [(h p hp.out K (-v.fst) v.fst 0).1]; ring)
    (fun u v w => by ext <;> simp only [core_arithmetic_eq_lem_98] <;> ring)
    (fun v w => by ext <;> simp only [core_arithmetic_eq_lem_98] <;> ring)
    (fun v => by ext <;> simp [core_arithmetic_eq_lem_152, core_arithmetic_eq_lem_98])
    (fun u v w => by
      ext
      · simp only [core_arithmetic_eq_lem_282, core_arithmetic_eq_lem_98]; ring
      · simp only [core_arithmetic_eq_lem_282, core_arithmetic_eq_lem_98]
        rw [add_pow_char, (h p hp.out K v.fst w.fst u.fst).2.2]; ring)

end CoreArithmeticNs1776

theorem core_arithmetic_eq_lem_15162 : IsMatrixLinearEqPred112 := by
  intro h p _ K _ _ ε
  let := CoreArithmeticNs1776.primeDef_6 (ε := ε) h
  refine ⟨CoreArithmeticNs1776 p ε, inferInstance,
    { toFun := CoreArithmeticNs1776.fst, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }, CoreArithmeticNs1776.snd, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    fun v w hvw => CoreArithmeticNs1776.ext (congrArg Prod.fst hvw) (congrArg Prod.snd hvw),
    fun x => ⟨⟨x.1, x.2⟩, rfl⟩⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs24
