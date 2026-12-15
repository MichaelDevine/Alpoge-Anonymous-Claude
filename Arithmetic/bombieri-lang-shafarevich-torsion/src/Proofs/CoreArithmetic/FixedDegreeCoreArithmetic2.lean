import Proofs.CoreArithmetic.FixedDegreeCoreArithmetic2110

namespace Arithmetic2.FixedDegree
open Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.RelativeForm

namespace CoreArithmeticNs3058

private noncomputable def coreArithmeticDef_2 (d : ℕ) : PolynomialRingsNs116 (Fin d) 0 :=
  PolynomialRingsNs116.mk Empty Empty.elim d (Function.Embedding.refl _) (fun _ => 0) Fin.elim0

private theorem core_arithmetic_mem_lem_834 (d : ℕ) (i : Fin d) :
    i ∈ Finset.map (coreArithmeticDef_2 d).e Finset.univ := by
  simp only [coreArithmeticDef_2, Finset.mem_map]
  exact ⟨i, Finset.mem_univ i, rfl⟩

private theorem card_eq_zero_lem_44 (d : ℕ) : (coreArithmeticDef_2 d).PolynomialRingsNs10 0 := by
  refine ⟨(Fintype.card_eq_zero : Fintype.card Empty = 0).le, fun _ => ?_, fun i => Fin.elim0 i⟩
  simp [coreArithmeticDef_2, Bounded2]

private theorem core_arithmetic_eq_lem_24044 (k : Type) [Field k] [NumberField k] (c : Empty → k) :
    height_2 c = 1 := by
  simp [height_2]

private theorem core_arithmetic_prop_lem_3420 (k : Type) [Field k] (d : ℕ) (c : (coreArithmeticDef_2 d).γ → k)
    (a : Fin d → k) : IsMvpolyPolyPropPred234 (coreArithmeticDef_2 d) c a := by
  refine ⟨fun i hi => absurd (core_arithmetic_mem_lem_834 d i) hi, fun v core_arithmetic_eq_lem_15176 _ => funext fun l => core_arithmetic_eq_lem_15176 l (core_arithmetic_mem_lem_834 d l)⟩

end CoreArithmeticNs3058

open CoreArithmeticNs3058 in
theorem core_arithmetic_eq_lem_25198 : CoreArithmeticNs3058 := fun k _ _ d =>
  ⟨coreArithmeticDef_2 d, Empty.elim, rfl, card_eq_zero_lem_44 d, core_arithmetic_eq_lem_24044 k _, core_arithmetic_prop_lem_3420 k d _⟩

end Arithmetic2.FixedDegree
