module
public import Proofs.PolynomialRings.WittSubspaceNs58LogLePred30

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58
open MatrixLinearNs2526

private lemma core_arithmetic_eq_lem_3478 (ext : PolynomialRingsStruct226) : SumStruct56 := by
  intro K _ _ κ s T D hT hD E hE
  have h := ext K κ K (Fin s) T hT (E - ∑ j, E (T j) • D j)
    (fun x hx => by simp [hE x hx, hD.1 _ x hx])
    (fun i => by simp [hD.2, Finset.sum_ite_eq'])
  exact sub_eq_zero.mp h

private lemma core_arithmetic_eq_lem_17948 (ext : PolynomialRingsStruct226) : PolynomialRingsStruct144 := by
  intro K₀ K _ _ _ _ j inf_place_fld_8 κ s T₀ D₀ D hT hj h_eq_hyp_3386 hD a x
  let _ : Algebra K₀ K := j.toAlgebra
  let d : Derivation ℚ K₀ K :=
    (D a).compAlgebraMap K₀ - (Algebra.linearMap K₀ K).compDer (D₀ a)
  have hd : ∀ y, d y = D a (j y) - j (D₀ a y) := fun y => rfl
  have h := ext K₀ inf_place_fld_8 K (Fin s) T₀ hT d
    (fun y hy => by rw [hd, hD.1 a _ (hj y hy), h_eq_hyp_3386.1 a y hy, map_zero, sub_zero])
    (fun i => by
      have h1 := hD.2 a i
      simp only [Function.comp_apply] at h1
      rw [hd, h1, h_eq_hyp_3386.2 a i]
      split_ifs <;> simp)
  have hx := congrArg (fun e : Derivation ℚ K₀ K => e x) h
  simp only [hd, Derivation.zero_apply] at hx
  exact (sub_eq_zero.mp hx).symm

theorem schemes_curves_eq_lem_3662 : IsPolynomialRingsEqPred278 := fun ext => ⟨core_arithmetic_eq_lem_3478 ext, core_arithmetic_eq_lem_17948 ext⟩

end Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58
