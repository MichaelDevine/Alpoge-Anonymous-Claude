import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

theorem artin_galois_eq_lem_6272 : IsCoreArithmeticEqPred162 := by
  intro val_fld_898 wedge decompose L K _ _ _ _ p m ω f hX hind diff_on_diff_exists_lem_8
  have : CharZero L := (algebraMap L ℂ).charZero
  obtain ⟨coeff_ne_zero_of_val_lem, g, hg, hgi⟩ := hind
  have hT : (PiTensorProduct.tprod K fun _ : Fin m => ω : V.SchemeSetting.PluriForm L K p m) ≠ 0 ∧
      f 0 ≠ 0 := by
    have h0 := coeff_ne_zero_of_val_lem
    simp only [poly_eq_lem_2] at h0
    exact ⟨right_ne_zero_of_smul h0, left_ne_zero_of_smul h0⟩
  have hgf : ∀ i, f i.succ = g i * f 0 := by
    intro i
    have h := hgi i
    simp only [poly_eq_lem_2] at h
    rw [smul_smul] at h
    exact smul_left_injective K hT.1 h
  have hs : (fun i => f i.succ / f 0) = g := funext fun i => by
    rw [hgf, mul_div_cancel_right₀ (g i) hT.2]
  obtain ⟨t, c, y, rfl⟩ := (val_fld_898 L K p).1 ω
  have hw : ∀ i, sum_eq_lem_32 L c (fun a => (Fin.cons (g i) (y a) : Fin (p + 1) → K)) = 0 := fun i =>
    wedge L K p m t c y (f 0) (g i) hX hT.2 fun O hO =>
      ⟨diff_on_diff_exists_lem_8 0 O hO, by rw [← hgf]; exact diff_on_diff_exists_lem_8 i.succ O hO⟩
  obtain ⟨a, ha⟩ := (decompose L K p t c y hX).1 g hg hw
  exact ⟨a, by rw [hs]; exact ha⟩

end Arithmetic2.PolynomialRingsNs1682
