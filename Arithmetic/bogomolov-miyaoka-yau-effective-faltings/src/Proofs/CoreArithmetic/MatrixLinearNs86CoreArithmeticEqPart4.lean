import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearIff

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical

namespace CoreArithmeticNs1330

variable {k F : Type} [Field k] [Field F] [Algebra k F] (X : Frame k F)

theorem core_arithmetic_eq_lem_296 (n : ℤ) (a : Derivation ℤ F F) (f g : F) : sum_eq_lem_6 X n a (f + g) = sum_eq_lem_6 X n a f + sum_eq_lem_6 X n a g := by
  unfold sum_eq_lem_6
  rw [map_add]
  ring

theorem mvpoly_poly_eq_lem_1564 {n : ℤ} {z : F} {P : Place k F}
    (matrix_linear_le_lem_250 : ∀ i f g, P.mvpoly_poly_tot_deg_exists_lem z i (f + g) = P.mvpoly_poly_tot_deg_exists_lem z i f + P.mvpoly_poly_tot_deg_exists_lem z i g) (i : ℤ) (f g : F) :
    coeff_eq_lem_6 X n z P i (f + g) = coeff_eq_lem_6 X n z P i f + coeff_eq_lem_6 X n z P i g := by
  unfold coeff_eq_lem_6
  rw [add_div, matrix_linear_le_lem_250]

theorem core_arithmetic_eq_lem_1614 {z : F} {P : Place k F}
    (matrix_linear_le_lem_250 : ∀ i f g, P.mvpoly_poly_tot_deg_exists_lem z i (f + g) = P.mvpoly_poly_tot_deg_exists_lem z i f + P.mvpoly_poly_tot_deg_exists_lem z i g) (i : ℤ) (f g : F) :
    P.mvpoly_poly_tot_deg_exists_lem z i (f - g) = P.mvpoly_poly_tot_deg_exists_lem z i f - P.mvpoly_poly_tot_deg_exists_lem z i g := by
  have h := matrix_linear_le_lem_250 i (f - g) g
  rw [sub_add_cancel] at h
  rw [h]
  ring

theorem core_arithmetic_eq_zero_lem_316 {n : ℤ} {z : F} {P : Place k F} (IsSumExistsPred28 : ∀ i f, P.suppSumProdDef i f ↔ ∀ l < i, P.mvpoly_poly_tot_deg_exists_lem z l f = 0)
    (log_height_le_lem_26 : ∀ (n i : ℤ) q, P.suppSumProdDef (i - n * X.K P) q ↔ P.suppSumProdDef i (q / X.D z ^ n)) {M : ℤ} {f : F}
    (hf : P.suppSumProdDef (-(n * X.K P) - M) f) {l : ℤ} (hl : l < -M) : coeff_eq_lem_6 X n z P l f = 0 := by
  have h := (log_height_le_lem_26 n (-M) f).1 (by rwa [show -M - n * X.K P = -(n * X.K P) - M by ring])
  exact (IsSumExistsPred28 _ _).1 h l hl

theorem core_arithmetic_prop_lem_1436 {n : ℤ} {z : F} {P : Place k F}
    (matrix_linear_le_lem_250 : ∀ i f g, P.mvpoly_poly_tot_deg_exists_lem z i (f + g) = P.mvpoly_poly_tot_deg_exists_lem z i f + P.mvpoly_poly_tot_deg_exists_lem z i g)
    (hshift : ∀ (i j : ℤ) f, P.mvpoly_poly_tot_deg_exists_lem z i (z ^ j * f) = P.mvpoly_poly_tot_deg_exists_lem z (i - j) f)
    (hconst : ∀ i c, P.mvpoly_poly_tot_deg_exists_lem z i (algebraMap k F c) = if i = 0 then c else 0)
    (IsSumExistsPred28 : ∀ i f, P.suppSumProdDef i f ↔ ∀ l < i, P.mvpoly_poly_tot_deg_exists_lem z l f = 0)
    (log_height_le_lem_26 : ∀ (n i : ℤ) q, P.suppSumProdDef (i - n * X.K P) q ↔ P.suppSumProdDef i (q / X.D z ^ n)) (hDz : X.D z ≠ 0)
    {e : ℕ → F} (he : ∀ i j, coeff_eq_lem_6 X n z P (matrix_linear_eq_lem_8260 i) (e j) = if i = j then 1 else 0) (j : ℕ) :
    P.suppSumProdDef (-(n * X.K P)) (e j - z ^ matrix_linear_eq_lem_8260 j * X.D z ^ n) := by
  rw [show -(n * X.K P) = 0 - n * X.K P by ring, log_height_le_lem_26, IsSumExistsPred28]
  intro l hl
  have hl' : l = matrix_linear_eq_lem_8260 (-l - 1).toNat := by unfold matrix_linear_eq_lem_8260; omega
  have h1 : P.mvpoly_poly_tot_deg_exists_lem z (l - matrix_linear_eq_lem_8260 j) 1 = if l - matrix_linear_eq_lem_8260 j = 0 then 1 else 0 := by simpa using hconst (l - matrix_linear_eq_lem_8260 j) 1
  have h2 : P.mvpoly_poly_tot_deg_exists_lem z l (e j / X.D z ^ n) = if (-l - 1).toNat = j then 1 else 0 := by
    have h := he (-l - 1).toNat j
    unfold coeff_eq_lem_6 at h
    rwa [← hl'] at h
  rw [sub_div, mul_div_assoc, div_self (zpow_ne_zero n hDz), core_arithmetic_eq_lem_1614 matrix_linear_le_lem_250, hshift, h1, h2]
  split_ifs with ha hb hb <;> first | (exfalso; unfold matrix_linear_eq_lem_8260 at *; omega) | simp

end CoreArithmeticNs1330

open CoreArithmeticNs1330 in
theorem core_arithmetic_mem_lem_798 : IsMatrixLinearEqPred1012 := by
  intro hL hC hO k F _ _ _ _ X d a D D' z z' N N' hlift mvpoly_poly_log_height_exists_lem_14 hsub hN hz hz'
  have hnew : ∀ P ∈ D', P ∉ D → P.suppSumProdDef 0 (a (z' P)) := by
    intro P hP h_step_hyp_56208
    have hp := P.matrix_linear_exists_lem_1188 hL.val_fld_3306
    refine (((hO k F X d a hlift).2 P P.polynomial_rings_exists_lem_18 hp).2.1 (mvpoly_poly_log_height_exists_lem_14.2 P h_step_hyp_56208) (z' P)).1 (Or.inr ?_)
    rw [hz' P hP]
    norm_num
  refine ⟨⟨fun P hP => ⟨hz' P hP, ?_⟩, fun P hP => mvpoly_poly_log_height_exists_lem_14.2 P fun h => hP (hsub h)⟩, ?_⟩
  · by_cases h_step_hyp_56208 : P ∈ D
    · rw [hz P h_step_hyp_56208]
      exact P.sum_mem_lem_1812 (by omega) (mvpoly_poly_log_height_exists_lem_14.1 P h_step_hyp_56208).2
    · exact P.sum_mem_lem_1812 (by omega) (hnew P hP h_step_hyp_56208)
  intro n e e' r q τ he hpe hq hτ
  have hV : ∀ P ∈ D', ∀ f, P.suppSumProdDef (-(n * X.K P)) f → ∀ l < -((if P ∈ D then N else 0 : ℕ) : ℤ),
      coeff_eq_lem_6 X n (z' P) P l (sum_eq_lem_6 X n a f) = 0 := by
    intro P hP f hf l hl
    obtain ⟨-, -, -, -, IsSumExistsPred28, -, -, -, log_height_le_lem_26, -⟩ := hC k F X P (z' P) (hz' P hP)
    obtain ⟨h1, h2, -, -⟩ := (hO k F X d a hlift).2 P (z' P) (hz' P hP)
    by_cases h_step_hyp_56208 : P ∈ D
    · simp only [h_step_hyp_56208, ↓reduceIte] at hl
      exact core_arithmetic_eq_zero_lem_316 X IsSumExistsPred28 log_height_le_lem_26 ((h1 N (by rw [hz P h_step_hyp_56208]; exact (mvpoly_poly_log_height_exists_lem_14.1 P h_step_hyp_56208).2) _ f hf).2 n) hl
    · simp only [h_step_hyp_56208, ↓reduceIte, Nat.cast_zero] at hl
      exact core_arithmetic_eq_zero_lem_316 X IsSumExistsPred28 log_height_le_lem_26 (M := 0) (by rw [sub_zero]; exact (h2 (hnew P hP h_step_hyp_56208) f).2 n hf) hl
  have hW : ∀ P ∈ D', ∀ j : ℕ, (if P ∈ D then N else 0) ≤ j →
      coeff_eq_lem_6 X n (z' P) P (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (e' P j)) - P.mvpoly_poly_tot_deg_exists_lem (z' P) 1 (a (z' P)) * ((matrix_linear_eq_lem_8260 j + n : ℤ) : k) = 0 := by
    intro P hP j hj
    obtain ⟨matrix_linear_le_lem_250, -, hshift, hconst, IsSumExistsPred28, -, -, -, log_height_le_lem_26, -⟩ := hC k F X P (z' P) (hz' P hP)
    have hDz := X.matrix_linear_ne_zero_lem_434 hL.val_fld_270 hL.val_fld_2444 hL.val_fld_2134 P (hz' P hP)
    have hreg := core_arithmetic_prop_lem_1436 X matrix_linear_le_lem_250 hshift hconst IsSumExistsPred28 log_height_le_lem_26 hDz (fun i j => ((hpe P hP) j).2 i) j
    have hsplit : e' P j = (e' P j - z' P ^ matrix_linear_eq_lem_8260 j * X.D (z' P) ^ n) + z' P ^ matrix_linear_eq_lem_8260 j * X.D (z' P) ^ n := by ring
    rw [hsplit, CoreArithmeticNs1330.core_arithmetic_eq_lem_296, mvpoly_poly_eq_lem_1564 X matrix_linear_le_lem_250, hV P hP _ hreg _ ?_,
      ((hO k F X d a hlift).2 P (z' P) (hz' P hP)).2.2.2 n (matrix_linear_eq_lem_8260 j) (matrix_linear_eq_lem_8260 j)]
    · simp
    · unfold matrix_linear_eq_lem_8260
      split_ifs at hj ⊢ <;> omega
  have hqr : ∀ (i : Fin r) (P : Place k F), P.suppSumProdDef (-(n * X.K P)) (q i) := fun i P => by
    have h := (hL.val_fld_2362 k F (n • X.K + 0) (q i)).1 (hq i) P
    simpa [Finsupp.smul_apply] using h
  have hrange : Finset.range N ⊆ Finset.range N' := fun j hj =>
    Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le hN.le)
  obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508⟩ := hτ
  unfold IsCoreArithmeticPropPred56 IsMatrixLinearPropPred88
  beta_reduce at hm1 matrix_linear_eq_zero_lem_508 ⊢
  refine ⟨m, fun i => (hm1 i).trans ?_, matrix_linear_eq_zero_lem_508.trans ?_⟩
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, coeff_eq_lem_6 X n (z x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (q i)) • e x j
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, coeff_eq_lem_6 X n (z' x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', coeff_eq_lem_6 X n (z' x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ h_le_hyp_8252 => by
            rw [hV x (hsub hx) _ (hqr i x) _ (by simp only [hx, ↓reduceIte]; simp at h_le_hyp_8252; unfold matrix_linear_eq_lem_8260; omega),
              zero_smul]
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ => by
            rw [hV x hx _ (hqr i x) _ (by simp only [hxD, ↓reduceIte, Nat.cast_zero]; unfold matrix_linear_eq_lem_8260; omega), zero_smul]
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, (coeff_eq_lem_6 X n (z x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (e x j)) -
          x.mvpoly_poly_tot_deg_exists_lem (z x) 1 (a (z x)) * ((matrix_linear_eq_lem_8260 j + n : ℤ) : k))
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, (coeff_eq_lem_6 X n (z' x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (e' x j)) -
          x.mvpoly_poly_tot_deg_exists_lem (z' x) 1 (a (z' x)) * ((matrix_linear_eq_lem_8260 j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', (coeff_eq_lem_6 X n (z' x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (e' x j)) -
          x.mvpoly_poly_tot_deg_exists_lem (z' x) 1 (a (z' x)) * ((matrix_linear_eq_lem_8260 j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ h_le_hyp_8252 =>
            hW x (hsub hx) j (by simp only [hx, ↓reduceIte]; simpa using h_le_hyp_8252)
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ =>
            hW x hx j (by simp only [hxD, ↓reduceIte]; omega)

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
