module
public import Proofs.WittSubspace.WittSubspaceNs1118AbsProdLe
public import Proofs.PolynomialRings.WittSubspaceNs1118ArtinGalois576
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties
open AbcStatement NumberField Height Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs
open WittSubspaceNs1118


section Value
variable {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F)

private theorem polynomial_rings_eq_lem_4206 {a : K} (ha : a ∈ z.A) : z.val a = z.φ ⟨a, ha⟩ := by
  unfold CoreArithmeticNs62.val
  simp only [ha, ↓reduceDIte]

private theorem artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.zero_mem]
  exact map_zero z.φ

private theorem artin_galois_mem_lem_22 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a + c) = z.val a + z.val c := by
  rw [polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z hc, polynomial_rings_eq_lem_4206 z (z.A.add_mem ha hc)]
  exact map_add z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem artin_galois_mem_lem_24 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z hc, polynomial_rings_eq_lem_4206 z (z.A.mul_mem ha hc)]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.one_mem]
  exact map_one z.φ

private theorem prod_mem_lem_162 {ι : Type} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    z.val (∏ i, f i) = ∏ i, z.val (f i) := by
  have h1 : ((∏ i, (⟨f i, hf i⟩ : z.A) : z.A) : K) = ∏ i, f i := by simp
  rw [← h1, polynomial_rings_eq_lem_4206 z (SetLike.coe_mem _), Subtype.coe_eta, map_prod]
  exact Finset.prod_congr rfl fun i _ => (polynomial_rings_eq_lem_4206 z (hf i)).symm

end Value

section Norms
variable (hL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F)
include hL

private theorem prod_eq_lem_4 {ι : Type} [Fintype ι] (f : ι → F) : w.norm (∏ i, f i) = ∏ i, w.norm (f i) := by
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hL F).1 w 1 1).2.2.2.1).1 h)
  have h1 : w.norm 1 = 1 := by
    have h := ((hL F).1 w 1 1).1
    rw [one_mul] at h
    exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)
  let φ : F →* ℝ := { toFun := w.norm, map_one' := h1, map_mul' := fun x y => ((hL F).1 w x y).1 }
  exact map_prod φ f Finset.univ

private theorem witt_subspace_le_lem_860 {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨m, hm⟩ := h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have he : N' = N * ⟨m, hm0⟩ := PNat.eq hm
  rw [he, ((hL F).2.1 w N ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w N 1).1) ((hL F).2.1 w ⟨m, hm0⟩ 1).1

end Norms

private theorem polynomial_rings_dvd_of_abs_lem (g k : ℕ) : g.factorial ^ k ∣ (k * g).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem prod_eq_lem_116 (P : Pair) (u : Fin P.n → P.K) (hu : ∀ i, u i ≠ 0) :
    P.matrixDetDef_90 u * ∏ i, u i = matrix_linear_eq_lem_128 P.deriv_sum_eq_of_coeff_lem u := by
  have h : (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j (u i)) = Matrix.of fun i j => u i * (P.deriv_sum_eq_of_coeff_lem j (u i) / u i) := by
    ext i j
    simp [mul_div_cancel₀ _ (hu i)]
  have h' := Matrix.det_mul_column u (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j (u i) / u i)
  simp only [Matrix.of_apply] at h'
  rw [matrix_linear_eq_lem_128, h, h', Pair.matrixDetDef_90, mul_comm]

theorem matrix_linear_eq_lem_4434 : WittSubspaceNs1118 := by
  intro hL G G' hG hS hT g P T s t b hP hD hs ht hb hO F _ _ z w hz supp_coeff_le_of_mvpoly_poly_lem_80
  obtain ⟨h_has_deriv_hyp_4, h_step_hyp_11026, hsum, hbs, primeSpectrumIdealPrimeDef, h_coeff_eq_hyp_48⟩ := core_arithmetic_le_lem_104 hG hS hP hD hs ht hb
  set g₁ := G^[3] g
  have h_le_hyp_9780 : g ≤ g₁ := hG.1.core_arithmetic_le_lem_262 3 g
  have h_step_hyp_39806 : G g₁ ≤ G' g := by omega
  have hgen : IsWittSubspaceMemPred14 (G g₁) (artinGaloisDef_576 P T hP.2.1).y z := fun f hf =>
    hz f ((show AlgOfSize (G g₁) (P.x ∘ T) f from hf).elim fun H hH =>
      ⟨H, hH.1, ⟨hH.2.1.1.trans h_step_hyp_39806, hH.2.1.2.trans (Nat.pow_le_pow_right (by norm_num) h_step_hyp_39806)⟩, hH.2.2⟩)
  have h_ne_hyp_442 : ∀ j, w.norm (z.val (t j)) ≤ w.bound (factorial_2 g₁) := fun j =>
    (supp_coeff_le_of_mvpoly_poly_lem_80 j).trans (witt_subspace_le_lem_860 hL w (by simpa [factorial_2] using Nat.factorial_dvd_factorial h_le_hyp_9780))
  obtain ⟨I, hI⟩ := hT (artinGaloisDef_576 P T hP.2.1) g₁ (Fin s) (Fin P.n → Fin s) t _ h_has_deriv_hyp_4 h_step_hyp_11026 hO F z w hgen h_ne_hyp_442
  set J := matrix_linear_eq_lem_128 P.deriv_sum_eq_of_coeff_lem (t ∘ I) with matrix_eq_zero_lem_168
  set y : Fin P.n → F := fun i => z.val (t (I i))
  have val_fld_1682 := (hL F).1 w
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := (hL F).2.1 w
  have h_mvpoly_poly_mem_hyp_4 : b ∈ z.A := hz b hbs
  have htA : ∀ j, t j ∈ z.A := fun j => hz _ (primeSpectrumIdealPrimeDef j)
  have h_mem_hyp_3576 : J ∈ z.A := hz _ (h_coeff_eq_hyp_48 I ∅).2.1
  have h_step_hyp_53618 : 1 ≤ w.bound (factorial_2 (G g₁)) * w.norm (z.val b * z.val J) := by
    rw [← artin_galois_mem_lem_24 z h_mvpoly_poly_mem_hyp_4 h_mem_hyp_3576]
    exact hI
  have h_ne_zero_hyp_314 : z.val b * z.val J ≠ 0 := fun h0 => by
    rw [h0, ((val_fld_1682 0 0).2.2.2.1).2 rfl, mul_zero] at h_step_hyp_53618
    exact absurd h_step_hyp_53618 (by norm_num)
  have hzJ : z.val J ≠ 0 := right_ne_zero_of_mul h_ne_zero_hyp_314
  have h_lt_hyp_1466 : J ≠ 0 := fun h0 => hzJ (by rw [h0, artin_galois_eq_zero_lem_6])
  have matrix_linear_exists_lem_1318 : ∀ i, t (I i) ≠ 0 := fun i h0 => h_lt_hyp_1466 (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  have h_log_le_hyp_1004 : P.matrixDetDef_90 (t ∘ I) ∈ z.A := by
    have h := (h_coeff_eq_hyp_48 I ∅).2.2
    have he : shift t I ∅ = t ∘ I := funext fun i => by simp [shift]
    rw [he] at h
    exact hz _ h
  have hy0 : ∀ i, y i ≠ 0 := by
    have mvpoly_poly_tot_deg_le_lem_206 : z.val J = z.val (P.matrixDetDef_90 (t ∘ I)) * ∏ i, y i := by
      have h_step_hyp_53576 : (∏ i, (t ∘ I) i) ∈ z.A := z.A.prod_mem fun i _ => htA (I i)
      rw [matrix_eq_zero_lem_168, ← prod_eq_lem_116 P (t ∘ I) matrix_linear_exists_lem_1318, artin_galois_mem_lem_24 z h_log_le_hyp_1004 h_step_hyp_53576,
        prod_mem_lem_162 z (t ∘ I) fun i => htA _]
      rfl
    have h := hzJ
    rw [mvpoly_poly_tot_deg_le_lem_206] at h
    exact fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) i (Finset.mem_univ i)
  obtain ⟨S, hS1, hS2⟩ := log_sum_ne_zero_lem hL w y (z.val J) (z.val b) (factorial_2 g) (factorial_2 (G g₁))
    (fun i => supp_coeff_le_of_mvpoly_poly_lem_80 (I i)) hy0 h_step_hyp_53618
  set u := shift t I S with hu
  have h_abs_le_hyp_170 : ∀ i, u i ∈ z.A := fun i => hz _ ((h_coeff_eq_hyp_48 I S).1 i)
  have zmodDef_48 : ∀ i, z.val (u i) = if i ∈ S then 1 + y i else y i := by
    intro i
    simp only [hu, shift]
    split_ifs
    · rw [artin_galois_mem_lem_22 z z.A.one_mem (htA _), tensor_liouville_eq_zero_lem_2]
    · rfl
  have hu0 : ∀ i, u i ≠ 0 := by
    intro i h0
    have h := zmodDef_48 i
    rw [h0, artin_galois_eq_zero_lem_6] at h
    split_ifs at h with hi
    · exact hS1 i hi h.symm
    · exact hy0 i h.symm
  have h_step_hyp_5298 : matrix_linear_eq_lem_128 P.deriv_sum_eq_of_coeff_lem u = J := by
    rw [matrix_eq_zero_lem_168, matrix_linear_eq_lem_128, matrix_linear_eq_lem_128]
    congr 1
    ext i j
    simp only [Matrix.of_apply, hu, shift, Function.comp_apply]
    split_ifs <;> simp
  have h_eq_hyp_322 : P.matrixDetDef_90 u * ∏ i, u i = J := (prod_eq_lem_116 P u hu0).trans h_step_hyp_5298
  have h_log_le_hyp_998 : P.matrixDetDef_90 u ≠ 0 := fun h0 => h_lt_hyp_1466 (by rw [← h_eq_hyp_322, h0, zero_mul])
  have h_mem_hyp_2172 : P.matrixDetDef_90 u ∈ z.A := hz _ (h_coeff_eq_hyp_48 I S).2.2
  have hzu : ∏ i, z.val (u i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by
    rw [zmodDef_48 i]
    split_ifs with hi
    · exact hS1 i hi
    · exact hy0 i
  have h_step_hyp_33848 : z.val (P.matrixDetDef_90 u) = z.val J / ∏ i, z.val (u i) := by
    rw [eq_div_iff hzu, ← prod_mem_lem_162 z _ h_abs_le_hyp_170, ← artin_galois_mem_lem_24 z h_mem_hyp_2172 (z.A.prod_mem fun i _ => h_abs_le_hyp_170 i), h_eq_hyp_322]
  have hnorm : w.norm (z.val (P.matrixDetDef_90 u)) =
      w.norm (z.val J) / ∏ i, w.norm (if i ∈ S then 1 + y i else y i) := by
    rw [h_step_hyp_33848, div_eq_mul_inv, (val_fld_1682 _ _).1, (val_fld_1682 _ 0).2.1, prod_eq_lem_4 hL w, ← div_eq_mul_inv]
    simp only [zmodDef_48]
  have h_step_hyp_29494 : IsAbelianHeightsExistsPred190 w (z.val ∘ u) = IsAbelianHeightsExistsPred190 w fun i => if i ∈ S then 1 + y i else y i := by
    congr 1
    exact funext zmodDef_48
  have hdvd : ((factorial_2 g ^ (P.n + 1) * factorial_2 (G g₁) : ℕ+) : ℕ) ∣ (factorial_2 (G' g) : ℕ) := by
    rw [PNat.mul_coe, PNat.pow_coe]
    simp only [factorial_2, PNat.mk_coe]
    refine (mul_dvd_mul_right (polynomial_rings_dvd_of_abs_lem g (P.n + 1)) _).trans
      ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial ?_))
    linarith
  have hB : Real.log (w.bound (factorial_2 g ^ (P.n + 1) * factorial_2 (G g₁))) ≤
      Real.log (w.bound (factorial_2 (G' g))) :=
    Real.log_le_log (zero_lt_one.trans_le (polynomial_rings_mem_of_mvpoly_poly_lem_170 _ 1).1) (witt_subspace_le_lem_860 hL w hdvd)
  refine ⟨u, (h_coeff_eq_hyp_48 I S).1, h_log_le_hyp_998, ?_⟩
  rw [hnorm, h_step_hyp_29494]
  linarith

end Arithmetic2.CompleteVarieties
