import Proofs.PolynomialRings.ArtinGaloisNs2148Flat
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.CoreArithmeticLocalNs

open Arithmetic2.CoreArithmeticNs3662

section Local

variable {K L : Type} [Field K] [Field L] [Algebra K L] [MatrixLinearNs232 K L]

theorem core_arithmetic_ne_zero_lem_402 (P : Place K L) {z : L} (hz : P.nat_deg_exists_lem z = 1) : z ≠ 0 := by
  intro h
  rw [h, Place.artin_galois_eq_zero_lem_4] at hz
  exact absurd hz (by norm_num)

theorem artin_galois_eq_zero_lem_6 (hL : LinearRecurrenceNs64) (P : Place K L) : P.val (0 : L) = 0 := by
  simpa using P.val_iff_lem_102 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816 (0 : K)

theorem abs_eq_zero_lem_202 (hL : LinearRecurrenceNs64) (P : Place K L) (z : L) (n : ℕ) : P.norm_exists_of_submodule_lem z 0 n = 0 := by
  induction n with
  | zero => simp [Place.norm_exists_of_submodule_lem]
  | succ n ih => simp [Place.norm_exists_of_submodule_lem, ih, artin_galois_eq_zero_lem_6 hL P]

theorem core_arithmetic_eq_zero_lem_272 (hL : LinearRecurrenceNs64) (P : Place K L) (z : L) (i : ℤ) : P.mvpoly_poly_tot_deg_exists_lem z i 0 = 0 := by
  unfold Place.mvpoly_poly_tot_deg_exists_lem
  split_ifs
  · rfl
  · rw [abs_eq_zero_lem_202 hL P, artin_galois_eq_zero_lem_6 hL P]

theorem core_arithmetic_prop_lem_1486 (hL : LinearRecurrenceNs64) (P : Place K L) {z : L} (hz : P.nat_deg_exists_lem z = 1) (f : L) (n : ℕ) :
    P.suppSumProdDef 0 (P.norm_exists_of_submodule_lem z f n) := by
  have h_step_hyp_21172 := core_arithmetic_ne_zero_lem_402 P hz
  induction n with
  | zero =>
    change P.suppSumProdDef 0 (f * z ^ (-(P.nat_deg_exists_lem f)))
    by_cases hf : f = 0
    · exact Or.inl (by simp [hf])
    · right
      rw [hL.val_eq_lem_308 K L P _ _ hf (zpow_ne_zero _ h_step_hyp_21172), P.artin_galois_eq_zero_lem_668 hL.val_eq_lem_308 h_step_hyp_21172, hz]
      omega
  | succ n ih =>
    change P.suppSumProdDef 0 ((P.norm_exists_of_submodule_lem z f n - algebraMap K L (P.val (P.norm_exists_of_submodule_lem z f n))) / z)
    by_cases h0 : P.norm_exists_of_submodule_lem z f n - algebraMap K L (P.val (P.norm_exists_of_submodule_lem z f n)) = 0
    · exact Or.inl (by rw [h0, zero_div])
    · have h1 := (P.matrix_linear_prop_lem_254 hL.val_fld_4816 ih).resolve_left h0
      right
      rw [P.sum_prod_ne_zero_lem_10 hL.val_eq_lem_308 h0 h_step_hyp_21172, hz]
      omega

theorem sum_mem_lem_270 (P : Place K L) {z : L} (hz : P.nat_deg_exists_lem z = 1) (f : L)
    (n : ℕ) : f = (∑ l ∈ Finset.Ico (P.nat_deg_exists_lem f) (P.nat_deg_exists_lem f + n),
      algebraMap K L (P.mvpoly_poly_tot_deg_exists_lem z l f) * z ^ l) + z ^ (P.nat_deg_exists_lem f + n) * P.norm_exists_of_submodule_lem z f n := by
  have h_step_hyp_21172 := core_arithmetic_ne_zero_lem_402 P hz
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Finset.Ico_self, Finset.sum_empty, zero_add, Place.norm_exists_of_submodule_lem]
    rw [mul_left_comm, ← zpow_add₀ h_step_hyp_21172, add_neg_cancel, zpow_zero, mul_one]
  | succ n ih =>
    have hI : Finset.Ico (P.nat_deg_exists_lem f) (P.nat_deg_exists_lem f + ((n + 1 : ℕ) : ℤ)) =
        insert (P.nat_deg_exists_lem f + n) (Finset.Ico (P.nat_deg_exists_lem f) (P.nat_deg_exists_lem f + n)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      push_cast
      omega
    have hc : P.mvpoly_poly_tot_deg_exists_lem z (P.nat_deg_exists_lem f + n) f = P.val (P.norm_exists_of_submodule_lem z f n) := by
      unfold Place.mvpoly_poly_tot_deg_exists_lem
      split_ifs with h
      · omega
      · rw [add_sub_cancel_left, Int.toNat_natCast]
    have hr : P.norm_exists_of_submodule_lem z f (n + 1) * z = P.norm_exists_of_submodule_lem z f n - algebraMap K L (P.val (P.norm_exists_of_submodule_lem z f n)) :=
      div_mul_cancel₀ _ h_step_hyp_21172
    have key : z ^ (P.nat_deg_exists_lem f + n) * P.norm_exists_of_submodule_lem z f n = algebraMap K L (P.val (P.norm_exists_of_submodule_lem z f n)) *
        z ^ (P.nat_deg_exists_lem f + n) + z ^ (P.nat_deg_exists_lem f + ((n + 1 : ℕ) : ℤ)) * P.norm_exists_of_submodule_lem z f (n + 1) := by
      push_cast
      rw [← add_assoc, zpow_add_one₀ h_step_hyp_21172]
      linear_combination (-(z ^ (P.nat_deg_exists_lem f + n))) * hr
    rw [hI, Finset.sum_insert (by simp), hc]
    calc f = _ := ih
      _ = _ := by rw [key]; ring

theorem polynomial_rings_prop_lem_2038 (hL : LinearRecurrenceNs64) (P : Place K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : ConvexMeasureNs256 b a) {z w : L} (hz : P.nat_deg_exists_lem z = 1) (hw : P.nat_deg_exists_lem w = 1) (ha : P.suppSumProdDef 0 (a z)) :
    P.suppSumProdDef 0 (a w) := by
  have h1 := (hL.val_fld_568 K L P z a b hz hab).1.mpr ((hL.val_fld_892 K L P _).mpr ha)
  have hw' : w ∈ P.R := (hL.val_fld_892 K L P w).mpr (Or.inr (by rw [hw]; norm_num))
  exact (hL.val_fld_892 K L P _).mp (h1 w hw')

theorem core_arithmetic_prop_lem_82 (hL : LinearRecurrenceNs64) (X : Frame K L) {q : L} (hq : q ∈ X.R 2 0) (P : Place K L)
    {z : L} (hz : P.nat_deg_exists_lem z = 1) : P.suppSumProdDef (2 * P.nat_deg_exists_lem (X.D z)) q := by
  have hq' : q ∈ matrixDef_200 K ((2 : ℤ) • X.K + 0) := hq
  have h := (hL.val_fld_2362 K L _ q).mp hq' P
  have hK := hL.val_fld_2682 K L X P z hz
  convert h using 1
  simp [hK]

theorem core_arithmetic_eq_zero_lem_50 (hL : LinearRecurrenceNs64) (X : Frame K L) (a : Derivation ℤ L L) {q : L}
    (hq : q ∈ X.R 2 0) (P : Place K L) {z : L} (hz : P.nat_deg_exists_lem z = 1) (ha : P.suppSumProdDef 0 (a z)) :
    X.tensor_liouville_le_lem_2 P (q * a z / X.D z) = 0 := by
  have hD := X.matrix_linear_ne_zero_lem_434 hL.val_fld_270 hL.val_fld_2444 hL.val_fld_2134 P hz
  have hK := hL.val_fld_2682 K L X P z hz
  apply hL.val_fld_6264 K L X P
  rw [hK, neg_neg, div_eq_mul_inv]
  have hi : P.suppSumProdDef (-P.nat_deg_exists_lem (X.D z)) (X.D z)⁻¹ := Or.inr (le_of_eq (P.artin_galois_eq_lem_9850 hL.val_eq_lem_308 hD).symm)
  have h1 := P.matrix_linear_le_lem_176 hL.val_eq_lem_308 (P.matrix_linear_le_lem_176 hL.val_eq_lem_308 (core_arithmetic_prop_lem_82 hL X hq P hz) ha) hi
  exact P.sum_mem_lem_1812 (by omega) h1

theorem core_arithmetic_eq_lem_13716 (hL : LinearRecurrenceNs64) (X : Frame K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : ConvexMeasureNs256 b a) {q : L} (hq : q ∈ X.R 2 0) (P : Place K L) {z w : L} (hz : P.nat_deg_exists_lem z = 1)
    (hw : P.nat_deg_exists_lem w = 1) : X.tensor_liouville_le_lem_2 P (q * a z / X.D z) = X.tensor_liouville_le_lem_2 P (q * a w / X.D w) := by
  have hDz := X.matrix_linear_ne_zero_lem_434 hL.val_fld_270 hL.val_fld_2444 hL.val_fld_2134 P hz
  have h_le_hyp_2874 := X.matrix_linear_ne_zero_lem_434 hL.val_fld_270 hL.val_fld_2444 hL.val_fld_2134 P hw
  let δ : Derivation ℤ L L := a - (a w / X.D w) • X.D.restrictScalars ℤ
  have hδ : ∀ y, δ y = a y - a w / X.D w * X.D y := fun y => rfl
  have h_step_hyp_62400 : ConvexMeasureNs256 b δ := fun y => by rw [hδ, hab y, X.D.map_algebraMap, mul_zero, sub_zero]
  have h_step_hyp_16040 : P.suppSumProdDef 0 (δ w) := Or.inl (by rw [hδ, div_mul_cancel₀ _ h_le_hyp_2874, sub_self])
  have h0 := core_arithmetic_eq_zero_lem_50 hL X δ hq P hz (polynomial_rings_prop_lem_2038 hL P b δ h_step_hyp_62400 hw hz h_step_hyp_16040)
  have he : q * a z / X.D z = q * a w / X.D w + q * δ z / X.D z := by
    rw [hδ]
    field_simp
    ring
  rw [he, (hL.val_fld_5768 K L X P _ _ 0).1, h0, add_zero]

theorem polynomial_rings_ne_zero_lem_440 (hL : LinearRecurrenceNs64) (P : Place K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : ConvexMeasureNs256 b a) {z : L} (hz : P.nat_deg_exists_lem z = 1) {e : ℤ} (h_step_hyp_21172 : a z ≠ 0) (he : P.nat_deg_exists_lem (a z) = -e)
    (he1 : 1 ≤ e) {f : L} (hf : f ≠ 0) (hn : P.nat_deg_exists_lem f ≠ 0) :
    a f ≠ 0 ∧ P.nat_deg_exists_lem (a f) = P.nat_deg_exists_lem f - 1 - e := by
  have hch : CharZero K := MatrixLinearNs232.val_fld_5046 (F := L)
  have hD := (hL.val_fld_568 K L P z a b hz hab).2 f
  have hfc : ∀ i < P.nat_deg_exists_lem f, P.mvpoly_poly_tot_deg_exists_lem z i f = 0 := fun i hi => by
    simp [Place.mvpoly_poly_tot_deg_exists_lem, hi]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ i < P.nat_deg_exists_lem f - 1 - e, P.mvpoly_poly_tot_deg_exists_lem z i (a f) = 0 := by
    intro i hi
    rw [hD, hfc i (by omega), map_zero, zero_add, he, Finset.Icc_eq_empty (by omega),
      Finset.sum_empty]
  have htop : P.mvpoly_poly_tot_deg_exists_lem z (P.nat_deg_exists_lem f - 1 - e) (a f) ≠ 0 := by
    rw [hD, hfc _ (by omega), map_zero, zero_add, he,
      show P.nat_deg_exists_lem f - 1 - e + 1 - P.nat_deg_exists_lem f = -e by ring, Finset.Icc_self, Finset.sum_singleton,
      show P.nat_deg_exists_lem f - 1 - e - -e + 1 = P.nat_deg_exists_lem f by ring]
    have h1 := (hL.val_fld_4136 K L P z (a z) hz h_step_hyp_21172).2
    have h2 := (hL.val_fld_4136 K L P z f hz hf).2
    rw [he] at h1
    exact mul_ne_zero (mul_ne_zero h1 (Int.cast_ne_zero.mpr hn)) h2
  have haf : a f ≠ 0 := fun h => htop (by rw [h, core_arithmetic_eq_zero_lem_272 hL])
  refine ⟨haf, ?_⟩
  have h3 := hL.val_fld_4136 K L P z (a f) hz haf
  rcases lt_trichotomy (P.nat_deg_exists_lem (a f)) (P.nat_deg_exists_lem f - 1 - e) with h | h | h
  · exact absurd (polynomial_rings_le_of_mvpoly_poly_lem_152 _ h) h3.2
  · exact h
  · exact absurd (h3.1 _ h) htop

theorem core_arithmetic_prop_lem_3664 (hL : LinearRecurrenceNs64) (P : Place K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : ConvexMeasureNs256 b a) (A : Subring L) (hA : ∀ f ∈ A, a f ∈ A) (hR : ∀ f ∈ A, P.suppSumProdDef 0 f)
    (hfr : ∀ y : L, ∃ u ∈ A, ∃ s ∈ A, y = u / s) {z : L} (hz : P.nat_deg_exists_lem z = 1) : P.suppSumProdDef 0 (a z) := by
  by_contra H
  have h_step_hyp_21172 : a z ≠ 0 := fun h => H (Or.inl h)
  have hneg : P.nat_deg_exists_lem (a z) < 0 := by
    by_contra h'
    exact H (Or.inr (by omega))
  set e := -P.nat_deg_exists_lem (a z) with h_step_hyp_55846
  have he : P.nat_deg_exists_lem (a z) = -e := by omega
  have he1 : 1 ≤ e := by omega
  have h_step_hyp_30152 : ∀ f ∈ A, f ≠ 0 → 0 ≤ P.nat_deg_exists_lem f := fun f hf h0 => (hR f hf).resolve_left h0
  have log_height_le_lem_26 : ∀ N : ℕ, ∀ f ∈ A, f ≠ 0 → P.nat_deg_exists_lem f = N → (e + 1) ∣ P.nat_deg_exists_lem f := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro f hf h0 hN
      by_cases val_fld_4070 : N = 0
      · rw [hN, val_fld_4070]
        exact dvd_zero _
      have ⟨haf, h_abs_le_hyp_136⟩ := polynomial_rings_ne_zero_lem_440 hL P b a hab hz h_step_hyp_21172 he he1 h0 (by omega)
      have hpos := h_step_hyp_30152 _ (hA f hf) haf
      have h1 := ih (P.nat_deg_exists_lem (a f)).toNat (by omega) _ (hA f hf) haf (by omega)
      have h2 : P.nat_deg_exists_lem f = P.nat_deg_exists_lem (a f) + (e + 1) := by omega
      rw [h2]
      exact dvd_add h1 (dvd_refl _)
  obtain ⟨u, hu, s, hs, h_step_hyp_30746⟩ := hfr z
  have hz' := core_arithmetic_ne_zero_lem_402 P hz
  have hs0 : s ≠ 0 := fun h => hz' (by rw [h_step_hyp_30746, h, div_zero])
  have hu0 : u ≠ 0 := fun h => hz' (by rw [h_step_hyp_30746, h, zero_div])
  have h1 := log_height_le_lem_26 _ u hu hu0 (Int.toNat_of_nonneg (h_step_hyp_30152 u hu hu0)).symm
  have h2 := log_height_le_lem_26 _ s hs hs0 (Int.toNat_of_nonneg (h_step_hyp_30152 s hs hs0)).symm
  have h3 : P.nat_deg_exists_lem z = P.nat_deg_exists_lem u - P.nat_deg_exists_lem s := by rw [h_step_hyp_30746, P.sum_prod_ne_zero_lem_10 hL.val_eq_lem_308 hu0 hs0]
  have h4 : (e + 1) ∣ P.nat_deg_exists_lem z := by
    rw [h3]
    exact dvd_sub h1 h2
  rw [hz] at h4
  have := Int.le_of_dvd one_pos h4
  omega

end Local

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.CoreArithmeticLocalNs
