import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly79
import Proofs.Submodule.SubmoduleLocalRingAlgHom
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs4049

open aux_sym_5167.AuxNs6291

section Local

variable {K L : Type} [Field K] [Field L] [Algebra K L] [AuxNs699 K L]

theorem aux_ne_zero_lem_596 (P : aux_sym_9762 K L) {z : L} (hz : P.aux_sym_61 z = 1) : z ≠ 0 := by
  intro h
  rw [h, aux_sym_9762.aux_sym_210] at hz
  exact absurd hz (by norm_num)

theorem aux_sym_290 (hL : AuxNs2638) (P : aux_sym_9762 K L) : P.val (0 : L) = 0 := by
  simpa using P.alg_hom_eq_lem_71 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926 (0 : K)

theorem aux_eq_zero_lem_971 (hL : AuxNs2638) (P : aux_sym_9762 K L) (z : L) (n : ℕ) : P.aux_decl_320 z 0 n = 0 := by
  induction n with
  | zero => simp [aux_sym_9762.aux_decl_320]
  | succ n ih => simp [aux_sym_9762.aux_decl_320, ih, aux_sym_290 hL P]

theorem aux_eq_zero_lem_556 (hL : AuxNs2638) (P : aux_sym_9762 K L) (z : L) (i : ℤ) : P.aux_decl_4 z i 0 = 0 := by
  unfold aux_sym_9762.aux_decl_4
  split_ifs
  · rfl
  · rw [aux_eq_zero_lem_971 hL P, aux_sym_290 hL P]

theorem aux_lem_12546 (hL : AuxNs2638) (P : aux_sym_9762 K L) {z : L} (hz : P.aux_sym_61 z = 1) (f : L) (n : ℕ) :
    P.aux_decl_218 0 (P.aux_decl_320 z f n) := by
  have h_step_18726 := aux_ne_zero_lem_596 P hz
  induction n with
  | zero =>
    change P.aux_decl_218 0 (f * z ^ (-(P.aux_sym_61 f)))
    by_cases hf : f = 0
    · exact Or.inl (by simp [hf])
    · right
      rw [hL.aux_sym_7194 K L P _ _ hf (zpow_ne_zero _ h_step_18726), P.aux_eq_lem_11419 hL.aux_sym_7194 h_step_18726, hz]
      omega
  | succ n ih =>
    change P.aux_decl_218 0 ((P.aux_decl_320 z f n - algebraMap K L (P.val (P.aux_decl_320 z f n))) / z)
    by_cases h0 : P.aux_decl_320 z f n - algebraMap K L (P.val (P.aux_decl_320 z f n)) = 0
    · exact Or.inl (by rw [h0, zero_div])
    · have h1 := (P.aux_sym_1310 hL.aux_sym_7926 ih).resolve_left h0
      right
      rw [P.aux_eq_lem_10546 hL.aux_sym_7194 h0 h_step_18726, hz]
      omega

theorem alg_hom_finset_eq_lem (P : aux_sym_9762 K L) {z : L} (hz : P.aux_sym_61 z = 1) (f : L)
    (n : ℕ) : f = (∑ l ∈ Finset.Ico (P.aux_sym_61 f) (P.aux_sym_61 f + n),
      algebraMap K L (P.aux_decl_4 z l f) * z ^ l) + z ^ (P.aux_sym_61 f + n) * P.aux_decl_320 z f n := by
  have h_step_18726 := aux_ne_zero_lem_596 P hz
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Finset.Ico_self, Finset.sum_empty, zero_add, aux_sym_9762.aux_decl_320]
    rw [mul_left_comm, ← zpow_add₀ h_step_18726, add_neg_cancel, zpow_zero, mul_one]
  | succ n ih =>
    have hI : Finset.Ico (P.aux_sym_61 f) (P.aux_sym_61 f + ((n + 1 : ℕ) : ℤ)) =
        insert (P.aux_sym_61 f + n) (Finset.Ico (P.aux_sym_61 f) (P.aux_sym_61 f + n)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      push_cast
      omega
    have hc : P.aux_decl_4 z (P.aux_sym_61 f + n) f = P.val (P.aux_decl_320 z f n) := by
      unfold aux_sym_9762.aux_decl_4
      split_ifs with h
      · omega
      · rw [add_sub_cancel_left, Int.toNat_natCast]
    have hr : P.aux_decl_320 z f (n + 1) * z = P.aux_decl_320 z f n - algebraMap K L (P.val (P.aux_decl_320 z f n)) :=
      div_mul_cancel₀ _ h_step_18726
    have key : z ^ (P.aux_sym_61 f + n) * P.aux_decl_320 z f n = algebraMap K L (P.val (P.aux_decl_320 z f n)) *
        z ^ (P.aux_sym_61 f + n) + z ^ (P.aux_sym_61 f + ((n + 1 : ℕ) : ℤ)) * P.aux_decl_320 z f (n + 1) := by
      push_cast
      rw [← add_assoc, zpow_add_one₀ h_step_18726]
      linear_combination (-(z ^ (P.aux_sym_61 f + n))) * hr
    rw [hI, Finset.sum_insert (by simp), hc]
    calc f = _ := ih
      _ = _ := by rw [key]; ring

theorem aux_sym_10934 (hL : AuxNs2638) (P : aux_sym_9762 K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : AuxNs1031 b a) {z w : L} (hz : P.aux_sym_61 z = 1) (hw : P.aux_sym_61 w = 1) (ha : P.aux_decl_218 0 (a z)) :
    P.aux_decl_218 0 (a w) := by
  have h1 := (hL.fld_264 K L P z a b hz hab).1.mpr ((hL.aux_sym_1768 K L P _).mpr ha)
  have hw' : w ∈ P.R := (hL.aux_sym_1768 K L P w).mpr (Or.inr (by rw [hw]; norm_num))
  exact (hL.aux_sym_1768 K L P _).mp (h1 w hw')

theorem aux_lem_816 (hL : AuxNs2638) (X : Frame K L) {q : L} (hq : q ∈ X.R 2 0) (P : aux_sym_9762 K L)
    {z : L} (hz : P.aux_sym_61 z = 1) : P.aux_decl_218 (2 * P.aux_sym_61 (X.D z)) q := by
  have hq' : q ∈ aux_sym_2217 K ((2 : ℤ) • X.K + 0) := hq
  have h := (hL.aux_sym_3971 K L _ q).mp hq' P
  have hK := hL.fld_1197 K L X P z hz
  convert h using 1
  simp [hK]

theorem aux_eq_zero_lem_88 (hL : AuxNs2638) (X : Frame K L) (a : Derivation ℤ L L) {q : L}
    (hq : q ∈ X.R 2 0) (P : aux_sym_9762 K L) {z : L} (hz : P.aux_sym_61 z = 1) (ha : P.aux_decl_218 0 (a z)) :
    X.aux_sym_81 P (q * a z / X.D z) = 0 := by
  have hD := X.aux_ne_zero_lem_598 hL.fld_124 hL.aux_sym_4124 hL.fld_949 P hz
  have hK := hL.fld_1197 K L X P z hz
  apply hL.fld_2770 K L X P
  rw [hK, neg_neg, div_eq_mul_inv]
  have hi : P.aux_decl_218 (-P.aux_sym_61 (X.D z)) (X.D z)⁻¹ := Or.inr (le_of_eq (P.aux_eq_lem_15486 hL.aux_sym_7194 hD).symm)
  have h1 := P.aux_sym_1014 hL.aux_sym_7194 (P.aux_sym_1014 hL.aux_sym_7194 (aux_lem_816 hL X hq P hz) ha) hi
  exact P.aux_lem_27824 (by omega) h1

theorem eq_of_derivation_lem_395 (hL : AuxNs2638) (X : Frame K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : AuxNs1031 b a) {q : L} (hq : q ∈ X.R 2 0) (P : aux_sym_9762 K L) {z w : L} (hz : P.aux_sym_61 z = 1)
    (hw : P.aux_sym_61 w = 1) : X.aux_sym_81 P (q * a z / X.D z) = X.aux_sym_81 P (q * a w / X.D w) := by
  have hDz := X.aux_ne_zero_lem_598 hL.fld_124 hL.aux_sym_4124 hL.fld_949 P hz
  have h_step_10580 := X.aux_ne_zero_lem_598 hL.fld_124 hL.aux_sym_4124 hL.fld_949 P hw
  let δ : Derivation ℤ L L := a - (a w / X.D w) • X.D.restrictScalars ℤ
  have hδ : ∀ y, δ y = a y - a w / X.D w * X.D y := fun y => rfl
  have h_step_55247 : AuxNs1031 b δ := fun y => by rw [hδ, hab y, X.D.map_algebraMap, mul_zero, sub_zero]
  have h_step_14157 : P.aux_decl_218 0 (δ w) := Or.inl (by rw [hδ, div_mul_cancel₀ _ h_step_10580, sub_self])
  have h0 := aux_eq_zero_lem_88 hL X δ hq P hz (aux_sym_10934 hL P b δ h_step_55247 hw hz h_step_14157)
  have he : q * a z / X.D z = q * a w / X.D w + q * δ z / X.D z := by
    rw [hδ]
    field_simp
    ring
  rw [he, (hL.fld_2548 K L X P _ _ 0).1, h0, add_zero]

theorem aux_lem_29044 (hL : AuxNs2638) (P : aux_sym_9762 K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : AuxNs1031 b a) {z : L} (hz : P.aux_sym_61 z = 1) {e : ℤ} (h_step_18726 : a z ≠ 0) (he : P.aux_sym_61 (a z) = -e)
    (he1 : 1 ≤ e) {f : L} (hf : f ≠ 0) (hn : P.aux_sym_61 f ≠ 0) :
    a f ≠ 0 ∧ P.aux_sym_61 (a f) = P.aux_sym_61 f - 1 - e := by
  have hch : CharZero K := AuxNs699.fld_2218 (F := L)
  have hD := (hL.fld_264 K L P z a b hz hab).2 f
  have hfc : ∀ i < P.aux_sym_61 f, P.aux_decl_4 z i f = 0 := fun i hi => by
    simp [aux_sym_9762.aux_decl_4, hi]
  have aux_sym_8976 : ∀ i < P.aux_sym_61 f - 1 - e, P.aux_decl_4 z i (a f) = 0 := by
    intro i hi
    rw [hD, hfc i (by omega), map_zero, zero_add, he, Finset.Icc_eq_empty (by omega),
      Finset.sum_empty]
  have htop : P.aux_decl_4 z (P.aux_sym_61 f - 1 - e) (a f) ≠ 0 := by
    rw [hD, hfc _ (by omega), map_zero, zero_add, he,
      show P.aux_sym_61 f - 1 - e + 1 - P.aux_sym_61 f = -e by ring, Finset.Icc_self, Finset.sum_singleton,
      show P.aux_sym_61 f - 1 - e - -e + 1 = P.aux_sym_61 f by ring]
    have h1 := (hL.fld_1823 K L P z (a z) hz h_step_18726).2
    have h2 := (hL.fld_1823 K L P z f hz hf).2
    rw [he] at h1
    exact mul_ne_zero (mul_ne_zero h1 (Int.cast_ne_zero.mpr hn)) h2
  have haf : a f ≠ 0 := fun h => htop (by rw [h, aux_eq_zero_lem_556 hL])
  refine ⟨haf, ?_⟩
  have h3 := hL.fld_1823 K L P z (a f) hz haf
  rcases lt_trichotomy (P.aux_sym_61 (a f)) (P.aux_sym_61 f - 1 - e) with h | h | h
  · exact absurd (aux_sym_8976 _ h) h3.2
  · exact h
  · exact absurd (h3.1 _ h) htop

theorem of_derivation_subring_lem (hL : AuxNs2638) (P : aux_sym_9762 K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : AuxNs1031 b a) (A : Subring L) (hA : ∀ f ∈ A, a f ∈ A) (hR : ∀ f ∈ A, P.aux_decl_218 0 f)
    (hfr : ∀ y : L, ∃ u ∈ A, ∃ s ∈ A, y = u / s) {z : L} (hz : P.aux_sym_61 z = 1) : P.aux_decl_218 0 (a z) := by
  by_contra H
  have h_step_18726 : a z ≠ 0 := fun h => H (Or.inl h)
  have hneg : P.aux_sym_61 (a z) < 0 := by
    by_contra h'
    exact H (Or.inr (by omega))
  set e := -P.aux_sym_61 (a z) with h_step_49467
  have he : P.aux_sym_61 (a z) = -e := by omega
  have he1 : 1 ≤ e := by omega
  have h_step_26621 : ∀ f ∈ A, f ≠ 0 → 0 ≤ P.aux_sym_61 f := fun f hf h0 => (hR f hf).resolve_left h0
  have aux_sym_2075 : ∀ N : ℕ, ∀ f ∈ A, f ≠ 0 → P.aux_sym_61 f = N → (e + 1) ∣ P.aux_sym_61 f := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro f hf h0 hN
      by_cases aux_sym_6804 : N = 0
      · rw [hN, aux_sym_6804]
        exact dvd_zero _
      have ⟨haf, h_step_25904⟩ := aux_lem_29044 hL P b a hab hz h_step_18726 he he1 h0 (by omega)
      have hpos := h_step_26621 _ (hA f hf) haf
      have h1 := ih (P.aux_sym_61 (a f)).toNat (by omega) _ (hA f hf) haf (by omega)
      have h2 : P.aux_sym_61 f = P.aux_sym_61 (a f) + (e + 1) := by omega
      rw [h2]
      exact dvd_add h1 (dvd_refl _)
  obtain ⟨u, hu, s, hs, h_step_27141⟩ := hfr z
  have hz' := aux_ne_zero_lem_596 P hz
  have hs0 : s ≠ 0 := fun h => hz' (by rw [h_step_27141, h, div_zero])
  have hu0 : u ≠ 0 := fun h => hz' (by rw [h_step_27141, h, zero_div])
  have h1 := aux_sym_2075 _ u hu hu0 (Int.toNat_of_nonneg (h_step_26621 u hu hu0)).symm
  have h2 := aux_sym_2075 _ s hs hs0 (Int.toNat_of_nonneg (h_step_26621 s hs hs0)).symm
  have h3 : P.aux_sym_61 z = P.aux_sym_61 u - P.aux_sym_61 s := by rw [h_step_27141, P.aux_eq_lem_10546 hL.aux_sym_7194 hu0 hs0]
  have h4 : (e + 1) ∣ P.aux_sym_61 z := by
    rw [h3]
    exact dvd_sub h1 h2
  rw [hz] at h4
  have := Int.le_of_dvd one_pos h4
  omega

end Local

end aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs4049
