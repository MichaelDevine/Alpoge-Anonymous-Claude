import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

namespace AuxNs3826

theorem aux_ne_zero_lem_397 (T : AuxNs210) {L : Type} [Field L] (S : AuxNs5357 L) (n : ℤ) (β : S.aux_sym_10325) :
    S.gen β ^ n ≠ 0 ∧ β.2.aux_sym_61 (S.gen β ^ n) = (n • (S.X β.1).K + n • S.aux_sym_5043 β.1) β.2 := by
  obtain ⟨-, -, hg, -⟩ := T.loc.skel L S
  refine ⟨zpow_ne_zero n (hg β).1, ?_⟩
  rw [β.2.aux_eq_lem_11419 T.aux_sym_6199.aux_sym_5632.aux_sym_7194 (hg β).1 n, (hg β).2, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem aux_sym_3218 (T : AuxNs210) {L : Type} [Field L] (S : AuxNs5357 L) (n : ℤ) (i : S.ι)
    (Z : Finset (aux_sym_9762 L (S.K i))) (c : aux_sym_9762 L (S.K i) → L)
    (h : 2 * (aux_sym_2928 L (S.K i) : ℤ) - 2 + Z.card < n * S.d i) :
    ∃ q ∈ (S.X i).R n (n • S.aux_sym_5043 i + (0 : ∀ j, AuxNs84 L (S.K j)) i),
      ∀ P ∈ Z, P.val (q * S.gen ⟨i, P⟩ ^ n) = c P := by
  have aux_sym_8921 : (n • (S.X i).K + n • S.aux_sym_5043 i).aux_sym_377 = n * S.d i := by
    rw [AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, AuxNs84.aux_lem_9692, AuxNs5357.d, AuxNs84.aux_lem_25787]
    ring
  obtain ⟨q, hq, aux_sym_6589⟩ := T.aux_sym_6199.form.eval L (S.K i) (n • (S.X i).K + n • S.aux_sym_5043 i) Z
    (fun P => S.gen ⟨i, P⟩ ^ n) c (fun P _ => aux_ne_zero_lem_397 T S n ⟨i, P⟩) (by rw [aux_sym_8921]; exact h)
  refine ⟨q, ?_, aux_sym_6589⟩
  simpa only [Frame.R, Pi.zero_apply, add_zero] using hq

theorem card_eq_lem_126 {L : Type} [Field L] (S : AuxNs5357 L) (i : S.ι) :
    (S.aux_decl_114.preimage (Sigma.mk i) sigma_mk_injective.injOn).card = S.val i := by
  rw [Finset.card_preimage]
  unfold AuxNs5357.val
  congr 1
  apply Finset.filter_congr
  rintro ⟨j, Q⟩ -
  constructor
  · rintro ⟨P, hP⟩
    exact (congrArg Sigma.fst hP).symm
  · rintro rfl
    exact ⟨Q, rfl⟩

end AuxNs3826

open AuxNs3826 in
theorem aux_lem_19872 : AuxNs3826 := by
  intro T L _ S E n l hB hE h_step_54295 hn
  obtain ⟨hd, -, -, h_step_21184, h_step_13132, hmem, -⟩ := T.loc.skel L S
  have h_step_2949 : ∀ β ∈ E, β ∈ S.aux_decl_114 ∧ 0 < S.d β.1 := fun β hβ => by
    have := hE hβ
    simp only [AuxNs5357.aux_sym_1207, Finset.mem_filter] at this
    exact this
  have h_step_42392 : ∀ i, S.d i = 0 → ∃ q ∈ (S.X i).R n (n • S.aux_sym_5043 i + (0 : ∀ j, AuxNs84 L (S.K j)) i),
      ∀ P ∈ (E.image S.aux_sym_2786).preimage (Sigma.mk i) sigma_mk_injective.injOn,
        P.val (q * S.gen ⟨i, P⟩ ^ n) = (-1) ^ n * l (S.aux_sym_2786 ⟨i, P⟩) := by
    intro i hi
    apply aux_sym_3218 T S n i
    have hg := (hB.1 i).2 hi
    have hcard : ((E.image S.aux_sym_2786).preimage (Sigma.mk i) sigma_mk_injective.injOn).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro P hP P' hP'
      rw [Finset.mem_preimage, Finset.mem_image] at hP hP'
      obtain ⟨β, h_step_8540, hβ⟩ := hP
      obtain ⟨β', h_step_23928, hβ'⟩ := hP'
      have h_step_29713 := (h_step_2949 β h_step_8540).1
      have h_step_21168 := (h_step_2949 β' h_step_23928).1
      obtain ⟨aux_sym_3543, -⟩ := (h_step_13132 hB β h_step_29713).2 (hE h_step_8540)
      obtain ⟨-, -, -, hiff⟩ := h_step_21184 β h_step_29713 aux_sym_3543
      have hc := (hiff (S.aux_sym_2786 β') (S.aux_sym_1375.mpr h_step_21168)).mp (by rw [hβ', hβ])
      rcases hc with h | h
      · rw [hβ', hβ] at h
        exact (sigma_mk_injective h).symm
      · exfalso
        exact h_step_54295 β h_step_8540 (S.aux_sym_9172 h ▸ h_step_23928)
    rw [hi, mul_zero, hg]
    push_cast
    omega
  choose yb hyb h_step_49044 using h_step_42392
  let y₁ : ∀ i, S.K i := fun i => if h : S.d i = 0 then yb i h else 0
  have hy₁ : ∀ i (h : S.d i = 0), y₁ i = yb i h := fun i h => by simp [y₁, h]
  have hst : ∀ i, 0 < S.d i → ∃ q ∈ (S.X i).R n (n • S.aux_sym_5043 i + (0 : ∀ j, AuxNs84 L (S.K j)) i),
      ∀ P ∈ S.aux_decl_114.preimage (Sigma.mk i) sigma_mk_injective.injOn,
        P.val (q * S.gen ⟨i, P⟩ ^ n) =
          (-1) ^ n * (S.aux_sym_2786 ⟨i, P⟩).2.val (y₁ (S.aux_sym_2786 ⟨i, P⟩).1 * S.gen (S.aux_sym_2786 ⟨i, P⟩) ^ n) := by
    intro i hi
    apply aux_sym_3218 T S n i
    rw [card_eq_lem_126]
    have := hd i
    nlinarith
  choose aux_sym_7479 aux_sym_3988 h_step_7500 using hst
  let y : ∀ i, S.K i := fun i => if h : S.d i = 0 then y₁ i else aux_sym_7479 i (lt_of_le_of_ne (hB.1 i).1 (Ne.symm h))
  have hy0 : ∀ i, S.d i = 0 → y i = y₁ i := fun i h => by simp [y, h]
  have hy1 : ∀ i (h : 0 < S.d i), y i = aux_sym_7479 i h := fun i h => by simp [y, h.ne']
  have h_step_55281 : ∀ β ∈ S.aux_decl_114, 0 < S.d β.1 → S.d (S.aux_sym_2786 β).1 = 0 := fun β hβ h => by
    have := (hB.2 (S.aux_sym_2786 β) (S.aux_sym_1375.mpr hβ)).mpr (by rw [S.aux_sym_5386]; exact h)
    exact this
  have h_step_6362 : ∀ a : L, (-1 : L) ^ n * ((-1) ^ n * a) = a := fun a => by
    rw [← mul_assoc, ← mul_zpow, neg_one_mul, neg_neg, one_zpow, one_mul]
  refine ⟨y, (hmem n 0 y (fun _ _ => by simp)).mpr ⟨fun i => ?_, fun β hβ => ?_⟩, fun β hβ => ?_⟩
  · by_cases h : S.d i = 0
    · rw [hy0 i h, hy₁ i h]
      exact hyb i h
    · rw [hy1 i (lt_of_le_of_ne (hB.1 i).1 (Ne.symm h))]
      exact aux_sym_3988 i _
  · obtain ⟨i, P⟩ := β
    rcases (hB.1 i).1.eq_or_lt with h | h
    ·
      have hj := (hB.2 ⟨i, P⟩ hβ).mp h.symm
      have hon := S.aux_sym_1375.mpr hβ
      generalize hγ : S.aux_sym_2786 ⟨i, P⟩ = γ at hj hon ⊢
      obtain ⟨j, Q⟩ := γ
      have hγ' : S.aux_sym_2786 ⟨j, Q⟩ = ⟨i, P⟩ := by rw [← hγ, S.aux_sym_5386]
      have aux_sym_6589 := h_step_7500 j hj Q (Finset.mem_preimage.mpr hon)
      rw [hγ'] at aux_sym_6589
      show P.val (y i * S.gen ⟨i, P⟩ ^ n) = (-1) ^ n * Q.val (y j * S.gen ⟨j, Q⟩ ^ n)
      rw [hy0 i h.symm, hy1 j hj, aux_sym_6589, h_step_6362]
    ·
      have aux_sym_6589 := h_step_7500 i h P (Finset.mem_preimage.mpr hβ)
      rw [hy1 i h, hy0 _ (h_step_55281 _ hβ h)]
      exact aux_sym_6589
  · obtain ⟨h_step_29713, h_step_38061⟩ := h_step_2949 β hβ
    obtain ⟨i, P⟩ := β
    have hj := h_step_55281 _ h_step_29713 h_step_38061
    have aux_sym_6589 := h_step_7500 i h_step_38061 P (Finset.mem_preimage.mpr h_step_29713)
    show P.val (y i * S.gen ⟨i, P⟩ ^ n) = l ⟨i, P⟩
    rw [hy1 i h_step_38061, aux_sym_6589]
    generalize hγ : S.aux_sym_2786 ⟨i, P⟩ = γ at hj ⊢
    obtain ⟨j, Q⟩ := γ
    have hγ' : S.aux_sym_2786 ⟨j, Q⟩ = ⟨i, P⟩ := by rw [← hγ, S.aux_sym_5386]
    have hb := h_step_49044 j hj Q (Finset.mem_preimage.mpr (Finset.mem_image.mpr ⟨⟨i, P⟩, hβ, hγ⟩))
    rw [hγ'] at hb
    show (-1) ^ n * Q.val (y₁ j * S.gen ⟨j, Q⟩ ^ n) = l ⟨i, P⟩
    rw [hy₁ j hj, hb, h_step_6362]

end aux_sym_5167.AuxNs6225.Loc
