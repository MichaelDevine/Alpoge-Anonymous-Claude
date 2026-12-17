module

public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial

private def mvpolyCoeffSumDef_22 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem mvpoly_coeff_eq_lem_36 {σ R : Type} [CommRing R] (i : σ) (P : MvPolynomial σ R)
    (t : σ →₀ ℕ) :
    (pderiv i P).coeff t = P.coeff (t + Finsupp.single i 1) * ((t i : R) + 1) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [pderiv_monomial, coeff_monomial, coeff_monomial]
    by_cases h1 : u = t + Finsupp.single i 1
    · subst h1
      simp [Finsupp.add_apply]
    · simp only [h1, ↓reduceIte, zero_mul]
      split_ifs with h2
      · have hu : u i = 0 := by
          by_contra hu
          apply h1
          rw [← h2]
          exact (tsub_add_cancel_of_le
            (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hu))).symm
        rw [hu, Nat.cast_zero, mul_zero]
      · rfl
  | add p q hp hq =>
    simp [hp, hq, add_mul]

private theorem aux_eq_lem_3248 {σ : Type} (t : σ →₀ ℕ) (i : σ) :
    ((t + Finsupp.single i 1).sum fun _ e => e) = (t.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

private theorem mvpoly_sum_le_lem_5 {σ R : Type} [CommRing R] {i : σ}
    {P : MvPolynomial σ R} {t : σ →₀ ℕ} (ht : t ∈ (pderiv i P).support) :
    (t.sum fun _ e => e) + 1 ≤ P.totalDegree := by
  rw [mem_support_iff, mvpoly_coeff_eq_lem_36] at ht
  have h := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul ht))
  rwa [aux_eq_lem_3248] at h

private theorem mvpoly_lem_282 {σ R : Type} [CommRing R] {i : σ} {P : MvPolynomial σ R}
    (h : pderiv i P ≠ 0) : (pderiv i P).totalDegree < P.totalDegree := by
  obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp h)
  have h0 := mvpoly_sum_le_lem_5 ht
  have hle : (pderiv i P).totalDegree ≤ P.totalDegree - 1 :=
    Finset.sup_le fun s hs => by have := mvpoly_sum_le_lem_5 hs; omega
  omega

private theorem mvpoly_le_lem_153 {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (pderiv i P) ≤ P.totalDegree * mvpolyCoeffSumDef_22 P := by
  classical
  unfold mvpolyCoeffSumDef_22
  calc ∑ t ∈ (pderiv i P).support, ((pderiv i P).coeff t).natAbs
      ≤ ∑ t ∈ (pderiv i P).support, P.totalDegree * (P.coeff (t + Finsupp.single i 1)).natAbs := by
        refine Finset.sum_le_sum fun t ht => ?_
        have hm : t + Finsupp.single i 1 ∈ P.support := by
          rw [mem_support_iff, mvpoly_coeff_eq_lem_36] at ht
          exact mem_support_iff.mpr (left_ne_zero_of_mul ht)
        have hle : t i + 1 ≤ P.totalDegree := by
          have := (monomial_le_degreeOf i hm).trans (degreeOf_le_totalDegree P i)
          simpa using this
        rw [mvpoly_coeff_eq_lem_36, Int.natAbs_mul, mul_comm,
          show ((t i : ℤ) + 1) = ((t i + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
        exact Nat.mul_le_mul_right _ hle
    _ = P.totalDegree *
        ∑ a ∈ (pderiv i P).support.image (· + Finsupp.single i 1), (P.coeff a).natAbs := by
        rw [Finset.mul_sum, Finset.sum_image fun _ _ _ _ h => add_right_cancel h]
    _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs := by
        refine Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset fun a ha => ?_)
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
        rw [mem_support_iff, mvpoly_coeff_eq_lem_36] at ht
        exact mem_support_iff.mpr (left_ne_zero_of_mul ht)

private theorem of_mvpoly_lem_124 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_22 (rename f P) = mvpolyCoeffSumDef_22 P := by
  classical
  unfold mvpolyCoeffSumDef_22
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simp_rw [coeff_rename_mapDomain f hf]

private def mvpolyDef_154 {γ ι K : Type} [Field K] (c : γ → K) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial ι K :=
  aeval (Sum.elim (fun j => C (c j)) X) P

private theorem aeval_eq_of_mvpoly_lem_66 {γ ι K : Type} [Field K] (c : γ → K) (z : ι → K)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval z (mvpolyDef_154 c P) = aeval (Sum.elim c z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvpolyDef_154]
  | add p q hp hq => simp only [mvpolyDef_154, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [mvpolyDef_154, map_mul] at hp ⊢
    rw [hp]
    rcases n with j | l <;> simp

private theorem mvpoly_eq_lem_120 {γ ι K : Type} [Field K] (c : γ → K) (i : ι)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    mvpolyDef_154 c (pderiv (.inr i) P) = pderiv i (mvpolyDef_154 c P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvpolyDef_154]
  | add p q hp hq => simp only [mvpolyDef_154, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [mvpolyDef_154, map_mul, pderiv_mul, map_add] at hp ⊢
    rw [hp]
    rcases n with j | l
    · simp [pderiv_X_of_ne (Sum.inl_ne_inr (a := j) (b := i))]
    · by_cases h : l = i
      · subst h
        simp
      · simp [pderiv_X_of_ne h, pderiv_X_of_ne (Sum.inr_injective.ne h)]

private theorem mvpoly_ne_zero_lem_16 {ι K : Type} [Field K] [CharZero K] {Q : MvPolynomial ι K}
    (z : ι → K) (hQ : Q ≠ 0) (hz : aeval z Q = 0) : ∃ i, pderiv i Q ≠ 0 := by
  classical
  obtain ⟨s, hs, i, hi⟩ : ∃ s ∈ Q.support, ∃ i, s i ≠ 0 := by
    by_contra h
    push Not at h
    have hC : Q = C (Q.coeff 0) := by
      ext m
      rw [coeff_C]
      by_cases hm : (0 : ι →₀ ℕ) = m
      · subst hm
        simp
      · simp only [hm, ↓reduceIte]
        by_contra aux_sym_8036
        exact hm (Finsupp.ext fun j => by rw [Finsupp.zero_apply, h m (mem_support_iff.mpr aux_sym_8036) j])
    rw [hC, aeval_C] at hz
    exact hQ (by rw [hC, show Q.coeff 0 = 0 from hz, map_zero])
  refine ⟨i, fun h0 => ?_⟩
  have hs' : s - Finsupp.single i 1 + Finsupp.single i 1 = s :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  have : (pderiv i Q).coeff (s - Finsupp.single i 1) = 0 := by simp [h0]
  rw [mvpoly_coeff_eq_lem_36, hs'] at this
  exact mul_ne_zero (mem_support_iff.mp hs) (Nat.cast_add_one_ne_zero _) this

private theorem mvpoly_aeval_ne_zero_lem_43 {γ ι K : Type} [Field K] [CharZero K] (c : γ → K)
    (z : ι → K) (D m : ℕ) : ∀ (k : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ), P.totalDegree ≤ m → m + k ≤ D →
      mvpolyCoeffSumDef_22 P ≤ D ^ k * 2 ^ D → mvpolyDef_154 c P ≠ 0 → aeval (Sum.elim c z) P = 0 →
      ∃ Q : MvPolynomial (γ ⊕ ι) ℤ, Q.totalDegree ≤ D ∧ mvpolyCoeffSumDef_22 Q ≤ D ^ D * 2 ^ D ∧
        aeval (Sum.elim c z) Q = 0 ∧ ∃ i, aeval (Sum.elim c z) (pderiv (.inr i) Q) ≠ 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro k P aux_sym_8921 aux_sym_1068 hnorm hP0 hPz
  obtain ⟨i, hi⟩ := mvpoly_ne_zero_lem_16 z hP0 (by rwa [aeval_eq_of_mvpoly_lem_66])
  rw [← mvpoly_eq_lem_120] at hi
  by_cases hPi : aeval (Sum.elim c z) (pderiv (.inr i) P) = 0
  · have hlt := mvpoly_lem_282 fun h => hi (by rw [h, mvpolyDef_154, map_zero])
    refine ih _ (hlt.trans_le aux_sym_8921) (k + 1) _ le_rfl (by omega) ?_ hi hPi
    calc mvpolyCoeffSumDef_22 (pderiv (.inr i) P) ≤ P.totalDegree * mvpolyCoeffSumDef_22 P := mvpoly_le_lem_153 _ _
      _ ≤ D * (D ^ k * 2 ^ D) := Nat.mul_le_mul (by omega) hnorm
      _ = D ^ (k + 1) * 2 ^ D := by ring
  · have hk : D ^ k ≤ D ^ D := by
      rcases Nat.eq_zero_or_pos D with hD | hD
      · obtain rfl : k = 0 := by omega
        simp [hD]
      · exact Nat.pow_le_pow_right hD (by omega)
    exact ⟨P, by omega, hnorm.trans (Nat.mul_le_mul_right _ hk), hPz, i, hPi⟩

private theorem finset_exists_lem_2 {γ ι K : Type} [Finite γ] [Field K] [CharZero K]
    (c : γ → K) (z : ι → K) (hz : ¬ AlgebraicIndependent (gen c) z) : ∃ s : Finset γ,
      AlgebraicIndependent ℚ (fun j : s => c j) ∧
        ¬ AlgebraicIndependent ℚ (Sum.elim (fun j : s => c j) z) := by
  classical
  have := Fintype.ofFinite γ
  obtain ⟨s, hs, hmax⟩ :=
    (Finset.univ.filter fun s : Finset γ => AlgebraicIndepOn ℚ c ↑s).exists_max_image Finset.card
      ⟨∅, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_empty]
        exact algebraicIndependent_empty_type⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs hmax
  refine ⟨s, hs, fun hind => hz ?_⟩
  set F := IntermediateField.adjoin ℚ (c '' s)
  have halg : ∀ j, IsAlgebraic F (c j) := by
    intro j
    by_cases hj : j ∈ s
    · exact isAlgebraic_algebraMap (⟨c j, IntermediateField.subset_adjoin _ _ ⟨j, hj, rfl⟩⟩ : F)
    · rw [IntermediateField.isAlgebraic_adjoin_iff]
      by_contra aux_sym_6778
      have h_step_35346 := (AlgebraicIndepOn.insert_iff (by simpa using hj)).mpr ⟨hs, aux_sym_6778⟩
      have := hmax (insert j s) (by simpa using h_step_35346)
      rw [Finset.card_insert_of_notMem hj] at this
      omega
  have hF : AlgebraicIndependent F z := by
    have h := (AlgebraicIndependent.sumElim_iff.mp
      (by simpa using hind.comp Sum.swap Sum.swap_leftInverse.injective)).2
    rw [IntermediateField.algebraicIndependent_adjoin_iff, Set.image_eq_range]
    exact h
  have hle : F ≤ gen c := IntermediateField.adjoin.mono _ _ _ (Set.image_subset_range _ _)
  let _ : Algebra F (gen c) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower F (gen c) K := .of_algebraMap_eq fun _ => rfl
  have hgen : gen c ≤ (IntermediateField.adjoin F (Set.range c)).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr fun _ h => IntermediateField.subset_adjoin F _ h
  have : Algebra.IsAlgebraic F (IntermediateField.adjoin F (Set.range c)) :=
    IntermediateField.isAlgebraic_adjoin fun _ ⟨j, hj⟩ => hj ▸ (halg j).isIntegral
  have : Algebra.IsAlgebraic F (gen c) := ⟨fun x => by
    rw [← isAlgebraic_algHom_iff (IsScalarTower.toAlgHom F (gen c) K) Subtype.val_injective]
    exact (Algebra.IsAlgebraic.isAlgebraic
      (⟨x, hgen x.2⟩ : IntermediateField.adjoin F (Set.range c))).algHom
        (IntermediateField.adjoin F (Set.range c)).val⟩
  exact hF.extendScalars (gen c)

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨hd, hn⟩, h_step_39941⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hn.trans (Nat.pow_le_pow_right two_pos h)⟩, h_step_39941⟩

private theorem aux_lem_1077 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    G (g + g) * G (g + g) + G (g + g) ≤ G' g := by
  obtain ⟨⟨hmono, aux_sym_5406⟩, h_step_25556⟩ := hG
  have hsq : ∀ b, b * b + b ≤ G b := fun b => le_trans (by
    nlinarith [Nat.pow_le_pow_right (show 0 < b + 2 by omega) (show 2 ≤ b + 2 by omega)]) (aux_sym_5406 b)
  have aux_sym_8526 : id ≤ G := fun b => (Nat.le_add_left b (b * b)).trans (hsq b)
  have h1 : g + g ≤ G g := le_trans (by nlinarith) (hsq g)
  calc G (g + g) * G (g + g) + G (g + g) ≤ G (G (g + g)) := hsq _
    _ ≤ G^[3] g := hmono (hmono h1)
    _ ≤ G^[99] g := Function.monotone_iterate_of_id_le aux_sym_8526 (by norm_num) g
    _ ≤ G' g := h_step_25556 g

theorem aux_lem_3813 : auxDef_2146 := by
  intro G G' hG h_step_32633 E g γ ι _ _ c z hc hz hind
  classical
  obtain ⟨s, hs, aux_sym_2965⟩ := finset_exists_lem_2 c z hind
  have aux_sym_9871 : E.AuxStruct302 (g + g) (Sum.elim (fun j : s => c j) z) := by
    refine ⟨by have := hc.1; omega, ?_, ?_⟩
    · rw [Fintype.card_sum, Fintype.card_coe]
      have := s.card_le_univ
      have := hc.2.1
      have := hz.2.1
      omega
    · rintro (j | l)
      · exact aux_sym_10705 (by omega) (hc.2.2 j)
      · exact aux_sym_10705 (by omega) (hz.2.2 l)
  obtain ⟨H, h_step_8519, ⟨h_step_22732, h_step_6697⟩, h_step_9457⟩ := h_step_32633 E (g + g) (s ⊕ ι) _ aux_sym_9871 aux_sym_2965
  have hinj : Function.Injective (Sum.map (Subtype.val : s → γ) (id : ι → ι)) :=
    Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩
  have h_step_11230 :
      AlgebraicIndependent ℤ (Sum.elim (fun j : s => (C (c j) : MvPolynomial ι E.K)) X) := by
    have h := (AlgebraicIndependent.sumElim_comp (hs.restrictScalars (algebraMap ℤ ℚ).injective_int)
      (MvPolynomial.algebraicIndependent_X ι E.K)).comp Sum.swap Sum.swap_leftInverse.injective
    convert h using 1
    ext (j | l) <;> simp [MvPolynomial.algebraMap_eq]
  have hsub : mvpolyDef_154 c (rename (Sum.map Subtype.val id) H) ≠ 0 := by
    rw [mvpolyDef_154, aeval_rename, Sum.elim_comp_map]
    exact fun h0 => h_step_8519 (algebraicIndependent_iff.mp h_step_11230 H h0)
  obtain ⟨Q, h_step_21559, h_step_46794, hQ, i, hi⟩ := mvpoly_aeval_ne_zero_lem_43 c z (G (g + g)) (G (g + g)) 0
    (rename (Sum.map Subtype.val id) H) ((totalDegree_rename_le _ _).trans h_step_22732)
    (Nat.add_zero _).le
    (by rw [of_mvpoly_lem_124 hinj, pow_zero, one_mul]; exact h_step_6697) hsub
    (by rw [aeval_rename, Sum.elim_comp_map]; exact h_step_9457)
  have hb := aux_lem_1077 hG g
  refine ⟨Q, ⟨by omega, h_step_46794.trans ?_⟩, hQ, i, hi⟩
  calc G (g + g) ^ G (g + g) * 2 ^ G (g + g) ≤ (2 ^ G (g + g)) ^ G (g + g) * 2 ^ G (g + g) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _)
    _ = 2 ^ (G (g + g) * G (g + g) + G (g + g)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ G' g := Nat.pow_le_pow_right two_pos hb

end aux_sym_5167.V.aux_sym_7037.AuxNs32
