import Proofs.General.AuxLemmas303

namespace aux_sym_5167.AuxNs5459.AuxNs4058

open MvPolynomial

variable {k : Type} [Field k] {N : ℕ}

def mvpolyAevalDef_63 {K : Type} [CommRing K] [Algebra k K] (x : Fin N → K) :
    Set (MvPolynomial (Fin N) k) :=
  {G | (∃ e, G.IsHomogeneous e) ∧ aeval x G = 0}

theorem mvpoly_ideal_eq_lem_12 {K : Type} [CommRing K] [Algebra k K] (x : Fin N → K) :
    ∃ (r : ℕ) (G : Fin r → MvPolynomial (Fin N) k), (∀ j, G j ∈ mvpolyAevalDef_63 x) ∧
      Ideal.span (Set.range G) = Ideal.span (mvpolyAevalDef_63 (k := k) x) := by
  classical
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (Ideal.span (mvpolyAevalDef_63 (k := k) x))
  have hfin : ∀ t ∈ T, ∃ U : Finset (MvPolynomial (Fin N) k),
      (U : Set _) ⊆ mvpolyAevalDef_63 (k := k) x ∧ t ∈ Ideal.span (U : Set _) := fun t ht =>
    Submodule.mem_span_finite_of_mem_span
      (by change t ∈ Ideal.span _; rw [← hT]; exact Submodule.subset_span ht)
  choose U hUS hUt using hfin
  set W : Set (MvPolynomial (Fin N) k) := ⋃ t : T, (U t.1 t.2 : Set _)
  have h_step_18403 : W ⊆ mvpolyAevalDef_63 (k := k) x := Set.iUnion_subset fun t => hUS t.1 t.2
  have h_step_47003 : W.Finite := Set.finite_iUnion fun t => Finset.finite_toSet _
  obtain ⟨r, G, hG⟩ := h_step_47003.fin_embedding
  refine ⟨r, G, fun j => h_step_18403 (by rw [← hG]; exact ⟨j, rfl⟩), ?_⟩
  rw [hG]
  refine le_antisymm (Ideal.span_mono h_step_18403) ?_
  have h_step_33947 : ∀ t ∈ T, t ∈ Ideal.span W := fun t ht =>
    Ideal.span_mono (Set.subset_iUnion_of_subset (⟨t, ht⟩ : T) subset_rfl) (hUt t ht)
  calc Ideal.span (mvpolyAevalDef_63 x) = Submodule.span _ (T : Set (MvPolynomial (Fin N) k)) := hT.symm
    _ ≤ Ideal.span W := Submodule.span_le.2 h_step_33947

theorem aeval_eq_of_mvpoly_lem_114 {A : Type} [CommRing A] [Algebra k A]
    {G : MvPolynomial (Fin N) k} {e : ℕ} (hG : G.IsHomogeneous e) (c : A) (y : Fin N → A) :
    aeval (c • y) G = c ^ e * aeval y G := by
  classical
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 := hG.degree_eq_sum_deg_support hd
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod_mul]
  rw [aux_sym_8921, Finsupp.prod, Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  ring

theorem ideal_ring_hom_lem_6 {K : Type} [Field K] [Algebra k K] (x : Fin N → K) (b : Fin N)
    (hb : x b ≠ 0) :
    RingHom.ker (aeval (R := k) fun i => x i / x b) =
      Ideal.span (insert (X b - 1) (mvpolyAevalDef_63 (k := k) x)) := by
  classical
  set z : Fin N → K := fun i => x i / x b
  have hxz : x b • z = x := by
    funext i
    simp [z, mul_div_cancel₀ _ hb]
  have aux_sym_4336 : ∀ {G : MvPolynomial (Fin N) k} {e : ℕ}, G.IsHomogeneous e →
      aeval x G = x b ^ e * aeval z G := fun {G e} hG => by
    have := aeval_eq_of_mvpoly_lem_114 hG (x b) z
    rwa [hxz] at this
  ext F
  rw [RingHom.mem_ker]
  constructor
  · intro hF
    set D := F.totalDegree
    set h_step_34927 : MvPolynomial (Fin N) k :=
      ∑ e ∈ Finset.range (D + 1), X b ^ (D - e) * homogeneousComponent e F with h_step_1316
    have hsum : ∑ e ∈ Finset.range (D + 1), homogeneousComponent e F = F :=
      sum_homogeneousComponent F
    have h_step_10987 : h_step_34927.IsHomogeneous D := by
      refine IsHomogeneous.sum _ _ D fun e he => ?_
      have := (isHomogeneous_X_pow (R := k) b (D - e)).mul (homogeneousComponent_isHomogeneous e F)
      rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 he))] at this
    have h_step_30986 : aeval x h_step_34927 = 0 := by
      have : aeval x h_step_34927 = x b ^ D * aeval z F := by
        rw [h_step_1316, map_sum]
        conv_rhs => rw [← hsum]
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [map_mul, map_pow, aeval_X, aux_sym_4336 (homogeneousComponent_isHomogeneous e F),
          ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 he))]
      rw [this, hF, mul_zero]
    have hdiff : h_step_34927 - F ∈ Ideal.span {X b - 1} := by
      have : h_step_34927 - F =
          ∑ e ∈ Finset.range (D + 1), (X b ^ (D - e) - 1) * homogeneousComponent e F := by
        conv_lhs => rw [← hsum]
        rw [h_step_1316, ← Finset.sum_sub_distrib]
        simp only [sub_mul, one_mul]
      rw [this]
      exact Ideal.sum_mem _ fun e _ => Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton.2 (sub_one_dvd_pow_sub_one _ _))
    have h_step_3259 : h_step_34927 ∈ Ideal.span (insert (X b - 1) (mvpolyAevalDef_63 (k := k) x)) :=
      Ideal.subset_span (Set.mem_insert_of_mem _ ⟨⟨D, h_step_10987⟩, h_step_30986⟩)
    have h_step_17804 : h_step_34927 - F ∈ Ideal.span (insert (X b - 1) (mvpolyAevalDef_63 (k := k) x)) :=
      Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) hdiff
    simpa using Ideal.sub_mem _ h_step_3259 h_step_17804
  · intro hF
    have hle : Ideal.span (insert (X b - 1) (mvpolyAevalDef_63 (k := k) x)) ≤
        RingHom.ker (aeval (R := k) z) := by
      refine Ideal.span_le.2 fun G hG => ?_
      rw [SetLike.mem_coe, RingHom.mem_ker]
      rcases hG with rfl | ⟨⟨e, hG⟩, hx0⟩
      · simp [z, div_self hb]
      · rw [aux_sym_4336 hG] at hx0
        exact (mul_eq_zero.1 hx0).resolve_left (pow_ne_zero _ hb)
    exact (RingHom.mem_ker).1 (hle hF)

theorem ideal_aeval_ne_zero_of_mvpoly_lem {κ : Type} {f : κ → MvPolynomial (Fin N) k}
    (hf : ∀ a, ∃ e, (f a).IsHomogeneous e) {g h : MvPolynomial (Fin N) k}
    (hg : ∃ e, g.IsHomogeneous e)
    {F : Type} [Field F] [Algebra k F] {y : Fin N → F} {b : Fin N} (hb : y b ≠ 0)
    (hh : aeval ((y b)⁻¹ • y) h ≠ 0) (hmem : h * g ∈ Ideal.span (insert (X b - 1) (Set.range f))) :
    ∃ H, aeval y H ≠ 0 ∧ H * g ∈ Ideal.span (Set.range f) := by
  classical
  obtain ⟨eg, h_step_5022⟩ := hg
  let P := MvPolynomial (Fin N) k
  let L := Localization.Away (X b : P)
  let ι : L := IsLocalization.Away.invSelf (S := L) (X b : P)
  have hι : algebraMap P L (X b) * ι = 1 := IsLocalization.Away.mul_invSelf (X b : P)
  let ψ : P →ₐ[k] L := aeval (ι • fun i => algebraMap P L (X i))
  have hinj : Function.Injective (algebraMap P L) :=
    IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero b))
  have halg : ∀ p : P, aeval (fun i => algebraMap P L (X i)) p = algebraMap P L p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => rw [aeval_C, IsScalarTower.algebraMap_apply k P L]; rfl
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  have h_step_179 : ∀ {p : P} {e : ℕ}, p.IsHomogeneous e → ψ p = ι ^ e * algebraMap P L p :=
    fun {p e} hp => by rw [← halg]; exact aeval_eq_of_mvpoly_lem_114 hp _ _
  have h_step_22602 : ∀ i, ψ (X i) = ι * algebraMap P L (X i) := fun i => aeval_X _ _
  have h_step_41002 : ψ (X b - 1) = 0 := by
    rw [map_sub, map_one, h_step_22602, mul_comm, hι, sub_self]
  set J : Ideal P := Ideal.span (Set.range f)
  have h_step_10191 : J ≤ (J.map (algebraMap P L)).comap ψ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    obtain ⟨e, he⟩ := hf a
    rw [SetLike.mem_coe, Ideal.mem_comap, h_step_179 he]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨a, rfl⟩))
  rw [Ideal.span_insert, Submodule.mem_sup] at hmem
  obtain ⟨u, hu, w, hw, huw⟩ := hmem
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hu
  have h1 : ψ h * (ι ^ eg * algebraMap P L g) ∈ J.map (algebraMap P L) := by
    rw [← h_step_179 h_step_5022, ← map_mul, ← huw, map_add, map_mul, h_step_41002, mul_zero, zero_add]
    exact h_step_10191 hw
  obtain ⟨⟨⟨w', hw'⟩, s⟩, hs⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (X b : P)) L).1 h1
  obtain ⟨n, hn⟩ := s.2
  obtain ⟨m, H0, h_step_8519⟩ := IsLocalization.Away.surj (X b : P) (ψ h)
  simp only at hs
  rw [← hn, map_pow] at hs
  refine ⟨H0 * X b ^ n, ?_, ?_⟩
  ·
    have hu : IsUnit ((aeval y : P →ₐ[k] F).toRingHom (X b)) := by
      simpa using hb
    let ev : L →+* F := IsLocalization.Away.lift (X b : P) hu
    have aux_sym_398 : ∀ p : P, ev (algebraMap P L p) = aeval y p := fun p =>
      IsLocalization.Away.lift_eq (X b : P) hu p
    have h_step_44722 : ev ι = (y b)⁻¹ := by
      have := congrArg ev hι
      rw [map_mul, map_one, aux_sym_398, aeval_X] at this
      exact eq_inv_of_mul_eq_one_right this
    have h_step_26495 : ev.comp ψ.toRingHom = (aeval ((y b)⁻¹ • y) : P →ₐ[k] F).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · change ev (ψ (C r)) = aeval ((y b)⁻¹ • y) (C r)
        rw [aeval_C, aeval_C, IsScalarTower.algebraMap_apply k P L, aux_sym_398, (aeval y).commutes]
      · change ev (ψ (X i)) = aeval ((y b)⁻¹ • y) (X i)
        rw [h_step_22602, map_mul, h_step_44722, aux_sym_398, aeval_X, aeval_X]
        rfl
    have h_step_12220 : aeval y H0 = aeval ((y b)⁻¹ • y) h * y b ^ m := by
      rw [← aux_sym_398, ← h_step_8519, map_mul, map_pow, aux_sym_398, aeval_X]
      congr 1
      exact RingHom.congr_fun h_step_26495 h
    rw [map_mul, map_pow, aeval_X, h_step_12220]
    exact mul_ne_zero (mul_ne_zero hh (pow_ne_zero _ hb)) (pow_ne_zero _ hb)
  · have heq : H0 * X b ^ n * g = w' * X b ^ (m + eg) := by
      apply hinj
      have h_step_35282 : algebraMap P L (X b) ^ eg * ι ^ eg = 1 := by rw [← mul_pow, hι, one_pow]
      simp only [map_mul, map_pow, pow_add]
      rw [← h_step_8519, ← hs]
      linear_combination
        -(ψ h * algebraMap P L (X b) ^ m * algebraMap P L (X b) ^ n * algebraMap P L g) * h_step_35282
    rw [heq]
    exact J.mul_mem_right _ hw'

end aux_sym_5167.AuxNs5459.AuxNs4058
