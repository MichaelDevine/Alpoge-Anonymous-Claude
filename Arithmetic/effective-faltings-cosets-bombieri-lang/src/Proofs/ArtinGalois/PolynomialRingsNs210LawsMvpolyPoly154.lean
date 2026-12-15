module

public import Proofs.PolynomialRings.SchemeSettingMvpolyPolySupp

@[expose] public section

noncomputable section

namespace Arithmetic2.V.SchemeSetting.PolynomialRingsNs210

open MvPolynomial Encodable Arithmetic2.V.EffectiveForm

abbrev mvpolyPolyDef_154 (p : SearchProcedure) : MvPolynomial ℕ ℤ := p.val X

section Laws

variable (hL : IsMvpolyPolyDerivIffPred)
include hL

lemma artin_galois_eq_lem_1066 (p q : SearchProcedure) : mvpolyPolyDef_154 (p ++ q) = mvpolyPolyDef_154 p + mvpolyPolyDef_154 q :=
  (hL p q).1

lemma artin_galois_eq_lem_5564 (p q : SearchProcedure) : mvpolyPolyDef_154 (p.core_arithmetic_prop_lem_12 q) = mvpolyPolyDef_154 p - mvpolyPolyDef_154 q :=
  (hL p q).2.1

lemma deriv_eq_lem_276 (p q : SearchProcedure) : mvpolyPolyDef_154 (p.mul q) = mvpolyPolyDef_154 p * mvpolyPolyDef_154 q :=
  (hL p q).2.2.1

lemma deriv_eq_lem_870 (p : SearchProcedure) (l : ℕ) :
    mvpolyPolyDef_154 (p.tendsto_exists_lem l) = pderiv l (mvpolyPolyDef_154 p) :=
  (hL p p).2.2.2.1 l

lemma mvpoly_poly_iff_lem_180 (p : SearchProcedure) : p.polynomialRingsDef_22 = true ↔ mvpolyPolyDef_154 p = 0 :=
  (hL p p).2.2.2.2.1

lemma mvpoly_poly_eq_lem_1990 {R : Type} [CommRing R] (x : ℕ → R) (p : SearchProcedure) :
    p.val x = aeval x (mvpolyPolyDef_154 p) :=
  (hL p p).2.2.2.2.2.1 R x

lemma core_arithmetic_iff_lem_4 (f : MvPolynomial ℕ ℤ) :
    ∃ r : SearchProcedure, mvpolyPolyDef_154 r = f ∧ ∀ m ∈ r, (m.2 : Multiset ℕ).toFinsupp ∈ f.support := by
  obtain ⟨r, h1, -, h3⟩ := (hL [] []).2.2.2.2.2.2 f
  exact ⟨r, h1, h3⟩

lemma artin_galois_eq_of_mvpoly_poly_lem_318 (f : MvPolynomial ℕ ℤ) (B : ℕ) (L : List ℕ)
    (hf : ∀ i ∈ f.vars, i < B ∨ i ∈ L) : ∃ r : SearchProcedure, mvpolyPolyDef_154 r = f ∧ r.IsAbsLtPred28 B L = true := by
  classical
  obtain ⟨r, hr, hm⟩ := core_arithmetic_iff_lem_4 hL f
  refine ⟨r, hr, ?_⟩
  simp only [SearchProcedure.IsAbsLtPred28, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem]
  intro m h_le_hyp_10594 i hi
  refine hf i ((mem_vars_iff_mem_support i).2 ⟨_, hm m h_le_hyp_10594, ?_⟩)
  simpa [Multiset.toFinsupp_support] using hi

end Laws

section Reduction

lemma artin_galois_exists_of_witt_mvpoly_lem {K : Type} [Field K] (N L : ℕ) (ξ : ℕ → K)
    (W : MvPolynomial ℕ ℤ) (D p : Fin L → MvPolynomial ℕ ℤ)
    (hD : ∀ d, D d ∈ supported ℤ (Set.Iio N)) (hp : ∀ d, p d ∈ supported ℤ (Set.Iio (N + 1)))
    (h_ne_zero_hyp_490 : ∀ d, aeval ξ (D d) ≠ 0) (hW : aeval ξ W = 0)
    (hξ : ∀ d : Fin L, aeval ξ (D d) * ξ (N + 1 + d) = aeval ξ (p d))
    (det_exists_lem_30 : ∀ f ∈ supported ℤ (Set.Iio (N + 1)), aeval ξ f = 0 → W ∣ f)
    (q : MvPolynomial ℕ ℤ) (hq : q ∈ supported ℤ (Set.Iio (N + 1 + L))) (polynomial_rings_eq_lem_1442 : aeval ξ q = 0) :
    ∃ E : MvPolynomial ℕ ℤ, E ∈ supported ℤ (Set.Iio N) ∧ aeval ξ E ≠ 0 ∧
      E * q ∈ Ideal.span (Set.range
        (Fin.cons W fun d : Fin L => D d * X (N + 1 + d) - p d :
          Fin (L + 1) → MvPolynomial ℕ ℤ)) := by
  classical
  set I := Ideal.span (Set.range
    (Fin.cons W fun d : Fin L => D d * X (N + 1 + d) - p d : Fin (L + 1) → MvPolynomial ℕ ℤ))
  set Δ := ∏ d, D d with hΔ
  have hmem : ∀ d : Fin L, D d * X (N + 1 + d) - p d ∈ I := fun d =>
    Ideal.subset_span ⟨d.succ, by simp⟩
  have h_step_hyp_44304 : W ∈ I := Ideal.subset_span ⟨0, by simp⟩
  have hsub : supported ℤ (Set.Iio N) ≤ supported ℤ (Set.Iio (N + 1)) :=
    supported_mono (Set.Iio_subset_Iio (Nat.le_succ N))
  have h_tot_deg_le_hyp_72 : Δ ∈ supported ℤ (Set.Iio N) := Subalgebra.prod_mem _ fun d _ => hD d
  have key : ∀ q ∈ supported ℤ (Set.Iio (N + 1 + L)), ∃ k : ℕ,
      ∃ r ∈ supported ℤ (Set.Iio (N + 1)), Δ ^ k * q - r ∈ I := by
    intro q hq
    rw [supported_eq_adjoin_X] at hq
    induction hq using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨t, ht, rfl⟩ := hx
      by_cases h_eq_hyp_1834 : t < N + 1
      · exact ⟨0, X t, X_mem_supported.2 h_eq_hyp_1834, by simp⟩
      · have ht' : t - (N + 1) < L := by simp only [Set.mem_Iio] at ht; omega
        set d : Fin L := ⟨t - (N + 1), ht'⟩
        have htd : N + 1 + (d : ℕ) = t := by simp [d]; omega
        refine ⟨1, (∏ e ∈ Finset.univ.erase d, D e) * p d,
          Subalgebra.mul_mem _ (hsub (Subalgebra.prod_mem _ fun e _ => hD e)) (hp d), ?_⟩
        have : Δ ^ 1 * X t - (∏ e ∈ Finset.univ.erase d, D e) * p d =
            (∏ e ∈ Finset.univ.erase d, D e) * (D d * X (N + 1 + d) - p d) := by
          rw [htd, pow_one, hΔ, ← Finset.prod_erase_mul _ _ (Finset.mem_univ d)]
          ring
        rw [this]
        exact I.mul_mem_left _ (hmem d)
    | algebraMap z => exact ⟨0, algebraMap ℤ _ z, Subalgebra.algebraMap_mem _ z, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨linear_recurrence_eq_lem_486, r1, hr1, h1⟩ := hx
      obtain ⟨linear_recurrence_eq_lem_500, r2, norm_le_lem_480, h2⟩ := hy
      refine ⟨linear_recurrence_eq_lem_486 + linear_recurrence_eq_lem_500, Δ ^ linear_recurrence_eq_lem_500 * r1 + Δ ^ linear_recurrence_eq_lem_486 * r2, Subalgebra.add_mem _
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hsub h_tot_deg_le_hyp_72) _) hr1)
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hsub h_tot_deg_le_hyp_72) _) norm_le_lem_480), ?_⟩
      have : Δ ^ (linear_recurrence_eq_lem_486 + linear_recurrence_eq_lem_500) * (x + y) - (Δ ^ linear_recurrence_eq_lem_500 * r1 + Δ ^ linear_recurrence_eq_lem_486 * r2) =
          Δ ^ linear_recurrence_eq_lem_500 * (Δ ^ linear_recurrence_eq_lem_486 * x - r1) + Δ ^ linear_recurrence_eq_lem_486 * (Δ ^ linear_recurrence_eq_lem_500 * y - r2) := by ring
      rw [this]
      exact I.add_mem (I.mul_mem_left _ h1) (I.mul_mem_left _ h2)
    | mul x y _ _ hx hy =>
      obtain ⟨linear_recurrence_eq_lem_486, r1, hr1, h1⟩ := hx
      obtain ⟨linear_recurrence_eq_lem_500, r2, norm_le_lem_480, h2⟩ := hy
      refine ⟨linear_recurrence_eq_lem_486 + linear_recurrence_eq_lem_500, r1 * r2, Subalgebra.mul_mem _ hr1 norm_le_lem_480, ?_⟩
      have : Δ ^ (linear_recurrence_eq_lem_486 + linear_recurrence_eq_lem_500) * (x * y) - r1 * r2 =
          (Δ ^ linear_recurrence_eq_lem_500 * y) * (Δ ^ linear_recurrence_eq_lem_486 * x - r1) + r1 * (Δ ^ linear_recurrence_eq_lem_500 * y - r2) := by ring
      rw [this]
      exact I.add_mem (I.mul_mem_left _ h1) (I.mul_mem_left _ h2)
  have h_step_hyp_48420 : I ≤ RingHom.ker (aeval ξ : MvPolynomial ℕ ℤ →ₐ[ℤ] K).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun d => ?_) i
    · simpa using hW
    · simp [hξ d]
  obtain ⟨k, r, hr, h_le_hyp_5810⟩ := key q hq
  have hr0 : aeval ξ r = 0 := by
    have h1 := h_step_hyp_48420 h_le_hyp_5810
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul,
      map_pow, polynomial_rings_eq_lem_1442, mul_zero, zero_sub, neg_eq_zero] at h1
    exact h1
  obtain ⟨g, hg⟩ := det_exists_lem_30 r hr hr0
  refine ⟨Δ ^ k, Subalgebra.pow_mem _ h_tot_deg_le_hyp_72 k, ?_, ?_⟩
  · rw [map_pow, hΔ, map_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun d _ => h_ne_zero_hyp_490 d)
  · have : Δ ^ k * q = (Δ ^ k * q - r) + W * g := by rw [← hg]; ring
    rw [this]
    exact I.add_mem h_le_hyp_5810 (I.mul_mem_right _ h_step_hyp_44304)

end Reduction

section InfPlaceFinPlaceFinrankStruct12

variable {K : Type} [Field K] [CharZero K]

lemma core_arithmetic_ne_zero_lem_692 {ι : Type} (w : ι → K) {c : K} (hc : c ∈ gen w) :
    ∃ s r : MvPolynomial ι ℤ, aeval w s ≠ 0 ∧ aeval w s * c = aeval w r := by
  induction hc using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, X i, by simp, by simp⟩
  | algebraMap q =>
    refine ⟨C (q.den : ℤ), C q.num, by simp [q.den_nz], ?_⟩
    simp only [map_natCast, map_intCast, eq_intCast]
    rw [show algebraMap ℚ K q = (q : K) from rfl, Rat.cast_def]
    have : (q.den : K) ≠ 0 := by exact_mod_cast q.den_nz
    field_simp
  | add x y _ _ hx hy =>
    obtain ⟨s1, r1, hs1, h1⟩ := hx
    obtain ⟨s2, r2, det_eq_lem_132, h2⟩ := hy
    refine ⟨s1 * s2, s2 * r1 + s1 * r2, by simp [hs1, det_eq_lem_132], ?_⟩
    simp only [map_mul, map_add, ← h1, ← h2]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨s1, r1, hs1, h1⟩ := hx
    obtain ⟨s2, r2, det_eq_lem_132, h2⟩ := hy
    refine ⟨s1 * s2, r1 * r2, by simp [hs1, det_eq_lem_132], ?_⟩
    simp only [map_mul, ← h1, ← h2]
    ring
  | inv x _ hx =>
    obtain ⟨s, r, hs, h⟩ := hx
    by_cases hx0 : x = 0
    · exact ⟨1, 0, by simp, by simp [hx0]⟩
    · have hr : aeval w r ≠ 0 := by rw [← h]; exact mul_ne_zero hs hx0
      refine ⟨r, s, hr, ?_⟩
      rw [← h]
      field_simp

lemma core_arithmetic_lt_lem_402 {ι : Type} (w : ι → K) (S : Finset K) (hS : ∀ c ∈ S, c ∈ gen w) :
    ∃ s : MvPolynomial ι ℤ, aeval w s ≠ 0 ∧ ∀ c ∈ S, ∃ r : MvPolynomial ι ℤ,
      aeval w s * c = aeval w r := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert c S h_mem_hyp_1054 ih =>
    obtain ⟨s, hs, h⟩ := ih fun c' hc' => hS c' (Finset.mem_insert_of_mem hc')
    obtain ⟨s', r', hs', h'⟩ := core_arithmetic_ne_zero_lem_692 w (hS c (Finset.mem_insert_self c S))
    refine ⟨s * s', by simp [hs, hs'], fun c'' prop_fld_290 => ?_⟩
    rcases Finset.mem_insert.1 prop_fld_290 with rfl | prop_fld_290
    · exact ⟨s * r', by simp only [map_mul, ← h']; ring⟩
    · obtain ⟨r, hr⟩ := h c'' prop_fld_290
      exact ⟨s' * r, by simp only [map_mul, ← hr]; ring⟩

lemma witt_subspace_exists_lem_80 {a : ℕ} {σ : Type} (y : Fin a → K) (z : σ → K)
    (F : MvPolynomial σ (gen y)) (s : MvPolynomial (Fin a) ℤ)
    (hs : ∀ m, ∃ r : MvPolynomial (Fin a) ℤ, aeval y s * (F.coeff m : K) = aeval y r) :
    ∃ G : MvPolynomial (Fin a ⊕ σ) ℤ, aeval (Sum.elim y z) G = aeval y s * aeval z F := by
  classical
  choose r hr using hs
  refine ⟨∑ m ∈ F.support, rename Sum.inl (r m) * rename Sum.inr (monomial m 1), ?_⟩
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, map_mul, aeval_rename, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, aeval_monomial, ← hr, map_one, one_mul]
  rw [mul_assoc]
  rfl

lemma artin_galois_eq_of_deg_lem {a J : ℕ} (y : Fin a → K) (x z : Fin J → K)
    (hxz : ∀ j, x j * z j = 1)
    (hcov : ∀ O : ValuationSubring K, (∀ c ∈ gen y, c ∈ O) → ∃ j, x j ∈ O) :
    ∃ e : MvPolynomial (Fin a) ℤ, aeval y e ≠ 0 ∧ ∃ g : MvPolynomial (Fin a ⊕ Fin J) ℤ,
      g ∈ Ideal.span (X '' Set.range Sum.inr) ∧ aeval (Sum.elim y z) g = aeval y e := by
  classical
  set A : Subalgebra (gen y) K := Algebra.adjoin (gen y) (Set.range z)
  let zmodZmodDef_140 : Fin J → A.toSubring := fun j => ⟨z j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have htop : Ideal.span (Set.range zmodZmodDef_140) = ⊤ := by
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨O, h_step_hyp_18290, hn⟩ := Ideal.image_subset_nonunits_valuationSubring _ coeff_ne_zero_of_val_lem
    obtain ⟨j, hj⟩ := hcov O fun c hc => h_step_hyp_18290 (A.algebraMap_mem ⟨c, hc⟩)
    have h_mem_hyp_2126 : z j ∈ O.nonunits := hn ⟨zmodZmodDef_140 j, Ideal.subset_span ⟨j, rfl⟩, rfl⟩
    rw [ValuationSubring.mem_nonunits_iff] at h_mem_hyp_2126
    have h_eq_hyp_5250 : O.valuation (x j) ≤ 1 := (O.valuation_le_one_iff _).2 hj
    have h1 : O.valuation (x j * z j) = 1 := by rw [hxz j, map_one]
    rw [map_mul] at h1
    have : O.valuation (x j) * O.valuation (z j) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' h_eq_hyp_5250) h_mem_hyp_2126
    exact absurd h1 this.ne
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1
    ((Ideal.eq_top_iff_one _).1 htop)
  have h_le_hyp_15204 : ∑ j, (c j : K) * z j = 1 := by
    have := congrArg Subtype.val hc
    simpa [zmodZmodDef_140] using this
  have hF : ∀ j, ∃ F : MvPolynomial (Fin J) (gen y), aeval z F = (c j : K) := by
    intro j
    have : (c j : K) ∈ Algebra.adjoin (gen y) (Set.range z) := (c j).2
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨F, hF⟩ := this
    exact ⟨F, hF⟩
  choose F hF using hF
  set S : Finset K := Finset.univ.biUnion fun j => (F j).support.image fun m => ((F j).coeff m : K)
  obtain ⟨s, hs, hsS⟩ := core_arithmetic_lt_lem_402 y S (by
    intro c hc
    simp only [S, Finset.mem_biUnion, Finset.mem_image] at hc
    obtain ⟨j, -, m, -, rfl⟩ := hc
    exact ((F j).coeff m).2)
  have hG : ∀ j, ∃ G : MvPolynomial (Fin a ⊕ Fin J) ℤ,
      aeval (Sum.elim y z) G = aeval y s * aeval z (F j) := by
    intro j
    refine witt_subspace_exists_lem_80 y z (F j) s fun m => ?_
    by_cases hm : m ∈ (F j).support
    · exact hsS _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩)
    · exact ⟨0, by simp [notMem_support_iff.1 hm]⟩
  choose G hG using hG
  refine ⟨s, hs, ∑ j, X (Sum.inr j) * G j, ?_, ?_⟩
  · exact Ideal.sum_mem _ fun j _ =>
      Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨Sum.inr j, ⟨j, rfl⟩, rfl⟩)
  · simp only [map_sum, map_mul, aeval_X, Sum.elim_inr, hG, hF]
    calc ∑ j, z j * (aeval y s * (c j : K)) = aeval y s * ∑ j, (c j : K) * z j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = aeval y s := by rw [h_le_hyp_15204, mul_one]

end InfPlaceFinPlaceFinrankStruct12

end Arithmetic2.V.SchemeSetting.PolynomialRingsNs210
