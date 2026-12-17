module

public import Proofs.MvPolynomial.MvpolyAeval8

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.aux_sym_956.AuxNs722

open MvPolynomial Encodable aux_sym_5167.V.aux_sym_7037

abbrev mvpolyDef_34 (p : AuxNs44) : MvPolynomial ℕ ℤ := p.val X

section Laws

variable (hL : mvpolyCoeffMultisetDef)
include hL

lemma aux_eq_lem_1834 (p q : AuxNs44) : mvpolyDef_34 (p ++ q) = mvpolyDef_34 p + mvpolyDef_34 q :=
  (hL p q).1

lemma aux_eq_lem_8878 (p q : AuxNs44) : mvpolyDef_34 (p.aux_sym_60 q) = mvpolyDef_34 p - mvpolyDef_34 q :=
  (hL p q).2.1

lemma aux_eq_lem_4656 (p q : AuxNs44) : mvpolyDef_34 (p.mul q) = mvpolyDef_34 p * mvpolyDef_34 q :=
  (hL p q).2.2.1

lemma mvpoly_eq_lem_235 (p : AuxNs44) (l : ℕ) :
    mvpolyDef_34 (p.aux_decl_81 l) = pderiv l (mvpolyDef_34 p) :=
  (hL p p).2.2.2.1 l

lemma aux_iff_lem_2060 (p : AuxNs44) : p.auxDef_130 = true ↔ mvpolyDef_34 p = 0 :=
  (hL p p).2.2.2.2.1

lemma aeval_eq_lem_120 {R : Type} [CommRing R] (x : ℕ → R) (p : AuxNs44) :
    p.val x = aeval x (mvpolyDef_34 p) :=
  (hL p p).2.2.2.2.2.1 R x

lemma aux_lem_172 (f : MvPolynomial ℕ ℤ) :
    ∃ r : AuxNs44, mvpolyDef_34 r = f ∧ ∀ m ∈ r, (m.2 : Multiset ℕ).toFinsupp ∈ f.support := by
  obtain ⟨r, h1, -, h3⟩ := (hL [] []).2.2.2.2.2.2 f
  exact ⟨r, h1, h3⟩

lemma eq_of_mvpoly_list_lem_3 (f : MvPolynomial ℕ ℤ) (B : ℕ) (L : List ℕ)
    (hf : ∀ i ∈ f.vars, i < B ∨ i ∈ L) : ∃ r : AuxNs44, mvpolyDef_34 r = f ∧ r.listDef_72 B L = true := by
  classical
  obtain ⟨r, hr, hm⟩ := aux_lem_172 hL f
  refine ⟨r, hr, ?_⟩
  simp only [AuxNs44.listDef_72, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem]
  intro m h_step_37784 i hi
  refine hf i ((mem_vars_iff_mem_support i).2 ⟨_, hm m h_step_37784, ?_⟩)
  simpa [Multiset.toFinsupp_support] using hi

end Laws

section Reduction

lemma ideal_ne_zero_of_mvpoly_lem {K : Type} [Field K] (N L : ℕ) (ξ : ℕ → K)
    (W : MvPolynomial ℕ ℤ) (D p : Fin L → MvPolynomial ℕ ℤ)
    (hD : ∀ d, D d ∈ supported ℤ (Set.Iio N)) (hp : ∀ d, p d ∈ supported ℤ (Set.Iio (N + 1)))
    (h_step_14463 : ∀ d, aeval ξ (D d) ≠ 0) (hW : aeval ξ W = 0)
    (hξ : ∀ d : Fin L, aeval ξ (D d) * ξ (N + 1 + d) = aeval ξ (p d))
    (aux_sym_5181 : ∀ f ∈ supported ℤ (Set.Iio (N + 1)), aeval ξ f = 0 → W ∣ f)
    (q : MvPolynomial ℕ ℤ) (hq : q ∈ supported ℤ (Set.Iio (N + 1 + L))) (aux_sym_2439 : aeval ξ q = 0) :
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
  have h_step_39144 : W ∈ I := Ideal.subset_span ⟨0, by simp⟩
  have hsub : supported ℤ (Set.Iio N) ≤ supported ℤ (Set.Iio (N + 1)) :=
    supported_mono (Set.Iio_subset_Iio (Nat.le_succ N))
  have h_step_43856 : Δ ∈ supported ℤ (Set.Iio N) := Subalgebra.prod_mem _ fun d _ => hD d
  have key : ∀ q ∈ supported ℤ (Set.Iio (N + 1 + L)), ∃ k : ℕ,
      ∃ r ∈ supported ℤ (Set.Iio (N + 1)), Δ ^ k * q - r ∈ I := by
    intro q hq
    rw [supported_eq_adjoin_X] at hq
    induction hq using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨t, ht, rfl⟩ := hx
      by_cases h_step_10498 : t < N + 1
      · exact ⟨0, X t, X_mem_supported.2 h_step_10498, by simp⟩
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
      obtain ⟨aux_sym_5336, r1, hr1, h1⟩ := hx
      obtain ⟨aux_sym_5555, r2, aux_sym_4352, h2⟩ := hy
      refine ⟨aux_sym_5336 + aux_sym_5555, Δ ^ aux_sym_5555 * r1 + Δ ^ aux_sym_5336 * r2, Subalgebra.add_mem _
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hsub h_step_43856) _) hr1)
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hsub h_step_43856) _) aux_sym_4352), ?_⟩
      have : Δ ^ (aux_sym_5336 + aux_sym_5555) * (x + y) - (Δ ^ aux_sym_5555 * r1 + Δ ^ aux_sym_5336 * r2) =
          Δ ^ aux_sym_5555 * (Δ ^ aux_sym_5336 * x - r1) + Δ ^ aux_sym_5336 * (Δ ^ aux_sym_5555 * y - r2) := by ring
      rw [this]
      exact I.add_mem (I.mul_mem_left _ h1) (I.mul_mem_left _ h2)
    | mul x y _ _ hx hy =>
      obtain ⟨aux_sym_5336, r1, hr1, h1⟩ := hx
      obtain ⟨aux_sym_5555, r2, aux_sym_4352, h2⟩ := hy
      refine ⟨aux_sym_5336 + aux_sym_5555, r1 * r2, Subalgebra.mul_mem _ hr1 aux_sym_4352, ?_⟩
      have : Δ ^ (aux_sym_5336 + aux_sym_5555) * (x * y) - r1 * r2 =
          (Δ ^ aux_sym_5555 * y) * (Δ ^ aux_sym_5336 * x - r1) + r1 * (Δ ^ aux_sym_5555 * y - r2) := by ring
      rw [this]
      exact I.add_mem (I.mul_mem_left _ h1) (I.mul_mem_left _ h2)
  have h_step_42838 : I ≤ RingHom.ker (aeval ξ : MvPolynomial ℕ ℤ →ₐ[ℤ] K).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun d => ?_) i
    · simpa using hW
    · simp [hξ d]
  obtain ⟨k, r, hr, h_step_20869⟩ := key q hq
  have hr0 : aeval ξ r = 0 := by
    have h1 := h_step_42838 h_step_20869
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul,
      map_pow, aux_sym_2439, mul_zero, zero_sub, neg_eq_zero] at h1
    exact h1
  obtain ⟨g, hg⟩ := aux_sym_5181 r hr hr0
  refine ⟨Δ ^ k, Subalgebra.pow_mem _ h_step_43856 k, ?_, ?_⟩
  · rw [map_pow, hΔ, map_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun d _ => h_step_14463 d)
  · have : Δ ^ k * q = (Δ ^ k * q - r) + W * g := by rw [← hg]; ring
    rw [this]
    exact I.add_mem h_step_20869 (I.mul_mem_right _ h_step_39144)

end Reduction

section numberFieldPlaceFinrankDef_59

variable {K : Type} [Field K] [CharZero K]

lemma aux_lem_29426 {ι : Type} (w : ι → K) {c : K} (hc : c ∈ gen w) :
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
    obtain ⟨s2, r2, aux_sym_4074, h2⟩ := hy
    refine ⟨s1 * s2, s2 * r1 + s1 * r2, by simp [hs1, aux_sym_4074], ?_⟩
    simp only [map_mul, map_add, ← h1, ← h2]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨s1, r1, hs1, h1⟩ := hx
    obtain ⟨s2, r2, aux_sym_4074, h2⟩ := hy
    refine ⟨s1 * s2, r1 * r2, by simp [hs1, aux_sym_4074], ?_⟩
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

lemma aux_lem_15150 {ι : Type} (w : ι → K) (S : Finset K) (hS : ∀ c ∈ S, c ∈ gen w) :
    ∃ s : MvPolynomial ι ℤ, aeval w s ≠ 0 ∧ ∀ c ∈ S, ∃ r : MvPolynomial ι ℤ,
      aeval w s * c = aeval w r := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert c S h_step_13127 ih =>
    obtain ⟨s, hs, h⟩ := ih fun c' hc' => hS c' (Finset.mem_insert_of_mem hc')
    obtain ⟨s', r', hs', h'⟩ := aux_lem_29426 w (hS c (Finset.mem_insert_self c S))
    refine ⟨s * s', by simp [hs, hs'], fun c'' aux_sym_1661 => ?_⟩
    rcases Finset.mem_insert.1 aux_sym_1661 with rfl | aux_sym_1661
    · exact ⟨s * r', by simp only [map_mul, ← h']; ring⟩
    · obtain ⟨r, hr⟩ := h c'' aux_sym_1661
      exact ⟨s' * r, by simp only [map_mul, ← hr]; ring⟩

lemma aux_lem_12963 {a : ℕ} {σ : Type} (y : Fin a → K) (z : σ → K)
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

lemma aux_lem_3018 {a J : ℕ} (y : Fin a → K) (x z : Fin J → K)
    (hxz : ∀ j, x j * z j = 1)
    (hcov : ∀ O : ValuationSubring K, (∀ c ∈ gen y, c ∈ O) → ∃ j, x j ∈ O) :
    ∃ e : MvPolynomial (Fin a) ℤ, aeval y e ≠ 0 ∧ ∃ g : MvPolynomial (Fin a ⊕ Fin J) ℤ,
      g ∈ Ideal.span (X '' Set.range Sum.inr) ∧ aeval (Sum.elim y z) g = aeval y e := by
  classical
  set A : Subalgebra (gen y) K := Algebra.adjoin (gen y) (Set.range z)
  let aux_sym_5491 : Fin J → A.toSubring := fun j => ⟨z j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have htop : Ideal.span (Set.range aux_sym_5491) = ⊤ := by
    by_contra aux_sym_8036
    obtain ⟨O, h_step_16159, hn⟩ := Ideal.image_subset_nonunits_valuationSubring _ aux_sym_8036
    obtain ⟨j, hj⟩ := hcov O fun c hc => h_step_16159 (A.algebraMap_mem ⟨c, hc⟩)
    have h_step_27609 : z j ∈ O.nonunits := hn ⟨aux_sym_5491 j, Ideal.subset_span ⟨j, rfl⟩, rfl⟩
    rw [ValuationSubring.mem_nonunits_iff] at h_step_27609
    have h_step_30374 : O.valuation (x j) ≤ 1 := (O.valuation_le_one_iff _).2 hj
    have h1 : O.valuation (x j * z j) = 1 := by rw [hxz j, map_one]
    rw [map_mul] at h1
    have : O.valuation (x j) * O.valuation (z j) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' h_step_30374) h_step_27609
    exact absurd h1 this.ne
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1
    ((Ideal.eq_top_iff_one _).1 htop)
  have h_step_55273 : ∑ j, (c j : K) * z j = 1 := by
    have := congrArg Subtype.val hc
    simpa [aux_sym_5491] using this
  have hF : ∀ j, ∃ F : MvPolynomial (Fin J) (gen y), aeval z F = (c j : K) := by
    intro j
    have : (c j : K) ∈ Algebra.adjoin (gen y) (Set.range z) := (c j).2
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨F, hF⟩ := this
    exact ⟨F, hF⟩
  choose F hF using hF
  set S : Finset K := Finset.univ.biUnion fun j => (F j).support.image fun m => ((F j).coeff m : K)
  obtain ⟨s, hs, hsS⟩ := aux_lem_15150 y S (by
    intro c hc
    simp only [S, Finset.mem_biUnion, Finset.mem_image] at hc
    obtain ⟨j, -, m, -, rfl⟩ := hc
    exact ((F j).coeff m).2)
  have hG : ∀ j, ∃ G : MvPolynomial (Fin a ⊕ Fin J) ℤ,
      aeval (Sum.elim y z) G = aeval y s * aeval z (F j) := by
    intro j
    refine aux_lem_12963 y z (F j) s fun m => ?_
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
      _ = aeval y s := by rw [h_step_55273, mul_one]

end numberFieldPlaceFinrankDef_59

end aux_sym_5167.V.aux_sym_956.AuxNs722
