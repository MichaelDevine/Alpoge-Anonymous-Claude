import Proofs.PolynomialRings.PolynomialRingsNs762MvpolyPolyMvpoly
set_option maxSynthPendingDepth 3

set_option autoImplicit false

namespace ArtinGaloisNs3042.PolynomialRingsNs762
open MvPolynomial IntermediateField PolynomialRingsNs
noncomputable section
variable {k Ω ν : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [CharZero k] [Fintype ν]

theorem polynomial_rings_subset_lem_20 (S : WittSubspaceNs1120 k) {y : S.ι → Ω} (hy : IsPolynomialRingsIffPred44 S y) : IsMvpolyPolyMvpolyEqZeroPred y S.F S.d :=
  ⟨lt_of_lt_of_le two_pos S.two_le, S.artin_galois_eq_lem_1890, fun _ _ _ _ O hO hz => polynomial_rings_eq_lem_2744 S (mvpoly_poly_mem_lem_284 S hy hz) O hO⟩

theorem polynomial_rings_exists_lem_562 (S T : WittSubspaceNs1120 k) (hd : T.d = S.d) {y : S.ι → Ω} {q : T.ι → Ω} (hy : IsPolynomialRingsIffPred44 S y) (hq : IsPolynomialRingsIffPred44 T q) {m : ℕ}
    (hs : mvpolyPolyIdealDef_114 k (S.matrix_linear_exists_lem_20 y) (T.matrix_linear_exists_lem_20 q) = mvpolyPolyIdealDef_114 k y q) (hr : linear_recurrence_le_lem q ⊆ adjoin k (linear_recurrence_le_lem y ∪ linear_recurrence_le_lem (T.matrix_linear_exists_lem_20 q)))
    (hm : mvpoly_poly_eq_lem_4 (adjoin k (linear_recurrence_le_lem q)) (linear_recurrence_le_lem y) = m)
    (hf : ∀ (K : Type) [Field K] [Algebra k K] (y' : S.ι → K) (q' : T.ι → K), mvpolyPolyIdealDef_114 k y q ≤ polyIdealPrimeDef k (Sum.elim y' q') → q' ≠ 0 →
      mvpoly_poly_eq_lem_4 (adjoin k (linear_recurrence_le_lem q')) (linear_recurrence_le_lem y') ≤ m) :
    ∃ (Q : Quot S) (q' : Q.T.ι → Ω), Q.b = 1 ∧ Q.m = m ∧ Q.D = mvpolyPolyIdealDef_114 k y q' ∧ IsPolynomialRingsIffPred44 Q.T q' ∧ linear_recurrence_le_lem q' = linear_recurrence_le_lem q ∧
      Set.range q' = Set.range q := by
  obtain ⟨K, _, _, _, _, _, t, ht⟩ := polynomial_rings_exists_lem_518 k Ω
  have hg := polynomial_rings_eq_lem_6172 (k := k) ht y q
  set Y : S.ι → K := t 0 • (algebraMap Ω K ∘ y)
  set Q : T.ι → K := t 1 • (algebraMap Ω K ∘ q)
  have hy0 := polynomial_rings_ne_zero_lem_98 S hy
  have polynomial_rings_eq_lem_1442 := polynomial_rings_ne_zero_lem_98 T hq
  have hY : S.GeneralPosition Y := by
    unfold ArtinGaloisNs1976.GeneralPosition
    rw [← ideal_eq_lem_274 S hy q, ← hg]
    ext P
    simp [polyIdealPrimeDef, aeval_rename]
  have hQ : T.GeneralPosition Q := by
    unfold ArtinGaloisNs1976.GeneralPosition
    rw [← polynomial_rings_eq_lem_3034 T hq y, ← hg]
    ext P
    simp [polyIdealPrimeDef, aeval_rename]
  have h_ne_zero_hyp_604 : Q ≠ 0 := polynomial_rings_ne_zero_lem_98 T fun m P _ => by rw [← hQ]; rfl
  obtain ⟨h1, h2⟩ := polynomial_rings_subset_lem_28 S T hd hs hr hg
  have matrix_linear_mem_lem_1702 : mvpoly_poly_eq_lem_4 k (Set.range (Sum.elim Y Q)) = mvpoly_poly_eq_lem_4 k (linear_recurrence_le_lem y ∪ linear_recurrence_le_lem q) + 2 := by
    rw [D.card_exists_lem_116, hg, mvpoly_poly_eq_lem_2396 hy0 polynomial_rings_eq_lem_1442]
  have hn := polynomial_rings_eq_lem_4010 S hy
  have hn' := polynomial_rings_eq_lem_4010 T hq
  obtain ⟨h3, h4⟩ := finrank_eq_lem_222 S T hd hY hQ.ge h_ne_zero_hyp_604 (h1.trans hg.symm) h2 (by
    rw [matrix_linear_mem_lem_1702, polynomial_rings_eq_lem_4960, ← hn, add_assoc, add_assoc, one_add_one_eq_two]
    gcongr
    exact le_add_self)
  have hdim : T.n + m = S.n := by
    rw [matrix_linear_mem_lem_1702, Set.union_comm, polynomial_rings_eq_lem_4960, hm] at h3
    have : ((T.n + m + 1 : ℕ) : Cardinal) = (S.n + 1 : ℕ) := by
      push_cast
      rw [← h3, ← hn']
      ring
    have := Nat.cast_injective this
    omega
  refine ⟨{ T := T, b := 1, m := m, b_pos := one_pos, deg := by rw [pow_one, hd], dim := hdim, D := mvpolyPolyIdealDef_114 k y q
            prime := prime_le_lem_22 y q, left := ideal_eq_lem_274 S hy q, right := polynomial_rings_eq_lem_3034 T hq y, scale := polynomial_rings_le_lem_1222 y q
            trdeg := by rw [← hg, ← D.card_exists_lem_116, h3]
            step := fun _ _ _ _ _ h => polynomial_rings_subset_lem_28 S T hd hs hr h
            combinatorics_graph_eq_lem_462 := fun _ _ _ _ y' q' hy' h => ?_
            fibre := hf }, q, rfl, rfl, rfl, hq, rfl, rfl⟩
  rw [← hg]
  refine polynomial_rings_exists_lem_174 S T hY hQ.ge (fun Y' hY' he => ?_) hy' (h1.trans_le h)
  obtain ⟨φ, a, b⟩ := polynomial_rings_mem_of_finrank_lem S hY.ge _ h4 hY' he
  exact ⟨φ, a, funext fun i => b _ (subset_adjoin _ _ ⟨i, rfl⟩)⟩

theorem polynomial_rings_iff_lem_58 (φ : Ω ≃ₐ[k] Ω) {s : Set Ω} (h : sum_eq_lem_12 k (φ '' s) = sum_eq_lem_12 k s) (a : Ω) : φ a ∈ sum_eq_lem_12 k s ↔ a ∈ sum_eq_lem_12 k s := by
  rw [← polynomial_rings_iff_lem_388 (φ : Ω →ₐ[k] Ω) s a]
  exact (show φ a ∈ sum_eq_lem_12 k (φ '' s) ↔ _ by rw [h]).symm

theorem polynomial_rings_prop_lem_828 (Ψ : IntermediateField k Ω) {ι : Type} [Fintype ι] (y : ι → Ω) {t : Ω} (ht : t ≠ 0) :
    IsMatrixLinearLePred62 Ψ y (t • y) ∧ IsMatrixLinearLePred62 Ψ (t • y) y :=
  ⟨polynomial_rings_eq_lem_1956 y t, by simpa [smul_smul, ht] using polynomial_rings_eq_lem_1956 (Ψ := Ψ) (t • y) t⁻¹⟩

theorem PolynomialRingsNs2150.finrank_abs_zmod_ne_zero_lem {ι : Type} [Fintype ι] {Ψ : IntermediateField k Ω} {y : ι → Ω} {m : ℕ}
    {C : MvPolynomial (Fin (m + 1) × ι) Ω} (h : PolynomialRingsNs2150 Ψ y m C) {α} (h1 : C.coeff α = 1) (φ : Ω ≃ₐ[k] Ω)
    (hφ : ∀ a, φ a ∈ Ψ ↔ a ∈ Ψ) : (∀ β, φ (C.coeff β) = C.coeff β) ↔ IsMatrixLinearLePred62 Ψ y (φ ∘ y) ∧ IsMatrixLinearLePred62 Ψ (φ ∘ y) y := by
  rw [← h.polynomial_rings_iff_of_mvpoly_poly_lem (h.map φ hφ) h1 (by simp [coeff_map, h1]), MvPolynomial.ext_iff]
  simp [coeff_map]

omit [IsAlgClosed k] [CharZero k] in
theorem polynomial_rings_le_lem_478 {s : Set Ω} : s ⊆ sum_eq_lem_12 k s := fun _ h => polynomial_rings_iff_lem_268.2 (polynomial_rings_eq_lem_2696 (subset_adjoin _ _ h))
omit [IsAlgClosed k] [CharZero k] in
theorem polynomial_rings_le_lem_1900 {s s' : Set Ω} (h : s ⊆ s') : sum_eq_lem_12 k s ≤ sum_eq_lem_12 k s' := polynomial_rings_le_lem_486 (h.trans polynomial_rings_le_lem_478)
theorem mvpoly_poly_eq_lem_2116 {X : Type} (f : X → X) {s : Set X} (h : ∀ a ∈ s, f a = a) : f '' s = s :=
  (Set.image_congr h).trans (Set.image_id' s)

section
variable {ι : Type} [Fintype ι] {Ψ : IntermediateField k Ω} {y y' : ι → Ω} {m : ℕ} {C : MvPolynomial (Fin (m + 1) × ι) Ω}
omit [IsAlgClosed k] [CharZero k] in
theorem PolynomialRingsNs2150.congr (h : PolynomialRingsNs2150 Ψ y m C) (h' : IsMatrixLinearLePred62 Ψ y y' ∧ IsMatrixLinearLePred62 Ψ y' y) : PolynomialRingsNs2150 Ψ y' m C :=
  h.imp fun _ h₀ => ⟨polynomial_rings_ne_zero_lem_60 h₀.1 h'.1 h'.2, h₀.2⟩
theorem PolynomialRingsNs2150.matrix_det_eq_lem_252 (h : PolynomialRingsNs2150 Ψ y m C) : PolynomialRingsNs2168 y C := by
  obtain ⟨C₀, h₀, rfl⟩ := h
  haveI : Infinite Ψ := .of_injective _ (algebraMap k Ψ).injective
  exact (polynomial_rings_iff_lem_270 h₀ (polynomial_rings_ne_zero_lem_136 h₀)).1 fun _ _ _ h => h
omit [IsAlgClosed k] [CharZero k] in
theorem PolynomialRingsNs2150.convex_measure_mem_lem_12 (h : PolynomialRingsNs2150 Ψ y m C) (α) : C.coeff α ∈ Ψ := by
  obtain ⟨C₀, _, rfl⟩ := h
  rw [coeff_map]
  exact (C₀.coeff α).2
theorem PolynomialRingsNs2150.polynomial_rings_iff_of_inj_lem_4 {e : ν → (Fin (m + 1) × ι →₀ ℕ)} {c : ν → Ω} (h : PolynomialRingsNs2150 Ψ y m (sum_eq_lem_32 e c)) (he : e.Injective)
    (h1 : ∃ i, c i = 1) (φ : Ω ≃ₐ[k] Ω) (hφ : ∀ a, φ a ∈ Ψ ↔ a ∈ Ψ) :
    (∀ i, φ (c i) = c i) ↔ IsMatrixLinearLePred62 Ψ y (φ ∘ y) ∧ IsMatrixLinearLePred62 Ψ (φ ∘ y) y := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨a, b⟩ := coeff_eq_zero_of_inj_lem he c
  rw [← h.finrank_abs_zmod_ne_zero_lem ((a i).trans hi) φ hφ]
  refine ⟨fun H β => ?_, fun H j => by simpa [a] using H (e j)⟩
  by_cases hβ : β ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hβ
    rw [a, H]
  · rw [b β hβ, map_zero]
end

theorem matrix_linear_prop_of_matrix_lem [IsAlgClosed Ω] (S : WittSubspaceNs1120 k) {y : S.ι → Ω} (hy : IsPolynomialRingsIffPred44 S y) (τ : Ω ≃ₐ[k] Ω) {l : Ω} (hl : l ≠ 0)
    (hτ : τ ∘ y = l • S.matrix_linear_exists_lem_20 y) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)} (he : e.Injective) (c : ν → Ω) (h1 : ∃ i, c i = 1)
    (hc : ∀ i, τ (c i) ∈ sum_eq_lem_12 k (Set.range c)) (hm : mvpoly_poly_eq_lem_4 (sum_eq_lem_12 k (Set.range c)) (linear_recurrence_le_lem y) = m)
    (hC : PolynomialRingsNs2150 (sum_eq_lem_12 k (Set.range c)) y m (sum_eq_lem_32 e c)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ Q.m = m ∧ Q.D = mvpolyPolyIdealDef_114 k y q ∧ IsPolynomialRingsIffPred44 Q.T q ∧
      adjoin k (linear_recurrence_le_lem q) = adjoin k (Set.range c) ∧ ∀ i, q i ∈ adjoin k (Set.range c) := by
  have h_step_hyp_24614 : sum_eq_lem_12 k (τ '' Set.range c) = sum_eq_lem_12 k (Set.range c) :=
    polynomial_rings_eq_lem_4608 (Set.finite_range c) (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hc i) (matrix_linear_eq_lem_1612 (τ : Ω →ₐ[k] Ω) _).ge
  have hC' : PolynomialRingsNs2150 (sum_eq_lem_12 k (Set.range c)) (S.matrix_linear_exists_lem_20 y) m (sum_eq_lem_32 e (τ ∘ c)) := by
    have := hC.map τ (polynomial_rings_iff_lem_58 τ h_step_hyp_24614)
    rw [abelian_heights_eq_lem_336, hτ] at this
    exact this.congr (polynomial_rings_prop_lem_828 _ _ hl).symm
  have h_eq_hyp_8490 : ∃ i, (τ ∘ c) i = 1 := h1.imp fun i hi => by simp [hi]
  have hmem : ∀ i, c i ∈ adjoin k (Set.range c) := fun i => subset_adjoin _ _ ⟨i, rfl⟩
  have a1 : ∀ i, τ (c i) ∈ adjoin k (Set.range c) := fun i => by
    refine artin_galois_mem_lem_1382 _ (polynomial_rings_iff_lem_268.1 (hc i)) fun φ hφ => ?_
    have hs := polynomial_rings_iff_lem_58 φ (congrArg (sum_eq_lem_12 k) (mvpoly_poly_eq_lem_2116 φ fun a (ha : a ∈ Set.range c) => hφ a (subset_adjoin _ _ ha)))
    obtain ⟨p, p'⟩ := (hC.polynomial_rings_iff_of_inj_lem_4 he h1 φ hs).1 fun i => hφ _ (hmem i)
    have e1 : S.matrix_linear_exists_lem_20 (φ ∘ y) = φ ∘ S.matrix_linear_exists_lem_20 y := core_arithmetic_eq_lem_4674 S (φ : Ω →ₐ[k] Ω) y
    exact (hC'.polynomial_rings_iff_of_inj_lem_4 he h_eq_hyp_8490 φ hs).2 (e1 ▸ ⟨polynomial_rings_eq_lem_4750 _ S.artin_galois_eq_lem_1890 p, polynomial_rings_eq_lem_4750 _ S.artin_galois_eq_lem_1890 p'⟩) i
  have a2 : ∀ i, c i ∈ adjoin k (linear_recurrence_le_lem y ∪ τ '' Set.range c) := fun i => by
    refine artin_galois_mem_lem_1382 _ (polynomial_rings_iff_lem_268.1 (polynomial_rings_le_lem_1900 Set.subset_union_right (h_step_hyp_24614 ▸ polynomial_rings_le_lem_478 ⟨i, rfl⟩))) fun φ hφ => ?_
    have hs := polynomial_rings_iff_lem_58 φ (congrArg (sum_eq_lem_12 k)
      (mvpoly_poly_eq_lem_2116 φ fun a (ha : a ∈ τ '' Set.range c) => hφ a (subset_adjoin _ _ (.inr ha))))
    rw [h_step_hyp_24614] at hs
    obtain ⟨t, ht, e1⟩ := polynomial_rings_ne_zero_lem_424 (φ : Ω →ₐ[k] Ω) y fun a ha => hφ a (subset_adjoin _ _ (.inl ha))
    have e2 : φ ∘ y = t • y := e1
    exact (hC.polynomial_rings_iff_of_inj_lem_4 he h1 φ hs).2 (e2 ▸ polynomial_rings_prop_lem_828 _ _ ht) i
  have IsPolyCoeffNatDegLePred6 : (sum_eq_lem_32 e (τ ∘ c)).totalDegree = (sum_eq_lem_32 e c).totalDegree := by
    have := abelian_heights_eq_lem_336 (τ : Ω →+* Ω) e c
    simp only [RingHom.coe_coe] at this
    rw [← this, totalDegree, totalDegree, support_map_of_injective _ τ.injective]
  obtain ⟨α, g, hα, hg, hg0, hp⟩ := val_eq_of_mvpoly_poly_lem_14 _ (polynomial_rings_subset_lem_20 S hy) hm hC hC' IsPolyCoeffNatDegLePred6
  simp only [polynomial_rings_eq_of_inj_lem_38 _ he] at hp
  obtain ⟨n, g', hn, hg', h_ne_zero_hyp_436, core_arithmetic_eq_lem_15176⟩ := val_mem_lem_90 _ (polynomial_rings_iff_lem_268.1 hg) hg0
  have hc0 : c ≠ 0 := by
    rintro rfl
    simpa using h1
  have hp' : ∀ O : ValuationSubring Ω, Over k O →
      valDef_34 O ((τ : Ω →ₐ[k] Ω) ∘ c) ^ (α * n) = valDef_34 O c ^ (α * n * S.d) * O.valuation g' := fun O hO => by
    rw [core_arithmetic_eq_lem_15176 O fun φ hφ => ?_, pow_mul, mul_right_comm, pow_mul _ _ n, ← mul_pow, ← hp O hO]
    · rfl
    have h2 := (val_iff_lem_28 (φ : Ω →+* Ω) O _ _ _ _ _).1 (hp _ fun a => by
      simpa [ValuationSubring.mem_comap] using hO a)
    have e1 : (φ : Ω →+* Ω) ∘ τ ∘ c = τ ∘ c := funext fun i => hφ _ (a1 i)
    have e2 : (φ : Ω →+* Ω) ∘ c = c := funext fun i => hφ _ (hmem i)
    rw [e1, e2, hp O hO] at h2
    obtain ⟨j, hj, hj'⟩ := val_exists_lem_128 O hc0
    exact (mul_left_cancel₀ (pow_ne_zero _ (by rw [hj']; simpa using hj)) h2).symm
  obtain ⟨T, q, r, t, hd, hq, hqm, hqa, ht, h_ne_zero_hyp_1444, mvpoly_poly_submodule_exists_lem_6, h_le_hyp_120⟩ :=
    polynomial_rings_exists_of_val_lem_6 (τ : Ω →ₐ[k] Ω) c h1 a1 hg' h_ne_zero_hyp_436 (Nat.mul_pos hα hn) S.two_le hp'
  obtain ⟨Q, q', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500⟩ := polynomial_rings_exists_lem_562 S T hd hy hq (m := m)
    (by rw [← polynomial_rings_eq_lem_2944 _ _ hl ht, ← hτ, ← h_ne_zero_hyp_1444]; exact mvpoly_poly_le_lem_328 (τ : Ω →ₐ[k] Ω) y q)
    (by
      have e1 : adjoin k (linear_recurrence_le_lem (T.matrix_linear_exists_lem_20 q)) = adjoin k (τ '' Set.range c) := by
        rw [← convex_measure_prop_of_zmod_lem_308 _ ht, ← h_ne_zero_hyp_1444, polynomial_rings_exists_lem_498, ← adjoin_map, hqa, adjoin_map]
        rfl
      refine (subset_adjoin k _).trans ?_
      rw [hqa, adjoin_union, e1, ← adjoin_union, SetLike.coe_subset_coe, adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact a2 i)
    (by rw [hqa, ← polynomial_rings_eq_lem_6992, hm])
    fun K _ _ y' q' h h0 => card_ne_zero_lem_2 he hC.matrix_det_eq_lem_252 mvpoly_poly_submodule_exists_lem_6 h_le_hyp_120 h h0
  refine ⟨Q, q', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, by rw [core_arithmetic_le_lem_4402, hqa], fun i => ?_⟩
  obtain ⟨j, hj⟩ : q' i ∈ Set.range q := val_fld_2500 ▸ ⟨i, rfl⟩
  exact hj ▸ hqm j

omit [IsAlgClosed k] [CharZero k] in
theorem polynomial_rings_eq_lem_3360 {K σ : Type} [Field K] [Algebra k K] (j : Ω →ₐ[k] K) (y : σ → Ω) : polyIdealPrimeDef k (j ∘ y) = polyIdealPrimeDef k y := by
  ext P
  have : aeval (j ∘ y) P = j (aeval y P) := (comp_aeval_apply y j P).symm
  simp [polyIdealPrimeDef, this]
omit [IsAlgClosed k] [CharZero k] in
theorem mvpoly_poly_coeff_le_lem_116 {σ : Type} (y : σ → Ω) : adjoin k (linear_recurrence_le_lem y) ≤ adjoin k (Set.range y) := by
  rw [adjoin_le_iff]
  rintro _ ⟨i, j, rfl⟩
  exact div_mem (subset_adjoin _ _ ⟨i, rfl⟩) (subset_adjoin _ _ ⟨j, rfl⟩)
theorem PolynomialRingsNs2150.coeff_mem_of_mvpoly_poly_lem [IsAlgClosed Ω] {ι : Type} [Fintype ι] {s : Set Ω} {y : ι → Ω} {m : ℕ}
    {C : MvPolynomial (Fin (m + 1) × ι) Ω} (h : PolynomialRingsNs2150 (sum_eq_lem_12 k s) y m C) {α} (h1 : C.coeff α = 1) (E : IntermediateField k Ω)
    (hs : s ⊆ E) (hy : linear_recurrence_le_lem y ⊆ E) (β) : C.coeff β ∈ E := by
  refine artin_galois_mem_lem_1382 E ?_ fun φ hφ => ?_
  · have := polynomial_rings_iff_lem_268.1 (polynomial_rings_le_lem_1900 hs (h.convex_measure_mem_lem_12 β))
    rwa [adjoin_self] at this
  obtain ⟨t, ht, e1⟩ := polynomial_rings_ne_zero_lem_424 (φ : Ω →ₐ[k] Ω) y fun a ha => hφ a (hy ha)
  have e2 : φ ∘ y = t • y := e1
  exact (h.finrank_abs_zmod_ne_zero_lem h1 φ (polynomial_rings_iff_lem_58 φ (congrArg (sum_eq_lem_12 k) (mvpoly_poly_eq_lem_2116 φ fun a ha => hφ a (hs ha))))).2 (e2 ▸ polynomial_rings_prop_lem_828 _ _ ht) β

theorem polynomial_rings_exists_lem_114 (S : WittSubspaceNs1120 k) {y : S.ι → Ω} (hy : S.GeneralPosition y) (φ : S.polynomialRingsDef_528 y →ₐ[k] Ω)
    (hφ : ∀ i, φ ⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩ = S.matrix_linear_exists_lem_20 y i) (s : Finset Ω) (hs : ↑s ⊆ (adjoin k (linear_recurrence_le_lem y) : Set Ω))
    (hst : ∀ a : S.polynomialRingsDef_528 y, (a : Ω) ∈ s → IsAlgebraic (adjoin k (s : Set Ω)) (φ a)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ q ≠ 0 ∧ Q.D ≤ polyIdealPrimeDef k (Sum.elim y q) ∧ mvpoly_poly_eq_lem_4 k (s : Set Ω) + 1 = Q.T.n ∧
      mvpoly_poly_eq_lem_4 k (linear_recurrence_le_lem q) + 1 = Q.T.n ∧ ∀ a ∈ linear_recurrence_le_lem q, IsAlgebraic (adjoin k (s : Set Ω)) a := by
  obtain ⟨K, _, _, _, _, _, -⟩ := polynomial_rings_exists_lem_518 k Ω
  have j : Ω →ₐ[k] K := IsScalarTower.toAlgHom k Ω K
  have hY : S.GeneralPosition (j ∘ y) := (polynomial_rings_eq_lem_3360 j y).trans hy
  have h_step_hyp_52336 : IsPolynomialRingsIffPred44 S (j ∘ y) := fun m P _ => by rw [← hY]; rfl
  obtain ⟨τ, hτ⟩ := D.polynomial_rings_eq_lem_90 (hY.trans ((S.polynomial_rings_iff_lem_516 hY.ge).2 hY).symm)
  have h_step_hyp_2684 : (τ : _ →ₐ[k] _).comp (j.comp (S.polynomialRingsDef_528 y).val) = j.comp φ := by
    refine adjoin_algHom_ext k ?_
    rintro _ ⟨i, rfl⟩
    have := congrFun hτ i
    rw [core_arithmetic_eq_lem_4674] at this
    exact this.trans (congrArg j (hφ i).symm)
  have hfin : (j '' s).Finite := s.finite_toSet.image _
  have hsy : j '' s ⊆ adjoin k (linear_recurrence_le_lem (j ∘ y)) := by
    rw [polynomial_rings_exists_lem_498, ← adjoin_map]
    exact Set.image_mono hs
  have h_mem_hyp_4058 : sum_eq_lem_12 k (τ '' (j '' s)) = sum_eq_lem_12 k (j '' s) := by
    refine polynomial_rings_eq_lem_4608 hfin ?_ (matrix_linear_eq_lem_1612 (τ : K →ₐ[k] K) (j '' s)).ge
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have e1 : τ (j a) = j (φ ⟨a, mvpoly_poly_coeff_le_lem_116 y (hs ha)⟩) := AlgHom.congr_fun h_step_hyp_2684 ⟨a, mvpoly_poly_coeff_le_lem_116 y (hs ha)⟩
    rw [e1]
    exact (polynomial_rings_iff_lem_388 j _ _).2 (polynomial_rings_iff_lem_268.2 (hst _ ha))
  obtain ⟨m, hm⟩ := polynomial_rings_eq_lem_2812 (k := sum_eq_lem_12 k (j '' s)) (polynomial_rings_ne_zero_lem_106 (j ∘ y))
  obtain ⟨C, α, hC, h1, -⟩ := mvpoly_poly_coeff_mem_lem_84 (polynomial_rings_ne_zero_lem_98 S h_step_hyp_52336) hm
  let c : C.support → K := fun β => C.coeff β
  have h_mem_hyp_4048 : ∀ β, C.coeff β ∈ adjoin k (linear_recurrence_le_lem (j ∘ y)) :=
    hC.coeff_mem_of_mvpoly_poly_lem h1 _ hsy (subset_adjoin _ _)
  have hcc : ∀ β, C.coeff β ∈ adjoin k (Set.range c) := fun β => by
    by_cases hβ : β ∈ C.support
    · exact subset_adjoin _ _ ⟨⟨β, hβ⟩, rfl⟩
    · rw [notMem_support_iff.1 hβ]
      exact zero_mem _
  have matrix_linear_mem_lem_1702 : mvpoly_poly_eq_lem_4 k (j '' s) ≤ mvpoly_poly_eq_lem_4 k (Set.range c) := by
    have h2 := polynomial_rings_le_of_coeff_lem_4 (by rintro rfl; simp at h1) hcc hC.matrix_det_eq_lem_252
    have h3 : mvpoly_poly_eq_lem_4 k (j '' s ∪ linear_recurrence_le_lem (j ∘ y)) ≤ mvpoly_poly_eq_lem_4 k (Set.range c ∪ linear_recurrence_le_lem (j ∘ y)) :=
      polynomial_rings_le_lem_1798 ((Set.union_subset (fun a ha => polynomial_rings_iff_lem_268.2 (polynomial_rings_eq_lem_2696 (hsy ha))) polynomial_rings_le_lem_478).trans
        (polynomial_rings_le_lem_1900 Set.subset_union_right))
    rw [polynomial_rings_eq_lem_4960, polynomial_rings_eq_lem_4960, ← polynomial_rings_eq_lem_6992, hm] at h3
    exact (Cardinal.add_nat_le_add_nat_iff m).1 (h3.trans (add_le_add le_rfl h2))
  have hsub : Set.range c ⊆ sum_eq_lem_12 k (j '' s) := by
    rintro _ ⟨β, rfl⟩
    exact hC.convex_measure_mem_lem_12 _
  have h_step_hyp_24614 := polynomial_rings_eq_lem_4608 hfin hsub matrix_linear_mem_lem_1702
  obtain ⟨Q, q', mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500⟩ := matrix_linear_prop_of_matrix_lem S h_step_hyp_52336 τ one_ne_zero (by rw [one_smul, hτ]) (m := m)
    (e := fun β : C.support => (β : _ →₀ ℕ)) Subtype.val_injective c ⟨⟨α, mem_support_iff.2 (by simp [h1])⟩, h1⟩
    (fun β => by rw [h_step_hyp_24614]; exact (polynomial_rings_iff_lem_58 τ h_mem_hyp_4058 _).2 (hC.convex_measure_mem_lem_12 _)) (by rw [h_step_hyp_24614, hm])
    (by rw [h_step_hyp_24614, coeff_eq_of_mvpoly_poly_lem_110 C _ subset_rfl]; exact hC)
  have hq : ∀ i, ∃ a, j a = q' i := fun i => by
    have : adjoin k (Set.range c) ≤ (adjoin k (linear_recurrence_le_lem y)).map j := by
      rw [adjoin_map, ← polynomial_rings_exists_lem_498, adjoin_le_iff]
      rintro _ ⟨β, rfl⟩
      exact h_mem_hyp_4048 _
    obtain ⟨a, -, ha⟩ := this (val_fld_2500 i)
    exact ⟨a, ha⟩
  choose q hq using hq
  obtain rfl : q' = j ∘ q := (funext hq).symm
  have hn := polynomial_rings_eq_lem_4010 Q.T polynomial_rings_exists_lem_690
  have h0 := polynomial_rings_ne_zero_lem_98 Q.T polynomial_rings_exists_lem_690
  refine ⟨Q, q, mvpoly_poly_eq_lem_1986, ?_, ?_, ?_, ?_, fun a ha => ?_⟩
  · rintro rfl
    exact h0 (funext fun i => by simp)
  · rw [polynomial_rings_eq_lem_3516, mvpoly_poly_le_lem_328]
    exact mvpoly_poly_le_lem_232 y q
  · rw [← hn, ← matrix_linear_eq_lem_1612 j, le_antisymm matrix_linear_mem_lem_1702 (polynomial_rings_le_lem_1798 hsub), mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, core_arithmetic_le_lem_4402]
  · rw [← hn, polynomial_rings_exists_lem_498, matrix_linear_eq_lem_1612]
  · rw [← polynomial_rings_iff_lem_268, ← polynomial_rings_iff_lem_388 j, ← h_step_hyp_24614, polynomial_rings_iff_lem_268, ← core_arithmetic_le_lem_4402]
    exact polynomial_rings_eq_lem_2696 (subset_adjoin _ _ (by rw [polynomial_rings_exists_lem_498]; exact ⟨a, ha, rfl⟩))

theorem mvpoly_poly_submodule_exists_lem_30 [IsAlgClosed Ω] {ι : Type} [Fintype ι] (β m : ℕ) : ∃ B, ∀ (E : IntermediateField k Ω) (w : ι → Ω), w ≠ 0 →
    mvpoly_poly_eq_lem_4 E (linear_recurrence_le_lem w) = m → (∀ a ∈ E ⊔ adjoin k (linear_recurrence_le_lem w), IsAlgebraic E a → a ∈ E) →
    (∀ e, Module.rank E (Submodule.span E {a | ∃ P : MvPolynomial ι k, P.IsHomogeneous e ∧ a = aeval w P}) ≤
      ((β * e + m).choose m : ℕ)) → ∃ (C : MvPolynomial (Fin (m + 1) × ι) Ω) (α : _), C.totalDegree ≤ B ∧ C.coeff α = 1 ∧
        Irreducible C ∧ PolynomialRingsNs2168 w C ∧ ∀ γ, C.coeff γ ∈ E := by
  obtain ⟨B, hB⟩ := mvpoly_poly_coeff_ne_zero_lem_20 (k := k) (Ω := Ω) (ι := ι) β m
  refine ⟨B, fun E w hw hm polynomial_rings_eq_lem_148 hb => ?_⟩
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := hB E w hw hb
  obtain ⟨C, α, hC, h1, hd⟩ := mvpoly_poly_coeff_mem_lem_84 (Ψ := sum_eq_lem_12 k (E : Set Ω)) (m := m) hw (by rw [polynomial_rings_eq_lem_6992, adjoin_self, hm])
  refine ⟨C, α, (totalDegree_le_of_dvd_of_isDomain (hd P (fun γ => polynomial_rings_le_lem_478 (core_arithmetic_ne_zero_lem_70 γ)) matrix_linear_le_lem_512) p1).trans p2, h1, ?_, hC.matrix_det_eq_lem_252,
    fun γ => polynomial_rings_eq_lem_148 _ (hC.coeff_mem_of_mvpoly_poly_lem h1 _ (fun a ha => (le_sup_left : E ≤ _) ha)
      (fun a ha => (le_sup_right : _ ≤ E ⊔ _) (subset_adjoin k _ ha)) γ) ?_⟩
  · obtain ⟨C₀, h₀, rfl⟩ := hC
    exact irred_prop_of_mvpoly_poly_lem_2 h₀.1
  · have := polynomial_rings_iff_lem_268.1 (hC.convex_measure_mem_lem_12 γ)
    rwa [adjoin_self] at this

omit [IsAlgClosed k] [CharZero k] in
theorem mvpoly_poly_le_lem_298 {σ : Type} {y : σ → Ω} {i : σ} (h : y i = 1) : mvpoly_poly_eq_lem_4 k (Set.range y) = mvpoly_poly_eq_lem_4 k (linear_recurrence_le_lem y) := by
  rw [mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, le_antisymm (mvpoly_poly_coeff_le_lem_116 y) (adjoin.mono k _ _ ?_)]
  rintro _ ⟨j, rfl⟩
  exact ⟨j, i, by simp [h]⟩
omit [IsAlgClosed k] [CharZero k] in
theorem polynomial_rings_le_of_mvpoly_poly_lem_118 {K σ σ' : Type} [Field K] [Algebra k K] {x : σ → Ω} {x' : σ → K} (h : polyIdealPrimeDef k x ≤ polyIdealPrimeDef k x')
    (f : σ' → MvPolynomial σ k) : polyIdealPrimeDef k (fun i => aeval x (f i)) ≤ polyIdealPrimeDef k fun i => aeval x' (f i) := fun P hP => by
  have := @h (bind₁ f P)
  simp only [polyIdealPrimeDef, RingHom.mem_ker, aeval_bind₁] at this hP ⊢
  exact this hP
omit [IsAlgClosed k] [CharZero k] in
theorem coeff_mem_of_inj_lem {A : Type} {e : ν → (A →₀ ℕ)} (he : e.Injective) {c : ν → Ω} {E : IntermediateField k Ω} (h : ∀ i, c i ∈ E)
    (α) : (sum_eq_lem_32 e c).coeff α ∈ E := by
  by_cases hα : α ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hα
    rw [(coeff_eq_zero_of_inj_lem he c).1]
    exact h i
  · rw [(coeff_eq_zero_of_inj_lem he c).2 α hα]
    exact zero_mem _

theorem tot_deg_le_of_mvpoly_poly_lem_248 {A K : Type} [Field K] {e : ν → (A →₀ ℕ)} (he : e.Injective) {c : ν → K}
    {c' : ν → Ω} (h : ∀ γ, c' γ ≠ 0) : (sum_eq_lem_32 e c).totalDegree ≤ (sum_eq_lem_32 e c').totalDegree := by
  refine Finset.sup_mono fun α hα => ?_
  obtain ⟨γ, rfl⟩ : α ∈ Set.range e := by
    by_contra h0
    exact mem_support_iff.1 hα ((coeff_eq_zero_of_inj_lem he c).2 α h0)
  exact mem_support_iff.2 ((coeff_eq_zero_of_inj_lem he c').1 γ ▸ h γ)

theorem polynomial_rings_exists_of_irred_inj_lem [IsAlgClosed Ω] (S : WittSubspaceNs1120 k) {y : S.ι → Ω} (hy : IsPolynomialRingsIffPred44 S y) (τ : Ω ≃ₐ[k] Ω) {l : Ω} (hl : l ≠ 0)
    (hτ : τ ∘ y = l • S.matrix_linear_exists_lem_20 y) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)} (he : e.Injective) (c : ν → Ω) (h1 : ∃ i, c i = 1)
    (hi : Irreducible (sum_eq_lem_32 e c)) (core_arithmetic_eq_lem_15176 : PolynomialRingsNs2168 y (sum_eq_lem_32 e c))
    (hm : (m : Cardinal) ≤ mvpoly_poly_eq_lem_4 (adjoin k (Set.range c ∪ Set.range (τ ∘ c))) (linear_recurrence_le_lem y)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ Q.m = m ∧ Q.D = mvpolyPolyIdealDef_114 k y q ∧ IsPolynomialRingsIffPred44 Q.T q ∧
      adjoin k (linear_recurrence_le_lem q) = adjoin k (Set.range c) ∧ ∀ i, q i ∈ adjoin k (Set.range c) := by
  have hy0 := polynomial_rings_ne_zero_lem_98 S hy
  rw [← polynomial_rings_eq_lem_6992] at hm
  have hle : sum_eq_lem_12 k (Set.range c) ≤ sum_eq_lem_12 k (Set.range c ∪ Set.range (τ ∘ c)) := polynomial_rings_le_lem_1900 Set.subset_union_left
  obtain ⟨hC, hm₁⟩ := polynomial_rings_eq_of_irred_coeff_lem (Ψ := sum_eq_lem_12 k (Set.range c)) hy0 hi (coeff_mem_of_inj_lem he fun i => polynomial_rings_le_lem_478 ⟨i, rfl⟩) core_arithmetic_eq_lem_15176 (hm.trans (polynomial_rings_le_lem_1196 hle _))
  have e1 : ∀ Ψ : IntermediateField k Ω, mvpoly_poly_eq_lem_4 Ψ (linear_recurrence_le_lem (τ ∘ y)) = mvpoly_poly_eq_lem_4 Ψ (linear_recurrence_le_lem y) := fun Ψ => by
    rw [hτ, convex_measure_prop_of_zmod_lem_308 _ hl]
    exact (polynomial_rings_ne_zero_lem_372 Ψ (polynomial_rings_subset_lem_20 S hy) hy0).2
  have e2 : map (τ : Ω →+* Ω) (sum_eq_lem_32 e c) = sum_eq_lem_32 e (τ ∘ c) := abelian_heights_eq_lem_336 _ _ _
  obtain ⟨hC', hm₂⟩ := polynomial_rings_eq_of_irred_coeff_lem (Ψ := sum_eq_lem_12 k (Set.range c ∪ Set.range (τ ∘ c))) (y := τ ∘ y) (C := sum_eq_lem_32 e (τ ∘ c))
    (fun h => hy0 (funext fun i => by simpa using congrFun h i))
    (e2 ▸ (MulEquiv.irreducible_iff (mapEquiv _ τ.toRingEquiv)).2 hi) (coeff_mem_of_inj_lem he fun i => polynomial_rings_le_lem_478 (.inr ⟨i, rfl⟩))
    (e2 ▸ (mvpoly_poly_iff_lem_146 (τ : Ω →+* Ω) y _).2 core_arithmetic_eq_lem_15176) (by rwa [e1])
  obtain ⟨i, hi1⟩ := h1
  refine matrix_linear_prop_of_matrix_lem S hy τ hl hτ he c ⟨i, hi1⟩ (fun j => ?_) hm₁ hC
  have := coeff_prop_lem_8 hle hC' (by rw [e1, hm₁]) hm₂ (α := e i) (by simp [(coeff_eq_zero_of_inj_lem he _).1, hi1]) (e j)
  rw [(coeff_eq_zero_of_inj_lem he _).1] at this
  exact polynomial_rings_le_lem_486 (s := sum_eq_lem_12 k (Set.range c)) subset_rfl (polynomial_rings_iff_lem_268.2 (by rwa [adjoin_self]))

theorem mvpoly_poly_exists_of_irred_inj_lem [IsAlgClosed Ω] (S : WittSubspaceNs1120 k) {b : ℕ} (hb : 0 < b) {y : S.ι → Ω} (hy : IsPolynomialRingsIffPred44 S y) (τ : Ω ≃ₐ[k] Ω) {l : Ω}
    (hl : l ≠ 0) (hτ : τ ∘ y = l • fun i => aeval y (artinGaloisDef_922 S b i)) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)}
    (he : e.Injective) (c : ν → Ω) (h1 : ∃ i, c i = 1) (hi : Irreducible (sum_eq_lem_32 e c)) (core_arithmetic_eq_lem_15176 : PolynomialRingsNs2168 y (sum_eq_lem_32 e c))
    (hm : (m : Cardinal) ≤ mvpoly_poly_eq_lem_4 (adjoin k (Set.range c ∪ Set.range (τ ∘ c))) (linear_recurrence_le_lem y)) :
    ∃ (Q : Quot S) (P : Q.T.ι → MvPolynomial ν k) (i : Q.T.ι), Q.m = m ∧ aeval c (P i) ≠ 0 ∧
      Q.D ≤ polyIdealPrimeDef k (Sum.elim y fun j => aeval c (P j)) := by
  obtain ⟨Q, q, -, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, -, val_fld_2500⟩ := polynomial_rings_exists_of_irred_inj_lem (artinGaloisDef_762 S b hb) hy τ hl hτ he c h1 hi core_arithmetic_eq_lem_15176 hm
  obtain ⟨P, t, ht, hP⟩ := mvpoly_poly_exists_lem_294 val_fld_2500
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (polynomial_rings_ne_zero_lem_98 _ polynomial_rings_exists_lem_690)
  have h2 := Q.scale _ _ _ 1 t (polynomial_rings_eq_lem_3516.trans_le (mvpoly_poly_le_lem_232 _ _))
  erw [one_smul, hP] at h2
  exact ⟨artinGaloisDef_1270 S b hb Q, P, i, polynomial_rings_eq_lem_4406, fun h0 => mul_ne_zero ht hi ((congrFun hP i).trans h0), h2⟩

section bij_dvd_lem
variable {K : Type} [Field K] [Algebra k K] {S : WittSubspaceNs1120 k} {v v' : ℕ → S.ι → Ω} {c c' : ℕ → ν → Ω} {s : Set ℕ}
  {y y' : S.ι → K} {a a' : ν → K}
  (core_arithmetic_eq_lem_7230 : ∀ g : MvPolynomial ((S.ι ⊕ ν) ⊕ S.ι ⊕ ν) k, aeval (Sum.elim (Sum.elim y a) (Sum.elim y' a')) g = 0 ↔
    ∀ u ∈ s, aeval (Sum.elim (Sum.elim (v u) (c u)) (Sum.elim (v' u) (c' u))) g = 0)
include core_arithmetic_eq_lem_7230
omit [IsAlgClosed k] [CharZero k]

omit [Fintype ν] in
theorem polynomial_rings_iff_lem_480 (P : S.R) : aeval y P = 0 ↔ ∀ u ∈ s, aeval (v u) P = 0 := by
  simpa [aeval_rename, Function.comp_def] using core_arithmetic_eq_lem_7230 (rename (Sum.inl ∘ Sum.inl) P)

omit [Fintype ν] in
theorem polynomial_rings_eq_lem_1042 (G : S.ι → S.R) (i j : S.ι) (h : ∀ u ∈ s, v' u i * aeval (v u) (G j) = aeval (v u) (G i)) :
    y' i * aeval y (G j) = aeval y (G i) := by
  have := core_arithmetic_eq_lem_7230 (X (.inr (.inl i)) * rename (Sum.inl ∘ Sum.inl) (G j) - rename (Sum.inl ∘ Sum.inl) (G i))
  simp only [map_sub, map_mul, aeval_X, aeval_rename, Function.comp_def, Sum.elim_inl, Sum.elim_inr, sub_eq_zero] at this
  exact this.2 h

omit [Fintype ν] in
theorem polynomial_rings_eq_lem_4094 {i : S.ι} {α : ν} (h : ∀ u ∈ s, v u i = 1 ∧ c u α = 1) : y i = 1 ∧ a α = 1 := by
  have h1 := core_arithmetic_eq_lem_7230 (X (.inl (.inl i)) - 1)
  have h2 := core_arithmetic_eq_lem_7230 (X (.inl (.inr α)) - 1)
  simp only [map_sub, map_one, aeval_X, Sum.elim_inl, Sum.elim_inr, sub_eq_zero] at h1 h2
  exact ⟨h1.2 fun u hu => (h u hu).1, h2.2 fun u hu => (h u hu).2⟩

theorem polynomial_rings_eq_lem_7012 {A : Type} (e : ν → (A × S.ι →₀ ℕ)) (h : ∀ u ∈ s, PolynomialRingsNs2168 (v u) (sum_eq_lem_32 e (c u))) : PolynomialRingsNs2168 y (sum_eq_lem_32 e a) := by
  have := (mvpoly_poly_coeff_iff_lem_16 _ (fun i => X (.inl (.inl i))) (sum_eq_lem_32 e fun γ => X (.inl (.inr γ)))).2 fun γ =>
    (core_arithmetic_eq_lem_7230 _).2 fun u hu => (mvpoly_poly_coeff_iff_lem_16 _ _ _).1 (by simpa [abelian_heights_eq_lem_336, Function.comp_def] using h u hu) γ
  simpa [abelian_heights_eq_lem_336, Function.comp_def] using this

theorem polynomial_rings_le_lem_1948 {m : Cardinal} (h : ∀ u ∈ s, m ≤ mvpoly_poly_eq_lem_4 (adjoin k (Set.range (c u) ∪ Set.range (c' u))) (Set.range (v u))) :
    m ≤ mvpoly_poly_eq_lem_4 (adjoin k (Set.range a ∪ Set.range a')) (Set.range y) := by
  obtain ⟨g, hg, H⟩ := polynomial_rings_le_lem_1024 (k := k) (Ω := Ω) (Sum.elim (Sum.elim y a) (Sum.elim y' a')) (Set.range (Sum.inl ∘ Sum.inl))
    (Set.range (Sum.inl ∘ Sum.inr) ∪ Set.range (Sum.inr ∘ Sum.inr))
  have h0 := mt (core_arithmetic_eq_lem_7230 g).2 hg
  push Not at h0
  obtain ⟨u, hu, hgu⟩ := h0
  have H' := H _ (fun P hP => (core_arithmetic_eq_lem_7230 P).1 hP u hu) hgu
  rw [Set.image_union, Set.image_union, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp,
    ← Set.range_comp, ← Set.range_comp] at H'
  exact (h u hu).trans H'

omit [Fintype ν] in
theorem polynomial_rings_le_of_mvpoly_poly_lem_198 {σ : Type} (P : σ → MvPolynomial ν k) {u} (hu : u ∈ s) :
    polyIdealPrimeDef k (Sum.elim y fun j => aeval a (P j)) ≤ polyIdealPrimeDef k (Sum.elim (v u) fun j => aeval (c u) (P j)) ∧ polyIdealPrimeDef k a ≤ polyIdealPrimeDef k (c u) := by
  have h0 : polyIdealPrimeDef k _ ≤ polyIdealPrimeDef k _ := fun P hP => (core_arithmetic_eq_lem_7230 P).1 hP u hu
  refine ⟨?_, by simpa using polynomial_rings_le_of_mvpoly_poly_lem_118 h0 fun γ => X (.inl (.inr γ))⟩
  convert polynomial_rings_le_of_mvpoly_poly_lem_118 h0 (Sum.elim (fun i => X (.inl (.inl i))) fun j => rename (Sum.inl ∘ Sum.inr) (P j)) using 2 <;>
    ext (a | a) <;> simp [aeval_rename, Function.comp_def]
end bij_dvd_lem

theorem polynomial_rings_prop_of_irred_inj_lem [IsAlgClosed Ω] (S : WittSubspaceNs1120 k) (w : ℕ → S.ι → Ω) (hw : ∀ u, S.ArtinGaloisNs2186 (w u) ∧ w u ≠ 0 ∧ S.matrix_linear_exists_lem_20 (w (u + 1)) = w u)
    (h_step_hyp_34084 : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → ArtinGaloisNs1422 {u | aeval (w u) P = 0})
    {s : Set ℕ} (hs : ¬ ArtinGaloisNs1422 s) (E : ℕ → IntermediateField k Ω) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)} (he : e.Injective)
    (c : ℕ → ν → Ω) (i₀ : S.ι) (α : ν) (h : ∀ u ∈ s, mvpoly_poly_eq_lem_4 (E u) (linear_recurrence_le_lem (w u)) = m ∧ w u i₀ ≠ 0 ∧ c u α = 1 ∧
      (∀ γ, c u γ ∈ E u ∧ c u γ ≠ 0) ∧ Irreducible (sum_eq_lem_32 e (c u)) ∧ PolynomialRingsNs2168 (w u) (sum_eq_lem_32 e (c u)))
    (hle : ∀ b, ArtinGaloisNs1422 {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}) :
    ∃ (Q : Quot S) (s' : Set ℕ), Q.m = m ∧ s' ⊆ s ∧ ¬ ArtinGaloisNs1422 s' ∧ ∀ u ∈ s', ∃ q : Q.T.ι → Ω, q ≠ 0 ∧
      Q.D ≤ polyIdealPrimeDef k (Sum.elim (w u) q) ∧ linear_recurrence_le_lem q ⊆ E u := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : ℕ → S.ι → Ω, ∀ u, v u = (w u i₀)⁻¹ • w u := ⟨_, fun _ => rfl⟩
  obtain ⟨b, s', K, _, _, _, z, z', hb, hs', hz, mvpoly_poly_submodule_exists_lem_6, hnl⟩ :=
    abs_exists_lem_348 (k := k) (fun u => Sum.elim (v u) (c u)) hs _ hle
  obtain ⟨y, a, rfl⟩ : ∃ y a, z = Sum.elim y a := ⟨_, _, (Sum.elim_comp_inl_inr z).symm⟩
  obtain ⟨y', a', rfl⟩ : ∃ y a, z' = Sum.elim y a := ⟨_, _, (Sum.elim_comp_inl_inr z').symm⟩
  have core_arithmetic_eq_lem_7230 : ∀ g : MvPolynomial ((S.ι ⊕ ν) ⊕ S.ι ⊕ ν) k, aeval (Sum.elim (Sum.elim y a) (Sum.elim y' a')) g = 0 ↔
      ∀ u ∈ s', aeval (Sum.elim (Sum.elim (v (u + b)) (c (u + b))) (Sum.elim (v u) (c u))) g = 0 := fun g =>
    ⟨fun hg u hu => (mvpoly_poly_submodule_exists_lem_6 u hu).2.2.2 hg, fun hg => by_contra fun h0 => hs' ((hnl g h0).mono fun u hu => ⟨hu, hg u hu⟩)⟩
  have hh := fun u hu => h (u + b) (mvpoly_poly_submodule_exists_lem_6 u hu).2.1
  have hh' := fun u hu => h u (mvpoly_poly_submodule_exists_lem_6 u hu).1
  have hwv : ∀ u ∈ s', w (u + b) i₀ • v (u + b) = w (u + b) := fun u hu => by
    rw [core_arithmetic_eq_lem_15176, smul_smul, mul_inv_cancel₀ (hh u hu).2.1, one_smul]
  have hv1 : ∀ u ∈ s', v (u + b) i₀ = 1 := fun u hu => by
    rw [core_arithmetic_eq_lem_15176]
    exact inv_mul_cancel₀ (hh u hu).2.1
  obtain ⟨u₀, h_ne_zero_hyp_810⟩ : s'.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hs' (h ▸ ArtinGaloisNs1422.ncard_eq_lem_2 Set.finite_empty)
  obtain ⟨τ, hτ⟩ := D.polynomial_rings_eq_lem_90 hz
  have h_step_hyp_46440 : τ ∘ y = y' := congrArg (· ∘ Sum.inl) hτ
  have h_step_hyp_2296 : τ ∘ a = a' := congrArg (· ∘ Sum.inr) hτ
  have hy : IsPolynomialRingsIffPred44 S y := fun n P hP => by
    rw [polynomial_rings_iff_lem_480 core_arithmetic_eq_lem_7230]
    refine ⟨fun hI u _ => core_arithmetic_eq_lem_15176 _ ▸ polynomial_rings_eq_lem_1956 _ _ n P hP ((hw _).1 hI), fun h0 => by_contra fun hI => ?_⟩
    refine hs' (((ncard_abs_sum_iff_lem _ b).2 (h_step_hyp_34084 n P hP hI)).mono fun u hu => ?_)
    have h2 := polynomial_rings_eq_lem_1956 (Ψ := k) _ (w (u + b) i₀) n P hP (h0 u hu)
    rwa [hwv u hu] at h2
  have hwb : ∀ n u, S.matrix_linear_exists_lem_20^[n] (w (u + n)) = w u := fun n u => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, ← add_assoc, (hw _).2.2, ih]
  have hG : ∀ u i, aeval (v (u + b)) (artinGaloisDef_922 S b i) = (w (u + b) i₀)⁻¹ ^ S.d ^ b * w u i := fun u i => by
    rw [core_arithmetic_eq_lem_15176, ← hwb b u, ← artin_galois_eq_lem_2226]
    exact artin_galois_eq_of_mvpoly_poly_lem_222 (abs_mem_lem_160 S b i) _ _
  have hl : aeval y (artinGaloisDef_922 S b i₀) ≠ 0 := fun h0 =>
    mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hh u₀ h_ne_zero_hyp_810).2.1)) (hh' u₀ h_ne_zero_hyp_810).2.1
      ((hG u₀ i₀).symm.trans ((polynomial_rings_iff_lem_480 core_arithmetic_eq_lem_7230 _).1 h0 u₀ h_ne_zero_hyp_810))
  obtain ⟨core_arithmetic_le_lem_1694, a1⟩ := polynomial_rings_eq_lem_4094 core_arithmetic_eq_lem_7230 fun u hu => ⟨hv1 u hu, (hh u hu).2.2.1⟩
  have h1 : τ ∘ y = (aeval y (artinGaloisDef_922 S b i₀))⁻¹ • fun i => aeval y (artinGaloisDef_922 S b i) := by
    rw [h_step_hyp_46440]
    funext i
    refine (eq_inv_mul_iff_mul_eq₀ hl).2 ((mul_comm _ _).trans (polynomial_rings_eq_lem_1042 core_arithmetic_eq_lem_7230 _ i i₀ fun u hu => ?_))
    have := (hh' u hu).2.1
    rw [hG, hG, core_arithmetic_eq_lem_15176, Pi.smul_apply, smul_eq_mul]
    field_simp
  have h2 : (m : Cardinal) ≤ mvpoly_poly_eq_lem_4 (adjoin k (Set.range a ∪ Set.range (τ ∘ a))) (linear_recurrence_le_lem y) := by
    rw [h_step_hyp_2296, ← mvpoly_poly_le_lem_298 core_arithmetic_le_lem_1694]
    refine polynomial_rings_le_lem_1948 core_arithmetic_eq_lem_7230 fun u hu => ?_
    rw [mvpoly_poly_le_lem_298 (hv1 u hu), core_arithmetic_eq_lem_15176, convex_measure_prop_of_zmod_lem_308 _ (inv_ne_zero (hh u hu).2.1), ← (hh u hu).1]
    refine polynomial_rings_le_lem_1196 (adjoin_le_iff.2 ?_) _
    rintro _ (⟨γ, rfl⟩ | ⟨γ, rfl⟩)
    · exact ((hh u hu).2.2.2.1 γ).1
    · exact not_not.1 (fun hn => (mvpoly_poly_submodule_exists_lem_6 u hu).2.2.1 ⟨(mvpoly_poly_submodule_exists_lem_6 u hu).1, (mvpoly_poly_submodule_exists_lem_6 u hu).2.1, hn⟩) ((hh' u hu).2.2.2.1 γ).1
  obtain ⟨Q, P, i, polynomial_rings_eq_lem_4406, hi, hD⟩ := mvpoly_poly_exists_of_irred_inj_lem S hb hy τ (inv_ne_zero hl) h1 he a ⟨α, a1⟩
    (irred_prop_of_inj_lem he (polynomial_rings_le_of_mvpoly_poly_lem_198 core_arithmetic_eq_lem_7230 X h_ne_zero_hyp_810).2
      (tot_deg_le_of_mvpoly_poly_lem_248 he fun γ => ((hh u₀ h_ne_zero_hyp_810).2.2.2.1 γ).2) (hh u₀ h_ne_zero_hyp_810).2.2.2.2.1)
    (polynomial_rings_eq_lem_7012 core_arithmetic_eq_lem_7230 e fun u hu => core_arithmetic_eq_lem_15176 _ ▸ polynomial_rings_eq_of_mvpoly_poly_lem_1290 (hh u hu).2.2.2.2.2 _) h2
  refine ⟨Q, {n | ∃ u ∈ s', n = u + b ∧ aeval (c n) (P i) ≠ 0}, polynomial_rings_eq_lem_4406, ?_, fun h0 => ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl, -⟩
    exact (mvpoly_poly_submodule_exists_lem_6 u hu).2.1
  · refine hs' ((((ncard_abs_sum_iff_lem _ b).2 h0).convex_measure_prop_of_measurable_lem (hnl (rename (Sum.inl ∘ Sum.inr) (P i)) fun h0 =>
      hi ((aeval_rename (Sum.inl ∘ Sum.inr) (Sum.elim (Sum.elim y a) (Sum.elim y' a')) _).symm.trans h0))).mono fun u hu => ?_)
    by_cases h1 : aeval (c (u + b)) (P i) = 0
    · exact .inr ⟨hu, (aeval_rename _ _ _).trans h1⟩
    · exact .inl ⟨u, hu, rfl, h1⟩
  rintro _ ⟨u, hu, rfl, h1⟩
  refine ⟨fun j => aeval (c (u + b)) (P j), fun h0 => h1 (congrFun h0 i), ?_, ?_⟩
  · have h4 := Q.scale Ω _ _ (w (u + b) i₀) 1 (hD.trans (polynomial_rings_le_of_mvpoly_poly_lem_198 core_arithmetic_eq_lem_7230 P hu).1)
    rwa [hwv u hu, one_smul] at h4
  · have h2 : ∀ j, aeval (c (u + b)) (P j) ∈ E (u + b) := fun j => by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_1352 (E (u + b)) (fun γ => ⟨_, ((hh u hu).2.2.2.1 γ).1⟩)]
      exact Subtype.prop _
    rintro _ ⟨j, j', rfl⟩
    exact div_mem (h2 j) (h2 j')

theorem polynomial_rings_prop_of_abs_lem_26 [IsAlgClosed Ω] (S : WittSubspaceNs1120 k) (w : ℕ → S.ι → Ω)
    (hw : ∀ u, S.ArtinGaloisNs2186 (w u) ∧ w u ≠ 0 ∧ S.matrix_linear_exists_lem_20 (w (u + 1)) = w u)
    (h_step_hyp_34084 : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → ArtinGaloisNs1422 {u | aeval (w u) P = 0})
    (s : Set ℕ) (hs : ¬ ArtinGaloisNs1422 s) (E : ℕ → IntermediateField k Ω) (m β : ℕ)
    (matrix_linear_mem_lem_1702 : ∀ u ∈ s, mvpoly_poly_eq_lem_4 (E u) (linear_recurrence_le_lem (w u)) = m)
    (polynomial_rings_eq_lem_148 : ∀ u ∈ s, ∀ a ∈ E u ⊔ adjoin k (linear_recurrence_le_lem (w u)), IsAlgebraic (E u) a → a ∈ E u)
    (hb : ∀ u ∈ s, ∀ e, Module.rank (E u) (Submodule.span (E u)
      {a | ∃ P : S.R, P.IsHomogeneous e ∧ a = aeval (w u) P}) ≤ ((β * e + m).choose m : ℕ))
    (hle : ∀ b, ArtinGaloisNs1422 {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}) :
    ∃ (Q : Quot S) (s' : Set ℕ), Q.m = m ∧ s' ⊆ s ∧ ¬ ArtinGaloisNs1422 s' ∧ ∀ u ∈ s', ∃ q : Q.T.ι → Ω, q ≠ 0 ∧
      Q.D ≤ polyIdealPrimeDef k (Sum.elim (w u) q) ∧ (∀ a ∈ linear_recurrence_le_lem q, IsAlgebraic (E u) a) ∧ (S.GeneralPosition (w u) → linear_recurrence_le_lem q ⊆ E u) := by
  classical
  obtain ⟨B, hB⟩ := mvpoly_poly_submodule_exists_lem_30 (k := k) (Ω := Ω) (ι := S.ι) β m
  let M := (Finsupp.finite_of_degree_le (σ := Fin (m + 1) × S.ι) B).toFinset
  obtain ⟨⟨t, α, i₀⟩, hs₁⟩ := abs_exists_lem_482 (F := M.powerset × M × S.ι) hs (fun u v => w u v.2.2 ≠ 0 ∧
      ∃ C : MvPolynomial (Fin (m + 1) × S.ι) Ω, C.support = v.1 ∧ C.coeff v.2.1 = 1 ∧ Irreducible C ∧ PolynomialRingsNs2168 (w u) C ∧
        ∀ γ, C.coeff γ ∈ E u) fun u hu => by
    obtain ⟨C, α, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := hB (E u) (w u) (hw u).2.1 (matrix_linear_mem_lem_1702 u hu) (polynomial_rings_eq_lem_148 u hu) (hb u hu)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hw u).2.1
    have hM : C.support ⊆ M := fun γ hγ => by
      simpa [M] using! (le_totalDegree hγ).trans a1
    exact ⟨(⟨C.support, Finset.mem_powerset.2 hM⟩, ⟨α, hM (mem_support_iff.2 (by simp [a2]))⟩, i), hi, C, rfl, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩
  set s₁ := {u | u ∈ s ∧ _}
  have hC : ∀ u ∈ s₁, ∃ C : MvPolynomial (Fin (m + 1) × S.ι) Ω, C.support = t ∧ C.coeff α = 1 ∧ Irreducible C ∧
      PolynomialRingsNs2168 (w u) C ∧ ∀ γ, C.coeff γ ∈ E u := fun u hu => hu.2.2
  choose! C c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 using hC
  obtain ⟨u₀, h_ne_zero_hyp_810⟩ : s₁.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hs₁ (h ▸ ArtinGaloisNs1422.ncard_eq_lem_2 Set.finite_empty)
  have hα : (α : _ →₀ ℕ) ∈ t.1 := c1 u₀ h_ne_zero_hyp_810 ▸ mem_support_iff.2 (by simp [c2 u₀ h_ne_zero_hyp_810])
  have hf : ∀ u ∈ s₁, sum_eq_lem_32 (fun γ : t.1 => (γ : _ →₀ ℕ)) (fun γ => (C u).coeff γ) = C u := fun u hu =>
    coeff_eq_of_mvpoly_poly_lem_110 _ _ (c1 u hu).subset
  obtain ⟨Q, s', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := polynomial_rings_prop_of_irred_inj_lem S w hw h_step_hyp_34084 hs₁ E (e := fun γ : t.1 => (γ : _ →₀ ℕ)) Subtype.val_injective
    (fun u γ => (C u).coeff γ) i₀ ⟨α, hα⟩ (fun u hu => ⟨matrix_linear_mem_lem_1702 u hu.1, hu.2.1, c2 u hu, fun γ => ⟨combinatoricsGraphDef_290 u hu _,
      mem_support_iff.1 ((c1 u hu).superset γ.2)⟩, (hf u hu).symm ▸ matrix_linear_eq_lem_12938 u hu, (hf u hu).symm ▸ combinatoricsGraphDef_634 u hu⟩)
    fun b => (hle b).mono fun u hu => ⟨hu.1.1, hu.2.1.1, hu.2.2⟩
  refine ⟨Q, s', mvpoly_poly_eq_lem_1986, fun u hu => (polynomial_rings_eq_lem_4406 hu).1, polynomial_rings_eq_lem_3516, fun u hu => ?_⟩
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := polynomial_rings_exists_lem_690 u hu
  exact ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, fun a ha => polynomial_rings_eq_lem_2696 (matrix_linear_ne_zero_lem_334 ha), fun _ => matrix_linear_ne_zero_lem_334⟩

end
end ArtinGaloisNs3042.PolynomialRingsNs762
