import Proofs.IntermediateField.IntermediateFieldValuationMvpoly6
set_option maxSynthPendingDepth 3

set_option autoImplicit false

namespace aux_sym_10583.AuxNs2392
open MvPolynomial IntermediateField AuxNs
noncomputable section
variable {k Ω ν : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [CharZero k] [Fintype ν]

theorem aux_lem_6539 (S : aux_sym_10109 k) {y : S.ι → Ω} (hy : aevalDef_29 S y) : mvpolyAevalDef_19 y S.F S.d :=
  ⟨lt_of_lt_of_le two_pos S.two_le, S.aux_sym_2222, fun _ _ _ _ O hO hz => aux_eq_lem_6177 S (aux_lem_29925 S hy hz) O hO⟩

theorem aux_eq_lem_10993 (S T : aux_sym_10109 k) (hd : T.d = S.d) {y : S.ι → Ω} {q : T.ι → Ω} (hy : aevalDef_29 S y) (hq : aevalDef_29 T q) {m : ℕ}
    (hs : mvpolyIdealRingHomDef_24 k (S.aux_sym_387 y) (T.aux_sym_387 q) = mvpolyIdealRingHomDef_24 k y q) (hr : aux_sym_138 q ⊆ adjoin k (aux_sym_138 y ∪ aux_sym_138 (T.aux_sym_387 q)))
    (hm : aux_sym_79 (adjoin k (aux_sym_138 q)) (aux_sym_138 y) = m)
    (hf : ∀ (K : Type) [Field K] [Algebra k K] (y' : S.ι → K) (q' : T.ι → K), mvpolyIdealRingHomDef_24 k y q ≤ aux_sym_407 k (Sum.elim y' q') → q' ≠ 0 →
      aux_sym_79 (adjoin k (aux_sym_138 q')) (aux_sym_138 y') ≤ m) :
    ∃ (Q : Quot S) (q' : Q.T.ι → Ω), Q.b = 1 ∧ Q.m = m ∧ Q.D = mvpolyIdealRingHomDef_24 k y q' ∧ aevalDef_29 Q.T q' ∧ aux_sym_138 q' = aux_sym_138 q ∧
      Set.range q' = Set.range q := by
  obtain ⟨K, _, _, _, _, _, t, ht⟩ := aux_lem_20466 k Ω
  have hg := alg_hom_eq_lem_337 (k := k) ht y q
  set Y : S.ι → K := t 0 • (algebraMap Ω K ∘ y)
  set Q : T.ι → K := t 1 • (algebraMap Ω K ∘ q)
  have hy0 := ne_zero_of_aeval_lem_2 S hy
  have aux_sym_2439 := ne_zero_of_aeval_lem_2 T hq
  have hY : S.AuxStruct27 Y := by
    unfold AuxStruct217.AuxStruct27
    rw [← comap_eq_lem_30 S hy q, ← hg]
    ext P
    simp [aux_sym_407, aeval_rename]
  have hQ : T.AuxStruct27 Q := by
    unfold AuxStruct217.AuxStruct27
    rw [← comap_eq_of_aeval_lem T hq y, ← hg]
    ext P
    simp [aux_sym_407, aeval_rename]
  have h_step_17208 : Q ≠ 0 := ne_zero_of_aeval_lem_2 T fun m P _ => by rw [← hQ]; rfl
  obtain ⟨h1, h2⟩ := aux_lem_9177 S T hd hs hr hg
  have aux_sym_6778 : aux_sym_79 k (Set.range (Sum.elim Y Q)) = aux_sym_79 k (aux_sym_138 y ∪ aux_sym_138 q) + 2 := by
    rw [D.aux_lem_30529, hg, mvpoly_eq_lem_212 hy0 aux_sym_2439]
  have hn := eq_of_aeval_lem_6 S hy
  have hn' := eq_of_aeval_lem_6 T hq
  obtain ⟨h3, h4⟩ := aux_lem_21070 S T hd hY hQ.ge h_step_17208 (h1.trans hg.symm) h2 (by
    rw [aux_sym_6778, aux_eq_lem_11110, ← hn, add_assoc, add_assoc, one_add_one_eq_two]
    gcongr
    exact le_add_self)
  have hdim : T.n + m = S.n := by
    rw [aux_sym_6778, Set.union_comm, aux_eq_lem_11110, hm] at h3
    have : ((T.n + m + 1 : ℕ) : Cardinal) = (S.n + 1 : ℕ) := by
      push_cast
      rw [← h3, ← hn']
      ring
    have := Nat.cast_injective this
    omega
  refine ⟨{ T := T, b := 1, m := m, b_pos := one_pos, deg := by rw [pow_one, hd], dim := hdim, D := mvpolyIdealRingHomDef_24 k y q
            prime := aux_lem_7067 y q, left := comap_eq_lem_30 S hy q, right := comap_eq_of_aeval_lem T hq y, scale := aux_le_lem_6562 y q
            trdeg := by rw [← hg, ← D.aux_lem_30529, h3]
            step := fun _ _ _ _ _ h => aux_lem_9177 S T hd hs hr h
            aux_sym_1139 := fun _ _ _ _ y' q' hy' h => ?_
            fibre := hf }, q, rfl, rfl, rfl, hq, rfl, rfl⟩
  rw [← hg]
  refine aux_lem_5852 S T hY hQ.ge (fun Y' hY' he => ?_) hy' (h1.trans_le h)
  obtain ⟨φ, a, b⟩ := alg_hom_eq_of_intermediate_field_lem S hY.ge _ h4 hY' he
  exact ⟨φ, a, funext fun i => b _ (subset_adjoin _ _ ⟨i, rfl⟩)⟩

theorem iff_of_alg_hom_lem_5 (φ : Ω ≃ₐ[k] Ω) {s : Set Ω} (h : aux_decl_91 k (φ '' s) = aux_decl_91 k s) (a : Ω) : φ a ∈ aux_decl_91 k s ↔ a ∈ aux_decl_91 k s := by
  rw [← iff_of_alg_hom_lem_30 (φ : Ω →ₐ[k] Ω) s a]
  exact (show φ a ∈ aux_decl_91 k (φ '' s) ↔ _ by rw [h]).symm

theorem of_intermediate_field_lem_23 (Ψ : IntermediateField k Ω) {ι : Type} [Fintype ι] (y : ι → Ω) {t : Ω} (ht : t ≠ 0) :
    auxDef_4582 Ψ y (t • y) ∧ auxDef_4582 Ψ (t • y) y :=
  ⟨aux_lem_9020 y t, by simpa [smul_smul, ht] using aux_lem_9020 (Ψ := Ψ) (t • y) t⁻¹⟩

theorem AuxNs6385.aux_decl_66 {ι : Type} [Fintype ι] {Ψ : IntermediateField k Ω} {y : ι → Ω} {m : ℕ}
    {C : MvPolynomial (Fin (m + 1) × ι) Ω} (h : AuxNs6385 Ψ y m C) {α} (h1 : C.coeff α = 1) (φ : Ω ≃ₐ[k] Ω)
    (hφ : ∀ a, φ a ∈ Ψ ↔ a ∈ Ψ) : (∀ β, φ (C.coeff β) = C.coeff β) ↔ auxDef_4582 Ψ y (φ ∘ y) ∧ auxDef_4582 Ψ (φ ∘ y) y := by
  rw [← h.aux_iff_lem_34 (h.map φ hφ) h1 (by simp [coeff_map, h1]), MvPolynomial.ext_iff]
  simp [coeff_map]

omit [IsAlgClosed k] [CharZero k] in
theorem aux_subset_lem_57 {s : Set Ω} : s ⊆ aux_decl_91 k s := fun _ h => aux_iff_lem_1047.2 (of_intermediate_field_lem_22 (subset_adjoin _ _ h))
omit [IsAlgClosed k] [CharZero k] in
theorem aux_le_lem_10366 {s s' : Set Ω} (h : s ⊆ s') : aux_decl_91 k s ≤ aux_decl_91 k s' := aux_le_lem_2695 (h.trans aux_subset_lem_57)
theorem aux_eq_lem_13193 {X : Type} (f : X → X) {s : Set X} (h : ∀ a ∈ s, f a = a) : f '' s = s :=
  (Set.image_congr h).trans (Set.image_id' s)

section
variable {ι : Type} [Fintype ι] {Ψ : IntermediateField k Ω} {y y' : ι → Ω} {m : ℕ} {C : MvPolynomial (Fin (m + 1) × ι) Ω}
omit [IsAlgClosed k] [CharZero k] in
theorem AuxNs6385.congr (h : AuxNs6385 Ψ y m C) (h' : auxDef_4582 Ψ y y' ∧ auxDef_4582 Ψ y' y) : AuxNs6385 Ψ y' m C :=
  h.imp fun _ h₀ => ⟨aux_lem_3340 h₀.1 h'.1 h'.2, h₀.2⟩
theorem AuxNs6385.aux_sym_7754 (h : AuxNs6385 Ψ y m C) : AuxNs6466 y C := by
  obtain ⟨C₀, h₀, rfl⟩ := h
  haveI : Infinite Ψ := .of_injective _ (algebraMap k Ψ).injective
  exact (alg_hom_iff_lem_28 h₀ (aux_ne_zero_lem_290 h₀)).1 fun _ _ _ h => h
omit [IsAlgClosed k] [CharZero k] in
theorem AuxNs6385.aux_sym_208 (h : AuxNs6385 Ψ y m C) (α) : C.coeff α ∈ Ψ := by
  obtain ⟨C₀, _, rfl⟩ := h
  rw [coeff_map]
  exact (C₀.coeff α).2
theorem AuxNs6385.iff_of_alg_hom_lem_20 {e : ν → (Fin (m + 1) × ι →₀ ℕ)} {c : ν → Ω} (h : AuxNs6385 Ψ y m (aux_sym_198 e c)) (he : e.Injective)
    (h1 : ∃ i, c i = 1) (φ : Ω ≃ₐ[k] Ω) (hφ : ∀ a, φ a ∈ Ψ ↔ a ∈ Ψ) :
    (∀ i, φ (c i) = c i) ↔ auxDef_4582 Ψ y (φ ∘ y) ∧ auxDef_4582 Ψ (φ ∘ y) y := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨a, b⟩ := coeff_lem_61 he c
  rw [← h.aux_decl_66 ((a i).trans hi) φ hφ]
  refine ⟨fun H β => ?_, fun H j => by simpa [a] using H (e j)⟩
  by_cases hβ : β ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hβ
    rw [a, H]
  · rw [b β hβ, map_zero]
end

theorem aux_sym_216 [IsAlgClosed Ω] (S : aux_sym_10109 k) {y : S.ι → Ω} (hy : aevalDef_29 S y) (τ : Ω ≃ₐ[k] Ω) {l : Ω} (hl : l ≠ 0)
    (hτ : τ ∘ y = l • S.aux_sym_387 y) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)} (he : e.Injective) (c : ν → Ω) (h1 : ∃ i, c i = 1)
    (hc : ∀ i, τ (c i) ∈ aux_decl_91 k (Set.range c)) (hm : aux_sym_79 (aux_decl_91 k (Set.range c)) (aux_sym_138 y) = m)
    (hC : AuxNs6385 (aux_decl_91 k (Set.range c)) y m (aux_sym_198 e c)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ Q.m = m ∧ Q.D = mvpolyIdealRingHomDef_24 k y q ∧ aevalDef_29 Q.T q ∧
      adjoin k (aux_sym_138 q) = adjoin k (Set.range c) ∧ ∀ i, q i ∈ adjoin k (Set.range c) := by
  have h_step_21786 : aux_decl_91 k (τ '' Set.range c) = aux_decl_91 k (Set.range c) :=
    aux_eq_lem_10416 (Set.finite_range c) (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hc i) (aux_sym_1426 (τ : Ω →ₐ[k] Ω) _).ge
  have hC' : AuxNs6385 (aux_decl_91 k (Set.range c)) (S.aux_sym_387 y) m (aux_sym_198 e (τ ∘ c)) := by
    have := hC.map τ (iff_of_alg_hom_lem_5 τ h_step_21786)
    rw [aux_lem_3786, hτ] at this
    exact this.congr (of_intermediate_field_lem_23 _ _ hl).symm
  have h_step_48525 : ∃ i, (τ ∘ c) i = 1 := h1.imp fun i hi => by simp [hi]
  have hmem : ∀ i, c i ∈ adjoin k (Set.range c) := fun i => subset_adjoin _ _ ⟨i, rfl⟩
  have a1 : ∀ i, τ (c i) ∈ adjoin k (Set.range c) := fun i => by
    refine aux_mem_lem_2754 _ (aux_iff_lem_1047.1 (hc i)) fun φ hφ => ?_
    have hs := iff_of_alg_hom_lem_5 φ (congrArg (aux_decl_91 k) (aux_eq_lem_13193 φ fun a (ha : a ∈ Set.range c) => hφ a (subset_adjoin _ _ ha)))
    obtain ⟨p, p'⟩ := (hC.iff_of_alg_hom_lem_20 he h1 φ hs).1 fun i => hφ _ (hmem i)
    have e1 : S.aux_sym_387 (φ ∘ y) = φ ∘ S.aux_sym_387 y := aux_sym_2216 S (φ : Ω →ₐ[k] Ω) y
    exact (hC'.iff_of_alg_hom_lem_20 he h_step_48525 φ hs).2 (e1 ▸ ⟨aeval_lem_52 _ S.aux_sym_2222 p, aeval_lem_52 _ S.aux_sym_2222 p'⟩) i
  have a2 : ∀ i, c i ∈ adjoin k (aux_sym_138 y ∪ τ '' Set.range c) := fun i => by
    refine aux_mem_lem_2754 _ (aux_iff_lem_1047.1 (aux_le_lem_10366 Set.subset_union_right (h_step_21786 ▸ aux_subset_lem_57 ⟨i, rfl⟩))) fun φ hφ => ?_
    have hs := iff_of_alg_hom_lem_5 φ (congrArg (aux_decl_91 k)
      (aux_eq_lem_13193 φ fun a (ha : a ∈ τ '' Set.range c) => hφ a (subset_adjoin _ _ (.inr ha))))
    rw [h_step_21786] at hs
    obtain ⟨t, ht, e1⟩ := ne_zero_of_alg_hom_lem_15 (φ : Ω →ₐ[k] Ω) y fun a ha => hφ a (subset_adjoin _ _ (.inl ha))
    have e2 : φ ∘ y = t • y := e1
    exact (hC.iff_of_alg_hom_lem_20 he h1 φ hs).2 (e2 ▸ of_intermediate_field_lem_23 _ _ ht) i
  have aux_sym_8921 : (aux_sym_198 e (τ ∘ c)).totalDegree = (aux_sym_198 e c).totalDegree := by
    have := aux_lem_3786 (τ : Ω →+* Ω) e c
    simp only [RingHom.coe_coe] at this
    rw [← this, totalDegree, totalDegree, support_map_of_injective _ τ.injective]
  obtain ⟨α, g, hα, hg, hg0, hp⟩ := ne_zero_of_mvpoly_aeval_lem_4 _ (aux_lem_6539 S hy) hm hC hC' aux_sym_8921
  simp only [aux_eq_lem_16522 _ he] at hp
  obtain ⟨n, g', hn, hg', h_step_12876, aux_sym_6589⟩ := aux_lem_32577 _ (aux_iff_lem_1047.1 hg) hg0
  have hc0 : c ≠ 0 := by
    rintro rfl
    simpa using h1
  have hp' : ∀ O : ValuationSubring Ω, Over k O →
      aux_sym_9734 O ((τ : Ω →ₐ[k] Ω) ∘ c) ^ (α * n) = aux_sym_9734 O c ^ (α * n * S.d) * O.valuation g' := fun O hO => by
    rw [aux_sym_6589 O fun φ hφ => ?_, pow_mul, mul_right_comm, pow_mul _ _ n, ← mul_pow, ← hp O hO]
    · rfl
    have h2 := (comap_iff_of_ring_hom_lem_2 (φ : Ω →+* Ω) O _ _ _ _ _).1 (hp _ fun a => by
      simpa [ValuationSubring.mem_comap] using hO a)
    have e1 : (φ : Ω →+* Ω) ∘ τ ∘ c = τ ∘ c := funext fun i => hφ _ (a1 i)
    have e2 : (φ : Ω →+* Ω) ∘ c = c := funext fun i => hφ _ (hmem i)
    rw [e1, e2, hp O hO] at h2
    obtain ⟨j, hj, hj'⟩ := aux_ne_zero_lem_740 O hc0
    exact (mul_left_cancel₀ (pow_ne_zero _ (by rw [hj']; simpa using hj)) h2).symm
  obtain ⟨T, q, r, t, hd, hq, hqm, hqa, ht, h_step_40079, aux_sym_2720, h_step_508⟩ :=
    submodule_ne_zero_of_alg_hom_lem (τ : Ω →ₐ[k] Ω) c h1 a1 hg' h_step_12876 (Nat.mul_pos hα hn) S.two_le hp'
  obtain ⟨Q, q', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226⟩ := aux_eq_lem_10993 S T hd hy hq (m := m)
    (by rw [← aux_eq_lem_6576 _ _ hl ht, ← hτ, ← h_step_40079]; exact eq_of_alg_hom_lem_279 (τ : Ω →ₐ[k] Ω) y q)
    (by
      have e1 : adjoin k (aux_sym_138 (T.aux_sym_387 q)) = adjoin k (τ '' Set.range c) := by
        rw [← aux_lem_31831 _ ht, ← h_step_40079, eq_of_alg_hom_lem_175, ← adjoin_map, hqa, adjoin_map]
        rfl
      refine (subset_adjoin k _).trans ?_
      rw [hqa, adjoin_union, e1, ← adjoin_union, SetLike.coe_subset_coe, adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact a2 i)
    (by rw [hqa, ← aux_eq_lem_15654, hm])
    fun K _ _ y' q' h h0 => aux_lem_731 he hC.aux_sym_7754 aux_sym_2720 h_step_508 h h0
  refine ⟨Q, q', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, by rw [aux_sym_7089, hqa], fun i => ?_⟩
  obtain ⟨j, hj⟩ : q' i ∈ Set.range q := aux_sym_4226 ▸ ⟨i, rfl⟩
  exact hj ▸ hqm j

omit [IsAlgClosed k] [CharZero k] in
theorem of_alg_hom_lem_110 {K σ : Type} [Field K] [Algebra k K] (j : Ω →ₐ[k] K) (y : σ → Ω) : aux_sym_407 k (j ∘ y) = aux_sym_407 k y := by
  ext P
  have : aeval (j ∘ y) P = j (aeval y P) := (comp_aeval_apply y j P).symm
  simp [aux_sym_407, this]
omit [IsAlgClosed k] [CharZero k] in
theorem aux_le_lem_7591 {σ : Type} (y : σ → Ω) : adjoin k (aux_sym_138 y) ≤ adjoin k (Set.range y) := by
  rw [adjoin_le_iff]
  rintro _ ⟨i, j, rfl⟩
  exact div_mem (subset_adjoin _ _ ⟨i, rfl⟩) (subset_adjoin _ _ ⟨j, rfl⟩)
theorem AuxNs6385.aux_lem_40 [IsAlgClosed Ω] {ι : Type} [Fintype ι] {s : Set Ω} {y : ι → Ω} {m : ℕ}
    {C : MvPolynomial (Fin (m + 1) × ι) Ω} (h : AuxNs6385 (aux_decl_91 k s) y m C) {α} (h1 : C.coeff α = 1) (E : IntermediateField k Ω)
    (hs : s ⊆ E) (hy : aux_sym_138 y ⊆ E) (β) : C.coeff β ∈ E := by
  refine aux_mem_lem_2754 E ?_ fun φ hφ => ?_
  · have := aux_iff_lem_1047.1 (aux_le_lem_10366 hs (h.aux_sym_208 β))
    rwa [adjoin_self] at this
  obtain ⟨t, ht, e1⟩ := ne_zero_of_alg_hom_lem_15 (φ : Ω →ₐ[k] Ω) y fun a ha => hφ a (hy ha)
  have e2 : φ ∘ y = t • y := e1
  exact (h.aux_decl_66 h1 φ (iff_of_alg_hom_lem_5 φ (congrArg (aux_decl_91 k) (aux_eq_lem_13193 φ fun a ha => hφ a (hs ha))))).2 (e2 ▸ of_intermediate_field_lem_23 _ _ ht) β

theorem ne_zero_of_alg_hom_finset_lem (S : aux_sym_10109 k) {y : S.ι → Ω} (hy : S.AuxStruct27 y) (φ : S.aux_sym_4696 y →ₐ[k] Ω)
    (hφ : ∀ i, φ ⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩ = S.aux_sym_387 y i) (s : Finset Ω) (hs : ↑s ⊆ (adjoin k (aux_sym_138 y) : Set Ω))
    (hst : ∀ a : S.aux_sym_4696 y, (a : Ω) ∈ s → IsAlgebraic (adjoin k (s : Set Ω)) (φ a)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ q ≠ 0 ∧ Q.D ≤ aux_sym_407 k (Sum.elim y q) ∧ aux_sym_79 k (s : Set Ω) + 1 = Q.T.n ∧
      aux_sym_79 k (aux_sym_138 q) + 1 = Q.T.n ∧ ∀ a ∈ aux_sym_138 q, IsAlgebraic (adjoin k (s : Set Ω)) a := by
  obtain ⟨K, _, _, _, _, _, -⟩ := aux_lem_20466 k Ω
  have j : Ω →ₐ[k] K := IsScalarTower.toAlgHom k Ω K
  have hY : S.AuxStruct27 (j ∘ y) := (of_alg_hom_lem_110 j y).trans hy
  have h_step_46316 : aevalDef_29 S (j ∘ y) := fun m P _ => by rw [← hY]; rfl
  obtain ⟨τ, hτ⟩ := D.aux_decl_416 (hY.trans ((S.aux_iff_lem_1917 hY.ge).2 hY).symm)
  have h_step_2314 : (τ : _ →ₐ[k] _).comp (j.comp (S.aux_sym_4696 y).val) = j.comp φ := by
    refine adjoin_algHom_ext k ?_
    rintro _ ⟨i, rfl⟩
    have := congrFun hτ i
    rw [aux_sym_2216] at this
    exact this.trans (congrArg j (hφ i).symm)
  have hfin : (j '' s).Finite := s.finite_toSet.image _
  have hsy : j '' s ⊆ adjoin k (aux_sym_138 (j ∘ y)) := by
    rw [eq_of_alg_hom_lem_175, ← adjoin_map]
    exact Set.image_mono hs
  have h_step_52148 : aux_decl_91 k (τ '' (j '' s)) = aux_decl_91 k (j '' s) := by
    refine aux_eq_lem_10416 hfin ?_ (aux_sym_1426 (τ : K →ₐ[k] K) (j '' s)).ge
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have e1 : τ (j a) = j (φ ⟨a, aux_le_lem_7591 y (hs ha)⟩) := AlgHom.congr_fun h_step_2314 ⟨a, aux_le_lem_7591 y (hs ha)⟩
    rw [e1]
    exact (iff_of_alg_hom_lem_30 j _ _).2 (aux_iff_lem_1047.2 (hst _ ha))
  obtain ⟨m, hm⟩ := aux_eq_lem_6287 (k := aux_decl_91 k (j '' s)) (aux_lem_6727 (j ∘ y))
  obtain ⟨C, α, hC, h1, -⟩ := mvpoly_coeff_eq_lem_64 (ne_zero_of_aeval_lem_2 S h_step_46316) hm
  let c : C.support → K := fun β => C.coeff β
  have h_step_52055 : ∀ β, C.coeff β ∈ adjoin k (aux_sym_138 (j ∘ y)) :=
    hC.aux_lem_40 h1 _ hsy (subset_adjoin _ _)
  have hcc : ∀ β, C.coeff β ∈ adjoin k (Set.range c) := fun β => by
    by_cases hβ : β ∈ C.support
    · exact subset_adjoin _ _ ⟨⟨β, hβ⟩, rfl⟩
    · rw [notMem_support_iff.1 hβ]
      exact zero_mem _
  have aux_sym_6778 : aux_sym_79 k (j '' s) ≤ aux_sym_79 k (Set.range c) := by
    have h2 := le_of_coeff_lem_6 (by rintro rfl; simp at h1) hcc hC.aux_sym_7754
    have h3 : aux_sym_79 k (j '' s ∪ aux_sym_138 (j ∘ y)) ≤ aux_sym_79 k (Set.range c ∪ aux_sym_138 (j ∘ y)) :=
      aux_le_lem_9815 ((Set.union_subset (fun a ha => aux_iff_lem_1047.2 (of_intermediate_field_lem_22 (hsy ha))) aux_subset_lem_57).trans
        (aux_le_lem_10366 Set.subset_union_right))
    rw [aux_eq_lem_11110, aux_eq_lem_11110, ← aux_eq_lem_15654, hm] at h3
    exact (Cardinal.add_nat_le_add_nat_iff m).1 (h3.trans (add_le_add le_rfl h2))
  have hsub : Set.range c ⊆ aux_decl_91 k (j '' s) := by
    rintro _ ⟨β, rfl⟩
    exact hC.aux_sym_208 _
  have h_step_21786 := aux_eq_lem_10416 hfin hsub aux_sym_6778
  obtain ⟨Q, q', aux_sym_8407, -, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226⟩ := aux_sym_216 S h_step_46316 τ one_ne_zero (by rw [one_smul, hτ]) (m := m)
    (e := fun β : C.support => (β : _ →₀ ℕ)) Subtype.val_injective c ⟨⟨α, mem_support_iff.2 (by simp [h1])⟩, h1⟩
    (fun β => by rw [h_step_21786]; exact (iff_of_alg_hom_lem_5 τ h_step_52148 _).2 (hC.aux_sym_208 _)) (by rw [h_step_21786, hm])
    (by rw [h_step_21786, coeff_eq_of_mvpoly_finset_lem C _ subset_rfl]; exact hC)
  have hq : ∀ i, ∃ a, j a = q' i := fun i => by
    have : adjoin k (Set.range c) ≤ (adjoin k (aux_sym_138 y)).map j := by
      rw [adjoin_map, ← eq_of_alg_hom_lem_175, adjoin_le_iff]
      rintro _ ⟨β, rfl⟩
      exact h_step_52055 _
    obtain ⟨a, -, ha⟩ := this (aux_sym_4226 i)
    exact ⟨a, ha⟩
  choose q hq using hq
  obtain rfl : q' = j ∘ q := (funext hq).symm
  have hn := eq_of_aeval_lem_6 Q.T aux_sym_9087
  have h0 := ne_zero_of_aeval_lem_2 Q.T aux_sym_9087
  refine ⟨Q, q, aux_sym_8407, ?_, ?_, ?_, ?_, fun a ha => ?_⟩
  · rintro rfl
    exact h0 (funext fun i => by simp)
  · rw [aux_sym_5404, eq_of_alg_hom_lem_279]
    exact aux_le_lem_6885 y q
  · rw [← hn, ← aux_sym_1426 j, le_antisymm aux_sym_6778 (aux_le_lem_9815 hsub), aux_sym_79, aux_sym_79, aux_sym_7089]
  · rw [← hn, eq_of_alg_hom_lem_175, aux_sym_1426]
  · rw [← aux_iff_lem_1047, ← iff_of_alg_hom_lem_30 j, ← h_step_21786, aux_iff_lem_1047, ← aux_sym_7089]
    exact of_intermediate_field_lem_22 (subset_adjoin _ _ (by rw [eq_of_alg_hom_lem_175]; exact ⟨a, ha, rfl⟩))

theorem intermediate_field_mvpoly_ne_zero_lem_3 [IsAlgClosed Ω] {ι : Type} [Fintype ι] (β m : ℕ) : ∃ B, ∀ (E : IntermediateField k Ω) (w : ι → Ω), w ≠ 0 →
    aux_sym_79 E (aux_sym_138 w) = m → (∀ a ∈ E ⊔ adjoin k (aux_sym_138 w), IsAlgebraic E a → a ∈ E) →
    (∀ e, Module.rank E (Submodule.span E {a | ∃ P : MvPolynomial ι k, P.IsHomogeneous e ∧ a = aeval w P}) ≤
      ((β * e + m).choose m : ℕ)) → ∃ (C : MvPolynomial (Fin (m + 1) × ι) Ω) (α : _), C.totalDegree ≤ B ∧ C.coeff α = 1 ∧
        Irreducible C ∧ AuxNs6466 w C ∧ ∀ γ, C.coeff γ ∈ E := by
  obtain ⟨B, hB⟩ := intermediate_field_mvpoly_ne_zero_lem_2 (k := k) (Ω := Ω) (ι := ι) β m
  refine ⟨B, fun E w hw hm aux_sym_446 hb => ?_⟩
  obtain ⟨P, p1, p2, aux_sym_838, aux_sym_2364⟩ := hB E w hw hb
  obtain ⟨C, α, hC, h1, hd⟩ := mvpoly_coeff_eq_lem_64 (Ψ := aux_decl_91 k (E : Set Ω)) (m := m) hw (by rw [aux_eq_lem_15654, adjoin_self, hm])
  refine ⟨C, α, (totalDegree_le_of_dvd_of_isDomain (hd P (fun γ => aux_subset_lem_57 (aux_sym_838 γ)) aux_sym_2364) p1).trans p2, h1, ?_, hC.aux_sym_7754,
    fun γ => aux_sym_446 _ (hC.aux_lem_40 h1 _ (fun a ha => (le_sup_left : E ≤ _) ha)
      (fun a ha => (le_sup_right : _ ≤ E ⊔ _) (subset_adjoin k _ ha)) γ) ?_⟩
  · obtain ⟨C₀, h₀, rfl⟩ := hC
    exact alg_hom_of_mvpoly_lem_2 h₀.1
  · have := aux_iff_lem_1047.1 (hC.aux_sym_208 γ)
    rwa [adjoin_self] at this

omit [IsAlgClosed k] [CharZero k] in
theorem aux_eq_lem_13824 {σ : Type} {y : σ → Ω} {i : σ} (h : y i = 1) : aux_sym_79 k (Set.range y) = aux_sym_79 k (aux_sym_138 y) := by
  rw [aux_sym_79, aux_sym_79, le_antisymm (aux_le_lem_7591 y) (adjoin.mono k _ _ ?_)]
  rintro _ ⟨j, rfl⟩
  exact ⟨j, i, by simp [h]⟩
omit [IsAlgClosed k] [CharZero k] in
theorem aeval_of_mvpoly_lem_66 {K σ σ' : Type} [Field K] [Algebra k K] {x : σ → Ω} {x' : σ → K} (h : aux_sym_407 k x ≤ aux_sym_407 k x')
    (f : σ' → MvPolynomial σ k) : aux_sym_407 k (fun i => aeval x (f i)) ≤ aux_sym_407 k fun i => aeval x' (f i) := fun P hP => by
  have := @h (bind₁ f P)
  simp only [aux_sym_407, RingHom.mem_ker, aeval_bind₁] at this hP ⊢
  exact this hP
omit [IsAlgClosed k] [CharZero k] in
theorem aux_mem_lem_39 {A : Type} {e : ν → (A →₀ ℕ)} (he : e.Injective) {c : ν → Ω} {E : IntermediateField k Ω} (h : ∀ i, c i ∈ E)
    (α) : (aux_sym_198 e c).coeff α ∈ E := by
  by_cases hα : α ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hα
    rw [(coeff_lem_61 he c).1]
    exact h i
  · rw [(coeff_lem_61 he c).2 α hα]
    exact zero_mem _

theorem aux_sym_7261 {A K : Type} [Field K] {e : ν → (A →₀ ℕ)} (he : e.Injective) {c : ν → K}
    {c' : ν → Ω} (h : ∀ γ, c' γ ≠ 0) : (aux_sym_198 e c).totalDegree ≤ (aux_sym_198 e c').totalDegree := by
  refine Finset.sup_mono fun α hα => ?_
  obtain ⟨γ, rfl⟩ : α ∈ Set.range e := by
    by_contra h0
    exact mem_support_iff.1 hα ((coeff_lem_61 he c).2 α h0)
  exact mem_support_iff.2 ((coeff_lem_61 he c').1 γ ▸ h γ)

theorem aux_lem_19823 [IsAlgClosed Ω] (S : aux_sym_10109 k) {y : S.ι → Ω} (hy : aevalDef_29 S y) (τ : Ω ≃ₐ[k] Ω) {l : Ω} (hl : l ≠ 0)
    (hτ : τ ∘ y = l • S.aux_sym_387 y) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)} (he : e.Injective) (c : ν → Ω) (h1 : ∃ i, c i = 1)
    (hi : Irreducible (aux_sym_198 e c)) (aux_sym_6589 : AuxNs6466 y (aux_sym_198 e c))
    (hm : (m : Cardinal) ≤ aux_sym_79 (adjoin k (Set.range c ∪ Set.range (τ ∘ c))) (aux_sym_138 y)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ Q.m = m ∧ Q.D = mvpolyIdealRingHomDef_24 k y q ∧ aevalDef_29 Q.T q ∧
      adjoin k (aux_sym_138 q) = adjoin k (Set.range c) ∧ ∀ i, q i ∈ adjoin k (Set.range c) := by
  have hy0 := ne_zero_of_aeval_lem_2 S hy
  rw [← aux_eq_lem_15654] at hm
  have hle : aux_decl_91 k (Set.range c) ≤ aux_decl_91 k (Set.range c ∪ Set.range (τ ∘ c)) := aux_le_lem_10366 Set.subset_union_left
  obtain ⟨hC, hm₁⟩ := eq_of_coeff_lem_5 (Ψ := aux_decl_91 k (Set.range c)) hy0 hi (aux_mem_lem_39 he fun i => aux_subset_lem_57 ⟨i, rfl⟩) aux_sym_6589 (hm.trans (le_of_intermediate_field_lem_9 hle _))
  have e1 : ∀ Ψ : IntermediateField k Ω, aux_sym_79 Ψ (aux_sym_138 (τ ∘ y)) = aux_sym_79 Ψ (aux_sym_138 y) := fun Ψ => by
    rw [hτ, aux_lem_31831 _ hl]
    exact (aeval_ne_zero_lem_26 Ψ (aux_lem_6539 S hy) hy0).2
  have e2 : map (τ : Ω →+* Ω) (aux_sym_198 e c) = aux_sym_198 e (τ ∘ c) := aux_lem_3786 _ _ _
  obtain ⟨hC', hm₂⟩ := eq_of_coeff_lem_5 (Ψ := aux_decl_91 k (Set.range c ∪ Set.range (τ ∘ c))) (y := τ ∘ y) (C := aux_sym_198 e (τ ∘ c))
    (fun h => hy0 (funext fun i => by simpa using congrFun h i))
    (e2 ▸ (MulEquiv.irreducible_iff (mapEquiv _ τ.toRingEquiv)).2 hi) (aux_mem_lem_39 he fun i => aux_subset_lem_57 (.inr ⟨i, rfl⟩))
    (e2 ▸ (iff_of_mvpoly_ring_hom_lem_6 (τ : Ω →+* Ω) y _).2 aux_sym_6589) (by rwa [e1])
  obtain ⟨i, hi1⟩ := h1
  refine aux_sym_216 S hy τ hl hτ he c ⟨i, hi1⟩ (fun j => ?_) hm₁ hC
  have := coeff_of_intermediate_field_lem_2 hle hC' (by rw [e1, hm₁]) hm₂ (α := e i) (by simp [(coeff_lem_61 he _).1, hi1]) (e j)
  rw [(coeff_lem_61 he _).1] at this
  exact aux_le_lem_2695 (s := aux_decl_91 k (Set.range c)) subset_rfl (aux_iff_lem_1047.2 (by rwa [adjoin_self]))

theorem mvpoly_aeval_ne_zero_of_alg_hom_lem [IsAlgClosed Ω] (S : aux_sym_10109 k) {b : ℕ} (hb : 0 < b) {y : S.ι → Ω} (hy : aevalDef_29 S y) (τ : Ω ≃ₐ[k] Ω) {l : Ω}
    (hl : l ≠ 0) (hτ : τ ∘ y = l • fun i => aeval y (auxDef_7782 S b i)) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)}
    (he : e.Injective) (c : ν → Ω) (h1 : ∃ i, c i = 1) (hi : Irreducible (aux_sym_198 e c)) (aux_sym_6589 : AuxNs6466 y (aux_sym_198 e c))
    (hm : (m : Cardinal) ≤ aux_sym_79 (adjoin k (Set.range c ∪ Set.range (τ ∘ c))) (aux_sym_138 y)) :
    ∃ (Q : Quot S) (P : Q.T.ι → MvPolynomial ν k) (i : Q.T.ι), Q.m = m ∧ aeval c (P i) ≠ 0 ∧
      Q.D ≤ aux_sym_407 k (Sum.elim y fun j => aeval c (P j)) := by
  obtain ⟨Q, q, -, aux_sym_6691, aux_sym_5404, aux_sym_9087, -, aux_sym_4226⟩ := aux_lem_19823 (auxDef_6563 S b hb) hy τ hl hτ he c h1 hi aux_sym_6589 hm
  obtain ⟨P, t, ht, hP⟩ := aux_lem_31946 aux_sym_4226
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne_zero_of_aeval_lem_2 _ aux_sym_9087)
  have h2 := Q.scale _ _ _ 1 t (aux_sym_5404.trans_le (aux_le_lem_6885 _ _))
  erw [one_smul, hP] at h2
  exact ⟨auxDef_11164 S b hb Q, P, i, aux_sym_6691, fun h0 => mul_ne_zero ht hi ((congrFun hP i).trans h0), h2⟩

section aux_sym_6342
variable {K : Type} [Field K] [Algebra k K] {S : aux_sym_10109 k} {v v' : ℕ → S.ι → Ω} {c c' : ℕ → ν → Ω} {s : Set ℕ}
  {y y' : S.ι → K} {a a' : ν → K}
  (aux_sym_3246 : ∀ g : MvPolynomial ((S.ι ⊕ ν) ⊕ S.ι ⊕ ν) k, aeval (Sum.elim (Sum.elim y a) (Sum.elim y' a')) g = 0 ↔
    ∀ u ∈ s, aeval (Sum.elim (Sum.elim (v u) (c u)) (Sum.elim (v' u) (c' u))) g = 0)
include aux_sym_3246
omit [IsAlgClosed k] [CharZero k]

omit [Fintype ν] in
theorem aeval_iff_lem_8 (P : S.R) : aeval y P = 0 ↔ ∀ u ∈ s, aeval (v u) P = 0 := by
  simpa [aeval_rename, Function.comp_def] using aux_sym_3246 (rename (Sum.inl ∘ Sum.inl) P)

omit [Fintype ν] in
theorem aeval_eq_lem_20 (G : S.ι → S.R) (i j : S.ι) (h : ∀ u ∈ s, v' u i * aeval (v u) (G j) = aeval (v u) (G i)) :
    y' i * aeval y (G j) = aeval y (G i) := by
  have := aux_sym_3246 (X (.inr (.inl i)) * rename (Sum.inl ∘ Sum.inl) (G j) - rename (Sum.inl ∘ Sum.inl) (G i))
  simp only [map_sub, map_mul, aeval_X, aeval_rename, Function.comp_def, Sum.elim_inl, Sum.elim_inr, sub_eq_zero] at this
  exact this.2 h

omit [Fintype ν] in
theorem aux_eq_lem_9204 {i : S.ι} {α : ν} (h : ∀ u ∈ s, v u i = 1 ∧ c u α = 1) : y i = 1 ∧ a α = 1 := by
  have h1 := aux_sym_3246 (X (.inl (.inl i)) - 1)
  have h2 := aux_sym_3246 (X (.inl (.inr α)) - 1)
  simp only [map_sub, map_one, aeval_X, Sum.elim_inl, Sum.elim_inr, sub_eq_zero] at h1 h2
  exact ⟨h1.2 fun u hu => (h u hu).1, h2.2 fun u hu => (h u hu).2⟩

theorem aux_lem_31542 {A : Type} (e : ν → (A × S.ι →₀ ℕ)) (h : ∀ u ∈ s, AuxNs6466 (v u) (aux_sym_198 e (c u))) : AuxNs6466 y (aux_sym_198 e a) := by
  have := (mvpoly_alg_hom_iff_lem_6 _ (fun i => X (.inl (.inl i))) (aux_sym_198 e fun γ => X (.inl (.inr γ)))).2 fun γ =>
    (aux_sym_3246 _).2 fun u hu => (mvpoly_alg_hom_iff_lem_6 _ _ _).1 (by simpa [aux_lem_3786, Function.comp_def] using h u hu) γ
  simpa [aux_lem_3786, Function.comp_def] using this

theorem aux_le_lem_10695 {m : Cardinal} (h : ∀ u ∈ s, m ≤ aux_sym_79 (adjoin k (Set.range (c u) ∪ Set.range (c' u))) (Set.range (v u))) :
    m ≤ aux_sym_79 (adjoin k (Set.range a ∪ Set.range a')) (Set.range y) := by
  obtain ⟨g, hg, H⟩ := aux_le_lem_5547 (k := k) (Ω := Ω) (Sum.elim (Sum.elim y a) (Sum.elim y' a')) (Set.range (Sum.inl ∘ Sum.inl))
    (Set.range (Sum.inl ∘ Sum.inr) ∪ Set.range (Sum.inr ∘ Sum.inr))
  have h0 := mt (aux_sym_3246 g).2 hg
  push Not at h0
  obtain ⟨u, hu, hgu⟩ := h0
  have H' := H _ (fun P hP => (aux_sym_3246 P).1 hP u hu) hgu
  rw [Set.image_union, Set.image_union, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp,
    ← Set.range_comp, ← Set.range_comp] at H'
  exact (h u hu).trans H'

omit [Fintype ν] in
theorem aeval_le_of_mvpoly_lem_20 {σ : Type} (P : σ → MvPolynomial ν k) {u} (hu : u ∈ s) :
    aux_sym_407 k (Sum.elim y fun j => aeval a (P j)) ≤ aux_sym_407 k (Sum.elim (v u) fun j => aeval (c u) (P j)) ∧ aux_sym_407 k a ≤ aux_sym_407 k (c u) := by
  have h0 : aux_sym_407 k _ ≤ aux_sym_407 k _ := fun P hP => (aux_sym_3246 P).1 hP u hu
  refine ⟨?_, by simpa using aeval_of_mvpoly_lem_66 h0 fun γ => X (.inl (.inr γ))⟩
  convert aeval_of_mvpoly_lem_66 h0 (Sum.elim (fun i => X (.inl (.inl i))) fun j => rename (Sum.inl ∘ Sum.inr) (P j)) using 2 <;>
    ext (a | a) <;> simp [aeval_rename, Function.comp_def]
end aux_sym_6342

theorem ne_zero_of_intermediate_field_aeval_lem [IsAlgClosed Ω] (S : aux_sym_10109 k) (w : ℕ → S.ι → Ω) (hw : ∀ u, S.aux_sym_7508 (w u) ∧ w u ≠ 0 ∧ S.aux_sym_387 (w (u + 1)) = w u)
    (h_step_30039 : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → AuxNs3220 {u | aeval (w u) P = 0})
    {s : Set ℕ} (hs : ¬ AuxNs3220 s) (E : ℕ → IntermediateField k Ω) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)} (he : e.Injective)
    (c : ℕ → ν → Ω) (i₀ : S.ι) (α : ν) (h : ∀ u ∈ s, aux_sym_79 (E u) (aux_sym_138 (w u)) = m ∧ w u i₀ ≠ 0 ∧ c u α = 1 ∧
      (∀ γ, c u γ ∈ E u ∧ c u γ ≠ 0) ∧ Irreducible (aux_sym_198 e (c u)) ∧ AuxNs6466 (w u) (aux_sym_198 e (c u)))
    (hle : ∀ b, AuxNs3220 {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}) :
    ∃ (Q : Quot S) (s' : Set ℕ), Q.m = m ∧ s' ⊆ s ∧ ¬ AuxNs3220 s' ∧ ∀ u ∈ s', ∃ q : Q.T.ι → Ω, q ≠ 0 ∧
      Q.D ≤ aux_sym_407 k (Sum.elim (w u) q) ∧ aux_sym_138 q ⊆ E u := by
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : ℕ → S.ι → Ω, ∀ u, v u = (w u i₀)⁻¹ • w u := ⟨_, fun _ => rfl⟩
  obtain ⟨b, s', K, _, _, _, z, z', hb, hs', hz, aux_sym_2720, hnl⟩ :=
    aux_le_lem_6441 (k := k) (fun u => Sum.elim (v u) (c u)) hs _ hle
  obtain ⟨y, a, rfl⟩ : ∃ y a, z = Sum.elim y a := ⟨_, _, (Sum.elim_comp_inl_inr z).symm⟩
  obtain ⟨y', a', rfl⟩ : ∃ y a, z' = Sum.elim y a := ⟨_, _, (Sum.elim_comp_inl_inr z').symm⟩
  have aux_sym_3246 : ∀ g : MvPolynomial ((S.ι ⊕ ν) ⊕ S.ι ⊕ ν) k, aeval (Sum.elim (Sum.elim y a) (Sum.elim y' a')) g = 0 ↔
      ∀ u ∈ s', aeval (Sum.elim (Sum.elim (v (u + b)) (c (u + b))) (Sum.elim (v u) (c u))) g = 0 := fun g =>
    ⟨fun hg u hu => (aux_sym_2720 u hu).2.2.2 hg, fun hg => by_contra fun h0 => hs' ((hnl g h0).mono fun u hu => ⟨hu, hg u hu⟩)⟩
  have hh := fun u hu => h (u + b) (aux_sym_2720 u hu).2.1
  have hh' := fun u hu => h u (aux_sym_2720 u hu).1
  have hwv : ∀ u ∈ s', w (u + b) i₀ • v (u + b) = w (u + b) := fun u hu => by
    rw [aux_sym_6589, smul_smul, mul_inv_cancel₀ (hh u hu).2.1, one_smul]
  have hv1 : ∀ u ∈ s', v (u + b) i₀ = 1 := fun u hu => by
    rw [aux_sym_6589]
    exact inv_mul_cancel₀ (hh u hu).2.1
  obtain ⟨u₀, h_step_22970⟩ : s'.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hs' (h ▸ AuxNs3220.aux_lem_565 Set.finite_empty)
  obtain ⟨τ, hτ⟩ := D.aux_decl_416 hz
  have h_step_41015 : τ ∘ y = y' := congrArg (· ∘ Sum.inl) hτ
  have h_step_1968 : τ ∘ a = a' := congrArg (· ∘ Sum.inr) hτ
  have hy : aevalDef_29 S y := fun n P hP => by
    rw [aeval_iff_lem_8 aux_sym_3246]
    refine ⟨fun hI u _ => aux_sym_6589 _ ▸ aux_lem_9020 _ _ n P hP ((hw _).1 hI), fun h0 => by_contra fun hI => ?_⟩
    refine hs' (((aux_iff_lem_1455 _ b).2 (h_step_30039 n P hP hI)).mono fun u hu => ?_)
    have h2 := aux_lem_9020 (Ψ := k) _ (w (u + b) i₀) n P hP (h0 u hu)
    rwa [hwv u hu] at h2
  have hwb : ∀ n u, S.aux_sym_387^[n] (w (u + n)) = w u := fun n u => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, ← add_assoc, (hw _).2.2, ih]
  have hG : ∀ u i, aeval (v (u + b)) (auxDef_7782 S b i) = (w (u + b) i₀)⁻¹ ^ S.d ^ b * w u i := fun u i => by
    rw [aux_sym_6589, ← hwb b u, ← aeval_eq_lem_30]
    exact aeval_eq_of_mvpoly_lem_125 (aux_lem_11763 S b i) _ _
  have hl : aeval y (auxDef_7782 S b i₀) ≠ 0 := fun h0 =>
    mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hh u₀ h_step_22970).2.1)) (hh' u₀ h_step_22970).2.1
      ((hG u₀ i₀).symm.trans ((aeval_iff_lem_8 aux_sym_3246 _).1 h0 u₀ h_step_22970))
  obtain ⟨aux_sym_2778, a1⟩ := aux_eq_lem_9204 aux_sym_3246 fun u hu => ⟨hv1 u hu, (hh u hu).2.2.1⟩
  have h1 : τ ∘ y = (aeval y (auxDef_7782 S b i₀))⁻¹ • fun i => aeval y (auxDef_7782 S b i) := by
    rw [h_step_41015]
    funext i
    refine (eq_inv_mul_iff_mul_eq₀ hl).2 ((mul_comm _ _).trans (aeval_eq_lem_20 aux_sym_3246 _ i i₀ fun u hu => ?_))
    have := (hh' u hu).2.1
    rw [hG, hG, aux_sym_6589, Pi.smul_apply, smul_eq_mul]
    field_simp
  have h2 : (m : Cardinal) ≤ aux_sym_79 (adjoin k (Set.range a ∪ Set.range (τ ∘ a))) (aux_sym_138 y) := by
    rw [h_step_1968, ← aux_eq_lem_13824 aux_sym_2778]
    refine aux_le_lem_10695 aux_sym_3246 fun u hu => ?_
    rw [aux_eq_lem_13824 (hv1 u hu), aux_sym_6589, aux_lem_31831 _ (inv_ne_zero (hh u hu).2.1), ← (hh u hu).1]
    refine le_of_intermediate_field_lem_9 (adjoin_le_iff.2 ?_) _
    rintro _ (⟨γ, rfl⟩ | ⟨γ, rfl⟩)
    · exact ((hh u hu).2.2.2.1 γ).1
    · exact not_not.1 (fun hn => (aux_sym_2720 u hu).2.2.1 ⟨(aux_sym_2720 u hu).1, (aux_sym_2720 u hu).2.1, hn⟩) ((hh' u hu).2.2.2.1 γ).1
  obtain ⟨Q, P, i, aux_sym_6691, hi, hD⟩ := mvpoly_aeval_ne_zero_of_alg_hom_lem S hb hy τ (inv_ne_zero hl) h1 he a ⟨α, a1⟩
    (of_mvpoly_lem_65 he (aeval_le_of_mvpoly_lem_20 aux_sym_3246 X h_step_22970).2
      (aux_sym_7261 he fun γ => ((hh u₀ h_step_22970).2.2.2.1 γ).2) (hh u₀ h_step_22970).2.2.2.2.1)
    (aux_lem_31542 aux_sym_3246 e fun u hu => aux_sym_6589 _ ▸ aux_lem_30976 (hh u hu).2.2.2.2.2 _) h2
  refine ⟨Q, {n | ∃ u ∈ s', n = u + b ∧ aeval (c n) (P i) ≠ 0}, aux_sym_6691, ?_, fun h0 => ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl, -⟩
    exact (aux_sym_2720 u hu).2.1
  · refine hs' ((((aux_iff_lem_1455 _ b).2 h0).aux_lem_9 (hnl (rename (Sum.inl ∘ Sum.inr) (P i)) fun h0 =>
      hi ((aeval_rename (Sum.inl ∘ Sum.inr) (Sum.elim (Sum.elim y a) (Sum.elim y' a')) _).symm.trans h0))).mono fun u hu => ?_)
    by_cases h1 : aeval (c (u + b)) (P i) = 0
    · exact .inr ⟨hu, (aeval_rename _ _ _).trans h1⟩
    · exact .inl ⟨u, hu, rfl, h1⟩
  rintro _ ⟨u, hu, rfl, h1⟩
  refine ⟨fun j => aeval (c (u + b)) (P j), fun h0 => h1 (congrFun h0 i), ?_, ?_⟩
  · have h4 := Q.scale Ω _ _ (w (u + b) i₀) 1 (hD.trans (aeval_le_of_mvpoly_lem_20 aux_sym_3246 P hu).1)
    rwa [hwv u hu, one_smul] at h4
  · have h2 : ∀ j, aeval (c (u + b)) (P j) ∈ E (u + b) := fun j => by
      rw [aeval_eq_of_intermediate_field_mvpoly_lem_2 (E (u + b)) (fun γ => ⟨_, ((hh u hu).2.2.2.1 γ).1⟩)]
      exact Subtype.prop _
    rintro _ ⟨j, j', rfl⟩
    exact div_mem (h2 j) (h2 j')

theorem ne_zero_of_intermediate_field_submodule_lem [IsAlgClosed Ω] (S : aux_sym_10109 k) (w : ℕ → S.ι → Ω)
    (hw : ∀ u, S.aux_sym_7508 (w u) ∧ w u ≠ 0 ∧ S.aux_sym_387 (w (u + 1)) = w u)
    (h_step_30039 : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → AuxNs3220 {u | aeval (w u) P = 0})
    (s : Set ℕ) (hs : ¬ AuxNs3220 s) (E : ℕ → IntermediateField k Ω) (m β : ℕ)
    (aux_sym_6778 : ∀ u ∈ s, aux_sym_79 (E u) (aux_sym_138 (w u)) = m)
    (aux_sym_446 : ∀ u ∈ s, ∀ a ∈ E u ⊔ adjoin k (aux_sym_138 (w u)), IsAlgebraic (E u) a → a ∈ E u)
    (hb : ∀ u ∈ s, ∀ e, Module.rank (E u) (Submodule.span (E u)
      {a | ∃ P : S.R, P.IsHomogeneous e ∧ a = aeval (w u) P}) ≤ ((β * e + m).choose m : ℕ))
    (hle : ∀ b, AuxNs3220 {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}) :
    ∃ (Q : Quot S) (s' : Set ℕ), Q.m = m ∧ s' ⊆ s ∧ ¬ AuxNs3220 s' ∧ ∀ u ∈ s', ∃ q : Q.T.ι → Ω, q ≠ 0 ∧
      Q.D ≤ aux_sym_407 k (Sum.elim (w u) q) ∧ (∀ a ∈ aux_sym_138 q, IsAlgebraic (E u) a) ∧ (S.AuxStruct27 (w u) → aux_sym_138 q ⊆ E u) := by
  classical
  obtain ⟨B, hB⟩ := intermediate_field_mvpoly_ne_zero_lem_3 (k := k) (Ω := Ω) (ι := S.ι) β m
  let M := (Finsupp.finite_of_degree_le (σ := Fin (m + 1) × S.ι) B).toFinset
  obtain ⟨⟨t, α, i₀⟩, hs₁⟩ := aux_mem_lem_2357 (F := M.powerset × M × S.ι) hs (fun u v => w u v.2.2 ≠ 0 ∧
      ∃ C : MvPolynomial (Fin (m + 1) × S.ι) Ω, C.support = v.1 ∧ C.coeff v.2.1 = 1 ∧ Irreducible C ∧ AuxNs6466 (w u) C ∧
        ∀ γ, C.coeff γ ∈ E u) fun u hu => by
    obtain ⟨C, α, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := hB (E u) (w u) (hw u).2.1 (aux_sym_6778 u hu) (aux_sym_446 u hu) (hb u hu)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hw u).2.1
    have hM : C.support ⊆ M := fun γ hγ => by
      simpa [M] using! (le_totalDegree hγ).trans a1
    exact ⟨(⟨C.support, Finset.mem_powerset.2 hM⟩, ⟨α, hM (mem_support_iff.2 (by simp [a2]))⟩, i), hi, C, rfl, a2, a3, aux_sym_6438, aux_sym_6135⟩
  set s₁ := {u | u ∈ s ∧ _}
  have hC : ∀ u ∈ s₁, ∃ C : MvPolynomial (Fin (m + 1) × S.ι) Ω, C.support = t ∧ C.coeff α = 1 ∧ Irreducible C ∧
      AuxNs6466 (w u) C ∧ ∀ γ, C.coeff γ ∈ E u := fun u hu => hu.2.2
  choose! C c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 using hC
  obtain ⟨u₀, h_step_22970⟩ : s₁.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hs₁ (h ▸ AuxNs3220.aux_lem_565 Set.finite_empty)
  have hα : (α : _ →₀ ℕ) ∈ t.1 := c1 u₀ h_step_22970 ▸ mem_support_iff.2 (by simp [c2 u₀ h_step_22970])
  have hf : ∀ u ∈ s₁, aux_sym_198 (fun γ : t.1 => (γ : _ →₀ ℕ)) (fun γ => (C u).coeff γ) = C u := fun u hu =>
    coeff_eq_of_mvpoly_finset_lem _ _ (c1 u hu).subset
  obtain ⟨Q, s', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := ne_zero_of_intermediate_field_aeval_lem S w hw h_step_30039 hs₁ E (e := fun γ : t.1 => (γ : _ →₀ ℕ)) Subtype.val_injective
    (fun u γ => (C u).coeff γ) i₀ ⟨α, hα⟩ (fun u hu => ⟨aux_sym_6778 u hu.1, hu.2.1, c2 u hu, fun γ => ⟨aux_sym_4544 u hu _,
      mem_support_iff.1 ((c1 u hu).superset γ.2)⟩, (hf u hu).symm ▸ aux_sym_10146 u hu, (hf u hu).symm ▸ aux_sym_10046 u hu⟩)
    fun b => (hle b).mono fun u hu => ⟨hu.1.1, hu.2.1.1, hu.2.2⟩
  refine ⟨Q, s', aux_sym_8407, fun u hu => (aux_sym_6691 hu).1, aux_sym_5404, fun u hu => ?_⟩
  obtain ⟨q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_sym_9087 u hu
  exact ⟨q, aux_sym_1323, aux_sym_1492, fun a ha => of_intermediate_field_lem_22 (aux_sym_4257 ha), fun _ => aux_sym_4257⟩

end
end aux_sym_10583.AuxNs2392
