import Proofs.ArtinGalois.SemiabelianArtinGaloisNs8

noncomputable section

namespace Arithmetic2.AbelianHeights.Semiabelian

open Function

theorem combinatorics_graph_prop_of_poly_coeff_lem_4 {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω] {x : Ω}
    (q : Polynomial Ω) (hq : q.Monic) (hx : q.eval x = 0)
    (hc : ∀ n, IsIntegral R (q.coeff n)) : IsIntegral R x := by
  have hl : q ∈ Polynomial.lifts (algebraMap (integralClosure R Ω) Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨r, hr, -, hrm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have h : IsIntegral (integralClosure R Ω) x :=
    ⟨r, hrm, by rw [← Polynomial.eval_map, hr]; exact hx⟩
  exact isIntegral_trans x h

theorem combinatorics_graph_prop_lem_1548 {k : Type} [Field k] {u x : ArtinGaloisNs8 k}
    (hx : x ∈ Algebra.adjoin k {u}) : IsIntegral (Algebra.adjoin k {u}) x :=
  isIntegral_algebraMap (R := Algebra.adjoin k {u}) (x := ⟨x, hx⟩)

theorem combinatorics_graph_mem_lem_134 {k : Type} [Field k] {u : ArtinGaloisNs8 k} (hu : u ≠ 0) {b : ArtinGaloisNs8 k}
    (hb : b ∈ Algebra.adjoin k {u⁻¹}) : ∃ j : ℕ, u ^ j * b ∈ Algebra.adjoin k {u} := by
  have hu' : u ∈ Algebra.adjoin k {u} := Algebra.self_mem_adjoin_singleton k u
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hu]; exact one_mem _⟩
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    refine ⟨i + j, ?_⟩
    have e : u ^ (i + j) * (x + y) = u ^ j * (u ^ i * x) + u ^ i * (u ^ j * y) := by ring
    rw [e]
    exact add_mem (mul_mem (pow_mem hu' _) hi) (mul_mem (pow_mem hu' _) hj)
  | mul x y _ _ hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    refine ⟨i + j, ?_⟩
    have e : u ^ (i + j) * (x * y) = (u ^ i * x) * (u ^ j * y) := by ring
    rw [e]
    exact mul_mem hi hj

theorem combinatorics_graph_mem_lem_108 {k : Type} [Field k] {u b : ArtinGaloisNs8 k} {i j : ℕ} (hij : i ≤ j)
    (h : u ^ i * b ∈ Algebra.adjoin k {u}) : u ^ j * b ∈ Algebra.adjoin k {u} := by
  have e : u ^ j * b = u ^ (j - i) * (u ^ i * b) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hij]
  rw [e]
  exact mul_mem (pow_mem (Algebra.self_mem_adjoin_singleton k u) _) h

theorem combinatorics_graph_mem_lem_88 {k : Type} [Field k] {u : ArtinGaloisNs8 k} (hu : u ≠ 0) {z : ArtinGaloisNs8 k}
    (hz : z ∈ valPrimeDef u⁻¹) : ∃ j : ℕ, u ^ j * z ∈ valPrimeDef u := by
  obtain ⟨P, h_step_hyp_1450, hPz⟩ := hz
  set Q := P.map (algebraMap (Algebra.adjoin k {u⁻¹}) (ArtinGaloisNs8 k)) with hQ
  have h_eq_hyp_5318 : Q.Monic := h_step_hyp_1450.map _
  have hQz : Q.eval z = 0 := by rw [hQ, Polynomial.eval_map]; exact hPz
  have hc : ∀ n, ∃ j : ℕ, u ^ j * Q.coeff n ∈ Algebra.adjoin k {u} := by
    intro n
    rw [hQ, Polynomial.coeff_map]
    exact combinatorics_graph_mem_lem_134 hu (P.coeff n).2
  choose detDef_26 core_arithmetic_lt_lem_364 using hc
  refine ⟨(Finset.range (Q.natDegree + 1)).sup detDef_26, ?_⟩
  set J := (Finset.range (Q.natDegree + 1)).sup detDef_26
  have hu' : u ∈ Algebra.adjoin k {u} := Algebra.self_mem_adjoin_singleton k u
  refine combinatorics_graph_prop_of_poly_coeff_lem_4 (Q.scaleRoots (u ^ J)) ((Polynomial.monic_scaleRoots_iff _).2 h_eq_hyp_5318)
    (by rw [Polynomial.scaleRoots_eval_mul, hQz, mul_zero]) ?_
  intro n
  rw [Polynomial.coeff_scaleRoots]
  by_cases hn : n < Q.natDegree
  · have hle : detDef_26 n ≤ J := Finset.le_sup (Finset.mem_range.2 (by omega))
    have h1 := combinatorics_graph_mem_lem_108 hle (core_arithmetic_lt_lem_364 n)
    obtain ⟨m, hm⟩ : ∃ m, Q.natDegree - n = m + 1 := ⟨Q.natDegree - n - 1, by omega⟩
    have e : Q.coeff n * (u ^ J) ^ (Q.natDegree - n) = (u ^ J * Q.coeff n) * (u ^ J) ^ m := by
      rw [hm, pow_succ]; ring
    rw [e]
    exact (combinatorics_graph_prop_lem_1548 h1).mul (combinatorics_graph_prop_lem_1548 (pow_mem (pow_mem hu' _) _))
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero, mul_one]
    rcases Nat.eq_or_lt_of_le (not_lt.1 hn) with h | h
    · rw [← h, h_eq_hyp_5318.coeff_natDegree]; exact isIntegral_one
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]; exact isIntegral_zero

theorem combinatorics_graph_mem_of_prime_lem_24 {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic F Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (E : IntermediateField F Ω)
    (c : Ω) (hc : ∀ σ : Ω ≃ₐ[E] Ω, σ c = c) :
    ∃ i : ℕ, c ^ p ^ i ∈ E ⊓ separableClosure F Ω := by
  classical
  have h_step_hyp_63364 : Algebra.IsAlgebraic E Ω :=
    Algebra.IsAlgebraic.extendScalars (R := F) (algebraMap F E).injective
  have : IsAlgClosure E Ω := ⟨inferInstance, h_step_hyp_63364⟩
  have h_step_hyp_39136 : IsAlgebraic E c := Algebra.IsAlgebraic.isAlgebraic c
  have hsep : (minpoly E c).natSepDegree = 1 := by
    rw [Polynomial.natSepDegree_eq_of_isAlgClosed Ω, Finset.card_eq_one]
    refine ⟨c, ?_⟩
    ext x
    rw [Multiset.mem_toFinset, Finset.mem_singleton, Polynomial.mem_aroots]
    constructor
    · rintro ⟨-, hx⟩
      obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' h_step_hyp_39136 hx
      rw [← hσ]
      exact hc σ
    · intro hx
      rw [hx]
      exact ⟨minpoly.ne_zero h_step_hyp_39136.isIntegral, minpoly.aeval E c⟩
  have hpc : c ∈ perfectClosure E Ω := mem_perfectClosure_iff_natSepDegree_eq_one.2 hsep
  have : CharP E p := (algebraMap E Ω).charP (algebraMap E Ω).injective p
  have : ExpChar E p := ExpChar.prime Fact.out
  obtain ⟨i, y, hy⟩ := (mem_perfectClosure_iff_pow_mem p).1 hpc
  have hi : c ^ p ^ i ∈ E := by rw [← hy]; exact y.2
  have : CharP (separableClosure F Ω) p := RingHom.charP _ (algebraMap _ Ω).injective p
  have : ExpChar (separableClosure F Ω) p := ExpChar.prime Fact.out
  obtain ⟨n, z, hz⟩ := IsPurelyInseparable.pow_mem (F := separableClosure F Ω) (E := Ω) (q := p)
    (x := c ^ p ^ i)
  refine ⟨i + n, ?_, ?_⟩
  · rw [pow_add, pow_mul]
    exact pow_mem hi _
  · rw [pow_add, pow_mul, ← hz]
    exact z.2

theorem poly_sum_eq_of_separable_lem {k' Ω : Type} [Field k'] [Field Ω] [Algebra (RatFunc k') Ω]
    [Algebra (Polynomial k') Ω] [IsScalarTower (Polynomial k') (RatFunc k') Ω]
    (K : IntermediateField (RatFunc k') Ω) [FiniteDimensional (RatFunc k') K]
    [Algebra.IsSeparable (RatFunc k') K] :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → Ω), (∀ x, g x ∈ K ∧ IsIntegral (Polynomial k') (g x)) ∧
      ∀ z ∈ K, IsIntegral (Polynomial k') z →
        ∃ f : ι → Polynomial k', z = ∑ x, algebraMap (Polynomial k') Ω (f x) * g x := by
  classical
  let C := integralClosure (Polynomial k') K
  have hfin : Module.Finite (Polynomial k') C :=
    IsIntegralClosure.finite (Polynomial k') (RatFunc k') K C
  obtain ⟨G, hG⟩ := hfin.fg_top
  have : IsScalarTower (Polynomial k') K Ω := IsScalarTower.of_algebraMap_eq (fun P => by
    rw [IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') K,
      ← IsScalarTower.algebraMap_apply (RatFunc k') K Ω,
      ← IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') Ω])
  have hiff : ∀ z : K, IsIntegral (Polynomial k') (z : Ω) ↔ IsIntegral (Polynomial k') z :=
    fun z => isIntegral_algHom_iff (IsScalarTower.toAlgHom (Polynomial k') K Ω)
      (algebraMap K Ω).injective
  refine ⟨{x // x ∈ G}, Finset.fintypeCoeSort G, fun x => ((x.1 : K) : Ω),
    fun x => ⟨(x.1 : K).2, (hiff _).2 x.1.2⟩, ?_⟩
  intro z h_mem_hyp_3330 hz
  let w : C := ⟨⟨z, h_mem_hyp_3330⟩, (hiff ⟨z, h_mem_hyp_3330⟩).1 hz⟩
  have hw : w ∈ Submodule.span (Polynomial k') (G : Set C) := by rw [hG]; trivial
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hw
  let ρ : C →+* Ω := (algebraMap K Ω).comp (algebraMap C K)
  have hρ : ∀ P, ρ (algebraMap (Polynomial k') C P) = algebraMap (Polynomial k') Ω P := fun P => by
    simp only [ρ, RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply (Polynomial k') C K,
      ← IsScalarTower.algebraMap_apply (Polynomial k') K Ω]
  have hsum : ∑ g ∈ G, algebraMap (Polynomial k') Ω (f g) * ((g : K) : Ω) = z := by
    have := congrArg ρ hf
    rw [map_sum] at this
    simp only [Algebra.smul_def, map_mul, hρ] at this
    exact this
  refine ⟨fun x => f x.1, ?_⟩
  rw [← hsum, ← Finset.sum_coe_sort G]

theorem poly_sum_eq_of_prime_lem_2 (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (s : Set (ArtinGaloisNs8 k)) (hs : s.Finite) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → ArtinGaloisNs8 k),
      (∀ x, g x ∈ valPrimeDef (polynomialRingsDef_42 k) ∧ ∀ σ ∈ schemes_curves_eq_lem_1644 s, σ (g x) = g x) ∧
      ∀ c : ArtinGaloisNs8 k, (∀ σ ∈ schemes_curves_eq_lem_1644 s, σ c = c) →
        (∃ j : ℕ, polynomialRingsDef_42 k ^ j * c ∈ valPrimeDef (polynomialRingsDef_42 k)) →
        ∃ i J : ℕ, ∃ f : ι → Polynomial (algebraicClosure k (ArtinGaloisNs8 k)),
          polynomialRingsDef_42 k ^ J * c ^ p ^ i = ∑ x, (f x).eval₂
            (algebraMap (algebraicClosure k (ArtinGaloisNs8 k)) (ArtinGaloisNs8 k)) (polynomialRingsDef_42 k) * g x := by
  classical
  let k' := algebraicClosure k (ArtinGaloisNs8 k)
  have h_step_hyp_12266 : ∀ c : k', IsAlgebraic k (c : ArtinGaloisNs8 k) := fun c => mem_algebraicClosure_iff.1 c.2
  have h_step_hyp_28400 : ∀ (u : ArtinGaloisNs8 k) (c : k'), (c : ArtinGaloisNs8 k) ∈ valPrimeDef u := fun u c =>
    ((h_step_hyp_12266 c).isIntegral).tower_top
  have abs_exists_of_submodule_lem_2 : Transcendental k (polynomialRingsDef_42 k) := by
    unfold polynomialRingsDef_42
    rw [transcendental_algebraMap_iff (algebraMap (RatFunc k) (ArtinGaloisNs8 k)).injective]
    exact RatFunc.transcendental_X
  have matrix_linear_exists_lem_1318 : polynomialRingsDef_42 k ≠ 0 := abs_exists_of_submodule_lem_2.ne_zero
  have h_le_hyp_7916 : Transcendental k' (polynomialRingsDef_42 k) := fun h => abs_exists_of_submodule_lem_2 (h.restrictScalars k)
  let schemesCurvesDef_408 : Polynomial k' →+* ArtinGaloisNs8 k :=
    Polynomial.eval₂RingHom (algebraMap k' (ArtinGaloisNs8 k)) (polynomialRingsDef_42 k)
  have h_ne_zero_hyp_34 : nonZeroDivisors (Polynomial k') ≤ (nonZeroDivisors (ArtinGaloisNs8 k)).comap schemesCurvesDef_408 := by
    intro P hP
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    have hP' : P ≠ 0 := nonZeroDivisors.ne_zero hP
    intro h0
    exact h_le_hyp_7916 ⟨P, hP', by rw [Polynomial.aeval_def]; exact h0⟩
  let φ : RatFunc k' →+* ArtinGaloisNs8 k := RatFunc.liftRingHom schemesCurvesDef_408 h_ne_zero_hyp_34
  let h_step_hyp_48996 : Algebra (RatFunc k') (ArtinGaloisNs8 k) := φ.toAlgebra
  let iA : Algebra (Polynomial k') (ArtinGaloisNs8 k) :=
    (φ.comp (algebraMap (Polynomial k') (RatFunc k'))).toAlgebra
  have : IsScalarTower (Polynomial k') (RatFunc k') (ArtinGaloisNs8 k) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hA : ∀ P : Polynomial k', algebraMap (Polynomial k') (ArtinGaloisNs8 k) P =
      Polynomial.eval₂ (algebraMap k' (ArtinGaloisNs8 k)) (polynomialRingsDef_42 k) P := fun P =>
    RatFunc.liftRingHom_algebraMap schemesCurvesDef_408 h_ne_zero_hyp_34 P
  have hAC : ∀ c : k', algebraMap (Polynomial k') (ArtinGaloisNs8 k) (Polynomial.C c) = c := fun c => by
    rw [hA, Polynomial.eval₂_C]; rfl
  have h_log_hyp_334 : algebraMap (Polynomial k') (ArtinGaloisNs8 k) Polynomial.X = polynomialRingsDef_42 k := by
    rw [hA, Polynomial.eval₂_X]
  let ψ : RatFunc k →+* RatFunc k' := RatFunc.liftRingHom
    ((algebraMap (Polynomial k') (RatFunc k')).comp (Polynomial.mapRingHom (algebraMap k k'))) (by
      intro P hP
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      have hP' : P ≠ 0 := nonZeroDivisors.ne_zero hP
      rw [RingHom.comp_apply, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
      rw [Polynomial.coe_mapRingHom, Polynomial.map_eq_zero_iff (algebraMap k k').injective]
      exact hP')
  have hcomp : (algebraMap (RatFunc k') (ArtinGaloisNs8 k)).comp ψ =
      (RingHom.id (ArtinGaloisNs8 k)).comp (algebraMap (RatFunc k) (ArtinGaloisNs8 k)) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k))
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, ψ, RatFunc.liftRingHom_algebraMap, Polynomial.coe_mapRingHom,
        Polynomial.map_C, RingHom.id_apply]
      rw [← IsScalarTower.algebraMap_apply, hAC]
      change _ = algebraMap (RatFunc k) (ArtinGaloisNs8 k)
        (algebraMap (Polynomial k) (RatFunc k) (algebraMap k (Polynomial k) a))
      rw [← IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k),
        ← IsScalarTower.algebraMap_apply k (RatFunc k) (ArtinGaloisNs8 k)]
      rfl
    · simp only [RingHom.comp_apply, ψ, RatFunc.liftRingHom_algebraMap, Polynomial.coe_mapRingHom,
        Polynomial.map_X, RingHom.id_apply]
      rw [← IsScalarTower.algebraMap_apply, h_log_hyp_334, RatFunc.algebraMap_X]
      rfl
  have halg : Algebra.IsAlgebraic (RatFunc k') (ArtinGaloisNs8 k) := ⟨fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc k) x).ringHom_of_comp_eq ψ (RingHom.id _)
      ψ.injective hcomp⟩
  have h_eq_hyp_6910 : ∀ σ ∈ schemes_curves_eq_lem_1644 s, ∀ y ∈ insert (polynomialRingsDef_42 k) s ∪ {x | IsAlgebraic k x}, σ y = y :=
    fun σ hσ y hy => by
      have := (mem_fixingSubgroup_iff _).1 hσ y hy
      rwa [AlgEquiv.smul_def] at this
  let E : IntermediateField (RatFunc k') (ArtinGaloisNs8 k) := IntermediateField.adjoin (RatFunc k') s
  have h_step_hyp_59306 : ∀ c : k', (c : ArtinGaloisNs8 k) ∈ E := fun c => by
    rw [← hAC c, IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') (ArtinGaloisNs8 k)]
    exact E.algebraMap_mem _
  have h_mem_hyp_104 : polynomialRingsDef_42 k ∈ E := by
    rw [← h_log_hyp_334, IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') (ArtinGaloisNs8 k)]
    exact E.algebraMap_mem _
  have h_le_hyp_566 : s ⊆ E := IntermediateField.subset_adjoin _ _
  have h_step_hyp_23296 : ∀ σ ∈ schemes_curves_eq_lem_1644 s, ∀ x : RatFunc k',
      σ (algebraMap (RatFunc k') (ArtinGaloisNs8 k) x) = algebraMap (RatFunc k') (ArtinGaloisNs8 k) x := by
    intro σ hσ x
    have h : ((σ : ArtinGaloisNs8 k ≃ₐ[k] ArtinGaloisNs8 k) : ArtinGaloisNs8 k →+* ArtinGaloisNs8 k).comp φ = φ := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k'))
      apply Polynomial.ringHom_ext
      · intro c
        change σ (algebraMap (Polynomial k') (ArtinGaloisNs8 k) (Polynomial.C c)) =
          algebraMap (Polynomial k') (ArtinGaloisNs8 k) (Polynomial.C c)
        rw [hAC]
        exact h_eq_hyp_6910 σ hσ _ (Or.inr (h_step_hyp_12266 c))
      · change σ (algebraMap (Polynomial k') (ArtinGaloisNs8 k) Polynomial.X) =
          algebraMap (Polynomial k') (ArtinGaloisNs8 k) Polynomial.X
        rw [h_log_hyp_334]
        exact h_eq_hyp_6910 σ hσ _ (Or.inl (Set.mem_insert _ _))
    exact RingHom.congr_fun h x
  have h_step_hyp_35948 : ∀ σ ∈ schemes_curves_eq_lem_1644 s, ∀ x ∈ E, σ x = x := by
    intro σ hσ x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact h_eq_hyp_6910 σ hσ x (Or.inl (Set.mem_insert_of_mem _ hx))
    | algebraMap x => exact h_step_hyp_23296 σ hσ x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  let K : IntermediateField (RatFunc k') (ArtinGaloisNs8 k) :=
    E ⊓ separableClosure (RatFunc k') (ArtinGaloisNs8 k)
  have h_mem_hyp_370 : K ≤ E := inf_le_left
  have : CharP (ArtinGaloisNs8 k) p := charP_of_injective_algebraMap (algebraMap k (ArtinGaloisNs8 k)).injective p
  have h_step_hyp_49662 : ∀ c : ArtinGaloisNs8 k, (∀ σ ∈ schemes_curves_eq_lem_1644 s, σ c = c) → ∃ i : ℕ, c ^ p ^ i ∈ K := by
    intro c hc
    refine combinatorics_graph_mem_of_prime_lem_24 p E c (fun σ => ?_)
    let τ : ArtinGaloisNs8 k ≃ₐ[k] ArtinGaloisNs8 k := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun a => by
      have ha : algebraMap k (ArtinGaloisNs8 k) a ∈ E := h_step_hyp_59306 (algebraMap k k' a)
      exact σ.commutes ⟨_, ha⟩)
    have hτ : τ ∈ schemes_curves_eq_lem_1644 s := (mem_fixingSubgroup_iff _).2 (fun y hy => by
      rw [AlgEquiv.smul_def]
      have h_submodule_mem_hyp_62 : y ∈ E := by
        rcases hy with hy | hy
        · rcases hy with rfl | hy
          · exact h_mem_hyp_104
          · exact h_le_hyp_566 hy
        · exact h_step_hyp_59306 ⟨y, mem_algebraicClosure_iff.2 hy⟩
      exact σ.commutes ⟨y, h_submodule_mem_hyp_62⟩)
    exact hc τ hτ
  have : Finite s := hs.to_subtype
  have : FiniteDimensional (RatFunc k') E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have : FiniteDimensional (RatFunc k') K := FiniteDimensional.of_injective
    (IntermediateField.inclusion h_mem_hyp_370).toLinearMap (IntermediateField.inclusion h_mem_hyp_370).injective
  have : Algebra.IsSeparable (RatFunc k') K :=
    ⟨fun x => IsSeparable.of_algHom _ K.val (x.2.2 : IsSeparable _ _)⟩
  have h_mem_hyp_1378 : polynomialRingsDef_42 k ∈ valPrimeDef (polynomialRingsDef_42 k) :=
    combinatorics_graph_prop_lem_1548 (Algebra.self_mem_adjoin_singleton k (polynomialRingsDef_42 k))
  have cardSumDef_10 : polynomialRingsDef_42 k ∈ K := by
    rw [← h_log_hyp_334, IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') (ArtinGaloisNs8 k)]
    exact K.algebraMap_mem _
  have h_step_hyp_8128 : ∀ y : ArtinGaloisNs8 k, IsIntegral (Polynomial k') y → y ∈ valPrimeDef (polynomialRingsDef_42 k) := by
    rintro y ⟨P, h_step_hyp_1450, h_step_hyp_38010⟩
    refine combinatorics_graph_prop_of_poly_coeff_lem_4 (P.map (algebraMap (Polynomial k') (ArtinGaloisNs8 k))) (h_step_hyp_1450.map _)
      (by rw [Polynomial.eval_map]; exact h_step_hyp_38010) ?_
    intro n
    show _ ∈ valPrimeDef (polynomialRingsDef_42 k)
    rw [Polynomial.coeff_map, hA, Polynomial.eval₂_eq_sum_range]
    exact sum_mem (fun m _ => mul_mem (h_step_hyp_28400 _ _) (pow_mem h_mem_hyp_1378 _))
  have mvpoly_poly_ideal_exists_lem_42 : ∀ y ∈ valPrimeDef (polynomialRingsDef_42 k), IsIntegral (Polynomial k') y := by
    rintro y ⟨P, h_step_hyp_1450, h_step_hyp_38010⟩
    refine combinatorics_graph_prop_of_poly_coeff_lem_4 (P.map (algebraMap (Algebra.adjoin k {polynomialRingsDef_42 k}) (ArtinGaloisNs8 k)))
      (h_step_hyp_1450.map _) (by rw [Polynomial.eval_map]; exact h_step_hyp_38010) ?_
    intro n
    rw [Polynomial.coeff_map]
    have h2 : ∀ z ∈ Algebra.adjoin k {polynomialRingsDef_42 k}, IsIntegral (Polynomial k') z := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff] at hx
        rw [hx, ← h_log_hyp_334]
        exact isIntegral_algebraMap
      | algebraMap r =>
        have e : algebraMap k (ArtinGaloisNs8 k) r =
            algebraMap (Polynomial k') (ArtinGaloisNs8 k) (Polynomial.C (algebraMap k k' r)) := by
          rw [hAC]; rfl
        rw [e]
        exact isIntegral_algebraMap
      | add x y _ _ hx hy => exact hx.add hy
      | mul x y _ _ hx hy => exact hx.mul hy
    exact h2 _ (P.coeff n).2
  obtain ⟨ι, hι, g, hg, h_mem_hyp_2074⟩ := poly_sum_eq_of_separable_lem K
  refine ⟨ι, hι, g, fun x => ⟨h_step_hyp_8128 _ (hg x).2, fun σ hσ => h_step_hyp_35948 σ hσ _ (h_mem_hyp_370 (hg x).1)⟩, ?_⟩
  rintro c hc ⟨j, hj⟩
  obtain ⟨i, h_le_hyp_15204⟩ := h_step_hyp_49662 c hc
  have hint : polynomialRingsDef_42 k ^ (j * p ^ i) * c ^ p ^ i ∈ valPrimeDef (polynomialRingsDef_42 k) := by
    rw [pow_mul, ← mul_pow]
    exact pow_mem hj _
  obtain ⟨f, hf⟩ := h_mem_hyp_2074 _ (mul_mem (pow_mem cardSumDef_10 _) h_le_hyp_15204) (mvpoly_poly_ideal_exists_lem_42 _ hint)
  refine ⟨i, j * p ^ i, f, ?_⟩
  rw [hf]
  exact Finset.sum_congr rfl (fun x _ => by rw [hA])

theorem combinatorics_graph_eq_lem_5094 : SubmodulePrimeStruct := by
  intro k _ p _ _ s hs
  classical
  obtain ⟨ι, _, g, hg, h_step_hyp_26672⟩ := poly_sum_eq_of_prime_lem_2 k p s hs
  let k' := algebraicClosure k (ArtinGaloisNs8 k)
  have h_step_hyp_12266 : ∀ c : k', IsAlgebraic k (c : ArtinGaloisNs8 k) := fun c => mem_algebraicClosure_iff.1 c.2
  have h_step_hyp_28400 : ∀ (u : ArtinGaloisNs8 k) (c : k'), (c : ArtinGaloisNs8 k) ∈ valPrimeDef u := fun u c =>
    ((h_step_hyp_12266 c).isIntegral).tower_top
  have matrix_linear_exists_lem_1318 : polynomialRingsDef_42 k ≠ 0 := by
    unfold polynomialRingsDef_42
    rw [ne_eq, map_eq_zero_iff _ (algebraMap (RatFunc k) (ArtinGaloisNs8 k)).injective]
    exact RatFunc.X_ne_zero
  have h_eq_hyp_6910 : ∀ σ ∈ schemes_curves_eq_lem_1644 s, ∀ y ∈ insert (polynomialRingsDef_42 k) s ∪ {x | IsAlgebraic k x}, σ y = y :=
    fun σ hσ y hy => by
      have := (mem_fixingSubgroup_iff _).1 hσ y hy
      rwa [AlgEquiv.smul_def] at this
  have h_mem_hyp_1378 : polynomialRingsDef_42 k ∈ valPrimeDef (polynomialRingsDef_42 k) :=
    combinatorics_graph_prop_lem_1548 (Algebra.self_mem_adjoin_singleton k (polynomialRingsDef_42 k))
  have h_mem_hyp_1268 : (polynomialRingsDef_42 k)⁻¹ ∈ valPrimeDef (polynomialRingsDef_42 k)⁻¹ :=
    combinatorics_graph_prop_lem_1548 (Algebra.self_mem_adjoin_singleton k (polynomialRingsDef_42 k)⁻¹)
  have h_le_hyp_5800 : ∀ x, ∃ N : ℕ, (polynomialRingsDef_42 k)⁻¹ ^ N * g x ∈ valPrimeDef (polynomialRingsDef_42 k)⁻¹ := fun x =>
    combinatorics_graph_mem_lem_88 (inv_ne_zero matrix_linear_exists_lem_1318) (by rw [inv_inv]; exact (hg x).1)
  choose Nf h_step_hyp_60142 using h_le_hyp_5800
  let N := Finset.univ.sup Nf
  let v : Finset (ArtinGaloisNs8 k) :=
    (Finset.univ ×ˢ Finset.range N).image (fun xl => (polynomialRingsDef_42 k)⁻¹ ^ xl.2 * g xl.1)
  refine ⟨v, ?_⟩
  let CoreArithmeticNs3170 : Submodule k' (ArtinGaloisNs8 k) :=
    { carrier := {z | ∃ a ∈ valPrimeDef (polynomialRingsDef_42 k), ∃ a' ∈ valPrimeDef (polynomialRingsDef_42 k)⁻¹,
        (∀ σ ∈ schemes_curves_eq_lem_1644 s, σ a = a) ∧ z - a - a' ∈ Submodule.span k' (v : Set (ArtinGaloisNs8 k))}
      add_mem' := by
        rintro matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 ⟨a1, polynomial_rings_lt_lem_106, h_le_hyp_4932, h_le_hyp_6916, val_fld_2826, h1⟩ ⟨a2, matrix_linear_eq_lem_2406, a2', h_ideal_hyp_156, val_fld_1674, h2⟩
        refine ⟨a1 + a2, add_mem polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406, h_le_hyp_4932 + a2', add_mem h_le_hyp_6916 h_ideal_hyp_156,
          fun σ hσ => by rw [map_add, val_fld_2826 σ hσ, val_fld_1674 σ hσ], ?_⟩
        have e : matrix_linear_mem_lem_1776 + matrix_linear_ne_zero_lem_38 - (a1 + a2) - (h_le_hyp_4932 + a2') = (matrix_linear_mem_lem_1776 - a1 - h_le_hyp_4932) + (matrix_linear_ne_zero_lem_38 - a2 - a2') := by ring
        rw [e]
        exact add_mem h1 h2
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, fun σ _ => map_zero σ, by simp⟩
      smul_mem' := by
        rintro c z ⟨a, ha, a', ha', hE, h⟩
        refine ⟨c • a, ?_, c • a', ?_, fun σ hσ => ?_, ?_⟩
        · rw [Algebra.smul_def]; exact mul_mem (h_step_hyp_28400 _ c) ha
        · rw [Algebra.smul_def]; exact mul_mem (h_step_hyp_28400 _ c) ha'
        · have h1 : σ (algebraMap k' (ArtinGaloisNs8 k) c) = algebraMap k' (ArtinGaloisNs8 k) c :=
            h_eq_hyp_6910 σ hσ _ (Or.inr (h_step_hyp_12266 c))
          rw [Algebra.smul_def, map_mul, h1, hE σ hσ]
        · rw [← smul_sub, ← smul_sub]; exact Submodule.smul_mem _ c h }
  have h_step_hyp_55074 : ∀ z, z ∈ CoreArithmeticNs3170 ↔ ∃ a ∈ valPrimeDef (polynomialRingsDef_42 k), ∃ a' ∈ valPrimeDef (polynomialRingsDef_42 k)⁻¹,
      (∀ σ ∈ schemes_curves_eq_lem_1644 s, σ a = a) ∧ z - a - a' ∈ Submodule.span k' (v : Set (ArtinGaloisNs8 k)) :=
    fun z => Iff.rfl
  have hmono : ∀ x, ∀ e : ℤ, (polynomialRingsDef_42 k) ^ e * g x ∈ CoreArithmeticNs3170 := by
    intro x e
    have h_step_hyp_16150 : Nf x ≤ N := Finset.le_sup (Finset.mem_univ x)
    rcases le_or_gt 0 e with he | he
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le he
      rw [zpow_natCast]
      refine (h_step_hyp_55074 _).2 ⟨polynomialRingsDef_42 k ^ m * g x, mul_mem (pow_mem h_mem_hyp_1378 _) (hg x).1, 0, zero_mem _,
        fun σ hσ => ?_, by simp⟩
      rw [map_mul, map_pow, h_eq_hyp_6910 σ hσ _ (Or.inl (Set.mem_insert _ _)), (hg x).2 σ hσ]
    · obtain ⟨l, hl⟩ := Int.exists_eq_neg_ofNat (le_of_lt he)
      have e1 : polynomialRingsDef_42 k ^ e * g x = (polynomialRingsDef_42 k)⁻¹ ^ l * g x := by
        rw [hl, zpow_neg, zpow_natCast, inv_pow]
      rw [e1]
      rcases lt_or_ge l N with h_log_ne_zero_hyp | h_log_ne_zero_hyp
      · refine (h_step_hyp_55074 _).2 ⟨0, zero_mem _, 0, zero_mem _, fun σ _ => map_zero σ, ?_⟩
        rw [sub_zero, sub_zero]
        apply Submodule.subset_span
        exact Finset.mem_coe.2 (Finset.mem_image.2
          ⟨(x, l), Finset.mem_product.2 ⟨Finset.mem_univ x, Finset.mem_range.2 h_log_ne_zero_hyp⟩, rfl⟩)
      · refine (h_step_hyp_55074 _).2 ⟨0, zero_mem _, (polynomialRingsDef_42 k)⁻¹ ^ l * g x, ?_, fun σ _ => map_zero σ,
          by simp⟩
        have e2 : (polynomialRingsDef_42 k)⁻¹ ^ l * g x = (polynomialRingsDef_42 k)⁻¹ ^ (l - Nf x) * ((polynomialRingsDef_42 k)⁻¹ ^ Nf x * g x) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_trans h_step_hyp_16150 h_log_ne_zero_hyp)]
        rw [e2]
        exact mul_mem (pow_mem h_mem_hyp_1268 _) (h_step_hyp_60142 x)
  have h_abs_hyp_36 : ∀ x, ∀ J : ℕ, ∀ P : Polynomial k',
      ((polynomialRingsDef_42 k) ^ J)⁻¹ * P.eval₂ (algebraMap k' (ArtinGaloisNs8 k)) (polynomialRingsDef_42 k) * g x ∈ CoreArithmeticNs3170 := by
    intro x J P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [Polynomial.eval₂_add, mul_add, add_mul]; exact add_mem hP hQ
    | monomial n c =>
      have e : ((polynomialRingsDef_42 k) ^ J)⁻¹ * (Polynomial.monomial n c).eval₂ (algebraMap k' (ArtinGaloisNs8 k))
          (polynomialRingsDef_42 k) * g x = c • ((polynomialRingsDef_42 k) ^ ((n : ℤ) - J) * g x) := by
        rw [Polynomial.eval₂_monomial, zpow_sub₀ matrix_linear_exists_lem_1318, zpow_natCast, zpow_natCast,
          Algebra.smul_def, div_eq_mul_inv]
        ring
      rw [e]
      exact CoreArithmeticNs3170.smul_mem c (hmono x _)
  intro y hy y' hy' hfix
  obtain ⟨j, hj⟩ := combinatorics_graph_mem_lem_88 matrix_linear_exists_lem_1318 hy'
  have hj' : polynomialRingsDef_42 k ^ j * (y - y') ∈ valPrimeDef (polynomialRingsDef_42 k) := by
    rw [mul_sub]
    exact sub_mem (mul_mem (pow_mem h_mem_hyp_1378 _) hy) hj
  obtain ⟨i, J, f, hsum⟩ := h_step_hyp_26672 (y - y') hfix ⟨j, hj'⟩
  have h_mem_hyp_3190 : (y - y') ^ p ^ i ∈ CoreArithmeticNs3170 := by
    have e : (y - y') ^ p ^ i = ((polynomialRingsDef_42 k) ^ J)⁻¹ * (polynomialRingsDef_42 k ^ J * (y - y') ^ p ^ i) := by
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ matrix_linear_exists_lem_1318), one_mul]
    rw [e, hsum, Finset.mul_sum]
    exact sum_mem (fun x _ => by rw [← mul_assoc]; exact h_abs_hyp_36 x J (f x))
  obtain ⟨a, ha, a', ha', matrix_eq_lem_2288, h_mem_hyp_2074⟩ := (h_step_hyp_55074 _).1 h_mem_hyp_3190
  exact ⟨i, a, ha, a', ha', matrix_eq_lem_2288, h_mem_hyp_2074⟩

end Arithmetic2.AbelianHeights.Semiabelian
