import Proofs.Galois.GaloisIntermediateFieldSubmodule2

noncomputable section

namespace aux_sym_5167.aux_sym_6953.aux_sym_8254

open Function

theorem of_poly_coeff_lem_21 {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω] {x : Ω}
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

theorem aux_lem_31406 {k : Type} [Field k] {u x : AuxNs101 k}
    (hx : x ∈ Algebra.adjoin k {u}) : IsIntegral (Algebra.adjoin k {u}) x :=
  isIntegral_algebraMap (R := Algebra.adjoin k {u}) (x := ⟨x, hx⟩)

theorem aux_mem_lem_919 {k : Type} [Field k] {u : AuxNs101 k} (hu : u ≠ 0) {b : AuxNs101 k}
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

theorem aux_mem_lem_751 {k : Type} [Field k] {u b : AuxNs101 k} {i j : ℕ} (hij : i ≤ j)
    (h : u ^ i * b ∈ Algebra.adjoin k {u}) : u ^ j * b ∈ Algebra.adjoin k {u} := by
  have e : u ^ j * b = u ^ (j - i) * (u ^ i * b) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hij]
  rw [e]
  exact mul_mem (pow_mem (Algebra.self_mem_adjoin_singleton k u) _) h

theorem aux_mem_lem_624 {k : Type} [Field k] {u : AuxNs101 k} (hu : u ≠ 0) {z : AuxNs101 k}
    (hz : z ∈ aux_decl_438 u⁻¹) : ∃ j : ℕ, u ^ j * z ∈ aux_decl_438 u := by
  obtain ⟨P, h_step_1237, hPz⟩ := hz
  set Q := P.map (algebraMap (Algebra.adjoin k {u⁻¹}) (AuxNs101 k)) with hQ
  have h_step_30683 : Q.Monic := h_step_1237.map _
  have hQz : Q.eval z = 0 := by rw [hQ, Polynomial.eval_map]; exact hPz
  have hc : ∀ n, ∃ j : ℕ, u ^ j * Q.coeff n ∈ Algebra.adjoin k {u} := by
    intro n
    rw [hQ, Polynomial.coeff_map]
    exact aux_mem_lem_919 hu (P.coeff n).2
  choose aux_sym_9256 aux_sym_4852 using hc
  refine ⟨(Finset.range (Q.natDegree + 1)).sup aux_sym_9256, ?_⟩
  set J := (Finset.range (Q.natDegree + 1)).sup aux_sym_9256
  have hu' : u ∈ Algebra.adjoin k {u} := Algebra.self_mem_adjoin_singleton k u
  refine of_poly_coeff_lem_21 (Q.scaleRoots (u ^ J)) ((Polynomial.monic_scaleRoots_iff _).2 h_step_30683)
    (by rw [Polynomial.scaleRoots_eval_mul, hQz, mul_zero]) ?_
  intro n
  rw [Polynomial.coeff_scaleRoots]
  by_cases hn : n < Q.natDegree
  · have hle : aux_sym_9256 n ≤ J := Finset.le_sup (Finset.mem_range.2 (by omega))
    have h1 := aux_mem_lem_751 hle (aux_sym_4852 n)
    obtain ⟨m, hm⟩ : ∃ m, Q.natDegree - n = m + 1 := ⟨Q.natDegree - n - 1, by omega⟩
    have e : Q.coeff n * (u ^ J) ^ (Q.natDegree - n) = (u ^ J * Q.coeff n) * (u ^ J) ^ m := by
      rw [hm, pow_succ]; ring
    rw [e]
    exact (aux_lem_31406 h1).mul (aux_lem_31406 (pow_mem (pow_mem hu' _) _))
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero, mul_one]
    rcases Nat.eq_or_lt_of_le (not_lt.1 hn) with h | h
    · rw [← h, h_step_30683.coeff_natDegree]; exact isIntegral_one
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]; exact isIntegral_zero

theorem mem_of_intermediate_field_alg_hom_lem_8 {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic F Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (E : IntermediateField F Ω)
    (c : Ω) (hc : ∀ σ : Ω ≃ₐ[E] Ω, σ c = c) :
    ∃ i : ℕ, c ^ p ^ i ∈ E ⊓ separableClosure F Ω := by
  classical
  have h_step_56117 : Algebra.IsAlgebraic E Ω :=
    Algebra.IsAlgebraic.extendScalars (R := F) (algebraMap F E).injective
  have : IsAlgClosure E Ω := ⟨inferInstance, h_step_56117⟩
  have h_step_34580 : IsAlgebraic E c := Algebra.IsAlgebraic.isAlgebraic c
  have hsep : (minpoly E c).natSepDegree = 1 := by
    rw [Polynomial.natSepDegree_eq_of_isAlgClosed Ω, Finset.card_eq_one]
    refine ⟨c, ?_⟩
    ext x
    rw [Multiset.mem_toFinset, Finset.mem_singleton, Polynomial.mem_aroots]
    constructor
    · rintro ⟨-, hx⟩
      obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' h_step_34580 hx
      rw [← hσ]
      exact hc σ
    · intro hx
      rw [hx]
      exact ⟨minpoly.ne_zero h_step_34580.isIntegral, minpoly.aeval E c⟩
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

theorem poly_alg_hom_eq_of_intermediate_field_lem {k' Ω : Type} [Field k'] [Field Ω] [Algebra (RatFunc k') Ω]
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
  intro z h_step_43403 hz
  let w : C := ⟨⟨z, h_step_43403⟩, (hiff ⟨z, h_step_43403⟩).1 hz⟩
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

theorem poly_alg_hom_eq_of_prime_lem (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (s : Set (AuxNs101 k)) (hs : s.Finite) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → AuxNs101 k),
      (∀ x, g x ∈ aux_decl_438 (aux_sym_353 k) ∧ ∀ σ ∈ aux_sym_4581 s, σ (g x) = g x) ∧
      ∀ c : AuxNs101 k, (∀ σ ∈ aux_sym_4581 s, σ c = c) →
        (∃ j : ℕ, aux_sym_353 k ^ j * c ∈ aux_decl_438 (aux_sym_353 k)) →
        ∃ i J : ℕ, ∃ f : ι → Polynomial (algebraicClosure k (AuxNs101 k)),
          aux_sym_353 k ^ J * c ^ p ^ i = ∑ x, (f x).eval₂
            (algebraMap (algebraicClosure k (AuxNs101 k)) (AuxNs101 k)) (aux_sym_353 k) * g x := by
  classical
  let k' := algebraicClosure k (AuxNs101 k)
  have h_step_10811 : ∀ c : k', IsAlgebraic k (c : AuxNs101 k) := fun c => mem_algebraicClosure_iff.1 c.2
  have h_step_25109 : ∀ (u : AuxNs101 k) (c : k'), (c : AuxNs101 k) ∈ aux_decl_438 u := fun u c =>
    ((h_step_10811 c).isIntegral).tower_top
  have aux_sym_3163 : Transcendental k (aux_sym_353 k) := by
    unfold aux_sym_353
    rw [transcendental_algebraMap_iff (algebraMap (RatFunc k) (AuxNs101 k)).injective]
    exact RatFunc.transcendental_X
  have aux_sym_9449 : aux_sym_353 k ≠ 0 := aux_sym_3163.ne_zero
  have h_step_28334 : Transcendental k' (aux_sym_353 k) := fun h => aux_sym_3163 (h.restrictScalars k)
  let aux_sym_5027 : Polynomial k' →+* AuxNs101 k :=
    Polynomial.eval₂RingHom (algebraMap k' (AuxNs101 k)) (aux_sym_353 k)
  have h_step_1004 : nonZeroDivisors (Polynomial k') ≤ (nonZeroDivisors (AuxNs101 k)).comap aux_sym_5027 := by
    intro P hP
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    have hP' : P ≠ 0 := nonZeroDivisors.ne_zero hP
    intro h0
    exact h_step_28334 ⟨P, hP', by rw [Polynomial.aeval_def]; exact h0⟩
  let φ : RatFunc k' →+* AuxNs101 k := RatFunc.liftRingHom aux_sym_5027 h_step_1004
  let h_step_43354 : Algebra (RatFunc k') (AuxNs101 k) := φ.toAlgebra
  let iA : Algebra (Polynomial k') (AuxNs101 k) :=
    (φ.comp (algebraMap (Polynomial k') (RatFunc k'))).toAlgebra
  have : IsScalarTower (Polynomial k') (RatFunc k') (AuxNs101 k) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hA : ∀ P : Polynomial k', algebraMap (Polynomial k') (AuxNs101 k) P =
      Polynomial.eval₂ (algebraMap k' (AuxNs101 k)) (aux_sym_353 k) P := fun P =>
    RatFunc.liftRingHom_algebraMap aux_sym_5027 h_step_1004 P
  have hAC : ∀ c : k', algebraMap (Polynomial k') (AuxNs101 k) (Polynomial.C c) = c := fun c => by
    rw [hA, Polynomial.eval₂_C]; rfl
  have h_step_34477 : algebraMap (Polynomial k') (AuxNs101 k) Polynomial.X = aux_sym_353 k := by
    rw [hA, Polynomial.eval₂_X]
  let ψ : RatFunc k →+* RatFunc k' := RatFunc.liftRingHom
    ((algebraMap (Polynomial k') (RatFunc k')).comp (Polynomial.mapRingHom (algebraMap k k'))) (by
      intro P hP
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      have hP' : P ≠ 0 := nonZeroDivisors.ne_zero hP
      rw [RingHom.comp_apply, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
      rw [Polynomial.coe_mapRingHom, Polynomial.map_eq_zero_iff (algebraMap k k').injective]
      exact hP')
  have hcomp : (algebraMap (RatFunc k') (AuxNs101 k)).comp ψ =
      (RingHom.id (AuxNs101 k)).comp (algebraMap (RatFunc k) (AuxNs101 k)) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k))
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, ψ, RatFunc.liftRingHom_algebraMap, Polynomial.coe_mapRingHom,
        Polynomial.map_C, RingHom.id_apply]
      rw [← IsScalarTower.algebraMap_apply, hAC]
      change _ = algebraMap (RatFunc k) (AuxNs101 k)
        (algebraMap (Polynomial k) (RatFunc k) (algebraMap k (Polynomial k) a))
      rw [← IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k),
        ← IsScalarTower.algebraMap_apply k (RatFunc k) (AuxNs101 k)]
      rfl
    · simp only [RingHom.comp_apply, ψ, RatFunc.liftRingHom_algebraMap, Polynomial.coe_mapRingHom,
        Polynomial.map_X, RingHom.id_apply]
      rw [← IsScalarTower.algebraMap_apply, h_step_34477, RatFunc.algebraMap_X]
      rfl
  have halg : Algebra.IsAlgebraic (RatFunc k') (AuxNs101 k) := ⟨fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc k) x).ringHom_of_comp_eq ψ (RingHom.id _)
      ψ.injective hcomp⟩
  have h_step_39632 : ∀ σ ∈ aux_sym_4581 s, ∀ y ∈ insert (aux_sym_353 k) s ∪ {x | IsAlgebraic k x}, σ y = y :=
    fun σ hσ y hy => by
      have := (mem_fixingSubgroup_iff _).1 hσ y hy
      rwa [AlgEquiv.smul_def] at this
  let E : IntermediateField (RatFunc k') (AuxNs101 k) := IntermediateField.adjoin (RatFunc k') s
  have h_step_52475 : ∀ c : k', (c : AuxNs101 k) ∈ E := fun c => by
    rw [← hAC c, IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') (AuxNs101 k)]
    exact E.algebraMap_mem _
  have h_step_1203 : aux_sym_353 k ∈ E := by
    rw [← h_step_34477, IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') (AuxNs101 k)]
    exact E.algebraMap_mem _
  have h_step_2048 : s ⊆ E := IntermediateField.subset_adjoin _ _
  have h_step_20612 : ∀ σ ∈ aux_sym_4581 s, ∀ x : RatFunc k',
      σ (algebraMap (RatFunc k') (AuxNs101 k) x) = algebraMap (RatFunc k') (AuxNs101 k) x := by
    intro σ hσ x
    have h : ((σ : AuxNs101 k ≃ₐ[k] AuxNs101 k) : AuxNs101 k →+* AuxNs101 k).comp φ = φ := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k'))
      apply Polynomial.ringHom_ext
      · intro c
        change σ (algebraMap (Polynomial k') (AuxNs101 k) (Polynomial.C c)) =
          algebraMap (Polynomial k') (AuxNs101 k) (Polynomial.C c)
        rw [hAC]
        exact h_step_39632 σ hσ _ (Or.inr (h_step_10811 c))
      · change σ (algebraMap (Polynomial k') (AuxNs101 k) Polynomial.X) =
          algebraMap (Polynomial k') (AuxNs101 k) Polynomial.X
        rw [h_step_34477]
        exact h_step_39632 σ hσ _ (Or.inl (Set.mem_insert _ _))
    exact RingHom.congr_fun h x
  have h_step_31718 : ∀ σ ∈ aux_sym_4581 s, ∀ x ∈ E, σ x = x := by
    intro σ hσ x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact h_step_39632 σ hσ x (Or.inl (Set.mem_insert_of_mem _ hx))
    | algebraMap x => exact h_step_20612 σ hσ x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  let K : IntermediateField (RatFunc k') (AuxNs101 k) :=
    E ⊓ separableClosure (RatFunc k') (AuxNs101 k)
  have h_step_4225 : K ≤ E := inf_le_left
  have : CharP (AuxNs101 k) p := charP_of_injective_algebraMap (algebraMap k (AuxNs101 k)).injective p
  have h_step_43967 : ∀ c : AuxNs101 k, (∀ σ ∈ aux_sym_4581 s, σ c = c) → ∃ i : ℕ, c ^ p ^ i ∈ K := by
    intro c hc
    refine mem_of_intermediate_field_alg_hom_lem_8 p E c (fun σ => ?_)
    let τ : AuxNs101 k ≃ₐ[k] AuxNs101 k := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun a => by
      have ha : algebraMap k (AuxNs101 k) a ∈ E := h_step_52475 (algebraMap k k' a)
      exact σ.commutes ⟨_, ha⟩)
    have hτ : τ ∈ aux_sym_4581 s := (mem_fixingSubgroup_iff _).2 (fun y hy => by
      rw [AlgEquiv.smul_def]
      have h_step_40408 : y ∈ E := by
        rcases hy with hy | hy
        · rcases hy with rfl | hy
          · exact h_step_1203
          · exact h_step_2048 hy
        · exact h_step_52475 ⟨y, mem_algebraicClosure_iff.2 hy⟩
      exact σ.commutes ⟨y, h_step_40408⟩)
    exact hc τ hτ
  have : Finite s := hs.to_subtype
  have : FiniteDimensional (RatFunc k') E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have : FiniteDimensional (RatFunc k') K := FiniteDimensional.of_injective
    (IntermediateField.inclusion h_step_4225).toLinearMap (IntermediateField.inclusion h_step_4225).injective
  have : Algebra.IsSeparable (RatFunc k') K :=
    ⟨fun x => IsSeparable.of_algHom _ K.val (x.2.2 : IsSeparable _ _)⟩
  have h_step_16759 : aux_sym_353 k ∈ aux_decl_438 (aux_sym_353 k) :=
    aux_lem_31406 (Algebra.self_mem_adjoin_singleton k (aux_sym_353 k))
  have aux_sym_9582 : aux_sym_353 k ∈ K := by
    rw [← h_step_34477, IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') (AuxNs101 k)]
    exact K.algebraMap_mem _
  have h_step_7145 : ∀ y : AuxNs101 k, IsIntegral (Polynomial k') y → y ∈ aux_decl_438 (aux_sym_353 k) := by
    rintro y ⟨P, h_step_1237, h_step_33559⟩
    refine of_poly_coeff_lem_21 (P.map (algebraMap (Polynomial k') (AuxNs101 k))) (h_step_1237.map _)
      (by rw [Polynomial.eval_map]; exact h_step_33559) ?_
    intro n
    show _ ∈ aux_decl_438 (aux_sym_353 k)
    rw [Polynomial.coeff_map, hA, Polynomial.eval₂_eq_sum_range]
    exact sum_mem (fun m _ => mul_mem (h_step_25109 _ _) (pow_mem h_step_16759 _))
  have aux_sym_10764 : ∀ y ∈ aux_decl_438 (aux_sym_353 k), IsIntegral (Polynomial k') y := by
    rintro y ⟨P, h_step_1237, h_step_33559⟩
    refine of_poly_coeff_lem_21 (P.map (algebraMap (Algebra.adjoin k {aux_sym_353 k}) (AuxNs101 k)))
      (h_step_1237.map _) (by rw [Polynomial.eval_map]; exact h_step_33559) ?_
    intro n
    rw [Polynomial.coeff_map]
    have h2 : ∀ z ∈ Algebra.adjoin k {aux_sym_353 k}, IsIntegral (Polynomial k') z := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff] at hx
        rw [hx, ← h_step_34477]
        exact isIntegral_algebraMap
      | algebraMap r =>
        have e : algebraMap k (AuxNs101 k) r =
            algebraMap (Polynomial k') (AuxNs101 k) (Polynomial.C (algebraMap k k' r)) := by
          rw [hAC]; rfl
        rw [e]
        exact isIntegral_algebraMap
      | add x y _ _ hx hy => exact hx.add hy
      | mul x y _ _ hx hy => exact hx.mul hy
    exact h2 _ (P.coeff n).2
  obtain ⟨ι, hι, g, hg, h_step_26873⟩ := poly_alg_hom_eq_of_intermediate_field_lem K
  refine ⟨ι, hι, g, fun x => ⟨h_step_7145 _ (hg x).2, fun σ hσ => h_step_31718 σ hσ _ (h_step_4225 (hg x).1)⟩, ?_⟩
  rintro c hc ⟨j, hj⟩
  obtain ⟨i, h_step_55273⟩ := h_step_43967 c hc
  have hint : aux_sym_353 k ^ (j * p ^ i) * c ^ p ^ i ∈ aux_decl_438 (aux_sym_353 k) := by
    rw [pow_mul, ← mul_pow]
    exact pow_mem hj _
  obtain ⟨f, hf⟩ := h_step_26873 _ (mul_mem (pow_mem aux_sym_9582 _) h_step_55273) (aux_sym_10764 _ hint)
  refine ⟨i, j * p ^ i, f, ?_⟩
  rw [hf]
  exact Finset.sum_congr rfl (fun x _ => by rw [hA])

theorem aux_lem_26998 : submodulePrimeFinsetDef := by
  intro k _ p _ _ s hs
  classical
  obtain ⟨ι, _, g, hg, h_step_23599⟩ := poly_alg_hom_eq_of_prime_lem k p s hs
  let k' := algebraicClosure k (AuxNs101 k)
  have h_step_10811 : ∀ c : k', IsAlgebraic k (c : AuxNs101 k) := fun c => mem_algebraicClosure_iff.1 c.2
  have h_step_25109 : ∀ (u : AuxNs101 k) (c : k'), (c : AuxNs101 k) ∈ aux_decl_438 u := fun u c =>
    ((h_step_10811 c).isIntegral).tower_top
  have aux_sym_9449 : aux_sym_353 k ≠ 0 := by
    unfold aux_sym_353
    rw [ne_eq, map_eq_zero_iff _ (algebraMap (RatFunc k) (AuxNs101 k)).injective]
    exact RatFunc.X_ne_zero
  have h_step_39632 : ∀ σ ∈ aux_sym_4581 s, ∀ y ∈ insert (aux_sym_353 k) s ∪ {x | IsAlgebraic k x}, σ y = y :=
    fun σ hσ y hy => by
      have := (mem_fixingSubgroup_iff _).1 hσ y hy
      rwa [AlgEquiv.smul_def] at this
  have h_step_16759 : aux_sym_353 k ∈ aux_decl_438 (aux_sym_353 k) :=
    aux_lem_31406 (Algebra.self_mem_adjoin_singleton k (aux_sym_353 k))
  have h_step_15505 : (aux_sym_353 k)⁻¹ ∈ aux_decl_438 (aux_sym_353 k)⁻¹ :=
    aux_lem_31406 (Algebra.self_mem_adjoin_singleton k (aux_sym_353 k)⁻¹)
  have h_step_20824 : ∀ x, ∃ N : ℕ, (aux_sym_353 k)⁻¹ ^ N * g x ∈ aux_decl_438 (aux_sym_353 k)⁻¹ := fun x =>
    aux_mem_lem_624 (inv_ne_zero aux_sym_9449) (by rw [inv_inv]; exact (hg x).1)
  choose Nf h_step_53245 using h_step_20824
  let N := Finset.univ.sup Nf
  let v : Finset (AuxNs101 k) :=
    (Finset.univ ×ˢ Finset.range N).image (fun xl => (aux_sym_353 k)⁻¹ ^ xl.2 * g xl.1)
  refine ⟨v, ?_⟩
  let aux_sym_8606 : Submodule k' (AuxNs101 k) :=
    { carrier := {z | ∃ a ∈ aux_decl_438 (aux_sym_353 k), ∃ a' ∈ aux_decl_438 (aux_sym_353 k)⁻¹,
        (∀ σ ∈ aux_sym_4581 s, σ a = a) ∧ z - a - a' ∈ Submodule.span k' (v : Set (AuxNs101 k))}
      add_mem' := by
        rintro aux_sym_7014 aux_sym_619 ⟨a1, aux_sym_4153, h_step_17768, h_step_24842, aux_sym_4735, h1⟩ ⟨a2, aux_sym_2090, a2', h_step_56034, aux_sym_2947, h2⟩
        refine ⟨a1 + a2, add_mem aux_sym_4153 aux_sym_2090, h_step_17768 + a2', add_mem h_step_24842 h_step_56034,
          fun σ hσ => by rw [map_add, aux_sym_4735 σ hσ, aux_sym_2947 σ hσ], ?_⟩
        have e : aux_sym_7014 + aux_sym_619 - (a1 + a2) - (h_step_17768 + a2') = (aux_sym_7014 - a1 - h_step_17768) + (aux_sym_619 - a2 - a2') := by ring
        rw [e]
        exact add_mem h1 h2
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, fun σ _ => map_zero σ, by simp⟩
      smul_mem' := by
        rintro c z ⟨a, ha, a', ha', hE, h⟩
        refine ⟨c • a, ?_, c • a', ?_, fun σ hσ => ?_, ?_⟩
        · rw [Algebra.smul_def]; exact mul_mem (h_step_25109 _ c) ha
        · rw [Algebra.smul_def]; exact mul_mem (h_step_25109 _ c) ha'
        · have h1 : σ (algebraMap k' (AuxNs101 k) c) = algebraMap k' (AuxNs101 k) c :=
            h_step_39632 σ hσ _ (Or.inr (h_step_10811 c))
          rw [Algebra.smul_def, map_mul, h1, hE σ hσ]
        · rw [← smul_sub, ← smul_sub]; exact Submodule.smul_mem _ c h }
  have h_step_48755 : ∀ z, z ∈ aux_sym_8606 ↔ ∃ a ∈ aux_decl_438 (aux_sym_353 k), ∃ a' ∈ aux_decl_438 (aux_sym_353 k)⁻¹,
      (∀ σ ∈ aux_sym_4581 s, σ a = a) ∧ z - a - a' ∈ Submodule.span k' (v : Set (AuxNs101 k)) :=
    fun z => Iff.rfl
  have hmono : ∀ x, ∀ e : ℤ, (aux_sym_353 k) ^ e * g x ∈ aux_sym_8606 := by
    intro x e
    have h_step_14239 : Nf x ≤ N := Finset.le_sup (Finset.mem_univ x)
    rcases le_or_gt 0 e with he | he
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le he
      rw [zpow_natCast]
      refine (h_step_48755 _).2 ⟨aux_sym_353 k ^ m * g x, mul_mem (pow_mem h_step_16759 _) (hg x).1, 0, zero_mem _,
        fun σ hσ => ?_, by simp⟩
      rw [map_mul, map_pow, h_step_39632 σ hσ _ (Or.inl (Set.mem_insert _ _)), (hg x).2 σ hσ]
    · obtain ⟨l, hl⟩ := Int.exists_eq_neg_ofNat (le_of_lt he)
      have e1 : aux_sym_353 k ^ e * g x = (aux_sym_353 k)⁻¹ ^ l * g x := by
        rw [hl, zpow_neg, zpow_natCast, inv_pow]
      rw [e1]
      rcases lt_or_ge l N with h_step_8977 | h_step_8977
      · refine (h_step_48755 _).2 ⟨0, zero_mem _, 0, zero_mem _, fun σ _ => map_zero σ, ?_⟩
        rw [sub_zero, sub_zero]
        apply Submodule.subset_span
        exact Finset.mem_coe.2 (Finset.mem_image.2
          ⟨(x, l), Finset.mem_product.2 ⟨Finset.mem_univ x, Finset.mem_range.2 h_step_8977⟩, rfl⟩)
      · refine (h_step_48755 _).2 ⟨0, zero_mem _, (aux_sym_353 k)⁻¹ ^ l * g x, ?_, fun σ _ => map_zero σ,
          by simp⟩
        have e2 : (aux_sym_353 k)⁻¹ ^ l * g x = (aux_sym_353 k)⁻¹ ^ (l - Nf x) * ((aux_sym_353 k)⁻¹ ^ Nf x * g x) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_trans h_step_14239 h_step_8977)]
        rw [e2]
        exact mul_mem (pow_mem h_step_15505 _) (h_step_53245 x)
  have h_step_12338 : ∀ x, ∀ J : ℕ, ∀ P : Polynomial k',
      ((aux_sym_353 k) ^ J)⁻¹ * P.eval₂ (algebraMap k' (AuxNs101 k)) (aux_sym_353 k) * g x ∈ aux_sym_8606 := by
    intro x J P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [Polynomial.eval₂_add, mul_add, add_mul]; exact add_mem hP hQ
    | monomial n c =>
      have e : ((aux_sym_353 k) ^ J)⁻¹ * (Polynomial.monomial n c).eval₂ (algebraMap k' (AuxNs101 k))
          (aux_sym_353 k) * g x = c • ((aux_sym_353 k) ^ ((n : ℤ) - J) * g x) := by
        rw [Polynomial.eval₂_monomial, zpow_sub₀ aux_sym_9449, zpow_natCast, zpow_natCast,
          Algebra.smul_def, div_eq_mul_inv]
        ring
      rw [e]
      exact aux_sym_8606.smul_mem c (hmono x _)
  intro y hy y' hy' hfix
  obtain ⟨j, hj⟩ := aux_mem_lem_624 aux_sym_9449 hy'
  have hj' : aux_sym_353 k ^ j * (y - y') ∈ aux_decl_438 (aux_sym_353 k) := by
    rw [mul_sub]
    exact sub_mem (mul_mem (pow_mem h_step_16759 _) hy) hj
  obtain ⟨i, J, f, hsum⟩ := h_step_23599 (y - y') hfix ⟨j, hj'⟩
  have h_step_41300 : (y - y') ^ p ^ i ∈ aux_sym_8606 := by
    have e : (y - y') ^ p ^ i = ((aux_sym_353 k) ^ J)⁻¹ * (aux_sym_353 k ^ J * (y - y') ^ p ^ i) := by
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ aux_sym_9449), one_mul]
    rw [e, hsum, Finset.mul_sum]
    exact sum_mem (fun x _ => by rw [← mul_assoc]; exact h_step_12338 x J (f x))
  obtain ⟨a, ha, a', ha', aux_sym_8343, h_step_26873⟩ := (h_step_48755 _).1 h_step_41300
  exact ⟨i, a, ha, a', ha', aux_sym_8343, h_step_26873⟩

end aux_sym_5167.aux_sym_6953.aux_sym_8254
