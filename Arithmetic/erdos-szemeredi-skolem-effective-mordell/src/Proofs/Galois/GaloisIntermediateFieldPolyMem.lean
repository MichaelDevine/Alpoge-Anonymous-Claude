import Proofs.Galois.GaloisIntermediateFieldSubmodule2

noncomputable section

namespace aux_sym_5167.aux_sym_6953.aux_sym_8254

open Function

section h_step_19034

variable {k : Type} [Field k]

theorem aux_mem_lem_1814 : aux_sym_353 k ∈ aux_decl_438 (aux_sym_353 k) :=
  (mem_integralClosure_iff _ _).2 (isIntegral_algebraMap (R := Algebra.adjoin k {aux_sym_353 k})
    (x := ⟨aux_sym_353 k, Algebra.self_mem_adjoin_singleton k _⟩))

theorem aux_mem_lem_372 {c : AuxNs101 k} (hc : IsAlgebraic k c) :
    c ∈ aux_decl_438 (aux_sym_353 k) :=
  (mem_integralClosure_iff _ _).2 (hc.isIntegral.tower_top (A := Algebra.adjoin k {aux_sym_353 k}))

theorem poly_alg_hom_eq_lem_24 :
    algebraMap (Polynomial k) (AuxNs101 k) = (Polynomial.aeval (aux_sym_353 k)).toRingHom := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · rw [IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) (AuxNs101 k), RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
    simp
  · simp [aux_sym_353, IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) (AuxNs101 k),
      RatFunc.algebraMap_X]

theorem poly_aeval_lem_10 (x : aux_decl_438 (aux_sym_353 k)) (f : Polynomial k) :
    ((Polynomial.aeval x f : aux_decl_438 (aux_sym_353 k)) : AuxNs101 k) =
      Polynomial.aeval (x : AuxNs101 k) f := by
  simpa using (Polynomial.aeval_algHom_apply
    (IsScalarTower.toAlgHom k (aux_decl_438 (aux_sym_353 k)) (AuxNs101 k)) x f).symm

theorem poly_lem_164 {y : AuxNs101 k} (hy : y ∈ aux_decl_438 (aux_sym_353 k)) :
    IsIntegral (Polynomial k) y := by
  obtain ⟨p, aux_sym_6094, hp⟩ := (mem_integralClosure_iff _ _).1 hy
  let ψ : Polynomial k →ₐ[k] Algebra.adjoin k {aux_sym_353 k} :=
    Polynomial.aeval ⟨aux_sym_353 k, Algebra.self_mem_adjoin_singleton k _⟩
  have hψ : Surjective ψ := by
    rintro ⟨r, hr⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hr
    obtain ⟨h, rfl⟩ := hr
    exact ⟨h, Subtype.ext (by simp [ψ, Polynomial.aeval_subalgebra_coe])⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective ψ.toRingHom hψ p)) aux_sym_6094
  refine ⟨q, hqm, ?_⟩
  have hcomp : algebraMap (Polynomial k) (AuxNs101 k) =
      (algebraMap (Algebra.adjoin k {aux_sym_353 k}) (AuxNs101 k)).comp ψ.toRingHom := by
    rw [poly_alg_hom_eq_lem_24]
    refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [ψ]
  rw [hcomp, ← Polynomial.eval₂_map, hq]
  exact hp

theorem mem_of_ring_hom_alg_hom_lem_3 (τ : AuxNs101 k →+* AuxNs101 k)
    (hk : ∀ c : k, τ (algebraMap k _ c) = algebraMap k _ c) (ht : τ (aux_sym_353 k) = aux_sym_353 k) :
    ∀ x ∈ aux_decl_438 (aux_sym_353 k), τ x ∈ aux_decl_438 (aux_sym_353 k) := by
  have hR : ∀ r ∈ Algebra.adjoin k {aux_sym_353 k}, τ r = r := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact ht
    | algebraMap c => exact hk c
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  intro x hx
  obtain ⟨p, aux_sym_6094, hp⟩ := (mem_integralClosure_iff _ _).1 hx
  refine (mem_integralClosure_iff _ _).2 ⟨p, aux_sym_6094, ?_⟩
  have hc : τ.comp (algebraMap (Algebra.adjoin k {aux_sym_353 k}) (AuxNs101 k)) = algebraMap _ _ := by
    ext r; exact hR r.1 r.2
  rw [← hc, ← Polynomial.hom_eval₂, hp, map_zero]

theorem eq_zero_of_ideal_lem_6 {P : Ideal (aux_decl_438 (aux_sym_353 k))} (hP : P ≠ ⊤)
    {z : aux_decl_438 (aux_sym_353 k)} (hz : IsAlgebraic k (z : AuxNs101 k)) (h_step_7754 : z ∈ P) : z = 0 := by
  by_contra h
  have h_step_18726 : (z : AuxNs101 k) ≠ 0 := fun h' => h (Subtype.ext h')
  have hinv := aux_mem_lem_372 hz.inv
  exact hP (Ideal.eq_top_of_isUnit_mem P h_step_7754
    (IsUnit.of_mul_eq_one (a := z) ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ h_step_18726))))

theorem card_eq_lem_9 [Fintype k] {R : Type} [CommRing R] [Algebra k R] (n : ℕ)
    (x : R) : ((FiniteField.frobeniusAlgHom k R).toRingHom ^ n) x = x ^ (Fintype.card k ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [RingHom.coe_pow] at ih ⊢
    rw [Function.iterate_succ_apply', ih]
    simp [← pow_mul, pow_succ]

end h_step_19034

section h_step_18604

variable {k : Type} [Field k]

theorem poly_eq_lem_170 (k : Type) [Field k] (N : ℕ) :
    ∃ f : Fin N → Polynomial k, Injective f ∧
      ∀ i, ∃ b : AuxNs101 k, IsIntegral k b ∧ f i = minpoly k b := by
  let A : Set (AuxNs101 k) := {b | IsIntegral k b}
  let M : Set (Polynomial k) := (fun b => minpoly k b) '' A
  have hA : A.Infinite := by
    have : IsAlgClosed (algebraicClosure k (AuxNs101 k)) :=
      (inferInstance : IsAlgClosure k (algebraicClosure k (AuxNs101 k))).isAlgClosed
    have hsub : Set.range (fun x : algebraicClosure k (AuxNs101 k) => (x : AuxNs101 k)) ⊆ A := by
      rintro _ ⟨x, rfl⟩
      exact (mem_algebraicClosure_iff.1 x.2).isIntegral
    exact Set.Infinite.mono hsub (Set.infinite_range_of_injective Subtype.val_injective)
  have hM : M.Infinite := by
    intro hfin
    apply hA
    refine (hfin.biUnion fun f _ => f.rootSet_finite (AuxNs101 k)).subset ?_
    intro b hb
    simp only [Set.mem_iUnion]
    refine ⟨minpoly k b, ⟨b, hb, rfl⟩, ?_⟩
    rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero hb, minpoly.aeval k b⟩
  let e := hM.natEmbedding
  refine ⟨fun i => (e i.val).1, fun i j h => Fin.ext (e.injective (Subtype.ext h)), fun i => ?_⟩
  obtain ⟨b, hb, hbe⟩ := (e i.val).2
  exact ⟨b, hb, hbe.symm⟩

theorem poly_ideal_mem_lem {f : Polynomial k} (hf : 0 < f.natDegree) :
    ∃ P : Ideal (aux_decl_438 (aux_sym_353 k)), P.IsMaximal ∧
      Polynomial.aeval (⟨aux_sym_353 k, aux_mem_lem_1814⟩ : aux_decl_438 (aux_sym_353 k)) f ∈ P := by
  let aux_sym_7579 := Algebra.adjoin k {aux_sym_353 k}
  let t0 : aux_sym_7579 := ⟨aux_sym_353 k, Algebra.self_mem_adjoin_singleton k _⟩
  have aux_sym_6778 : Transcendental k (aux_sym_353 k) := by
    unfold aux_sym_353
    rw [transcendental_algebraMap_iff (algebraMap (RatFunc k) (AuxNs101 k)).injective]
    exact RatFunc.transcendental_X
  have h_step_13830 : ¬ IsUnit (Polynomial.aeval t0 f) := by
    rintro ⟨u, hu⟩
    obtain ⟨h, hh⟩ : ∃ h : Polynomial k, Polynomial.aeval (aux_sym_353 k) h = ((u⁻¹ : aux_sym_7579ˣ) : aux_sym_7579) := by
      have := ((u⁻¹ : aux_sym_7579ˣ) : aux_sym_7579).2
      change _ ∈ Algebra.adjoin k {aux_sym_353 k} at this
      rw [Algebra.adjoin_singleton_eq_range_aeval] at this
      obtain ⟨h, hh⟩ := this
      exact ⟨h, hh⟩
    have h1 : Polynomial.aeval (aux_sym_353 k) (f * h - 1) = 0 := by
      have hmul : ((u : aux_sym_7579) * ((u⁻¹ : aux_sym_7579ˣ) : aux_sym_7579)) = 1 := u.mul_inv
      rw [hu] at hmul
      have hc := congrArg Subtype.val hmul
      rw [map_sub, map_mul, map_one, hh, ← sub_eq_zero.2 hc]
      simp [t0, aux_sym_7579, Polynomial.aeval_subalgebra_coe]
    have h2 : f * h - 1 = 0 := by
      by_contra aux_sym_8036
      exact aux_sym_6778 ⟨_, aux_sym_8036, h1⟩
    have h3 : IsUnit f := IsUnit.of_mul_eq_one h (sub_eq_zero.1 h2)
    have := Polynomial.natDegree_eq_zero_of_isUnit h3
    omega
  obtain ⟨P0, hP0, h_step_53082⟩ := Ideal.exists_le_maximal (Ideal.span {Polynomial.aeval t0 f})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := aux_decl_438 (aux_sym_353 k)) P0 (by
      intro x hx
      have hx0 : x = 0 := Subtype.ext (by
        have := congrArg Subtype.val ((RingHom.mem_ker).1 hx)
        exact this)
      rw [hx0]; exact P0.zero_mem)
  refine ⟨Q, hQ, ?_⟩
  have hmem : Polynomial.aeval t0 f ∈ Q.under aux_sym_7579 := hQP ▸ h_step_53082 (Ideal.subset_span rfl)
  have heq : algebraMap aux_sym_7579 (aux_decl_438 (aux_sym_353 k)) (Polynomial.aeval t0 f) =
      Polynomial.aeval (⟨aux_sym_353 k, aux_mem_lem_1814⟩ : aux_decl_438 (aux_sym_353 k)) f := by
    apply Subtype.ext
    rw [poly_aeval_lem_10]
    simp [t0, aux_sym_7579, Polynomial.aeval_subalgebra_coe]
  rw [← heq]
  exact hmem

theorem poly_finrank_le_of_intermediate_field_lem_2 (E : IntermediateField (RatFunc k) (AuxNs101 k))
    [FiniteDimensional (RatFunc k) E] {y : AuxNs101 k} (h_step_40408 : y ∈ E)
    (hyi : IsIntegral (Polynomial k) y) :
    (minpoly (Polynomial k) y).natDegree ≤ Module.finrank (RatFunc k) E := by
  have h1 := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc k) hyi
  have h2 : (minpoly (RatFunc k) y).natDegree ≤ Module.finrank (RatFunc k) E := by
    rw [← IntermediateField.minpoly_eq (⟨y, h_step_40408⟩ : E)]
    exact minpoly.natDegree_le _
  rwa [h1, Polynomial.natDegree_map_eq_of_injective
    (IsFractionRing.injective (Polynomial k) (RatFunc k))] at h2

end h_step_18604

section h_step_8253

variable {k : Type} [Field k]

theorem poly_aeval_eq_zero_lem_9 (y : aux_decl_438 (aux_sym_353 k)) (g : Polynomial (Polynomial k))
    (hg : Polynomial.aeval (y : AuxNs101 k) g = 0) :
    g.eval₂ (Polynomial.aeval (⟨aux_sym_353 k, aux_mem_lem_1814⟩ : aux_decl_438 (aux_sym_353 k))).toRingHom y
      = 0 := by
  apply Subtype.ext
  have hc : (algebraMap (aux_decl_438 (aux_sym_353 k)) (AuxNs101 k)).comp
      (Polynomial.aeval (⟨aux_sym_353 k, aux_mem_lem_1814⟩ : aux_decl_438 (aux_sym_353 k))).toRingHom =
      algebraMap (Polynomial k) (AuxNs101 k) := by
    rw [poly_alg_hom_eq_lem_24]
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_C]
      rfl
    · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_X]
      rfl
  have := Polynomial.hom_eval₂ g
    (Polynomial.aeval (⟨aux_sym_353 k, aux_mem_lem_1814⟩ : aux_decl_438 (aux_sym_353 k))).toRingHom
    (algebraMap (aux_decl_438 (aux_sym_353 k)) (AuxNs101 k)) y
  rw [hc] at this
  exact this.trans hg

theorem card_eq_of_poly_aeval_lem [Fintype k] {F : Type} [Field F] [Algebra k F]
    (f : Polynomial k) (aux_sym_706 : f ≠ 0) (A D : ℕ) (hfA : f.natDegree ≤ A) (b z : F)
    (hb : Polynomial.aeval b f = 0) (g : Polynomial (Polynomial k)) (hgm : g.Monic)
    (h_step_234 : g.natDegree ≤ D) (hz : g.eval₂ (Polynomial.aeval b).toRingHom z = 0) :
    z ^ (Fintype.card k ^ (A * D).factorial) = z := by
  classical
  have aux_sym_6026 : IsIntegral k b := (show IsAlgebraic k b from ⟨f, aux_sym_706, hb⟩).isIntegral
  let aux_sym_5369 := IntermediateField.adjoin k {b}
  have : FiniteDimensional k aux_sym_5369 := IntermediateField.adjoin.finiteDimensional aux_sym_6026
  have : Finite aux_sym_5369 := Module.finite_of_finite k
  let _ : Fintype aux_sym_5369 := Fintype.ofFinite _
  have aux_sym_1538 : Fintype.card aux_sym_5369 = Fintype.card k ^ Module.finrank k aux_sym_5369 := Module.card_eq_pow_finrank
  have h_step_48193 : Module.finrank k aux_sym_5369 ≤ A := by
    rw [IntermediateField.adjoin.finrank aux_sym_6026]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd k b hb) aux_sym_706).trans hfA
  have h_step_44332 : 0 < Module.finrank k aux_sym_5369 := Module.finrank_pos
  let aux_sym_8407 : aux_sym_5369 := ⟨b, IntermediateField.mem_adjoin_simple_self k b⟩
  let G := g.map (Polynomial.aeval aux_sym_8407).toRingHom
  have h_step_40784 : G.Monic := hgm.map _
  have h_step_53182 : G.natDegree ≤ D := by
    rw [hgm.natDegree_map]; exact h_step_234
  have hG : Polynomial.aeval z G = 0 := by
    have hc1 : (algebraMap (↥aux_sym_5369) F).comp (Polynomial.aeval aux_sym_8407).toRingHom =
        (Polynomial.aeval (R := k) b).toRingHom := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_C]
        rfl
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_X]
        rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc1, hz]
  have hzi : IsIntegral aux_sym_5369 z := ⟨G, h_step_40784, hG⟩
  let aux_sym_4354 := IntermediateField.adjoin aux_sym_5369 {z}
  have : FiniteDimensional aux_sym_5369 aux_sym_4354 := IntermediateField.adjoin.finiteDimensional hzi
  have : Finite aux_sym_4354 := Module.finite_of_finite aux_sym_5369
  let _ : Fintype aux_sym_4354 := Fintype.ofFinite _
  have aux_sym_5488 : Fintype.card aux_sym_4354 = Fintype.card aux_sym_5369 ^ Module.finrank aux_sym_5369 aux_sym_4354 :=
    Module.card_eq_pow_finrank
  have h_step_15059 : Module.finrank aux_sym_5369 aux_sym_4354 ≤ D := by
    rw [IntermediateField.adjoin.finrank hzi]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd aux_sym_5369 _ hG) h_step_40784.ne_zero).trans h_step_53182
  have h_step_11838 : 0 < Module.finrank aux_sym_5369 aux_sym_4354 := Module.finrank_pos
  obtain ⟨j, hj⟩ : Module.finrank k aux_sym_5369 * Module.finrank aux_sym_5369 aux_sym_4354 ∣ (A * D).factorial :=
    Nat.dvd_factorial (Nat.mul_pos h_step_44332 h_step_11838) (Nat.mul_le_mul h_step_48193 h_step_15059)
  have key := FiniteField.pow_card_pow j
    (⟨z, IntermediateField.mem_adjoin_simple_self aux_sym_5369 _⟩ : aux_sym_4354)
  rw [aux_sym_5488, aux_sym_1538, ← pow_mul, ← pow_mul, ← mul_assoc, ← hj] at key
  exact congrArg Subtype.val key

theorem card_mem_of_poly_ideal_lem [Fintype k] (P : Ideal (aux_decl_438 (aux_sym_353 k))) [P.IsMaximal]
    (f : Polynomial k) (aux_sym_706 : f ≠ 0) (A D : ℕ) (hfA : f.natDegree ≤ A)
    (hfP : Polynomial.aeval (⟨aux_sym_353 k, aux_mem_lem_1814⟩ : aux_decl_438 (aux_sym_353 k)) f ∈ P)
    (y : aux_decl_438 (aux_sym_353 k)) (hyi : IsIntegral (Polynomial k) (y : AuxNs101 k))
    (h_step_27721 : (minpoly (Polynomial k) (y : AuxNs101 k)).natDegree ≤ D) :
    y ^ (Fintype.card k ^ (A * D).factorial) - y ∈ P := by
  let _ : Field (aux_decl_438 (aux_sym_353 k) ⧸ P) := Ideal.Quotient.field P
  let aux_sym_569 : aux_decl_438 (aux_sym_353 k) := ⟨aux_sym_353 k, aux_mem_lem_1814⟩
  let π := Ideal.Quotient.mkₐ k P
  have hb : Polynomial.aeval (π aux_sym_569) f = 0 := by
    rw [Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.2 hfP]
  have hgm : (minpoly (Polynomial k) (y : AuxNs101 k)).Monic := minpoly.monic hyi
  have hz : (minpoly (Polynomial k) (y : AuxNs101 k)).eval₂ (Polynomial.aeval (π aux_sym_569)).toRingHom
      (π y) = 0 := by
    have hc1 : (Polynomial.aeval (R := k) (π aux_sym_569)).toRingHom =
        π.toRingHom.comp (Polynomial.aeval (R := k) aux_sym_569).toRingHom := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_C, AlgHom.commutes]
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_X]
    rw [hc1]
    refine (Polynomial.hom_eval₂ (minpoly (Polynomial k) (y : AuxNs101 k))
      (Polynomial.aeval (R := k) aux_sym_569).toRingHom π.toRingHom y).symm.trans ?_
    rw [poly_aeval_eq_zero_lem_9 y _ (minpoly.aeval _ _), map_zero]
  have key := card_eq_of_poly_aeval_lem f aux_sym_706 A D hfA (π aux_sym_569) (π y) hb _ hgm h_step_27721 hz
  rw [← Ideal.Quotient.eq]
  simpa [π, map_pow] using key

theorem of_ideal_ring_hom_lem_2 (P : Ideal (aux_decl_438 (aux_sym_353 k))) [hP : P.IsPrime]
    (O : ValuationSubring (AuxNs101 k))
    (hO : ∀ x, x ∈ O ↔ ∃ a b : aux_decl_438 (aux_sym_353 k), b ∉ P ∧ x * b = a)
    (hN : ∀ x : aux_decl_438 (aux_sym_353 k), x.1 ∈ O.nonunits ↔ x ∈ P)
    (φ : AuxNs101 k →+* AuxNs101 k) (Q : ℕ)
    (h_step_28861 : ∀ x ∈ aux_decl_438 (aux_sym_353 k), φ x ∈ aux_decl_438 (aux_sym_353 k))
    (hφ : ∀ x : aux_decl_438 (aux_sym_353 k), (⟨φ x, h_step_28861 x x.2⟩ : aux_decl_438 (aux_sym_353 k)) - x ^ Q ∈ P) :
    AuxNs56 O φ (· ^ Q) := by
  intro x hx
  obtain ⟨a, b, hb, hab⟩ := (hO x).1 hx
  let h_step_30210 : aux_decl_438 (aux_sym_353 k) := ⟨φ a, h_step_28861 a a.2⟩
  let h_step_51544 : aux_decl_438 (aux_sym_353 k) := ⟨φ b, h_step_28861 b b.2⟩
  have h_step_53993 : b ^ Q ∉ P := fun h => hb (hP.mem_of_pow_mem Q h)
  have h_step_17733 : h_step_51544 ∉ P := by
    intro h
    apply h_step_53993
    have : b ^ Q = h_step_51544 - (h_step_51544 - b ^ Q) := by ring
    rw [this]
    exact P.sub_mem h (hφ b)
  have h_step_46656 : φ x * φ b = φ a := by rw [← map_mul, hab]
  have h_step_15766 : φ x ∈ O := (hO _).2 ⟨h_step_30210, h_step_51544, h_step_17733, h_step_46656⟩
  refine ⟨h_step_15766, O.pow_mem hx Q, ?_⟩
  let B : aux_decl_438 (aux_sym_353 k) := h_step_51544 * b ^ Q
  have hB : B ∉ P := by
    intro h
    rcases hP.mem_or_mem h with h | h
    · exact h_step_17733 h
    · exact h_step_53993 h
  let n : aux_decl_438 (aux_sym_353 k) := h_step_30210 * b ^ Q - a ^ Q * h_step_51544
  have hn : n ∈ P := by
    have : n = (h_step_30210 - a ^ Q) * b ^ Q - a ^ Q * (h_step_51544 - b ^ Q) := by ring
    rw [this]
    exact P.sub_mem (P.mul_mem_right _ (hφ a)) (P.mul_mem_left _ (hφ b))
  have hab' : x ^ Q * (b : AuxNs101 k) ^ Q = (a : AuxNs101 k) ^ Q := by rw [← mul_pow, hab]
  have aux_sym_8200 : (φ x - x ^ Q) * (B : AuxNs101 k) = (n : AuxNs101 k) := by
    simp only [B, n, h_step_30210, h_step_51544, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_pow]
    linear_combination ((b : AuxNs101 k) ^ Q) * h_step_46656 - (φ b) * hab'
  have h_step_48952 : (B : AuxNs101 k) ∈ O :=
    (hO _).2 ⟨B, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h),
    by simp⟩
  have hv1 : O.valuation (B : AuxNs101 k) = 1 := by
    have h1 := (O.valuation_le_one_iff _).2 h_step_48952
    have h2 : ¬ O.valuation (B : AuxNs101 k) < 1 := fun h => hB ((hN B).1
      ((O.mem_nonunits_iff).2 h))
    exact le_antisymm h1 (not_lt.1 h2)
  have h_step_48820 : O.valuation (n : AuxNs101 k) < 1 := (O.mem_nonunits_iff).1 ((hN n).2 hn)
  rw [O.mem_nonunits_iff]
  rw [← aux_sym_8200, map_mul, hv1, mul_one] at h_step_48820
  exact h_step_48820

end h_step_8253

section h_step_25803

variable {k : Type} [Field k]

theorem finrank_alg_hom_eq_of_intermediate_field_lem [Fintype k] (hconj : AuxNs446) (s : Set (AuxNs101 k))
    (E : IntermediateField (RatFunc k) (AuxNs101 k)) [FiniteDimensional (RatFunc k) E]
    (h_step_2048 : insert (aux_sym_353 k) s ⊆ E) (P : Ideal (aux_decl_438 (aux_sym_353 k))) [P.IsMaximal]
    (f : Polynomial k) (aux_sym_706 : f ≠ 0) (A : ℕ) (hfA : f.natDegree ≤ A)
    (hfP : Polynomial.aeval (⟨aux_sym_353 k, aux_mem_lem_1814⟩ : aux_decl_438 (aux_sym_353 k)) f ∈ P) :
    ∃ φ : AuxNs101 k ≃ₐ[k] AuxNs101 k, (∀ x ∈ insert (aux_sym_353 k) s, φ x = x) ∧
      ∃ hS : ∀ x ∈ aux_decl_438 (aux_sym_353 k), φ x ∈ aux_decl_438 (aux_sym_353 k),
        ∀ x : aux_decl_438 (aux_sym_353 k), (⟨φ x, hS x x.2⟩ : aux_decl_438 (aux_sym_353 k)) -
          x ^ (Fintype.card k ^ (A * Module.finrank (RatFunc k) E).factorial) ∈ P := by
  classical
  obtain ⟨p, hchar⟩ := CharP.exists k
  have hp : p.Prime := CharP.char_is_prime k p
  have : ExpChar k p := ExpChar.prime hp
  let D := Module.finrank (RatFunc k) E
  let Q := Fintype.card k ^ (A * D).factorial
  let L := perfectClosure E (AuxNs101 k)
  have : ExpChar E p := expChar_of_injective_ringHom (algebraMap k E).injective p
  have : Algebra.IsAlgebraic E (AuxNs101 k) := Algebra.IsAlgebraic.tower_top (K := RatFunc k) E
  have : Algebra.IsAlgebraic L (AuxNs101 k) := Algebra.IsAlgebraic.tower_top (K := E) L
  have : IsAlgClosure L (AuxNs101 k) := ⟨inferInstance, inferInstance⟩
  have : IsGalois L (AuxNs101 k) := ⟨⟩
  let S := aux_decl_438 (aux_sym_353 k)
  let _ : Field (S ⧸ P) := Ideal.Quotient.field P
  have : ExpChar (S ⧸ P) p := expChar_of_injective_ringHom (algebraMap k (S ⧸ P)).injective p
  have hfix : ∀ z ∈ E, ∀ σ : AuxNs101 k ≃ₐ[L] AuxNs101 k, σ z = z := by
    intro z hz σ
    have h_step_45742 : z ∈ L := by
      simpa using IntermediateField.algebraMap_mem L (⟨z, hz⟩ : E)
    exact σ.commutes (⟨z, h_step_45742⟩ : L)
  have h_step_1651 : ∀ c : k, algebraMap k (AuxNs101 k) c ∈ E := fun c => by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) (AuxNs101 k)]
    exact E.algebraMap_mem _
  have h_step_1203 : aux_sym_353 k ∈ E := h_step_2048 (Set.mem_insert _ _)
  have hstab : ∀ σ : AuxNs101 k ≃ₐ[L] AuxNs101 k, ∀ x ∈ S.toSubring, σ x ∈ S.toSubring :=
    fun σ x hx => mem_of_ring_hom_alg_hom_lem_3 (σ : AuxNs101 k →+* AuxNs101 k)
      (fun c => hfix _ (h_step_1651 c) σ) (hfix _ h_step_1203 σ) x hx
  let j : S.toSubring →+* S := S.toSubring.subtype.codRestrict S (fun x => x.2)
  let fr : S →+* S := (FiniteField.frobeniusAlgHom k S).toRingHom ^ (A * D).factorial
  have hfr : ∀ x : S, fr x = x ^ Q := card_eq_lem_9 _
  let e : S.toSubring →+* S ⧸ P := (Ideal.Quotient.mk P).comp j
  let e' : S.toSubring →+* S ⧸ P := (Ideal.Quotient.mk P).comp (fr.comp j)
  have h_step_43093 : ∀ (x : S.toSubring) (c : L), (x : AuxNs101 k) = algebraMap L (AuxNs101 k) c →
      e x = e' x := by
    intro x c hxc
    obtain ⟨n, w, hw⟩ := (mem_perfectClosure_iff_pow_mem p).1 c.2
    let y : S := (j x) ^ (p ^ n)
    have h_step_40408 : (y : AuxNs101 k) ∈ E := by
      have hy : (y : AuxNs101 k) = (c : AuxNs101 k) ^ p ^ n := by
        rw [Subalgebra.coe_pow]
        exact congrArg (fun z => z ^ p ^ n) hxc
      rw [hy, ← hw]
      exact w.2
    have hyi := poly_lem_164 y.2
    have hres := card_mem_of_poly_ideal_lem P f aux_sym_706 A D hfA hfP y hyi
      (poly_finrank_le_of_intermediate_field_lem_2 E h_step_40408 hyi)
    have h1 : (Ideal.Quotient.mk P (j x) ^ Q) ^ p ^ n = (Ideal.Quotient.mk P (j x)) ^ p ^ n := by
      rw [pow_right_comm, ← map_pow, ← map_pow]
      exact Ideal.Quotient.eq.2 hres
    have h2 : Ideal.Quotient.mk P (j x) ^ Q = Ideal.Quotient.mk P (j x) :=
      iterateFrobenius_inj (S ⧸ P) p n
        (by rw [iterateFrobenius_def, iterateFrobenius_def]; exact h1)
    simp only [e, e', RingHom.coe_comp, comp_apply, hfr, map_pow]
    exact h2.symm
  obtain ⟨σ, hσ⟩ := hconj L (AuxNs101 k) (S ⧸ P) S.toSubring hstab e e' h_step_43093
  refine ⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun c => hfix _ (h_step_1651 c) σ), ?_,
    fun x hx => hstab σ x hx, ?_⟩
  · intro x hx
    exact hfix x (h_step_2048 hx) σ
  · intro x
    have h := hσ ⟨x.1, x.2⟩
    simp only [e, e', RingHom.coe_comp, comp_apply, hfr] at h
    rw [← Ideal.Quotient.eq]
    exact h.symm

end h_step_25803

theorem aux_lem_30507 : auxDef_2649 := by
  intro hconj hloc k _ _ s N hs
  classical
  let E := IntermediateField.adjoin (RatFunc k) (insert (aux_sym_353 k) s)
  have : Finite (insert (aux_sym_353 k) s : Set (AuxNs101 k)) := (hs.insert _).to_subtype
  have : FiniteDimensional (RatFunc k) E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  obtain ⟨f, hfinj, hfb⟩ := poly_eq_lem_170 k N
  choose b aux_sym_6026 h_step_5610 using hfb
  let A := Finset.univ.sup (fun i => (f i).natDegree)
  have hfA : ∀ i, (f i).natDegree ≤ A := fun i =>
    Finset.le_sup (f := fun i => (f i).natDegree) (Finset.mem_univ i)
  have aux_sym_706 : ∀ i, f i ≠ 0 := fun i => by rw [h_step_5610 i]; exact minpoly.ne_zero (aux_sym_6026 i)
  have h_step_30869 : ∀ i, 0 < (f i).natDegree := fun i => by
    rw [h_step_5610 i]; exact minpoly.natDegree_pos (aux_sym_6026 i)
  choose P h_step_2512 hfP using fun i => poly_ideal_mem_lem (h_step_30869 i)
  have hL := fun i => hloc k (aux_sym_353 k) (P i) (Or.inl rfl) (h_step_2512 i)
  choose c hc using fun i => (hL i).1 ⟨aux_sym_353 k, aux_mem_lem_1814⟩
  choose O hO hN using fun i => (hL i).2
  have h_step_2048 : insert (aux_sym_353 k) s ⊆ E := IntermediateField.subset_adjoin _ _
  have hfr := fun i => @finrank_alg_hom_eq_of_intermediate_field_lem k _ _ hconj s E _ h_step_2048 (P i) (h_step_2512 i) (f i)
    (aux_sym_706 i) A (hfA i) (hfP i)
  choose φ h_step_39543 h_step_28861 hφ using hfr
  have aux_sym_5102 : ∀ i, Polynomial.aeval (c i : AuxNs101 k) (f i) = 0 := by
    intro i
    let aux_sym_569 : aux_decl_438 (aux_sym_353 k) := ⟨aux_sym_353 k, aux_mem_lem_1814⟩
    have h_step_7877 : Polynomial.aeval (c i) (f i) ∈ P i := by
      obtain ⟨r, hr⟩ := Polynomial.sub_dvd_eval_sub (c i) aux_sym_569
        ((f i).map (algebraMap k (aux_decl_438 (aux_sym_353 k))))
      rw [Polynomial.eval_map_algebraMap, Polynomial.eval_map_algebraMap] at hr
      have hsplit : Polynomial.aeval (c i) (f i) =
          (Polynomial.aeval (c i) (f i) - Polynomial.aeval aux_sym_569 (f i)) +
            Polynomial.aeval aux_sym_569 (f i) := by
        ring
      rw [hsplit, hr]
      refine (P i).add_mem ((P i).mul_mem_right r ?_) (hfP i)
      have := (P i).neg_mem (hc i).2
      rwa [neg_sub] at this
    have halg : IsAlgebraic k ((Polynomial.aeval (c i) (f i) : aux_decl_438 (aux_sym_353 k)) : AuxNs101 k) := by
      rw [poly_aeval_lem_10]
      exact ((mem_integralClosure_iff _ _).1 (adjoin_le_integralClosure (hc i).1.isIntegral
        (Polynomial.aeval_mem_adjoin_singleton k _))).isAlgebraic
    have h0 := eq_zero_of_ideal_lem_6 (h_step_2512 i).ne_top halg h_step_7877
    have := congrArg Subtype.val h0
    rwa [poly_aeval_lem_10] at this
  have aux_sym_2099 : ∀ i, f i = minpoly k (c i : AuxNs101 k) := fun i =>
    minpoly.eq_of_irreducible_of_monic (by rw [h_step_5610 i]; exact minpoly.irreducible (aux_sym_6026 i))
      (aux_sym_5102 i) (by rw [h_step_5610 i]; exact minpoly.monic (aux_sym_6026 i))
  refine ⟨(A * Module.finrank (RatFunc k) E).factorial, fun i => (c i : AuxNs101 k), O, φ,
    Nat.factorial_pos _, ?_, fun i => ⟨(hc i).1, ?_, ?_, h_step_39543 i, ?_⟩⟩
  · intro i j hij
    apply hfinj
    rw [aux_sym_2099 i, aux_sym_2099 j]
    simp only at hij
    rw [hij]
  · intro y hy
    exact (hO i y).2 ⟨⟨y, hy⟩, 1, fun h => (h_step_2512 i).ne_top ((Ideal.eq_top_iff_one _).2 h),
      by simp⟩
  · exact (hN i (⟨aux_sym_353 k, aux_mem_lem_1814⟩ - c i)).2 (hc i).2
  · exact of_ideal_ring_hom_lem_2 (P i) (O i) (hO i) (hN i) (φ i : AuxNs101 k →+* AuxNs101 k) _
      (h_step_28861 i) (hφ i)

end aux_sym_5167.aux_sym_6953.aux_sym_8254
