import Proofs.ArtinGalois.SemiabelianArtinGaloisNs8

noncomputable section

namespace Arithmetic2.AbelianHeights.Semiabelian

open Function

section h_step_hyp_21524

variable {k : Type} [Field k]

theorem artin_galois_mem_lem_902 : polynomialRingsDef_42 k ∈ valPrimeDef (polynomialRingsDef_42 k) :=
  (mem_integralClosure_iff _ _).2 (isIntegral_algebraMap (R := Algebra.adjoin k {polynomialRingsDef_42 k})
    (x := ⟨polynomialRingsDef_42 k, Algebra.self_mem_adjoin_singleton k _⟩))

theorem artin_galois_mem_lem_206 {c : ArtinGaloisNs8 k} (hc : IsAlgebraic k c) :
    c ∈ valPrimeDef (polynomialRingsDef_42 k) :=
  (mem_integralClosure_iff _ _).2 (hc.isIntegral.tower_top (A := Algebra.adjoin k {polynomialRingsDef_42 k}))

theorem poly_eq_lem_112 :
    algebraMap (Polynomial k) (ArtinGaloisNs8 k) = (Polynomial.aeval (polynomialRingsDef_42 k)).toRingHom := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · rw [IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) (ArtinGaloisNs8 k), RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
    simp
  · simp [polynomialRingsDef_42, IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) (ArtinGaloisNs8 k),
      RatFunc.algebraMap_X]

theorem poly_eq_lem_340 (x : valPrimeDef (polynomialRingsDef_42 k)) (f : Polynomial k) :
    ((Polynomial.aeval x f : valPrimeDef (polynomialRingsDef_42 k)) : ArtinGaloisNs8 k) =
      Polynomial.aeval (x : ArtinGaloisNs8 k) f := by
  simpa using (Polynomial.aeval_algHom_apply
    (IsScalarTower.toAlgHom k (valPrimeDef (polynomialRingsDef_42 k)) (ArtinGaloisNs8 k)) x f).symm

theorem poly_prop_lem_26 {y : ArtinGaloisNs8 k} (hy : y ∈ valPrimeDef (polynomialRingsDef_42 k)) :
    IsIntegral (Polynomial k) y := by
  obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := (mem_integralClosure_iff _ _).1 hy
  let ψ : Polynomial k →ₐ[k] Algebra.adjoin k {polynomialRingsDef_42 k} :=
    Polynomial.aeval ⟨polynomialRingsDef_42 k, Algebra.self_mem_adjoin_singleton k _⟩
  have hψ : Surjective ψ := by
    rintro ⟨r, hr⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hr
    obtain ⟨h, rfl⟩ := hr
    exact ⟨h, Subtype.ext (by simp [ψ, Polynomial.aeval_subalgebra_coe])⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective ψ.toRingHom hψ p)) matrix_linear_eq_lem_7668
  refine ⟨q, hqm, ?_⟩
  have hcomp : algebraMap (Polynomial k) (ArtinGaloisNs8 k) =
      (algebraMap (Algebra.adjoin k {polynomialRingsDef_42 k}) (ArtinGaloisNs8 k)).comp ψ.toRingHom := by
    rw [poly_eq_lem_112]
    refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [ψ]
  rw [hcomp, ← Polynomial.eval₂_map, hq]
  exact hp

theorem artin_galois_mem_lem_344 (τ : ArtinGaloisNs8 k →+* ArtinGaloisNs8 k)
    (hk : ∀ c : k, τ (algebraMap k _ c) = algebraMap k _ c) (ht : τ (polynomialRingsDef_42 k) = polynomialRingsDef_42 k) :
    ∀ x ∈ valPrimeDef (polynomialRingsDef_42 k), τ x ∈ valPrimeDef (polynomialRingsDef_42 k) := by
  have hR : ∀ r ∈ Algebra.adjoin k {polynomialRingsDef_42 k}, τ r = r := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact ht
    | algebraMap c => exact hk c
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  intro x hx
  obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := (mem_integralClosure_iff _ _).1 hx
  refine (mem_integralClosure_iff _ _).2 ⟨p, matrix_linear_eq_lem_7668, ?_⟩
  have hc : τ.comp (algebraMap (Algebra.adjoin k {polynomialRingsDef_42 k}) (ArtinGaloisNs8 k)) = algebraMap _ _ := by
    ext r; exact hR r.1 r.2
  rw [← hc, ← Polynomial.hom_eval₂, hp, map_zero]

theorem artin_galois_eq_zero_of_ideal_lem_4 {P : Ideal (valPrimeDef (polynomialRingsDef_42 k))} (hP : P ≠ ⊤)
    {z : valPrimeDef (polynomialRingsDef_42 k)} (hz : IsAlgebraic k (z : ArtinGaloisNs8 k)) (h_step_hyp_8818 : z ∈ P) : z = 0 := by
  by_contra h
  have h_step_hyp_21172 : (z : ArtinGaloisNs8 k) ≠ 0 := fun h' => h (Subtype.ext h')
  have hinv := artin_galois_mem_lem_206 hz.inv
  exact hP (Ideal.eq_top_of_isUnit_mem P h_step_hyp_8818
    (IsUnit.of_mul_eq_one (a := z) ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ h_step_hyp_21172))))

theorem card_eq_lem_26 [Fintype k] {R : Type} [CommRing R] [Algebra k R] (n : ℕ)
    (x : R) : ((FiniteField.frobeniusAlgHom k R).toRingHom ^ n) x = x ^ (Fintype.card k ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [RingHom.coe_pow] at ih ⊢
    rw [Function.iterate_succ_apply', ih]
    simp [← pow_mul, pow_succ]

end h_step_hyp_21524

section h_step_hyp_21028

variable {k : Type} [Field k]

theorem artin_galois_eq_of_poly_inj_lem (k : Type) [Field k] (N : ℕ) :
    ∃ f : Fin N → Polynomial k, Injective f ∧
      ∀ i, ∃ b : ArtinGaloisNs8 k, IsIntegral k b ∧ f i = minpoly k b := by
  let A : Set (ArtinGaloisNs8 k) := {b | IsIntegral k b}
  let M : Set (Polynomial k) := (fun b => minpoly k b) '' A
  have hA : A.Infinite := by
    have : IsAlgClosed (algebraicClosure k (ArtinGaloisNs8 k)) :=
      (inferInstance : IsAlgClosure k (algebraicClosure k (ArtinGaloisNs8 k))).isAlgClosed
    have hsub : Set.range (fun x : algebraicClosure k (ArtinGaloisNs8 k) => (x : ArtinGaloisNs8 k)) ⊆ A := by
      rintro _ ⟨x, rfl⟩
      exact (mem_algebraicClosure_iff.1 x.2).isIntegral
    exact Set.Infinite.mono hsub (Set.infinite_range_of_injective Subtype.val_injective)
  have hM : M.Infinite := by
    intro hfin
    apply hA
    refine (hfin.biUnion fun f _ => f.rootSet_finite (ArtinGaloisNs8 k)).subset ?_
    intro b hb
    simp only [Set.mem_iUnion]
    refine ⟨minpoly k b, ⟨b, hb, rfl⟩, ?_⟩
    rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero hb, minpoly.aeval k b⟩
  let e := hM.natEmbedding
  refine ⟨fun i => (e i.val).1, fun i j h => Fin.ext (e.injective (Subtype.ext h)), fun i => ?_⟩
  obtain ⟨b, hb, hbe⟩ := (e i.val).2
  exact ⟨b, hb, hbe.symm⟩

theorem poly_ideal_mem_of_nat_deg_lem {f : Polynomial k} (hf : 0 < f.natDegree) :
    ∃ P : Ideal (valPrimeDef (polynomialRingsDef_42 k)), P.IsMaximal ∧
      Polynomial.aeval (⟨polynomialRingsDef_42 k, artin_galois_mem_lem_902⟩ : valPrimeDef (polynomialRingsDef_42 k)) f ∈ P := by
  let MatrixLinearNs1918 := Algebra.adjoin k {polynomialRingsDef_42 k}
  let t0 : MatrixLinearNs1918 := ⟨polynomialRingsDef_42 k, Algebra.self_mem_adjoin_singleton k _⟩
  have matrix_linear_mem_lem_1702 : Transcendental k (polynomialRingsDef_42 k) := by
    unfold polynomialRingsDef_42
    rw [transcendental_algebraMap_iff (algebraMap (RatFunc k) (ArtinGaloisNs8 k)).injective]
    exact RatFunc.transcendental_X
  have h_eq_hyp_2426 : ¬ IsUnit (Polynomial.aeval t0 f) := by
    rintro ⟨u, hu⟩
    obtain ⟨h, hh⟩ : ∃ h : Polynomial k, Polynomial.aeval (polynomialRingsDef_42 k) h = ((u⁻¹ : MatrixLinearNs1918ˣ) : MatrixLinearNs1918) := by
      have := ((u⁻¹ : MatrixLinearNs1918ˣ) : MatrixLinearNs1918).2
      change _ ∈ Algebra.adjoin k {polynomialRingsDef_42 k} at this
      rw [Algebra.adjoin_singleton_eq_range_aeval] at this
      obtain ⟨h, hh⟩ := this
      exact ⟨h, hh⟩
    have h1 : Polynomial.aeval (polynomialRingsDef_42 k) (f * h - 1) = 0 := by
      have hmul : ((u : MatrixLinearNs1918) * ((u⁻¹ : MatrixLinearNs1918ˣ) : MatrixLinearNs1918)) = 1 := u.mul_inv
      rw [hu] at hmul
      have hc := congrArg Subtype.val hmul
      rw [map_sub, map_mul, map_one, hh, ← sub_eq_zero.2 hc]
      simp [t0, MatrixLinearNs1918, Polynomial.aeval_subalgebra_coe]
    have h2 : f * h - 1 = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      exact matrix_linear_mem_lem_1702 ⟨_, coeff_ne_zero_of_val_lem, h1⟩
    have h3 : IsUnit f := IsUnit.of_mul_eq_one h (sub_eq_zero.1 h2)
    have := Polynomial.natDegree_eq_zero_of_isUnit h3
    omega
  obtain ⟨P0, hP0, h_step_hyp_59970⟩ := Ideal.exists_le_maximal (Ideal.span {Polynomial.aeval t0 f})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := valPrimeDef (polynomialRingsDef_42 k)) P0 (by
      intro x hx
      have hx0 : x = 0 := Subtype.ext (by
        have := congrArg Subtype.val ((RingHom.mem_ker).1 hx)
        exact this)
      rw [hx0]; exact P0.zero_mem)
  refine ⟨Q, hQ, ?_⟩
  have hmem : Polynomial.aeval t0 f ∈ Q.under MatrixLinearNs1918 := hQP ▸ h_step_hyp_59970 (Ideal.subset_span rfl)
  have heq : algebraMap MatrixLinearNs1918 (valPrimeDef (polynomialRingsDef_42 k)) (Polynomial.aeval t0 f) =
      Polynomial.aeval (⟨polynomialRingsDef_42 k, artin_galois_mem_lem_902⟩ : valPrimeDef (polynomialRingsDef_42 k)) f := by
    apply Subtype.ext
    rw [poly_eq_lem_340]
    simp [t0, MatrixLinearNs1918, Polynomial.aeval_subalgebra_coe]
  rw [← heq]
  exact hmem

theorem poly_finrank_nat_deg_le_lem (E : IntermediateField (RatFunc k) (ArtinGaloisNs8 k))
    [FiniteDimensional (RatFunc k) E] {y : ArtinGaloisNs8 k} (h_submodule_mem_hyp_62 : y ∈ E)
    (hyi : IsIntegral (Polynomial k) y) :
    (minpoly (Polynomial k) y).natDegree ≤ Module.finrank (RatFunc k) E := by
  have h1 := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc k) hyi
  have h2 : (minpoly (RatFunc k) y).natDegree ≤ Module.finrank (RatFunc k) E := by
    rw [← IntermediateField.minpoly_eq (⟨y, h_submodule_mem_hyp_62⟩ : E)]
    exact minpoly.natDegree_le _
  rwa [h1, Polynomial.natDegree_map_eq_of_injective
    (IsFractionRing.injective (Polynomial k) (RatFunc k))] at h2

end h_step_hyp_21028

section h_step_hyp_9400

variable {k : Type} [Field k]

theorem poly_eq_zero_lem_42 (y : valPrimeDef (polynomialRingsDef_42 k)) (g : Polynomial (Polynomial k))
    (hg : Polynomial.aeval (y : ArtinGaloisNs8 k) g = 0) :
    g.eval₂ (Polynomial.aeval (⟨polynomialRingsDef_42 k, artin_galois_mem_lem_902⟩ : valPrimeDef (polynomialRingsDef_42 k))).toRingHom y
      = 0 := by
  apply Subtype.ext
  have hc : (algebraMap (valPrimeDef (polynomialRingsDef_42 k)) (ArtinGaloisNs8 k)).comp
      (Polynomial.aeval (⟨polynomialRingsDef_42 k, artin_galois_mem_lem_902⟩ : valPrimeDef (polynomialRingsDef_42 k))).toRingHom =
      algebraMap (Polynomial k) (ArtinGaloisNs8 k) := by
    rw [poly_eq_lem_112]
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_C]
      rfl
    · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_X]
      rfl
  have := Polynomial.hom_eval₂ g
    (Polynomial.aeval (⟨polynomialRingsDef_42 k, artin_galois_mem_lem_902⟩ : valPrimeDef (polynomialRingsDef_42 k))).toRingHom
    (algebraMap (valPrimeDef (polynomialRingsDef_42 k)) (ArtinGaloisNs8 k)) y
  rw [hc] at this
  exact this.trans hg

theorem card_eq_of_poly_nat_deg_lem [Fintype k] {F : Type} [Field F] [Algebra k F]
    (f : Polynomial k) (core_arithmetic_eq_zero_lem_46 : f ≠ 0) (A D : ℕ) (hfA : f.natDegree ≤ A) (b z : F)
    (hb : Polynomial.aeval b f = 0) (g : Polynomial (Polynomial k)) (hgm : g.Monic)
    (h_mem_hyp_16 : g.natDegree ≤ D) (hz : g.eval₂ (Polynomial.aeval b).toRingHom z = 0) :
    z ^ (Fintype.card k ^ (A * D).factorial) = z := by
  classical
  have matrix_linear_eq_lem_7622 : IsIntegral k b := (show IsAlgebraic k b from ⟨f, core_arithmetic_eq_zero_lem_46, hb⟩).isIntegral
  let PolynomialRingsNs1186 := IntermediateField.adjoin k {b}
  have : FiniteDimensional k PolynomialRingsNs1186 := IntermediateField.adjoin.finiteDimensional matrix_linear_eq_lem_7622
  have : Finite PolynomialRingsNs1186 := Module.finite_of_finite k
  let _ : Fintype PolynomialRingsNs1186 := Fintype.ofFinite _
  have core_arithmetic_eq_lem_3242 : Fintype.card PolynomialRingsNs1186 = Fintype.card k ^ Module.finrank k PolynomialRingsNs1186 := Module.card_eq_pow_finrank
  have h_finrank_le_hyp_146 : Module.finrank k PolynomialRingsNs1186 ≤ A := by
    rw [IntermediateField.adjoin.finrank matrix_linear_eq_lem_7622]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd k b hb) core_arithmetic_eq_zero_lem_46).trans hfA
  have h_finrank_lt_hyp_20 : 0 < Module.finrank k PolynomialRingsNs1186 := Module.finrank_pos
  let mvpoly_poly_eq_lem_1986 : PolynomialRingsNs1186 := ⟨b, IntermediateField.mem_adjoin_simple_self k b⟩
  let G := g.map (Polynomial.aeval mvpoly_poly_eq_lem_1986).toRingHom
  have h_measurable_hyp_90 : G.Monic := hgm.map _
  have h_supp_le_hyp_2 : G.natDegree ≤ D := by
    rw [hgm.natDegree_map]; exact h_mem_hyp_16
  have hG : Polynomial.aeval z G = 0 := by
    have hc1 : (algebraMap (↥PolynomialRingsNs1186) F).comp (Polynomial.aeval mvpoly_poly_eq_lem_1986).toRingHom =
        (Polynomial.aeval (R := k) b).toRingHom := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_C]
        rfl
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_X]
        rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc1, hz]
  have hzi : IsIntegral PolynomialRingsNs1186 z := ⟨G, h_measurable_hyp_90, hG⟩
  let MatrixLinearNs1124 := IntermediateField.adjoin PolynomialRingsNs1186 {z}
  have : FiniteDimensional PolynomialRingsNs1186 MatrixLinearNs1124 := IntermediateField.adjoin.finiteDimensional hzi
  have : Finite MatrixLinearNs1124 := Module.finite_of_finite PolynomialRingsNs1186
  let _ : Fintype MatrixLinearNs1124 := Fintype.ofFinite _
  have has_deriv_eq_lem_62 : Fintype.card MatrixLinearNs1124 = Fintype.card PolynomialRingsNs1186 ^ Module.finrank PolynomialRingsNs1186 MatrixLinearNs1124 :=
    Module.card_eq_pow_finrank
  have h_finrank_le_hyp_48 : Module.finrank PolynomialRingsNs1186 MatrixLinearNs1124 ≤ D := by
    rw [IntermediateField.adjoin.finrank hzi]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd PolynomialRingsNs1186 _ hG) h_measurable_hyp_90.ne_zero).trans h_supp_le_hyp_2
  have h_finrank_lt_hyp_4 : 0 < Module.finrank PolynomialRingsNs1186 MatrixLinearNs1124 := Module.finrank_pos
  obtain ⟨j, hj⟩ : Module.finrank k PolynomialRingsNs1186 * Module.finrank PolynomialRingsNs1186 MatrixLinearNs1124 ∣ (A * D).factorial :=
    Nat.dvd_factorial (Nat.mul_pos h_finrank_lt_hyp_20 h_finrank_lt_hyp_4) (Nat.mul_le_mul h_finrank_le_hyp_146 h_finrank_le_hyp_48)
  have key := FiniteField.pow_card_pow j
    (⟨z, IntermediateField.mem_adjoin_simple_self PolynomialRingsNs1186 _⟩ : MatrixLinearNs1124)
  rw [has_deriv_eq_lem_62, core_arithmetic_eq_lem_3242, ← pow_mul, ← pow_mul, ← mul_assoc, ← hj] at key
  exact congrArg Subtype.val key

theorem card_mem_of_poly_ideal_lem [Fintype k] (P : Ideal (valPrimeDef (polynomialRingsDef_42 k))) [P.IsMaximal]
    (f : Polynomial k) (core_arithmetic_eq_zero_lem_46 : f ≠ 0) (A D : ℕ) (hfA : f.natDegree ≤ A)
    (hfP : Polynomial.aeval (⟨polynomialRingsDef_42 k, artin_galois_mem_lem_902⟩ : valPrimeDef (polynomialRingsDef_42 k)) f ∈ P)
    (y : valPrimeDef (polynomialRingsDef_42 k)) (hyi : IsIntegral (Polynomial k) (y : ArtinGaloisNs8 k))
    (h_mem_hyp_2138 : (minpoly (Polynomial k) (y : ArtinGaloisNs8 k)).natDegree ≤ D) :
    y ^ (Fintype.card k ^ (A * D).factorial) - y ∈ P := by
  let _ : Field (valPrimeDef (polynomialRingsDef_42 k) ⧸ P) := Ideal.Quotient.field P
  let coeffSumDef_6 : valPrimeDef (polynomialRingsDef_42 k) := ⟨polynomialRingsDef_42 k, artin_galois_mem_lem_902⟩
  let π := Ideal.Quotient.mkₐ k P
  have hb : Polynomial.aeval (π coeffSumDef_6) f = 0 := by
    rw [Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.2 hfP]
  have hgm : (minpoly (Polynomial k) (y : ArtinGaloisNs8 k)).Monic := minpoly.monic hyi
  have hz : (minpoly (Polynomial k) (y : ArtinGaloisNs8 k)).eval₂ (Polynomial.aeval (π coeffSumDef_6)).toRingHom
      (π y) = 0 := by
    have hc1 : (Polynomial.aeval (R := k) (π coeffSumDef_6)).toRingHom =
        π.toRingHom.comp (Polynomial.aeval (R := k) coeffSumDef_6).toRingHom := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_C, AlgHom.commutes]
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_X]
    rw [hc1]
    refine (Polynomial.hom_eval₂ (minpoly (Polynomial k) (y : ArtinGaloisNs8 k))
      (Polynomial.aeval (R := k) coeffSumDef_6).toRingHom π.toRingHom y).symm.trans ?_
    rw [poly_eq_zero_lem_42 y _ (minpoly.aeval _ _), map_zero]
  have key := card_eq_of_poly_nat_deg_lem f core_arithmetic_eq_zero_lem_46 A D hfA (π coeffSumDef_6) (π y) hb _ hgm h_mem_hyp_2138 hz
  rw [← Ideal.Quotient.eq]
  simpa [π, map_pow] using key

theorem artin_galois_prop_of_ideal_prime_lem_2 (P : Ideal (valPrimeDef (polynomialRingsDef_42 k))) [hP : P.IsPrime]
    (O : ValuationSubring (ArtinGaloisNs8 k))
    (hO : ∀ x, x ∈ O ↔ ∃ a b : valPrimeDef (polynomialRingsDef_42 k), b ∉ P ∧ x * b = a)
    (hN : ∀ x : valPrimeDef (polynomialRingsDef_42 k), x.1 ∈ O.nonunits ↔ x ∈ P)
    (φ : ArtinGaloisNs8 k →+* ArtinGaloisNs8 k) (Q : ℕ)
    (h_step_hyp_32750 : ∀ x ∈ valPrimeDef (polynomialRingsDef_42 k), φ x ∈ valPrimeDef (polynomialRingsDef_42 k))
    (hφ : ∀ x : valPrimeDef (polynomialRingsDef_42 k), (⟨φ x, h_step_hyp_32750 x x.2⟩ : valPrimeDef (polynomialRingsDef_42 k)) - x ^ Q ∈ P) :
    CoreArithmeticNs22 O φ (· ^ Q) := by
  intro x hx
  obtain ⟨a, b, hb, hab⟩ := (hO x).1 hx
  let h_step_hyp_34280 : valPrimeDef (polynomialRingsDef_42 k) := ⟨φ a, h_step_hyp_32750 a a.2⟩
  let h_step_hyp_58242 : valPrimeDef (polynomialRingsDef_42 k) := ⟨φ b, h_step_hyp_32750 b b.2⟩
  have h_eq_hyp_9456 : b ^ Q ∉ P := fun h => hb (hP.mem_of_pow_mem Q h)
  have h_step_hyp_20040 : h_step_hyp_58242 ∉ P := by
    intro h
    apply h_eq_hyp_9456
    have : b ^ Q = h_step_hyp_58242 - (h_step_hyp_58242 - b ^ Q) := by ring
    rw [this]
    exact P.sub_mem h (hφ b)
  have h_step_hyp_52698 : φ x * φ b = φ a := by rw [← map_mul, hab]
  have h_mem_hyp_1288 : φ x ∈ O := (hO _).2 ⟨h_step_hyp_34280, h_step_hyp_58242, h_step_hyp_20040, h_step_hyp_52698⟩
  refine ⟨h_mem_hyp_1288, O.pow_mem hx Q, ?_⟩
  let B : valPrimeDef (polynomialRingsDef_42 k) := h_step_hyp_58242 * b ^ Q
  have hB : B ∉ P := by
    intro h
    rcases hP.mem_or_mem h with h | h
    · exact h_step_hyp_20040 h
    · exact h_eq_hyp_9456 h
  let n : valPrimeDef (polynomialRingsDef_42 k) := h_step_hyp_34280 * b ^ Q - a ^ Q * h_step_hyp_58242
  have hn : n ∈ P := by
    have : n = (h_step_hyp_34280 - a ^ Q) * b ^ Q - a ^ Q * (h_step_hyp_58242 - b ^ Q) := by ring
    rw [this]
    exact P.sub_mem (P.mul_mem_right _ (hφ a)) (P.mul_mem_left _ (hφ b))
  have hab' : x ^ Q * (b : ArtinGaloisNs8 k) ^ Q = (a : ArtinGaloisNs8 k) ^ Q := by rw [← mul_pow, hab]
  have mvpoly_poly_tot_deg_le_lem_206 : (φ x - x ^ Q) * (B : ArtinGaloisNs8 k) = (n : ArtinGaloisNs8 k) := by
    simp only [B, n, h_step_hyp_34280, h_step_hyp_58242, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_pow]
    linear_combination ((b : ArtinGaloisNs8 k) ^ Q) * h_step_hyp_52698 - (φ b) * hab'
  have h_eq_hyp_8564 : (B : ArtinGaloisNs8 k) ∈ O :=
    (hO _).2 ⟨B, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h),
    by simp⟩
  have hv1 : O.valuation (B : ArtinGaloisNs8 k) = 1 := by
    have h1 := (O.valuation_le_one_iff _).2 h_eq_hyp_8564
    have h2 : ¬ O.valuation (B : ArtinGaloisNs8 k) < 1 := fun h => hB ((hN B).1
      ((O.mem_nonunits_iff).2 h))
    exact le_antisymm h1 (not_lt.1 h2)
  have h_eq_hyp_8526 : O.valuation (n : ArtinGaloisNs8 k) < 1 := (O.mem_nonunits_iff).1 ((hN n).2 hn)
  rw [O.mem_nonunits_iff]
  rw [← mvpoly_poly_tot_deg_le_lem_206, map_mul, hv1, mul_one] at h_eq_hyp_8526
  exact h_eq_hyp_8526

end h_step_hyp_9400

section h_step_hyp_29206

variable {k : Type} [Field k]

theorem artin_galois_prop_of_poly_ideal_lem [Fintype k] (hconj : CombinatoricsGraphNs38) (s : Set (ArtinGaloisNs8 k))
    (E : IntermediateField (RatFunc k) (ArtinGaloisNs8 k)) [FiniteDimensional (RatFunc k) E]
    (h_le_hyp_566 : insert (polynomialRingsDef_42 k) s ⊆ E) (P : Ideal (valPrimeDef (polynomialRingsDef_42 k))) [P.IsMaximal]
    (f : Polynomial k) (core_arithmetic_eq_zero_lem_46 : f ≠ 0) (A : ℕ) (hfA : f.natDegree ≤ A)
    (hfP : Polynomial.aeval (⟨polynomialRingsDef_42 k, artin_galois_mem_lem_902⟩ : valPrimeDef (polynomialRingsDef_42 k)) f ∈ P) :
    ∃ φ : ArtinGaloisNs8 k ≃ₐ[k] ArtinGaloisNs8 k, (∀ x ∈ insert (polynomialRingsDef_42 k) s, φ x = x) ∧
      ∃ hS : ∀ x ∈ valPrimeDef (polynomialRingsDef_42 k), φ x ∈ valPrimeDef (polynomialRingsDef_42 k),
        ∀ x : valPrimeDef (polynomialRingsDef_42 k), (⟨φ x, hS x x.2⟩ : valPrimeDef (polynomialRingsDef_42 k)) -
          x ^ (Fintype.card k ^ (A * Module.finrank (RatFunc k) E).factorial) ∈ P := by
  classical
  obtain ⟨p, hchar⟩ := CharP.exists k
  have hp : p.Prime := CharP.char_is_prime k p
  have : ExpChar k p := ExpChar.prime hp
  let D := Module.finrank (RatFunc k) E
  let Q := Fintype.card k ^ (A * D).factorial
  let L := perfectClosure E (ArtinGaloisNs8 k)
  have : ExpChar E p := expChar_of_injective_ringHom (algebraMap k E).injective p
  have : Algebra.IsAlgebraic E (ArtinGaloisNs8 k) := Algebra.IsAlgebraic.tower_top (K := RatFunc k) E
  have : Algebra.IsAlgebraic L (ArtinGaloisNs8 k) := Algebra.IsAlgebraic.tower_top (K := E) L
  have : IsAlgClosure L (ArtinGaloisNs8 k) := ⟨inferInstance, inferInstance⟩
  have : IsGalois L (ArtinGaloisNs8 k) := ⟨⟩
  let S := valPrimeDef (polynomialRingsDef_42 k)
  let _ : Field (S ⧸ P) := Ideal.Quotient.field P
  have : ExpChar (S ⧸ P) p := expChar_of_injective_ringHom (algebraMap k (S ⧸ P)).injective p
  have hfix : ∀ z ∈ E, ∀ σ : ArtinGaloisNs8 k ≃ₐ[L] ArtinGaloisNs8 k, σ z = z := by
    intro z hz σ
    have h_mem_hyp_3538 : z ∈ L := by
      simpa using IntermediateField.algebraMap_mem L (⟨z, hz⟩ : E)
    exact σ.commutes (⟨z, h_mem_hyp_3538⟩ : L)
  have h_le_hyp_464 : ∀ c : k, algebraMap k (ArtinGaloisNs8 k) c ∈ E := fun c => by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) (ArtinGaloisNs8 k)]
    exact E.algebraMap_mem _
  have h_mem_hyp_104 : polynomialRingsDef_42 k ∈ E := h_le_hyp_566 (Set.mem_insert _ _)
  have hstab : ∀ σ : ArtinGaloisNs8 k ≃ₐ[L] ArtinGaloisNs8 k, ∀ x ∈ S.toSubring, σ x ∈ S.toSubring :=
    fun σ x hx => artin_galois_mem_lem_344 (σ : ArtinGaloisNs8 k →+* ArtinGaloisNs8 k)
      (fun c => hfix _ (h_le_hyp_464 c) σ) (hfix _ h_mem_hyp_104 σ) x hx
  let j : S.toSubring →+* S := S.toSubring.subtype.codRestrict S (fun x => x.2)
  let fr : S →+* S := (FiniteField.frobeniusAlgHom k S).toRingHom ^ (A * D).factorial
  have hfr : ∀ x : S, fr x = x ^ Q := card_eq_lem_26 _
  let e : S.toSubring →+* S ⧸ P := (Ideal.Quotient.mk P).comp j
  let e' : S.toSubring →+* S ⧸ P := (Ideal.Quotient.mk P).comp (fr.comp j)
  have h_step_hyp_48690 : ∀ (x : S.toSubring) (c : L), (x : ArtinGaloisNs8 k) = algebraMap L (ArtinGaloisNs8 k) c →
      e x = e' x := by
    intro x c hxc
    obtain ⟨n, w, hw⟩ := (mem_perfectClosure_iff_pow_mem p).1 c.2
    let y : S := (j x) ^ (p ^ n)
    have h_submodule_mem_hyp_62 : (y : ArtinGaloisNs8 k) ∈ E := by
      have hy : (y : ArtinGaloisNs8 k) = (c : ArtinGaloisNs8 k) ^ p ^ n := by
        rw [Subalgebra.coe_pow]
        exact congrArg (fun z => z ^ p ^ n) hxc
      rw [hy, ← hw]
      exact w.2
    have hyi := poly_prop_lem_26 y.2
    have hres := card_mem_of_poly_ideal_lem P f core_arithmetic_eq_zero_lem_46 A D hfA hfP y hyi
      (poly_finrank_nat_deg_le_lem E h_submodule_mem_hyp_62 hyi)
    have h1 : (Ideal.Quotient.mk P (j x) ^ Q) ^ p ^ n = (Ideal.Quotient.mk P (j x)) ^ p ^ n := by
      rw [pow_right_comm, ← map_pow, ← map_pow]
      exact Ideal.Quotient.eq.2 hres
    have h2 : Ideal.Quotient.mk P (j x) ^ Q = Ideal.Quotient.mk P (j x) :=
      iterateFrobenius_inj (S ⧸ P) p n
        (by rw [iterateFrobenius_def, iterateFrobenius_def]; exact h1)
    simp only [e, e', RingHom.coe_comp, comp_apply, hfr, map_pow]
    exact h2.symm
  obtain ⟨σ, hσ⟩ := hconj L (ArtinGaloisNs8 k) (S ⧸ P) S.toSubring hstab e e' h_step_hyp_48690
  refine ⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun c => hfix _ (h_le_hyp_464 c) σ), ?_,
    fun x hx => hstab σ x hx, ?_⟩
  · intro x hx
    exact hfix x (h_le_hyp_566 hx) σ
  · intro x
    have h := hσ ⟨x.1, x.2⟩
    simp only [e, e', RingHom.coe_comp, comp_apply, hfr] at h
    rw [← Ideal.Quotient.eq]
    exact h.symm

end h_step_hyp_29206

theorem artin_galois_eq_lem_9678 : IsArtinGaloisEqPred410 := by
  intro hconj hloc k _ _ s N hs
  classical
  let E := IntermediateField.adjoin (RatFunc k) (insert (polynomialRingsDef_42 k) s)
  have : Finite (insert (polynomialRingsDef_42 k) s : Set (ArtinGaloisNs8 k)) := (hs.insert _).to_subtype
  have : FiniteDimensional (RatFunc k) E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  obtain ⟨f, hfinj, hfb⟩ := artin_galois_eq_of_poly_inj_lem k N
  choose b matrix_linear_eq_lem_7622 h_ne_zero_hyp_184 using hfb
  let A := Finset.univ.sup (fun i => (f i).natDegree)
  have hfA : ∀ i, (f i).natDegree ≤ A := fun i =>
    Finset.le_sup (f := fun i => (f i).natDegree) (Finset.mem_univ i)
  have core_arithmetic_eq_zero_lem_46 : ∀ i, f i ≠ 0 := fun i => by rw [h_ne_zero_hyp_184 i]; exact minpoly.ne_zero (matrix_linear_eq_lem_7622 i)
  have h_step_hyp_35008 : ∀ i, 0 < (f i).natDegree := fun i => by
    rw [h_ne_zero_hyp_184 i]; exact minpoly.natDegree_pos (matrix_linear_eq_lem_7622 i)
  choose P h_step_hyp_2918 hfP using fun i => poly_ideal_mem_of_nat_deg_lem (h_step_hyp_35008 i)
  have hL := fun i => hloc k (polynomialRingsDef_42 k) (P i) (Or.inl rfl) (h_step_hyp_2918 i)
  choose c hc using fun i => (hL i).1 ⟨polynomialRingsDef_42 k, artin_galois_mem_lem_902⟩
  choose O hO hN using fun i => (hL i).2
  have h_le_hyp_566 : insert (polynomialRingsDef_42 k) s ⊆ E := IntermediateField.subset_adjoin _ _
  have hfr := fun i => @artin_galois_prop_of_poly_ideal_lem k _ _ hconj s E _ h_le_hyp_566 (P i) (h_step_hyp_2918 i) (f i)
    (core_arithmetic_eq_zero_lem_46 i) A (hfA i) (hfP i)
  choose φ h_step_hyp_44796 h_step_hyp_32750 hφ using hfr
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ i, Polynomial.aeval (c i : ArtinGaloisNs8 k) (f i) = 0 := by
    intro i
    let coeffSumDef_6 : valPrimeDef (polynomialRingsDef_42 k) := ⟨polynomialRingsDef_42 k, artin_galois_mem_lem_902⟩
    have h_step_hyp_8946 : Polynomial.aeval (c i) (f i) ∈ P i := by
      obtain ⟨r, hr⟩ := Polynomial.sub_dvd_eval_sub (c i) coeffSumDef_6
        ((f i).map (algebraMap k (valPrimeDef (polynomialRingsDef_42 k))))
      rw [Polynomial.eval_map_algebraMap, Polynomial.eval_map_algebraMap] at hr
      have hsplit : Polynomial.aeval (c i) (f i) =
          (Polynomial.aeval (c i) (f i) - Polynomial.aeval coeffSumDef_6 (f i)) +
            Polynomial.aeval coeffSumDef_6 (f i) := by
        ring
      rw [hsplit, hr]
      refine (P i).add_mem ((P i).mul_mem_right r ?_) (hfP i)
      have := (P i).neg_mem (hc i).2
      rwa [neg_sub] at this
    have halg : IsAlgebraic k ((Polynomial.aeval (c i) (f i) : valPrimeDef (polynomialRingsDef_42 k)) : ArtinGaloisNs8 k) := by
      rw [poly_eq_lem_340]
      exact ((mem_integralClosure_iff _ _).1 (adjoin_le_integralClosure (hc i).1.isIntegral
        (Polynomial.aeval_mem_adjoin_singleton k _))).isAlgebraic
    have h0 := artin_galois_eq_zero_of_ideal_lem_4 (h_step_hyp_2918 i).ne_top halg h_step_hyp_8946
    have := congrArg Subtype.val h0
    rwa [poly_eq_lem_340] at this
  have artin_galois_exists_of_submodule_matrix_lem : ∀ i, f i = minpoly k (c i : ArtinGaloisNs8 k) := fun i =>
    minpoly.eq_of_irreducible_of_monic (by rw [h_ne_zero_hyp_184 i]; exact minpoly.irreducible (matrix_linear_eq_lem_7622 i))
      (witt_subspace_prop_of_mvpoly_poly_lem_138 i) (by rw [h_ne_zero_hyp_184 i]; exact minpoly.monic (matrix_linear_eq_lem_7622 i))
  refine ⟨(A * Module.finrank (RatFunc k) E).factorial, fun i => (c i : ArtinGaloisNs8 k), O, φ,
    Nat.factorial_pos _, ?_, fun i => ⟨(hc i).1, ?_, ?_, h_step_hyp_44796 i, ?_⟩⟩
  · intro i j hij
    apply hfinj
    rw [artin_galois_exists_of_submodule_matrix_lem i, artin_galois_exists_of_submodule_matrix_lem j]
    simp only at hij
    rw [hij]
  · intro y hy
    exact (hO i y).2 ⟨⟨y, hy⟩, 1, fun h => (h_step_hyp_2918 i).ne_top ((Ideal.eq_top_iff_one _).2 h),
      by simp⟩
  · exact (hN i (⟨polynomialRingsDef_42 k, artin_galois_mem_lem_902⟩ - c i)).2 (hc i).2
  · exact artin_galois_prop_of_ideal_prime_lem_2 (P i) (O i) (hO i) (hN i) (φ i : ArtinGaloisNs8 k →+* ArtinGaloisNs8 k) _
      (h_step_hyp_32750 i) (hφ i)

end Arithmetic2.AbelianHeights.Semiabelian
