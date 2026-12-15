import Mathlib
import Proofs.ArtinGalois.CPoly30

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.C.ArtinGaloisNs2648

open Polynomial

noncomputable section

variable {r : ℕ}

theorem mvpoly_poly_exists_lem_294 (t : Fin r → ℂ) (S : Finset (MatrixLinearNs972 t)) :
    ∃ hq : MvPolynomial (Fin r) ℚ, MvPolynomial.aeval t hq ≠ 0 ∧
      ∀ c ∈ S, ∃ p : MvPolynomial (Fin r) ℚ,
        (c : ℂ) * MvPolynomial.aeval t hq = MvPolynomial.aeval t p := by
  have key : ∀ c : MatrixLinearNs972 t, ∃ polynomialRingsDef_1072 : MvPolynomial (Fin r) ℚ × MvPolynomial (Fin r) ℚ,
      MvPolynomial.aeval t polynomialRingsDef_1072.2 ≠ 0 ∧
        (c : ℂ) * MvPolynomial.aeval t polynomialRingsDef_1072.2 = MvPolynomial.aeval t polynomialRingsDef_1072.1 := by
    intro c
    have hc := c.2
    change (c : ℂ) ∈ IntermediateField.adjoin ℚ (Set.range t) at hc
    rw [IntermediateField.mem_adjoin_iff_div] at hc
    obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, huv⟩ := hc
    rw [Algebra.adjoin_range_eq_range_aeval] at hu core_arithmetic_eq_lem_15176
    obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hu
    obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).1 core_arithmetic_eq_lem_15176
    by_cases polynomial_rings_eq_lem_1442 : MvPolynomial.aeval t q = 0
    · exact ⟨(0, 1), by simp, by simp [huv, polynomial_rings_eq_lem_1442]⟩
    · exact ⟨(p, q), polynomial_rings_eq_lem_1442, by rw [huv]; exact div_mul_cancel₀ _ polynomial_rings_eq_lem_1442⟩
  choose polynomialRingsDef_1072 hpq using key
  refine ⟨∏ c ∈ S, (polynomialRingsDef_1072 c).2, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun c _ => (hpq c).1
  · intro c hc
    obtain ⟨e, he⟩ : (polynomialRingsDef_1072 c).2 ∣ ∏ c ∈ S, (polynomialRingsDef_1072 c).2 := Finset.dvd_prod_of_mem _ hc
    refine ⟨(polynomialRingsDef_1072 c).1 * e, ?_⟩
    rw [he, map_mul, map_mul, ← mul_assoc, (hpq c).2]

theorem mvpoly_poly_ne_zero_lem_8 (t : Fin r → ℂ) (hq : MvPolynomial (Fin r) ℚ)
    (h0 : MvPolynomial.aeval t hq ≠ 0) : ∃ a : Fin r → ℚ, MvPolynomial.eval a hq ≠ 0 := by
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have h1 : hq = 0 := MvPolynomial.funext fun a => by simp [coeff_ne_zero_of_val_lem a]
  exact h0 (by simp [h1])

theorem mvpoly_poly_eq_lem_2248 (a : Fin r → ℚ) (p : MvPolynomial (Fin r) ℚ) :
    MvPolynomial.aeval (fun i => ((a i : ℚ) : AlgebraicNumbers)) p = algebraMap ℚ AlgebraicNumbers (MvPolynomial.eval a p) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left]
  congr 1

instance h_step_hyp_13612 : Algebra.IsAlgebraic ℚ AlgebraicNumbers := algebraicClosure.isAlgebraic ℚ ℂ

theorem mvpoly_poly_exists_lem_160 (t : Fin r → ℂ) (ht : AlgebraicIndependent ℚ t) : AlgebraicIndependent AlgebraicNumbers t :=
  ht.extendScalars AlgebraicNumbers

theorem matrix_linear_prop_of_matrix_lem (t : Fin r → ℂ) (val_prod_le_lem_4 : AlgebraicIndependent AlgebraicNumbers t) (hq : MvPolynomial (Fin r) ℚ)
    (a : Fin r → ℚ) (matrix_linear_exists_lem_1318 : MvPolynomial.aeval t hq ≠ 0) (ha0 : MvPolynomial.eval a hq ≠ 0)
    {n : ℕ} (z : Fin n → ℂ) (f : Fin n → (MatrixLinearNs972 t)[X]) (h_step_hyp_18768 : ∀ j, (f j).Monic)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ j, aeval (z j) (f j) = 0)
    (h_step_hyp_40776 : ∀ j k, ∃ p : MvPolynomial (Fin r) ℚ,
      ((f j).coeff k : ℂ) * MvPolynomial.aeval t hq = MvPolynomial.aeval t p) :
    ∃ z' : Fin n → AlgebraicNumbers, (∀ j, ∃ g : ℚ[X], g.Monic ∧ g.natDegree = (f j).natDegree ∧
        aeval (z' j : ℂ) g = 0) ∧
      ∀ P : MvPolynomial (Fin r ⊕ Fin n) AlgebraicNumbers, MvPolynomial.aeval (Sum.elim t z) P = 0 →
        MvPolynomial.aeval (Sum.elim (fun i => ((a i : ℚ) : ℂ)) (fun j => (z' j : ℂ))) P = 0 := by
  classical
  set h : MvPolynomial (Fin r) AlgebraicNumbers := MvPolynomial.map (algebraMap ℚ AlgebraicNumbers) hq with h_def
  let M : Submonoid (MvPolynomial (Fin r) AlgebraicNumbers) := Submonoid.powers h
  let L := Localization M
  let artinGaloisDef_1138 : MvPolynomial (Fin r) AlgebraicNumbers →+* ℂ :=
    (MvPolynomial.aeval t : MvPolynomial (Fin r) AlgebraicNumbers →ₐ[AlgebraicNumbers] ℂ).toRingHom
  let cont_mem_lem_4 : MvPolynomial (Fin r) AlgebraicNumbers →+* AlgebraicNumbers :=
    (MvPolynomial.aeval (fun i => ((a i : ℚ) : AlgebraicNumbers)) : MvPolynomial (Fin r) AlgebraicNumbers →ₐ[AlgebraicNumbers] AlgebraicNumbers).toRingHom
  have h_step_hyp_17254 : artinGaloisDef_1138 h = MvPolynomial.aeval t hq := MvPolynomial.aeval_map_algebraMap AlgebraicNumbers t hq
  have h_step_hyp_34812 : ∀ p : MvPolynomial (Fin r) ℚ,
      artinGaloisDef_1138 (MvPolynomial.map (algebraMap ℚ AlgebraicNumbers) p) = MvPolynomial.aeval t p :=
    fun p => MvPolynomial.aeval_map_algebraMap AlgebraicNumbers t p
  have h_step_hyp_1148 : ∀ p : MvPolynomial (Fin r) ℚ,
      cont_mem_lem_4 (MvPolynomial.map (algebraMap ℚ AlgebraicNumbers) p) = algebraMap ℚ AlgebraicNumbers (MvPolynomial.eval a p) := by
    intro p
    change MvPolynomial.aeval _ (MvPolynomial.map (algebraMap ℚ AlgebraicNumbers) p) = _
    rw [MvPolynomial.aeval_map_algebraMap, mvpoly_poly_eq_lem_2248]
  have h_ne_zero_hyp_1280 : cont_mem_lem_4 h ≠ 0 := by
    rw [h_def, h_step_hyp_1148]
    exact (_root_.map_ne_zero _).2 ha0
  have h_inj_hyp_4 : Function.Injective artinGaloisDef_1138 := val_prod_le_lem_4
  have h_step_hyp_4510 : ∀ y : M, IsUnit (artinGaloisDef_1138 y) := by
    rintro ⟨y, k, rfl⟩
    simp only [map_pow]
    exact (isUnit_iff_ne_zero.2 (h_step_hyp_17254 ▸ matrix_linear_exists_lem_1318)).pow k
  have h_abs_le_hyp_170 : ∀ y : M, IsUnit (cont_mem_lem_4 y) := by
    rintro ⟨y, k, rfl⟩
    simp only [map_pow]
    exact (isUnit_iff_ne_zero.2 h_ne_zero_hyp_1280).pow k
  let ι : L →+* ℂ := IsLocalization.lift h_step_hyp_4510
  let φ : L →+* AlgebraicNumbers := IsLocalization.lift h_abs_le_hyp_170
  have hι : ∀ p, ι (algebraMap (MvPolynomial (Fin r) AlgebraicNumbers) L p) = artinGaloisDef_1138 p := IsLocalization.lift_eq h_step_hyp_4510
  have hφ : ∀ p, φ (algebraMap (MvPolynomial (Fin r) AlgebraicNumbers) L p) = cont_mem_lem_4 p := IsLocalization.lift_eq h_abs_le_hyp_170
  have h_inj_hyp_154 : Function.Injective ι := by
    refine (IsLocalization.lift_injective_iff h_step_hyp_4510).2 fun p q => ⟨fun e => ?_, fun e => ?_⟩
    · have e2 := congrArg ι e
      rwa [hι, hι] at e2
    · rw [h_inj_hyp_4 e]
  letI : Algebra L ℂ := ι.toAlgebra
  have hlift : ∀ j, ∃ q : L[X], q.Monic ∧ q.natDegree = (f j).natDegree ∧
      q.map ι = (f j).map (algebraMap (MatrixLinearNs972 t) ℂ) ∧
      ∀ k, ∃ p : MvPolynomial (Fin r) ℚ,
        q.coeff k * algebraMap (MvPolynomial (Fin r) AlgebraicNumbers) L h = algebraMap (MvPolynomial (Fin r) AlgebraicNumbers) L (MvPolynomial.map (algebraMap ℚ AlgebraicNumbers) p) := by
    intro j
    have hl : (f j).map (algebraMap (MatrixLinearNs972 t) ℂ) ∈ Polynomial.lifts ι := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      obtain ⟨p, hp⟩ := h_step_hyp_40776 j k
      refine ⟨IsLocalization.mk' L (MvPolynomial.map (algebraMap ℚ AlgebraicNumbers) p) (⟨h, Submonoid.mem_powers h⟩ : M), ?_⟩
      have e1 := congrArg ι (IsLocalization.mk'_spec L (MvPolynomial.map (algebraMap ℚ AlgebraicNumbers) p)
        (⟨h, Submonoid.mem_powers h⟩ : M))
      simp only [map_mul, hι, h_step_hyp_34812, h_step_hyp_17254] at e1
      rw [← hp] at e1
      rw [coeff_map]
      exact mul_right_cancel₀ matrix_linear_exists_lem_1318 e1
    obtain ⟨q, hqm, h_step_hyp_9328, h_step_hyp_23466⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((h_step_hyp_18768 j).map _)
    refine ⟨q, h_step_hyp_23466, by rw [h_step_hyp_9328, (h_step_hyp_18768 j).natDegree_map], hqm, fun k => ?_⟩
    obtain ⟨p, hp⟩ := h_step_hyp_40776 j k
    refine ⟨p, h_inj_hyp_154 ?_⟩
    simp only [map_mul, hι, h_step_hyp_34812, h_step_hyp_17254]
    rw [← hp, ← coeff_map, hqm, coeff_map]
    rfl
  choose qs h_step_hyp_23466 h_nat_deg_hyp_38 h_step_hyp_9986 h_step_hyp_57418 using hlift
  have hint : ∀ j, IsIntegral L (z j) := by
    intro j
    refine ⟨qs j, h_step_hyp_23466 j, ?_⟩
    change eval₂ ι (z j) (qs j) = 0
    rw [← eval_map, h_step_hyp_9986 j, eval_map, ← aeval_def]
    exact witt_subspace_prop_of_mvpoly_poly_lem_138 j
  let A : Subalgebra L ℂ := Algebra.adjoin L (Set.range z)
  haveI : Algebra.IsIntegral L A := Algebra.IsIntegral.adjoin (by rintro _ ⟨j, rfl⟩; exact hint j)
  have h_inj_hyp_326 : Function.Injective (algebraMap L A) := fun l l' e =>
    h_inj_hyp_154 (congrArg Subtype.val e)
  have h_surj_hyp_32 : Function.Surjective φ := fun q => ⟨algebraMap (MvPolynomial (Fin r) AlgebraicNumbers) L (MvPolynomial.C q), by
    rw [hφ]; simp [cont_mem_lem_4]⟩
  haveI hmax : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ h_surj_hyp_32
  obtain ⟨Q, h_step_hyp_44898, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A) (RingHom.ker φ)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 h_inj_hyp_326]; exact bot_le)
  haveI := h_step_hyp_44898
  let IsZmodLePred10 : AlgebraicNumbers →+* L := (algebraMap (MvPolynomial (Fin r) AlgebraicNumbers) L).comp MvPolynomial.C
  have hφc : ∀ q, φ (IsZmodLePred10 q) = q := fun q => by
    change φ (algebraMap (MvPolynomial (Fin r) AlgebraicNumbers) L (MvPolynomial.C q)) = q
    rw [hφ]; simp [cont_mem_lem_4]
  let ψ : AlgebraicNumbers →+* A ⧸ Q := (Ideal.Quotient.mk Q).comp ((algebraMap L A).comp IsZmodLePred10)
  have h_step_hyp_9098 : ∀ l : L, Ideal.Quotient.mk Q (algebraMap L A l) = ψ (φ l) := by
    intro l
    change _ = Ideal.Quotient.mk Q (algebraMap L A (IsZmodLePred10 (φ l)))
    rw [Ideal.Quotient.eq, ← map_sub, ← Ideal.mem_comap, ← Ideal.under_def, hQ, RingHom.mem_ker, map_sub, hφc, sub_self]
  letI : Algebra AlgebraicNumbers (A ⧸ Q) := ψ.toAlgebra
  haveI : Algebra.IsIntegral AlgebraicNumbers (A ⧸ Q) := ⟨fun u => by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨p, hp, h_step_hyp_45388⟩ := Algebra.IsIntegral.isIntegral (R := L) v
    refine ⟨p.map φ, hp.map φ, ?_⟩
    have hc : (algebraMap AlgebraicNumbers (A ⧸ Q)).comp φ = (Ideal.Quotient.mk Q).comp (algebraMap L A) :=
      RingHom.ext fun l => (h_step_hyp_9098 l).symm
    rw [eval₂_map, hc, ← hom_eval₂, h_step_hyp_45388, map_zero]⟩
  have hbij : Function.Bijective ψ := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := AlgebraicNumbers)
  let e := RingEquiv.ofBijective ψ hbij
  let s : A →+* AlgebraicNumbers := e.symm.toRingHom.comp (Ideal.Quotient.mk Q)
  have hs : ∀ u, ψ (s u) = Ideal.Quotient.mk Q u := fun u => e.apply_symm_apply _
  have hsL : ∀ l, s (algebraMap L A l) = φ l := fun l => hbij.1 (by rw [hs, h_step_hyp_9098])
  let core_arithmetic_eq_lem_5790 : Fin n → A := fun j => ⟨z j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  refine ⟨fun j => s (core_arithmetic_eq_lem_5790 j), fun j => ?_, fun P hP => ?_⟩
  ·
    have h_step_hyp_21172 : aeval (core_arithmetic_eq_lem_5790 j) (qs j) = 0 := by
      apply Subtype.val_injective
      change A.val (aeval (core_arithmetic_eq_lem_5790 j) (qs j)) = 0
      rw [← aeval_algHom_apply]
      change eval₂ ι (z j) (qs j) = 0
      rw [← eval_map, h_step_hyp_9986 j, eval_map, ← aeval_def]
      exact witt_subspace_prop_of_mvpoly_poly_lem_138 j
    have matrix_linear_eq_lem_13028 : ((qs j).map φ).eval (s (core_arithmetic_eq_lem_5790 j)) = 0 := by
      have matrix_linear_eq_lem_9940 := congrArg s h_step_hyp_21172
      rw [map_zero, aeval_def, hom_eval₂, show s.comp (algebraMap L A) = φ from RingHom.ext hsL] at matrix_linear_eq_lem_9940
      rw [eval_map]
      exact matrix_linear_eq_lem_9940
    have hl : (qs j).map φ ∈ Polynomial.lifts (algebraMap ℚ AlgebraicNumbers) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      obtain ⟨p, hp⟩ := h_step_hyp_57418 j k
      have e1 := congrArg φ hp
      simp only [map_mul, hφ, h_def, h_step_hyp_1148] at e1
      refine ⟨MvPolynomial.eval a p / MvPolynomial.eval a hq, ?_⟩
      rw [coeff_map, map_div₀, ← e1, mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).2 ha0)]
    obtain ⟨g, hgm, hgd, h_step_hyp_1340⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((h_step_hyp_23466 j).map φ)
    refine ⟨g, h_step_hyp_1340, by rw [hgd, (h_step_hyp_23466 j).natDegree_map, h_nat_deg_hyp_38 j], ?_⟩
    rw [show ((s (core_arithmetic_eq_lem_5790 j) : AlgebraicNumbers) : ℂ) = algebraMap AlgebraicNumbers ℂ (s (core_arithmetic_eq_lem_5790 j)) from rfl, aeval_algebraMap_apply,
      aeval_def, ← eval_map, hgm, matrix_linear_eq_lem_13028, map_zero]
  ·
    let coreArithmeticDef_2748 : AlgebraicNumbers →+* A := (algebraMap L A).comp IsZmodLePred10
    let v : Fin r ⊕ Fin n → A :=
      Sum.elim (fun i => algebraMap L A (algebraMap (MvPolynomial (Fin r) AlgebraicNumbers) L (MvPolynomial.X i))) core_arithmetic_eq_lem_5790
    have e0 : MvPolynomial.eval₂ coreArithmeticDef_2748 v P = 0 := by
      apply Subtype.val_injective
      change A.val.toRingHom (MvPolynomial.eval₂ coreArithmeticDef_2748 v P) = 0
      rw [MvPolynomial.eval₂_comp_left, ← hP, MvPolynomial.aeval_def]
      congr 1
      · ext q
        change ι (algebraMap (MvPolynomial (Fin r) AlgebraicNumbers) L (MvPolynomial.C q)) = _
        rw [hι]
        simp [artinGaloisDef_1138]
      · funext i
        cases i with
        | inl i =>
          change ι (algebraMap (MvPolynomial (Fin r) AlgebraicNumbers) L (MvPolynomial.X i)) = _
          rw [hι]
          simp [artinGaloisDef_1138]
        | inr j => rfl
    have e1 := congrArg s e0
    rw [MvPolynomial.eval₂_comp_left, map_zero] at e1
    have mvpoly_poly_supp_mem_lem_114 : s.comp coreArithmeticDef_2748 = RingHom.id AlgebraicNumbers := RingHom.ext fun q => by
      change s (algebraMap L A (IsZmodLePred10 q)) = q
      rw [hsL, hφc]
    rw [mvpoly_poly_supp_mem_lem_114] at e1
    have e2 := congrArg (algebraMap AlgebraicNumbers ℂ) e1
    rw [MvPolynomial.eval₂_comp_left, map_zero] at e2
    rw [← e2, MvPolynomial.aeval_def]
    congr 1
    funext i
    cases i with
    | inl i =>
      change ((a i : ℚ) : ℂ) = algebraMap AlgebraicNumbers ℂ (s (algebraMap L A (algebraMap (MvPolynomial (Fin r) AlgebraicNumbers) L (MvPolynomial.X i))))
      rw [hsL, hφ]
      simp [cont_mem_lem_4]
    | inr j => rfl

def mvpolyPolyDef_1022 (r : ℕ) (b : ℚ[X]) : MvPolynomial (Fin r ⊕ Fin 3) AlgebraicNumbers :=
  Polynomial.aeval (MvPolynomial.X (Sum.inr 0)) (b.map (algebraMap ℚ AlgebraicNumbers)) *
    MvPolynomial.X (Sum.inr 2) - 1

theorem mvpoly_poly_eq_lem_2278 (b : ℚ[X]) (v : Fin r ⊕ Fin 3 → ℂ) :
    MvPolynomial.aeval v (mvpolyPolyDef_1022 r b) = aeval (v (Sum.inr 0)) b * v (Sum.inr 2) - 1 := by
  rw [mvpolyPolyDef_1022, map_sub, map_mul, map_one, MvPolynomial.aeval_X, ← Polynomial.aeval_algHom_apply,
    MvPolynomial.aeval_X, Polynomial.aeval_map_algebraMap]

end

end PolynomialRingsNs360.C.ArtinGaloisNs2648

namespace PolynomialRingsNs360.C

open Polynomial

theorem core_arithmetic_eq_lem_1946 : PolynomialRingsNs1868 := by
  intro r t ht m x y hx hy hdx hdy b hb
  classical
  have val_prod_le_lem_4 := ArtinGaloisNs2648.mvpoly_poly_exists_lem_160 t ht
  set w : ℂ := (aeval x b)⁻¹ with h_step_hyp_2108
  have hxi : IsIntegral (MatrixLinearNs972 t) x := hx.isIntegral
  have hβ : IsAlgebraic (MatrixLinearNs972 t) (aeval x b) := by
    rw [← Polynomial.aeval_map_algebraMap (MatrixLinearNs972 t)]
    exact (adjoin_le_integralClosure hxi (Polynomial.aeval_mem_adjoin_singleton _ x)).isAlgebraic
  have hw : IsAlgebraic (MatrixLinearNs972 t) w := hβ.inv
  let z : Fin 3 → ℂ := ![x, y, w]
  have hz : ∀ j, IsIntegral (MatrixLinearNs972 t) (z j) := by
    intro j
    fin_cases j
    · exact hxi
    · exact hy.isIntegral
    · exact hw.isIntegral
  let f : Fin 3 → (MatrixLinearNs972 t)[X] := fun j => minpoly (MatrixLinearNs972 t) (z j)
  obtain ⟨hq, matrix_linear_exists_lem_1318, hS⟩ := ArtinGaloisNs2648.mvpoly_poly_exists_lem_294 t
    (Finset.univ.biUnion fun j => (Finset.range ((f j).natDegree + 1)).image (f j).coeff)
  obtain ⟨a, ha0⟩ := ArtinGaloisNs2648.mvpoly_poly_ne_zero_lem_8 t hq matrix_linear_exists_lem_1318
  have h_step_hyp_40776 : ∀ j k, ∃ p : MvPolynomial (Fin r) ℚ,
      ((f j).coeff k : ℂ) * MvPolynomial.aeval t hq = MvPolynomial.aeval t p := by
    intro j k
    by_cases hk : k ≤ (f j).natDegree
    · exact hS _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
        Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), rfl⟩⟩)
    · refine ⟨0, ?_⟩
      rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hk)]
      simp
  obtain ⟨z', IsPolyCoeffNatDegLePred6, hP⟩ := ArtinGaloisNs2648.matrix_linear_prop_of_matrix_lem t val_prod_le_lem_4 hq a matrix_linear_exists_lem_1318 ha0 z f
    (fun j => minpoly.monic (hz j)) (fun j => minpoly.aeval _ _) h_step_hyp_40776
  have h_finrank_le_hyp_42 : ∀ j, (minpoly ℚ (z' j : ℂ)).natDegree ≤ (f j).natDegree := by
    intro j
    obtain ⟨g, h_step_hyp_1340, hgd, hg0⟩ := IsPolyCoeffNatDegLePred6 j
    rw [← hgd]
    exact natDegree_le_natDegree (minpoly.min ℚ _ h_step_hyp_1340 hg0)
  refine ⟨a, z' 0, z' 1, ?_, (h_finrank_le_hyp_42 0).trans hdx, (h_finrank_le_hyp_42 1).trans hdy, fun P hP0 => ?_⟩
  · intro polynomial_rings_eq_lem_496
    have e := hP (ArtinGaloisNs2648.mvpolyPolyDef_1022 r b) (by
      rw [ArtinGaloisNs2648.mvpoly_poly_eq_lem_2278]
      simp [z, w, hb])
    rw [ArtinGaloisNs2648.mvpoly_poly_eq_lem_2278] at e
    simp [polynomial_rings_eq_lem_496] at e
  · have core_arithmetic_eq_lem_15176 : Sum.elim t z ∘ Sum.map id Fin.castSucc = Sum.elim t ![x, y] := by
      funext i
      rcases i with i | i
      · rfl
      · fin_cases i <;> rfl
    have hv' : (Sum.elim (fun i => ((a i : ℚ) : ℂ)) fun j => (z' j : ℂ)) ∘ Sum.map id Fin.castSucc =
        Sum.elim (fun i => ((a i : ℚ) : ℂ)) ![(z' 0 : ℂ), (z' 1 : ℂ)] := by
      funext i
      rcases i with i | i
      · rfl
      · fin_cases i <;> rfl
    have e := hP (MvPolynomial.rename (Sum.map id Fin.castSucc) P)
      (by rw [MvPolynomial.aeval_rename, core_arithmetic_eq_lem_15176]; exact hP0)
    rwa [MvPolynomial.aeval_rename, hv'] at e

theorem artin_galois_eq_lem_5414 : IsNatDegLePred := artin_galois_eq_lem_5950 core_arithmetic_eq_lem_1946

end PolynomialRingsNs360.C
