import Proofs.PolynomialRings.ZAbsSumEq
import Proofs.AbelianHeights.ZCardStruct40
import Proofs.PolynomialRings.KCoreArithmeticExists

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.Z
open PureShimura PureShimura.Z MvPolynomial
open MatrixLinearNs2372.F (AlgebraicNumbers IsMvpolyPolyIdealEqZeroPred2)
variable {j t R s : ℕ} {F : ℕ → ℕ} {κ ι : Type} {η y : κ → ℂ} {I : Fin s → κ}
theorem artin_galois_le_lem_1810 (g : PolynomialRingsNs712 F) (t : ℕ) {k : ℕ} (j R : ℕ) (h : k ≤ 9 * t := by omega) : A k (F^[j] R) ≤ F^[t + j] R :=
  (K.core_arithmetic_le_lem_2526 g h _).trans_eq (Function.iterate_add_apply F t j R).symm
theorem mvpoly_poly_eq_zero_lem_34 (h : y ∈ IsArtinGaloisLtPred22 η) (Q : MvPolynomial κ ℤ) (e : aeval η Q = 0) : aeval y Q = 0 := by
  rw [← aeval_map_algebraMap ℚ] at e ⊢; exact mvpoly_poly_ne_zero_lem_190 h _ e
theorem polynomial_rings_eq_of_mvpoly_poly_lem_1084 {K S : Type} [CommRing S] [CommRing K] [Algebra S K] (x : κ → K) (c : κ) (Q : MvPolynomial (Option (Fin s)) S) :
    aeval x (rename (fun o : Option (Fin s) => o.elim c I) Q) = aeval (fun o : Option _ => o.elim (x c) (x ∘ I)) Q :=
  (aeval_rename _ _ _).trans (congrArg (aeval · Q) (funext fun o => by cases o <;> rfl))
theorem CoreArithmeticNs228.matrix_linear_eq_of_mvpoly_poly_lem (h : CoreArithmeticNs228 R η I) : PolynomialRingsNs852 η I := ⟨h.1, fun c => by_contra fun t => (h.2 c).elim fun Q q => q.2.2 (by
  rw [map_injective _ (algebraMap ℤ ℚ).injective_int ((algebraicIndependent_iff.1 (AlgebraicIndependent.option_iff.2 ⟨h.1, t⟩) _
    ((aeval_map_algebraMap ℚ _ Q).trans q.2.1)).trans (map_zero _).symm), map_zero, map_zero])⟩
theorem CoreArithmeticNs228.convexMeasureDef_16 (h : CoreArithmeticNs228 R η I) (e : IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers y = IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers η) : CoreArithmeticNs228 R y I := by
  have a : y ∈ IsArtinGaloisLtPred22 η := by rw [IsArtinGaloisLtPred22, ← e]; exact artin_galois_eq_lem_7946
  have b : η ∈ IsArtinGaloisLtPred22 y := by rw [IsArtinGaloisLtPred22, e]; exact artin_galois_eq_lem_7946
  exact ⟨algebraicIndependent_iff.2 fun Q q => algebraicIndependent_iff.1 h.1 Q (mvpoly_poly_ne_zero_lem_190 (mvpoly_poly_eq_zero_lem_24 I b) Q q), fun c => (h.2 c).imp fun Q q =>
    ⟨q.1, (polynomial_rings_eq_of_mvpoly_poly_lem_1084 y c Q).symm.trans (mvpoly_poly_eq_zero_lem_34 a _ ((polynomial_rings_eq_of_mvpoly_poly_lem_1084 η c Q).trans q.2.1)),
      fun u => q.2.2 ((polynomial_rings_eq_of_mvpoly_poly_lem_1084 η c _).symm.trans (mvpoly_poly_eq_zero_lem_34 b _ ((polynomial_rings_eq_of_mvpoly_poly_lem_1084 y c _).trans u)))⟩⟩
theorem polynomial_rings_le_lem_132 [Fintype κ] (h : AlgebraicIndependent ℚ (η ∘ I)) : s ≤ Fintype.card κ :=
  (Fintype.card_fin s).ge.trans (Fintype.card_le_of_injective I (.of_comp h.injective))
theorem mvpoly_poly_eq_lem_2488 (τ : ℂ ≃+* ℂ) (h : ∀ a ∈ AlgebraicNumbers, τ a = a) : IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers (τ ∘ η) = IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers η := by
  have e : ∀ Q : MvPolynomial κ AlgebraicNumbers, aeval (τ ∘ η) Q = τ (aeval η Q) := fun Q =>
    (comp_aeval_apply η ({ τ.toRingHom with commutes' := fun a => h a a.2 } : ℂ →ₐ[AlgebraicNumbers] ℂ) Q).symm
  exact tensor_liouville_eq_of_matrix_lem_4 (mvpoly_poly_eq_zero_lem_256.2 fun Q q => by rw [e, q, map_zero]) (mvpoly_poly_eq_zero_lem_256.2 fun Q q => τ.injective (by rw [← e, q, map_zero]))
theorem artin_galois_iff_lem_816 {k : IntermediateField ℚ ℂ} {x : κ → k} : MatrixLinearNs2372.CurveReduction.Indep x R ↔ MatrixLinearNs2372.CurveReduction.Indep (fun c => (x c : ℂ)) R :=
  forall₂_congr fun f _ => imp_congr_left ((map_eq_zero_iff k.val.toRingHom.toIntAlgHom k.val.injective).symm.trans
    (by rw [comp_aeval_apply]; rfl))
theorem polynomial_rings_mem_lem_318 {z : ℂ} (h : PolynomialRingsNs410 R z) : z ∈ AlgebraicNumbers := h.elim fun P p =>
  mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (algebraMap ℤ ℚ).injective_int ⟨P, p.1, p.2.2.2⟩)
theorem mvpoly_poly_le_lem_338 (b : ContainsSpecialLinear R) : PolynomialRingsNs8 R (1 : MvPolynomial κ ℂ) :=
  PolynomialRingsNs274.mvpoly_poly_le_lem_318 (Int.cast_one (R := ℂ) ▸ PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (by exact_mod_cast K.P.IsCoreArithmeticEqPred2 b) (K.P.IsCoreArithmeticEqPred2 b))
theorem CombinatoricsGraphNs6 : A 1 R = ack 6 R := rfl
attribute [local irreducible] A
variable [Fintype κ] (q : IsComplexAnalyticEqPred54) (b : ContainsSpecialLinear R) (n : Fintype.card κ ≤ R) (h : CoreArithmeticNs228 R η I) {P : ι → MvPolynomial κ ℂ}
  (p : ∀ i, PolynomialRingsNs8 R (P i) ∧ eval η (P i) ≠ 0)
include q b n h p
theorem CoreArithmeticNs228.core_arithmetic_eq_lem_90 : CoreArithmeticNs228 (A 6 R) (Sum.elim η fun i => (eval η (P i))⁻¹) (Sum.inl ∘ I) := by
  classical
  exact ⟨h.1, Sum.rec (fun c => (h.2 c).mono (matrix_linear_le_lem_576 6 R)) fun i => mono_eq_lem_66 5 1 R ▸ q s κ η I _ (polynomial_rings_le_lem_736 b (matrix_linear_le_lem_576 1 R)) (n.trans (matrix_linear_le_lem_576 1 R))
    (h.mono (matrix_linear_le_lem_576 1 R)) _ (K.poly_nat_deg_eq_lem_22 b n (mvpoly_poly_le_lem_338 b) (p i).1 (p i).2 ((inv_mul_cancel₀ (p i).2).trans (map_one _).symm))⟩
theorem CoreArithmeticNs228.ext [Fintype ι] (sp : IsCoreArithmeticExistsPred242) (n' : Fintype.card ι ≤ R) {ν : Type} [Fintype ν] (π : ν → κ)
    {I' : Fin s → ν} (e : π ∘ I' = I) {x : ν → ℂ} (m : x ∈ IsArtinGaloisLtPred22 (η ∘ π)) (g : MatrixLinearNs2372.CurveReduction.Indep (x ∘ I') (A 7 R)) :
    ∃ y ∈ IsArtinGaloisLtPred22 η, y ∘ π = x ∧ ∀ i, eval y (P i) ≠ 0 := by
  obtain ⟨ξ, rfl, e2, pr⟩ : ∃ ξ : κ ⊕ ι → ℂ, ξ ∘ .inl = η ∧ (∀ i, ξ (.inr i) * eval η (P i) = 1) ∧ CoreArithmeticNs228 (A 6 R) ξ (.inl ∘ I) :=
    ⟨_, rfl, fun i => inv_mul_cancel₀ (p i).2, h.core_arithmetic_eq_lem_90 q b n p⟩
  subst e
  have c1 : Fintype.card (κ ⊕ ι) ≤ A 6 R := Fintype.card_sum.trans_le ((Nat.add_le_add n n').trans ((two_mul R).ge.trans
    ((Nat.mul_le_mul_right R (by omega)).trans ((K.core_arithmetic_exists_lem_22 R).trans ((ack_le_ack (by omega) le_rfl).trans (CombinatoricsGraphNs6.ge.trans (core_arithmetic_le_lem_4240 (by omega) R)))))))
  obtain ⟨y, a, c⟩ := sp s _ ξ _ _ (polynomial_rings_le_lem_736 b (matrix_linear_le_lem_576 6 R)) c1 pr ν (Sum.inl ∘ π) I' rfl x m (polynomial_rings_le_lem_1634 g (core_arithmetic_eq_lem_4466 6 R).ge)
  have a' := mvpoly_poly_eq_zero_lem_24 Sum.inl a
  refine ⟨y ∘ .inl, a', c, fun i u => ?_⟩
  obtain ⟨Q, hQ⟩ : P i ∈ Set.range (map (algebraMap AlgebraicNumbers ℂ)) := mem_range_map_iff_coeffs_subset.2 fun z w =>
    (mem_coeffs_iff.1 w).elim fun m v => ⟨⟨_, polynomial_rings_mem_lem_318 ((p i).1.2 m)⟩, v.2.symm⟩
  have v : ∀ x : κ → ℂ, aeval x Q = eval x (P i) := fun x => by rw [← hQ, eval_map, aeval_def]
  have := mvpoly_poly_eq_zero_lem_256.1 a (X (.inr i) * rename .inl Q - 1) (by rw [map_sub, map_mul, aeval_rename, aeval_X, map_one, v, e2, sub_self])
  rw [map_sub, map_mul, aeval_rename, v, u, mul_zero, map_one, zero_sub] at this
  exact one_ne_zero (neg_eq_zero.1 this)
end PureShimuraBounds.Z
