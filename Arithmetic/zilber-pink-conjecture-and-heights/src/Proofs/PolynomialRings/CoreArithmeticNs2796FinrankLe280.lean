import Proofs.CoreArithmetic.MatrixLinearNs44SchemesCurvesNs522
import Proofs.PolynomialRings.CoreArithmeticNs2084AbsSumLe
import Proofs.MatrixLinear.CoreArithmeticNs2796MatrixLinearNs1836
import Proofs.ArtinGalois.CoreArithmeticNs2796WittSubspaceEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs44.CoreArithmeticNs2796
open MvPolynomial Set CoreArithmeticNs192.PolynomialRingsNs1144 MatrixLinearNs2372.CoreArithmeticNs3602
open MatrixLinearNs2372.F (IsMvpolyPolyIdealExistsPred70 MatrixLinearNs2376 IsMvpolyPolyIdealEqZeroPred2 CoreArithmeticNs124 polynomial_rings_iff_lem_218 IsMvpolyPolyCoeffExistsPred32 mvpolyPolyIdealDef_66)
variable {κ : Type} {w c : ℕ}
theorem finrank_le_lem_280 [Fintype κ] (linear_recurrence_eq_lem_486 : CoreArithmeticNs124) {P : Ideal (MvPolynomial κ ℂ)} (p : P.IsPrime) {j : Fin w → κ} (i : MatrixLinearNs2376 P j)
    (h : ∀ k, ¬ MatrixLinearNs2376 P (Fin.cons k j : Fin (w + 1) → κ)) : IsMvpolyPolyIdealExistsPred70 P ≤ w := by
  obtain ⟨f, g⟩ := ((linear_recurrence_eq_lem_486 _ P p).1 _).1 le_rfl
  have mvpoly_poly_ideal_mem_lem_34 := Ideal.Quotient.mkₐ_surjective ℂ P
  simp only [ideal_iff_of_mvpoly_poly_lem_4] at i h g
  generalize Ideal.Quotient.mkₐ ℂ P = π at mvpoly_poly_ideal_mem_lem_34 i h g
  have b := i.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun x => by
    obtain ⟨x, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 x
    induction x using MvPolynomial.induction_on with
    | C a =>
      rw [show π (C a) = algebraMap ℂ _ a from π.commutes a]
      exact isAlgebraic_algebraMap (⟨_, Subalgebra.algebraMap_mem _ a⟩ : Algebra.adjoin ℂ (range fun i => π (X (j i))))
    | add x y u v => rw [map_add]; exact u.add v
    | mul_X x k u =>
      rw [map_mul]
      refine u.mul (by_contra fun n => h k ?_)
      exact (algebraicIndependent_equiv' (_root_.finSuccEquiv w) (funext fun l => l.cases rfl fun _ => rfl)).2
        ((i.option_iff_transcendental _).2 n)⟩
  have := g.cardinalMk_le_trdeg
  rw [← b.cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.mk_fin] at this
  exact_mod_cast this
theorem polynomial_rings_iff_of_mvpoly_poly_lem_106 (F : MvPolynomial κ ℂ) (c₀ : κ) {N : ℕ} (h : F.totalDegree ≤ N) : ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (1 + N) ∧
    ∀ x : κ → ℂ, eval x Q = 0 ↔ (x c₀ ≠ 0 → eval (fun c => x c / x c₀) F = 0) := by
  have q : (∑ i ∈ Finset.range (F.totalDegree + 1), X c₀ ^ (N - i) * homogeneousComponent i F).IsHomogeneous N :=
    IsHomogeneous.sum _ _ _ fun i u => by
      simpa [(Nat.lt_succ_iff.1 (Finset.mem_range.1 u)).trans h] using ((isHomogeneous_X ℂ c₀).pow (N - i)).mul
        (homogeneousComponent_isHomogeneous i F)
  refine ⟨_, (isHomogeneous_X ℂ c₀).mul q, fun x => ?_⟩
  rw [map_mul, eval_X, mul_eq_zero, or_iff_not_imp_left]
  refine imp_congr_right fun u => (log_height_le_lem_26 q u x).symm.trans ?_
  conv_rhs => rw [← sum_homogeneousComponent F]
  simp [u]

theorem deg_ne_lem : matrix_linear_eq_lem_7916 := fun v A κ _ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ M S h δ => by
  classical
  obtain ⟨c, h⟩ := h (δ + 1)
  refine ⟨1 + (Fintype.card κ + 1) * c, fun V cut W w => ?_⟩
  obtain ⟨-, -, -, -, N⟩ := v.n1 A X (polynomial_rings_iff_lem_218 θ) (v.tensorKronecker A κ X θ 𝒯 M).1
  have IsNormLePred22 : MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 θ) V := let ⟨T, a, e⟩ := cut; ⟨(fun P x => eval (θ x) P) '' T, by
    rintro _ ⟨P, m, rfl⟩; exact ⟨δ, P, a P m, fun _ => trivial, rfl⟩, by simp only [e, forall_mem_image]⟩
  obtain ⟨s, T, hT, e⟩ := ((v.linear_recurrence_eq_lem_320 A κ X θ).1 V IsNormLePred22).1
  obtain ⟨K, IsNormNormLePred, matrixLinearDef_800, h_step_hyp_15432, sumDef_80⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K ∧ ζ ∈ K ∧ Subfield.closure (s : Set ℂ) ≤ K := by
    have := card_eq_lem_462 (insert ζ s)
    have l : ∀ x ∈ insert ζ s, x ∈ (algebraicClosure (Subfield.closure ((insert ζ s : Finset ℂ) : Set ℂ)) ℂ).toSubfield := fun x u =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, Subfield.subset_closure u⟩ : Subfield.closure _))
    exact ⟨_, core_arithmetic_prop_lem_3812 _, core_arithmetic_prop_lem_2574 _, l ζ (Finset.mem_insert_self _ _),
      Subfield.closure_le.2 fun x u => l x (Finset.mem_insert_of_mem u)⟩
  replace hT : T ⊆ IsMvpolyPolyCoeffExistsPred32 θ K := fun f u => let ⟨k, P, a, b, d⟩ := hT u; ⟨k, P, a, fun m => sumDef_80 (b m), d⟩
  obtain ⟨-, a3, polynomial_rings_eq_lem_3516⟩ := v.core_arithmetic_ne_zero_lem_70 A κ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ M S
  have polynomial_rings_eq_lem_4406 := (v.p2 A κ X θ 𝒯 M).2 (S.sub X S.top).2 K matrixLinearDef_800
  have artin_galois_le_lem_818 : ∀ p ∈ X, p ∈ MatrixLinearNs2372.F.core_arithmetic_eq_lem_236 X θ K p := fun p u => ⟨u, fun _ _ h => h⟩
  obtain ⟨p, m, l⟩ := (v.p2 A κ X θ 𝒯 M).1 W K w.1 (countable_coe_iff.1 IsNormNormLePred)
  have core_arithmetic_eq_lem_9530 : W ⊆ X := fun x u => (w.1.1.choose_spec.2.le u).1
  have polynomialRingsDef_452 := core_arithmetic_eq_lem_9530 m
  have lw : MatrixLinearNs2372.F.core_arithmetic_eq_lem_236 X θ K p = W := by_contra fun n => by
    have lt : W ⊂ MatrixLinearNs2372.F.core_arithmetic_eq_lem_236 X θ K p := lt_of_le_of_ne l (Ne.symm n)
    have h1 := w.2.2 _ (polynomial_rings_eq_lem_4406 p polynomialRingsDef_452).1 lt fun x u => e.superset ⟨u.1, fun f k => u.2 f (hT k) ((e.subset (w.2.1 m)).2 f k)⟩
    have h4 := (N W w.1).2 _ (polynomial_rings_eq_lem_4406 p polynomialRingsDef_452).1 lt
    rw [(a3 K matrixLinearDef_800 p polynomialRingsDef_452).2 W m l, (a3 K matrixLinearDef_800 p polynomialRingsDef_452).2 _ (artin_galois_le_lem_818 p polynomialRingsDef_452) subset_rfl] at h1
    omega
  obtain ⟨c₀, (c0 : θ p c₀ ≠ 0)⟩ := Function.ne_iff.1 (M.ne p polynomialRingsDef_452)
  obtain ⟨r1, r2⟩ := (polynomial_rings_eq_lem_4406 p polynomialRingsDef_452).2 c₀ c0
  rw [lw] at r1 r2
  have IsAbsExistsPred342 : ∀ q ∈ X, MatrixLinearNs2372.F.core_arithmetic_eq_lem_236 X θ K q = W → θ q c₀ ≠ 0 → ∀ j : Fin (MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) W) → κ, AlgebraicIndependent K (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ q ∘ j) →
      ¬ MatrixLinearNs2372.F.CoreArithmeticNs78 X θ sp {τ ∈ V | ∀ i, θ τ (j i) = MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ q (j i) * θ τ c₀} q := by
    rintro q u rfl c1 j
    exact v.matrix_linear_eq_lem_10522 A κ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ M S K IsNormNormLePred matrixLinearDef_800 V ⟨T, hT, e⟩ q u w c₀ j c1
  have abs_ne_zero_lem_140 := fun W (u : MatrixLinearNs2372.F.Subvariety X (polynomial_rings_iff_lem_218 θ) W) (m : p ∈ W) => And.intro (((v.linear_recurrence_eq_lem_500 A κ X θ 𝒯 M).2 c₀).1 W u ⟨p, m, c0⟩).1
    ((v.tensorKronecker A κ X θ 𝒯 M).2 W c₀ u ⟨p, m, c0⟩)
  obtain ⟨p1, p2⟩ := abs_ne_zero_lem_140 W w.1 m
  obtain ⟨j, hj⟩ := ((v.linear_recurrence_eq_lem_486 _ _ p1).1 _).1 p2.le
  have cont_eq_lem_72 := p2.trans_le (v.linear_recurrence_eq_lem_486 _ _ p1).2.1
  replace N := (N W w.1).2
  clear p2 a3
  generalize MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) W = d at j hj cont_eq_lem_72 N IsAbsExistsPred342 r2
  have R := mvpoly_poly_exists_of_finrank_lem_4 (w := d) (c := c) K (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ p) fun j i => by
    obtain ⟨e0, e1, e2⟩ := matrix_linear_eventually_lem_2 K (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ p ∘ j)
    generalize (IntermediateField.adjoin K (range (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ p ∘ j))).toSubfield = E at e0 e1 e2
    have al : ∀ k, MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ p k ∈ algebraicClosure E ℂ := fun k => core_arithmetic_mem_lem_456 _
      (fun y u => isAlgebraic_algebraMap (⟨y, e1 u⟩ : E)) e2 i _ fun u => d.not_succ_le_self ((r2 _).2 ⟨Fin.cons k j, by rwa [Fin.comp_cons]⟩)
    obtain ⟨n, σ, s1, -, ⟨L, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩, s2⟩ := (v.a2 E e0).2.2 κ (θ p) (M.ne p polynomialRingsDef_452) fun a b => mem_algebraicClosure_iff.1
      (by rw [← div_div_div_cancel_right₀ c0]; exact div_mem (al b) (al a))
    refine ⟨L, l1, sqrtNormIntegralDef.trans ?_, core_arithmetic_le_lem_1308 c₀⟩
    choose q val_lt_lem_128 _ using fun i => S.galois_mem_lem_4 (σ i) (s1 i ζ (e1 h_step_hyp_15432)) p polynomialRingsDef_452
    have polynomialRingsDef_1072 : ∀ i i', MatrixLinearNs2372.ConvexMeasureNs1122 (θ (q i)) (θ (q i')) → i = i' := fun i i' u => s2 i i' (card_coeff_lt_lem (val_lt_lem_128 i).2.2 u (val_lt_lem_128 i').2.2)
    have := h _ (CoreArithmeticNs2084.convex_measure_eq_lem_120 M.ne cut c₀ j fun i => MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ p (j i)) (Finset.univ.image q) (fun x u => ?_) fun x u y u' z => ?_
    · rwa [Finset.card_image_of_injective _ fun i i' u => polynomialRingsDef_1072 i i' ⟨1, one_ne_zero, by rw [u, one_smul]⟩, Finset.card_fin] at this
    · obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 u
      obtain ⟨c1, t⟩ := mvpoly_poly_iff_lem_150 (val_lt_lem_128 i').2.2 c0
      have convexMeasureDef_126 : ∀ k, MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (q i') (j k) = MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ p (j k) := fun k => (t (j k)).trans (s1 i' _ (e2 k))
      have lq := (((polynomial_rings_eq_lem_3516 _ (s1 i' ζ (e1 h_step_hyp_15432))).2 p _ (val_lt_lem_128 i')).2 K fun y u => s1 i' y (e1 u)).1.trans lw
      have := IsAbsExistsPred342 _ (val_lt_lem_128 i').2.1 lq c1 j (by rwa [show MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (q i') ∘ j = MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ p ∘ j from funext convexMeasureDef_126])
      simp only [convexMeasureDef_126] at this
      exact ⟨⟨w.2.1 (lq.le (artin_galois_le_lem_818 _ (val_lt_lem_128 i').2.1)), fun k => ((congrArg (· * _) (convexMeasureDef_126 k).symm).trans (div_mul_cancel₀ _ c1)).symm⟩, this⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 u
      obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 u'
      rw [polynomialRingsDef_1072 i i' z]
  rw [← r1] at R
  choose F linear_recurrence_eq_lem_96 f1 f2 using PrimeStruct136 v.linear_recurrence_eq_lem_486 p1 hj R
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using fun k => polynomial_rings_iff_of_mvpoly_poly_lem_106 (rename (Fin.cons k j : Fin (d + 1) → κ) (F k)) c₀ ((totalDegree_rename_le _ _).trans
    ((f1 k).trans (Nat.mul_le_mul_right c (Nat.succ_le_succ cont_eq_lem_72))))
  refine ⟨_, ⟨range Q, forall_mem_range.2 witt_subspace_eq_lem_336, rfl⟩, ⟨w.1, fun x u => ⟨core_arithmetic_eq_lem_9530 u, forall_mem_range.2 fun k => (core_arithmetic_exists_lem_182 k _).2 fun z =>
    f2 k _ ⟨x, ⟨u, z⟩, rfl⟩⟩⟩, fun W' u t => by_contra fun n => ?_⟩
  obtain ⟨core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := abs_ne_zero_lem_140 W' u.1 (t m)
  refine (N W' u.1 ⟨t, n⟩).not_ge (matrix_linear_le_lem_512.trans_le (finrank_le_lem_280 v.linear_recurrence_eq_lem_486 core_arithmetic_ne_zero_lem_70 (j := j) (fun R z => hj R fun _ ⟨x, y, e⟩ => z _ ⟨x, ⟨t y.1, y.2⟩, e⟩)
    fun k z => linear_recurrence_eq_lem_96 k (z _ ?_)))
  rintro _ ⟨x, y, rfl⟩
  exact (core_arithmetic_exists_lem_182 k _).1 ((u.2 y.1).2 _ ⟨k, rfl⟩) y.2
end PureShimura.MatrixLinearNs44.CoreArithmeticNs2796
