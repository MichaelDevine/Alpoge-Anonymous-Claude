import Proofs.PolynomialRings.MPolynomialRingsEqPart3
import Proofs.ArtinGalois.ArtinGaloisNs2176ArtinGalois58
import Proofs.MatrixLinear.KCoreArithmeticNs2824
import Proofs.MatrixLinear.PolynomialRingsNs274MatrixLinearLe
set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.M.ArtinGaloisNs2176
open MvPolynomial Finset PureShimuraBounds.K PureShimura PureShimura.ArtinGaloisNs1350

variable {κ ι μ : Type} [Fintype κ] [Fintype ι] [Fintype μ] {R : ℕ}
def E (e : μ → κ →₀ ℕ) (v : μ → ℂ) (w : κ → ℂ) : ℂ := ∑ m, v m * ∏ i, w i ^ e m i
theorem mvpoly_poly_sum_eq_lem_48 (e : μ → κ →₀ ℕ) (v : μ → ℂ) (w : κ → ℂ) : eval w (∑ m, monomial (e m) (v m)) = E e v w := by
  simp only [E, map_sum, eval_monomial, Finsupp.prod_pow]
variable {Y : (κ → ℂ) → Prop} {P : ι → ι → MvPolynomial (MatrixLinearNs44.ι ℂ ((κ → ℂ) × ℂ)) ℂ}
variable (Y P) in
def CoreArithmeticNs1252 (e : μ → κ →₀ ℕ) (y : κ → ℂ) (l : ι) (v : ι → μ → ℂ) : Prop := (∀ w, Y w → (∃ i, ¬E e (v i) w = 0) ∧
  ∀ i (s : ℂ), s * E e (v l) w = E e (v i) w → E e (v l) w = 0 ∨ ev (w, s) (P i l) = 0) ∧ E e (v l) y = 1
section
variable (matrixMatrixDef_114 : IsPolynomialRingsEqPred1502) (b : ContainsSpecialLinear R) (n : Fintype.card κ ≤ R) (d : IsArtinGaloisEqPred1512 R Y) (p : ∀ i l, PolynomialRingsNs8 R (P i l))
include matrixMatrixDef_114 b n d p
theorem convexMeasureDef_34 : IsArtinGaloisEqPred1512 (A 9 R) fun a : Unit × (κ → ℂ) => Y a.2 ∧ ∀ i l, ∃ t : ℂ, ¬ev (a.2, t) (P i l) = 0 := by
  have := MatrixLinearNs502.coreArithmeticDef_2880 matrixMatrixDef_114 b
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card κ) 0 := ⟨n⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) d).comp
  have := fun i l => (CoreArithmeticNs226.convexMeasureDef_16 (K := ℂ) (s := coreArithmeticDef_2880 b) (f := fun a : (κ → ℂ) × ℂ => ev a (P i l)) fun _ => ⟨_, p i l, fun _ => rfl⟩).comp
  exact polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 b) 9
theorem deriv_eq_lem_18 (n' : Fintype.card ι ≤ R) (n'' : Fintype.card μ ≤ A 1 R) {e : μ → κ →₀ ℕ} (he : ∀ m i, e m i ≤ R) {y : κ → ℂ} (hy : IsArtinGaloisEqPred1018 ℂ (A 12 R) y)
    (l i : ι) : IsArtinGaloisEqPred1512 (A 40 R) fun a : (κ → ℂ) × ℂ => ∃ v, CoreArithmeticNs1252 Y P e y l v ∧ a.2 = E e (v i) a.1 := by
  have := MatrixLinearNs502.coreArithmeticDef_2880 matrixMatrixDef_114 b
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card κ) 0 := ⟨n⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card ι) 0 := ⟨n'⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card μ) 1 := ⟨n''⟩
  have : ∀ m i, CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (e m i) 0 := fun m i => ⟨he m i⟩
  have : LinearRecurrenceNs138 ℂ (coreArithmeticDef_2880 b) y 12 := ⟨hy⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) d).comp
  have := fun i l => (CoreArithmeticNs226.convexMeasureDef_16 (K := ℂ) (s := coreArithmeticDef_2880 b) (f := fun a : (κ → ℂ) × ℂ => ev a (P i l)) fun _ => ⟨_, p i l, fun _ => rfl⟩).comp
  have := CoreArithmeticNs226.comp₂ (g := E e) (inferInstance : CoreArithmeticNs226 ℂ (coreArithmeticDef_2880 b) (fun a : (μ → ℂ) × (κ → ℂ) => ∑ m, a.1 m * ∏ i, a.2 i ^ e m i) _)
  unfold CoreArithmeticNs1252
  exact polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 b) 40
end
theorem mvpoly_poly_exists_lem_178 {z : ℂ} (h : PolynomialRingsNs410 R z) : z ∈ Q := mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective
  (h.imp fun _ h => ⟨h.1, h.2.2.2⟩))
theorem lift {P : MvPolynomial (MatrixLinearNs44.ι ℂ ((κ → ℂ) × ℂ)) ℂ} (h : PolynomialRingsNs8 R P) :
    ∃ P₀ : MvPolynomial ((κ × Unit) ⊕ Unit) Q, ∀ w t, ev (w, t) P = aeval (IsConvexMeasureExistsPred2 w t) P₀ :=
  (mvpoly_poly_le_of_submodule_lem (κ := (κ × Unit) ⊕ Unit) (P := P) fun m => mvpoly_poly_exists_lem_178 (h.2 m)).imp fun _ e w t => .trans (congrArg (eval · P) (funext fun i => by
    cases i <;> rfl)) (e (IsConvexMeasureExistsPred2 w t))
theorem convex_measure_eq_lem_120 {ξ y w : κ → ℂ} {χ : Finset (κ →₀ ℕ)} {e : μ → κ →₀ ℕ} {l : ι} (p : ∀ i l, PolynomialRingsNs8 R (P i l))
    (mvpoly_poly_eq_zero_lem_82 : ∀ w, Y w ↔ (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) ∧ ∀ P : MvPolynomial κ Q, aeval ξ P = 0 → aeval w P = 0)
    (a : Y y) (ay : ∀ i, y i ∈ Q) (h : ∀ i, ∃ t : ℂ, ¬ev (y, t) (P i l) = 0) (c : Y w) (i : ι) :
    {t | ∃ v, CoreArithmeticNs1252 Y P e y l v ∧ t = E e (v i) w}.Countable := by
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := card_le_of_mvpoly_poly_lem_20 w
  choose P₀ hP using fun i => lift (p i l)
  choose t ht using h
  have D : ∀ x i, eval x (aeval (Sum.elim (X ·.1) fun _ => C (t i)) (map (algebraMap Q ℂ) (P₀ i))) = aeval (IsConvexMeasureExistsPred2 x (t i)) (P₀ i) := fun x i =>
    (comp_aeval_apply _ (aeval x) _).trans ((aeval_map_algebraMap ℂ _ _).trans (congrArg (aeval · _) (funext fun i => by cases i <;> simp [IsConvexMeasureExistsPred2])))
  refine linear_recurrence_eq_lem_320.mono ?_
  rintro s ⟨v, ⟨u, u1⟩, hs⟩ V matrix_linear_eventually_lem_148
  rw [hs, ← mvpoly_poly_sum_eq_lem_48]
  refine matrixDef_582 mvpoly_poly_eq_zero_lem_82 (v := fun i => ∑ m, monomial (e m) (v i m)) (P := ∏ i, aeval (Sum.elim (X ·.1) fun _ => C (t i)) (map (algebraMap Q ℂ) (P₀ i)))
    (l := l) (fun w a => by simpa only [mvpoly_poly_sum_eq_lem_48] using (u w a).1) (fun x a b z i => ?_) a ay ((mvpoly_poly_sum_eq_lem_48 ..).trans u1) (by
      rw [map_prod]; exact prod_ne_zero_iff.2 fun i _ => by rw [D, ← hP]; exact ht i) c linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 V matrix_linear_eventually_lem_148 i
  rw [map_mul, map_prod, mvpoly_poly_sum_eq_lem_48] at z
  rw [mvpoly_poly_sum_eq_lem_48, mvpoly_poly_sum_eq_lem_48]
  exact mvpoly_poly_exists_of_ideal_prime_lem b ((hP i _ _).symm.trans (((u x a).2 i _ (div_mul_cancel₀ _ (right_ne_zero_of_mul z))).resolve_left (right_ne_zero_of_mul z)))
    (D x i ▸ prod_ne_zero_iff.1 (left_ne_zero_of_mul z) i (mem_univ i))

theorem core_arithmetic_eq_lem_12712 (matrixMatrixDef_114 : IsPolynomialRingsEqPred1502) (cont_eq_lem_72 : IsPolynomialRingsEqPred660) (IsMvpolyPolyCoeffNeZeroPred : IsPolynomialRingsEqPred330) {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (en : IsMatrixLinearExistsPred330 F) : IsCardExistsPred6 (IsCombinatoricsGraphLePred60 F) := fun T m R m0 ι _ u ξ j matrix_linear_eq_lem_12936 n' h_step_hyp_36478 hu nz => by
  classical
  have up : ∀ {R'}, R ≤ R' → MatrixLinearNs14 m R' := fun l => ⟨m0.1.trans l, m0.2.1.trans l, m0.2.2.1.trans l, m0.2.2.2.1.trans l, m0.2.2.2.2.1.trans l,
    P.matrix_linear_eq_lem_5486 m0.2.2.2.2.2 l⟩
  obtain ⟨b, n, -, -, -, d⟩ := m0
  have mvpoly_poly_card_le_lem_30 := fun k => b.trans (PolynomialRingsNs274.matrix_linear_le_lem_576 k R)
  have c1 : ∀ k, diff_deriv_eq_lem ℂ (m.κ → ℂ) ≤ A k R := fun k => (Fintype.card_congr (Equiv.prodPUnit _)).trans_le (n.trans (PolynomialRingsNs274.matrix_linear_le_lem_576 k R))
  have complexAnalyticDef_58 : ∀ x (P : MvPolynomial m.κ AlgebraicNumbers), T.ev x (aeval m.z P) = aeval (polynomial_rings_eq_lem_4492 m x) P := fun x => comp_aeval_apply _ _
  have mvpoly_poly_eq_zero_lem_82 : ∀ w, w ∈ Set.range (polynomial_rings_eq_lem_4492 m) ↔ (∃ c ∈ m.χ, ∀ i ∈ c.support, w i ≠ 0) ∧
      ∀ P : MvPolynomial m.κ Q, aeval (polynomial_rings_eq_lem_4492 m ξ) P = 0 → aeval w P = 0 := fun w =>
    ((exists_congr fun _ => eq_comm).trans (m.matrix_linear_nonempty_lem_12 w)).trans (and_congr_right' (forall_congr' fun P => by rw [← complexAnalyticDef_58, map_eq_zero_iff _ h_step_hyp_36478]))
  choose P p1 p2 core_arithmetic_ne_zero_lem_70 using fun i l => (hu i).2.2 l ()
  choose U hU using fun i => (Algebra.adjoin_range_eq_range_aeval AlgebraicNumbers m.z).le ((m.full _).1 (hu i).1)
  replace hU : ∀ x i, T.ev x (u i) = aeval (polynomial_rings_eq_lem_4492 m x) (U i) := fun x i => (congrArg _ (hU i).symm).trans (complexAnalyticDef_58 x _)
  obtain ⟨_, ⟨⟨x₀, rfl⟩, y2⟩, h_val_hyp_172⟩ := (cont_eq_lem_72 Unit (m.κ → ℂ) _ (mvpoly_poly_card_le_lem_30 9) (Nat.zero_le _) (c1 9) _ (convexMeasureDef_34 matrixMatrixDef_114 b n d p1) () () _ ⟨⟨ξ, rfl⟩, core_arithmetic_ne_zero_lem_70⟩).1
  rw [PolynomialRingsNs274.core_arithmetic_le_lem_2860] at h_val_hyp_172
  have IsWittSubspaceLtPred50 := IsMvpolyPolyCoeffNeZeroPred.1 Unit (m.κ → ℂ) _ (mvpoly_poly_card_le_lem_30 _) (Nat.zero_le _) (c1 _) () _ (fun i => Empty.elim i) h_val_hyp_172
  rw [PolynomialRingsNs274.core_arithmetic_le_lem_2860] at IsWittSubspaceLtPred50
  have h_eventually_hyp_96 : ∀ i, polynomial_rings_eq_lem_4492 m x₀ i ∈ Q := fun i => mvpoly_poly_exists_lem_178 (IsWittSubspaceLtPred50 (i, ()))
  obtain ⟨l, convexMeasureDef_642⟩ := nz x₀
  obtain ⟨c, hc⟩ : ∃ c : AlgebraicNumbers, (c : ℂ) * T.ev x₀ (u l) = 1 := ⟨⟨_, inv_mem (by
    rw [hU]; exact (aeval_algebraMap_apply ℂ (fun i => (⟨_, h_eventually_hyp_96 i⟩ : Q)) (U l)).symm ▸ Subtype.property _)⟩, inv_mul_cancel₀ convexMeasureDef_642⟩
  have c0 := left_ne_zero_of_mul_eq_one hc
  have core_arithmetic_eq_lem_15176 : ∀ x i, E Subtype.val (fun a : finsuppAntidiag univ j => c * (map (algebraMap AlgebraicNumbers ℂ) (U i)).coeff a) (polynomial_rings_eq_lem_4492 m x) = c * T.ev x (u i) := fun x i => by
    rw [hom (P := map (algebraMap AlgebraicNumbers ℂ) (U i)) (w := polynomial_rings_eq_lem_4492 m x) (c := T.ev x (u i)) (j := j) fun s s0 => by
      rw [eval_map, ← aeval_def, show (fun i => s * polynomial_rings_eq_lem_4492 m x i) = polynomial_rings_eq_lem_4492 m (Units.mk0 s s0 • x) from
        funext fun i => ((m.matrix_linear_mem_lem_1776 i _ x).trans (congrArg (· * _) (pow_one s))).symm, ← hU]
      exact (hu i).2.1 _ x, mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  have un : CoreArithmeticNs1252 (· ∈ Set.range (polynomial_rings_eq_lem_4492 m)) P Subtype.val (polynomial_rings_eq_lem_4492 m x₀) l
      fun i (a : finsuppAntidiag univ j) => c * (map (algebraMap AlgebraicNumbers ℂ) (U i)).coeff a := by
    refine ⟨?_, (core_arithmetic_eq_lem_15176 _ _).trans hc⟩
    rintro _ ⟨x, rfl⟩
    simp only [core_arithmetic_eq_lem_15176]
    refine ⟨(nz x).imp fun _ => mul_ne_zero c0, fun i s e => or_iff_not_imp_left.2 fun z => ?_⟩
    obtain ⟨P₀, hP⟩ := lift (p1 i l)
    obtain ⟨N, H, h⟩ := spec m.z (u i) (u l) P₀
    have z' := right_ne_zero_of_mul z
    have := h _ z'
    rw [(map_eq_zero_iff _ h_step_hyp_36478).1 ((h _ ((map_ne_zero_iff _ h_step_hyp_36478).2 fun e => z' (by rw [e, map_zero]))).trans
      (mul_eq_zero_of_right _ ((hP _ _).symm.trans (p2 i l)))), map_zero] at this
    rw [hP, eq_div_of_mul_eq z e, mul_div_mul_left _ _ c0]
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ z')
  refine ⟨c, fun e => c0 (congrArg Subtype.val e), fun i => ?_⟩
  have r := ((cont_eq_lem_72 (m.κ → ℂ) ℂ _ (mvpoly_poly_card_le_lem_30 40) (c1 40) (K.P.IsCoreArithmeticEqPred2 (mvpoly_poly_card_le_lem_30 40) (k := 1)) _ (deriv_eq_lem_18 matrixMatrixDef_114 b n d p1 n' ((box j).2.trans ((PolynomialRingsNs274.artin_galois_le_of_nat_deg_lem (by omega) (by omega)).trans
    (PolynomialRingsNs274.mvpoly_poly_le_lem_174 (k := 1) b))) (fun a i => ((box j).1 a i).trans matrix_linear_eq_lem_12936) IsWittSubspaceLtPred50 l i) () _ _ ⟨_, un, (core_arithmetic_eq_lem_15176 ξ i).symm⟩).2
      (convex_measure_eq_lem_120 p1 mvpoly_poly_eq_zero_lem_82 ⟨x₀, rfl⟩ h_eventually_hyp_96 (y2 · l) ⟨ξ, rfl⟩ i)).1
  rw [PolynomialRingsNs274.core_arithmetic_le_lem_2860] at r
  have f : ∀ x, x ≤ F x := fun x => (PolynomialRingsNs274.matrix_linear_le_lem_576 9 x).trans (g.le x)
  have l1 := (PolynomialRingsNs274.matrix_linear_le_lem_576 (2 + 40) R).trans (f _)
  obtain ⟨S, s1, s2⟩ := ((en T m _ (up l1) (c • u i)).2 ((en T m _ (up (PolynomialRingsNs274.matrix_linear_le_lem_576 _ R)) _).1 ξ h_step_hyp_36478 (by rw [map_smul]; exact r))).2.2.1 j (matrix_linear_eq_lem_12936.trans l1)
    (fun s x => by
      show T.ev _ _ = _ * T.ev _ _
      rw [map_smul, map_smul, mul_smul_comm]; exact congrArg _ ((hu i).2.1 s x)) fun γ a => by rw [map_smul, (hu i).1 γ a]
  refine ⟨S, PolynomialRingsNs274.polynomial_rings_eq_lem_1320 s1 (((g.mono.iterate 2 (core_arithmetic_le_lem_2526 g (n := 5) (by omega) R)).trans_eq (Function.iterate_add_apply F 2 5 R).symm).trans
    (Function.monotone_iterate_of_id_le f (by omega : 2 + 5 ≤ 99) R)), s2⟩
end PureShimuraBounds.M.ArtinGaloisNs2176
