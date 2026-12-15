import Proofs.CoreArithmetic.MatrixLinearNs1292MatrixCardExists
import Proofs.CoreArithmetic.KSumEq62
import Proofs.LinearRecurrence.LinearRecurrenceNs146ComplexAnalyticEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs746
open PureShimura Matrix PolynomialRingsNs274 K K.P PureShimura.L PureShimura.LT PureShimura.LT.A PureShimura.MatrixLinearNs832.LinearRecurrenceNs146 PureShimura.CoreArithmeticNs3762.ArtinGaloisNs3056 Submodule
open PureShimura.Lie (MatrixLinearNs946 matrix_linear_le_of_matrix_lem_2)
open PureShimura.Top (CoreArithmeticNs2402)
variable {D : PolynomialRingsNs280} {𝔱 : MatrixLinearNs1520 D.n} {F G : Sc} {R n r j : ℕ} {L : MatrixMatrixSumStruct n} {E E₀ : CoreArithmeticNs2402}

theorem combinatoricsGraphDef_36 (c : D.cen 𝔱 = 𝔱) (a) : a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 :=
  (SetLike.ext_iff.1 c a).symm.trans (L.matrix_linear_iff_lem_1120.trans (forall₂_congr fun b _ => by rw [matrix_eq_lem_1910, neg_eq_zero]))
theorem artin_galois_eq_lem_6072 : IsMatrixLinearEqPred1698 := fun D 𝔱 y h c => by
  classical
  have a := combinatoricsGraphDef_36 c
  obtain ⟨I, _, β, χ, e, s⟩ := IsFinrankHasSumSumExistsPred h a
  refine ⟨fun x => ⟨fun k => artin_galois_mem_lem_1238 a fun t u => (k t u).trans (zero_smul _ _), fun k t u => (artin_galois_eq_zero_lem_244 a (matrix_linear_iff_lem_1016.2 u) k).trans
    (zero_smul ℂ x).symm⟩, fun x _ => coeff_mem_of_mvpoly_poly_lem β fun j _ => subset_span ⟨fun t => if u : t ∈ 𝔱 then χ ⟨_, matrix_linear_iff_lem_1016.2 u⟩ j else 0, fun t u => by
      simp only [dif_pos u]; exact e ⟨_, matrix_linear_iff_lem_1016.2 u⟩ j⟩, fun l x w d => ⟨fun t u => (mvpolyPolySumDef_28 (t := matrix_linear_prop_of_prime_lem_26 t) (connectedComponentIn_subset _ _ h.1)
    (inj_ne_zero_lem_10 ((inj_eq_lem_266 _ _).trans ((artin_galois_eq_zero_lem_244 a (artin_galois_iff_lem_40.2 h.2.2) (matrix_linear_iff_lem_1016.2 u)).trans (funext fun _ => rfl))))).1 d (w t u), fun m x' w' => ?_⟩⟩
  obtain ⟨j, p, q⟩ : ∃ j, β.repr x j ≠ 0 ∧ β j ∉ core_arithmetic_le_lem 𝔱 := by
    by_contra! k
    exact m (coeff_mem_of_mvpoly_poly_lem β k)
  have k : ∀ z, (∀ t ∈ 𝔱, ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 t)) *ᵥ z = l t • z) → ∃ r : ℂ, r • β j = z := fun z b => mem_span_singleton.1
    (coeff_mem_of_mvpoly_poly_lem β fun i o => by_contra fun v => ((s j).resolve_left q i fun o => v (o ▸ mem_span_singleton_self _)).elim fun t g => g (by
      have f : ∀ (t : core_arithmetic_le_lem 𝔱) i, (β.coord i ∘ₗ (B D.L).flip (β i)) t = χ t i := fun t i => by simp [e]
      rw [← f, ← f]
      exact submodule_le_lem_38 (V := LinearMap.eqLocus _ _).2 (fun u d => (f ⟨_, matrix_linear_iff_lem_1016.2 d⟩ j).trans (((complex_analytic_eq_lem_226 β (e ⟨_, matrix_linear_iff_lem_1016.2 d⟩) (w u d) p).trans
        (complex_analytic_eq_lem_226 β (e ⟨_, matrix_linear_iff_lem_1016.2 d⟩) (b u d) o).symm).trans (f ⟨_, matrix_linear_iff_lem_1016.2 d⟩ i).symm)) t.2))
  obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro (k x w) (k x' w')
  exact ⟨v / u, by rw [smul_smul, div_mul_cancel₀ _ (left_ne_zero_of_smul d)]⟩

section
variable {s : K.Sc} {x y : ℂ} {v w : IsPolynomialRingsEqPred490 n ℂ}
theorem up {i : ℕ} (h : PolynomialRingsNs410 (s.convex_measure_le_lem_54 i) x) (l : i ≤ j := by omega) : PolynomialRingsNs410 (s.convex_measure_le_lem_54 j) x := polynomial_rings_le_lem_1476 h (s.up l)
theorem core_arithmetic_le_lem_90 (h : PolynomialRingsNs410 (s.convex_measure_le_lem_54 j) x) (h' : PolynomialRingsNs410 (s.convex_measure_le_lem_54 j) y) : PolynomialRingsNs410 (s.convex_measure_le_lem_54 (j + 1)) (x * y) := polynomial_rings_le_lem_1476 (card_sum_le_lem_134 h h' (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 j))) (s.matrix_linear_le_lem_32 j 4)
theorem mvpoly_poly_coeff_ne_zero_lem (h : PolynomialRingsNs410 (s.convex_measure_le_lem_54 j) x) (h' : PolynomialRingsNs410 (s.convex_measure_le_lem_54 j) y) : PolynomialRingsNs410 (s.convex_measure_le_lem_54 (j + 1)) (x + y) := polynomial_rings_le_lem_1476 (polynomial_rings_le_lem_932 h h' (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 j))) (s.matrix_linear_le_lem_32 j 4)
variable (c : ConvexMeasurePermNs L (s.convex_measure_le_lem_54 0))
include c
theorem matrix_det_sum_eq_lem (h : LinearRecurrenceNs128 (s.convex_measure_le_lem_54 j) v) (h' : LinearRecurrenceNs128 (s.convex_measure_le_lem_54 j) w) : PolynomialRingsNs410 (s.convex_measure_le_lem_54 (j + 2)) (∑ k, v k * w k) :=
  polynomial_rings_le_lem_1476 (card_sum_prod_le_lem_10 (((Finset.card_fin n).trans_le c.1).trans s.up) fun k _ => core_arithmetic_le_lem_90 (h k) (h' k)) (s.matrix_linear_le_lem_32 _ 4)
theorem polynomialRingsDef_692 (h : LinearRecurrenceNs128 (s.convex_measure_le_lem_54 j) v) : CoreArithmeticNs3798 (s.convex_measure_le_lem_54 (j + 2)) (ad L ℂ v) := fun p q => by
  rw [ad, Matrix.sum_apply]
  exact matrix_det_sum_eq_lem c h fun k => up (polynomial_rings_le_of_abs_lem_8 (c.2 k p q) (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 0)))
theorem artin_galois_le_lem_508 (h : LinearRecurrenceNs128 (s.convex_measure_le_lem_54 j) v) (h' : LinearRecurrenceNs128 (s.convex_measure_le_lem_54 j) w) : LinearRecurrenceNs128 (s.convex_measure_le_lem_54 (j + 4)) (B L v w) := fun p => matrix_det_sum_eq_lem c (polynomialRingsDef_692 c h p) fun k => up (h' k)
end
theorem fin (h : ArtinGaloisNs3068 F G) (b : ContainsSpecialLinear R) (j : ℕ) (l : j ≤ 99 := by omega) : (coreArithmeticDef_1832 h.1 b).convex_measure_le_lem_54 j ≤ G R := ((coreArithmeticDef_1832 h.1 b).up l).trans (h.2 R)

theorem artin_galois_ne_zero_lem_794 (h : ArtinGaloisNs3068 F G) (lin : SumStruct4 F) (schemes_curves_eq_lem_2204 : IsTendstoEventuallyPred2 F) : IsCoreArithmeticExistsPred420 G := fun D R 𝔱 y l x E ⟨b, c⟩ a z u m w => by
  have x0 : x ≠ 0 := fun e => m (e ▸ zero_mem _)
  let s := coreArithmeticDef_1832 h.1 b
  have cd : ∀ j, Fintype.card (Fin D.n) ≤ s.convex_measure_le_lem_54 j := fun j => ((Fintype.card_fin _).trans_le c.1).trans (s.up j.zero_le)
  have q : ∀ t, LinearRecurrenceNs128 R t → CoreArithmeticNs3798 (s.convex_measure_le_lem_54 2) (ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 t))) := fun t v => polynomialRingsDef_692 (s := s) (j := 0) c fun k => coeff_ne_zero_lem_18 (Rat.castHom ℂ) (v k)
  have p : ∀ t ∈ 𝔱, LinearRecurrenceNs128 R t → PolynomialRingsNs410 (s.convex_measure_le_lem_54 3) (l t) := fun t o v => (s.computable_eq_lem_30 2).symm ▸ (schemes_curves_eq_lem_2204 _ _ (s.abs_lt_lem_418 2) (cd 2)).2 _ _ x (q t v) x0 (w t o).1
  refine ⟨fun t o v => polynomial_rings_le_lem_1476 (p t o v) (fin h b 3), ?_⟩
  let M : Matrix ({t // t ∈ 𝔱 ∧ LinearRecurrenceNs128 R t} × Fin D.n) (Fin D.n) ℂ := of fun i k => ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 i.1.1)) i.2 k +
    l i.1.1 * (if i.2 = k then -1 else 0 : ℤ)
  have e : ∀ v, M *ᵥ v = 0 ↔ ∀ t ∈ 𝔱, LinearRecurrenceNs128 R t → ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 t)) *ᵥ v = l t • v := fun v => by
    simp [M, funext_iff, mulVec, dotProduct, add_mul, Finset.sum_add_distrib, add_neg_eq_zero]
  obtain ⟨v, ⟨v1, v2, v3⟩, v0⟩ : ∃ v ∈ {y | M *ᵥ y = 0 ∧ LinearRecurrenceNs128 (F (s.convex_measure_le_lem_54 5)) y ∧ ∀ j, y j ∈ E}, v ≠ 0 := by
    by_contra! k
    exact x0 ((span_eq_bot.2 k).le (((lin _ _ _ M 0 E (s.abs_lt_lem_418 5) (cd 5) (fun i k => mvpoly_poly_coeff_ne_zero_lem (up (q _ i.1.2.2 _ _)) (core_arithmetic_le_lem_90 (p _ i.1.2.1 i.1.2.2)
      (polynomial_rings_le_of_abs_lem_8 (by split_ifs <;> simp [IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 3) (k := 1)]) (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 3))))) fun _ => polynomial_rings_le_lem_102 (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 5))).1 fun i => ⟨zero_mem _,
      fun k => add_mem (matrix_mem_lem_234 (fun _ => SubfieldClass.ratCast_mem E _) _ _) (mul_mem (w _ i.1.2.1).2 (intCast_mem E _))⟩).1 x
      ((e x).2 fun t o _ => (w t o).1)))
  have k : ∀ t ∈ span ℚ {x ∈ 𝔱 | LinearRecurrenceNs128 R x}, ∃ c : ℂ, B D.L (matrixLinearDef_828 _ t) x = c • x ∧ B D.L (matrixLinearDef_828 _ t) v = c • v := fun t o => by
    induction o using span_induction with
    | mem t o => exact ⟨_, matrix_linear_eq_lem_13572 t ▸ (w t o.1).1, matrix_linear_eq_lem_13572 t ▸ (e v).1 v1 t o.1 o.2⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ f g =>
      obtain ⟨⟨c, f⟩, d, g⟩ := And.intro f g
      exact ⟨c + d, by simp [f, g, add_smul]⟩
    | smul d _ _ f =>
      obtain ⟨c, f⟩ := f
      exact ⟨d * c, by simp only [map_smul, ← Rat.cast_smul_eq_qsmul ℂ d (matrixLinearDef_828 _ _), LinearMap.smul_apply, f, smul_smul, and_self]⟩
  obtain ⟨d, rfl⟩ := ((artin_galois_eq_lem_6072 D 𝔱 y a z).2.2 l x (fun t o => (w t o).1) x0).2 m v fun t o => by
    obtain ⟨c, f, g⟩ := k t (u o)
    rw [matrix_linear_eq_lem_13572] at f g
    exact smul_left_injective ℂ x0 (f.symm.trans (w t o).1) ▸ g
  exact ⟨d, left_ne_zero_of_smul v0, fun i => polynomial_rings_le_lem_1476 (v2 i) ((s.computable_eq_lem_30 5).ge.trans (fin h b 6)), v3⟩

theorem tensorLiouvilleDef_6 {J U} {A : MatrixLinearNs942 r} (P : MatrixLinearNs946 L J E A U) {s : Fin r → ℂ} (s0 : ∀ i, s i ≠ 0)
    (m : ∀ i k, (s i • P.e i) k ∈ E₀ ∧ ((s i)⁻¹ • P.f i) k ∈ E₀) :
    ∃ P' : MatrixLinearNs946 L J E₀ A U, P'.μ = P.μ ∧ ∀ i, P'.e i = s i • P.e i ∧ P'.f i = (s i)⁻¹ • P.f i := by
  have b : ∀ (c d : ℂ) x y, matrix_linear_le_of_matrix_lem_2 L ℂ (c • x) (d • y) = (c * d) • matrix_linear_le_of_matrix_lem_2 L ℂ x y := fun c d x y => by
    rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, smul_smul, matrix_linear_le_of_matrix_lem_2]
  have h : ∀ i, matrix_linear_le_of_matrix_lem_2 L ℂ (s i • P.e i) ((s i)⁻¹ • P.f i) = matrix_linear_le_of_matrix_lem_2 L ℂ (P.e i) (P.f i) := fun i => by
    rw [b, mul_inv_cancel₀ (s0 i), one_smul]
  refine ⟨⟨fun i => s i • P.e i, fun i => (s i)⁻¹ • P.f i, fun i => star (s i) * P.c i * s i, P.μ, P.matrix_linear_le_lem_378, fun i =>
    ⟨smul_ne_zero (s0 i) (P.mem i).1, m i, ?_⟩, fun i k => ⟨?_, fun d => ?_⟩, fun σ i => ?_, fun σ i k => ?_, ?_,
    fun W a u σ i k => ?_⟩, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · rw [star_smul, (P.mem i).2.2, mul_smul, smul_inv_smul₀ (s0 i), mul_smul]
  · rw [h, matrix_linear_le_of_matrix_lem_2, mulVec_smul, smul_comm (A i k)]; exact congrArg _ (P.rel i k).1
  · rw [b, (P.rel i k).2 d, smul_zero]
  · rw [matrix_linear_eq_lem_13994, matrix_linear_le_of_matrix_lem_2, mulVec_smul, smul_comm _ (σ _)]; exact congrArg _ (P.matrix_linear_eq_lem_5466 σ i)
  · rw [h, h, P.tor]
  · simpa only [matrix_linear_eq_lem_13994, fun (W : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)) (σ : LinearRecurrenceNs94) i => W.smul_mem_iff (x := σ ∘ P.e i) ((map_ne_zero σ).2 (s0 i))]
      using P.gen
  · rw [matrix_linear_eq_lem_13994, b]
    exact W.smul_mem _ (P.polyIdealPrimeDef W a (fun i => ⟨(W.smul_mem_iff (s0 i)).1 (u i).1, (W.smul_mem_iff (inv_ne_zero (s0 i))).1 (u i).2⟩) σ i k)

theorem rep (h : ArtinGaloisNs3068 F G) (matrix_linear_iff_lem_120 : IsCoreArithmeticExistsPred420 F) : IsPolynomialRingsEqPred18 G := fun D R J E r A U P 𝔱 E₀ c a z u v w => by
  let s := coreArithmeticDef_1832 h.1 c.1
  have t := det_eq_lem_342 P
  have : ∀ i, ∃ d : ℂ, d ≠ 0 ∧ ∀ k, (PolynomialRingsNs410 (G R) ((d • P.e i) k) ∧ PolynomialRingsNs410 (G R) ((d⁻¹ • P.f i) k)) ∧ (d • P.e i) k ∈ E₀ ∧ (d⁻¹ • P.f i) k ∈ E₀ :=
    fun i => by
    choose! l l1 sqrtNormIntegralDef using fun a m => w a m i
    obtain ⟨r1, -, r2⟩ := artin_galois_eq_lem_6072 D 𝔱 J a z
    have core_arithmetic_le_lem_1308 : ∀ a ∈ 𝔱, B D.L (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a)) (P.f i) = -l a • P.f i := fun a m => by
      have := congrArg (S val_lt_lem_128) (sqrtNormIntegralDef a m)
      rw [← artin_galois_eq_lem_5694, matrix_eq_lem_1498, artin_galois_eq_lem_4612, artin_galois_eq_lem_8172, t.polynomial_rings_eq_lem_2330, map_smul, poly_ideal_mem_lem_2, (r2 l _ sqrtNormIntegralDef (t.e0 i)).1 a m, smul_comm (-l a)] at this
      exact smul_right_injective _ (t.coeff_eq_lem_2 i) this
    have e0 : P.e i ∉ core_arithmetic_le_lem 𝔱 := fun m => smul_ne_zero two_ne_zero (t.e0 i) ((t.artinGaloisDef_18 i).symm.trans (artin_galois_eq_zero_lem_244 (combinatoricsGraphDef_36 z) ((r1 _).1 fun a m => by
      rw [← artin_galois_eq_lem_5694, IsDerivExistsPred14, core_arithmetic_le_lem_1308 a m, artin_galois_eq_lem_5694 (mvpoly_poly_eq_lem_10 _), sqrtNormIntegralDef a m]; simp) m))
    have linear_recurrence_eq_lem_96 : P.f i ∉ core_arithmetic_le_lem 𝔱 := fun m => e0 (by rw [← artin_galois_eq_lem_6038 (P.e i), t.polynomial_rings_eq_lem_2330]; exact submodule_matrix_mem_lem_18 val_lt_lem_128 _ (smul_mem _ _ m))
    obtain ⟨-, d, d0, d1, d2⟩ := matrix_linear_iff_lem_120 D R 𝔱 J l _ E₀ c a z u e0 fun a m => ⟨sqrtNormIntegralDef a m, l1 a m⟩
    obtain ⟨-, d', h_finrank_le_hyp_128, h_deriv_hyp_4, h_le_hyp_5908⟩ := matrix_linear_iff_lem_120 D R 𝔱 J (-l) _ E₀ c a z u linear_recurrence_eq_lem_96 fun a m => ⟨core_arithmetic_le_lem_1308 a m, neg_mem (l1 a m)⟩
    replace d1 : LinearRecurrenceNs128 (s.convex_measure_le_lem_54 1) (d • P.e i) := d1
    replace h_deriv_hyp_4 : LinearRecurrenceNs128 (s.convex_measure_le_lem_54 1) (d' • P.f i) := h_deriv_hyp_4
    obtain ⟨j, o⟩ := Function.ne_iff.1 (t.e0 i)
    have q : ∀ k, (d⁻¹ • P.f i) k = ((d • P.e i) j + (d • P.e i) j) * (B D.L (B D.L (d • P.e i) (d' • P.f i)) (d • P.e i) j)⁻¹ *
        (d' • P.f i) k := fun k => by
      replace o : P.e i j ≠ 0 := o
      simp only [map_smul, LinearMap.smul_apply, t.artinGaloisDef_18, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    refine ⟨d, d0, fun k => ⟨⟨polynomial_rings_le_lem_1476 (d1 k) (fin h c.1 1), ?_⟩, d2 k, ?_⟩⟩ <;> rw [q]
    · exact polynomial_rings_le_lem_1476 (core_arithmetic_le_lem_90 (core_arithmetic_le_lem_90 (up (mvpoly_poly_coeff_ne_zero_lem (d1 j) (d1 j))) (poly_coeff_nat_deg_ne_zero_lem (artin_galois_le_lem_508 c.2 (artin_galois_le_lem_508 c.2 d1 h_deriv_hyp_4) (fun k => up (d1 k)) j))) (up (h_deriv_hyp_4 k)))
        (fin h c.1 _)
    · exact mul_mem (mul_mem (add_mem (d2 j) (d2 j)) (inv_mem (ArtinGaloisNs846.matrix_linear_le_of_matrix_lem_2 (ArtinGaloisNs846.matrix_linear_le_of_matrix_lem_2 d2 h_le_hyp_5908) d2 j))) (h_le_hyp_5908 k)
  choose d d0 d1 using this
  obtain ⟨P', p, q⟩ := tensorLiouvilleDef_6 P d0 fun i k => (d1 i k).2
  exact ⟨P', ⟨le_trans v (IntermediateField.adjoin.mono _ _ _ fun _ a => ⟨a.1, polynomial_rings_le_lem_1476 a.2 (fin h c.1 0)⟩), fun i =>
    ⟨(q i).1 ▸ fun k => (d1 i k).1.1, (q i).2 ▸ fun k => (d1 i k).1.2⟩⟩, p, fun i => ⟨_, (q i).1, by
      rw [(q i).2, smul_inv_smul₀ (d0 i)]⟩⟩
end PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs746
