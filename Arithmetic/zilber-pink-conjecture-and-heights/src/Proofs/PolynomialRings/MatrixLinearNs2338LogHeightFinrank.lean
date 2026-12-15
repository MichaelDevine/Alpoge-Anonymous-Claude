import Proofs.PolynomialRings.ArtinGaloisNs2080MatrixLinearNs1698
import Proofs.PolynomialRings.PolynomialRingsNs296PolynomialRingsMem
import Proofs.CoreArithmetic.AbCoreArithmeticEq
import Proofs.MatrixLinear.LMatrixLinearMemPart2
import Proofs.PolynomialRings.ArtinGaloisNs1548PolynomialRingsNs1260

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs2080.MatrixLinearNs2338
open Matrix Complex MvPolynomial PureShimura.PolynomialRingsNs280 PureShimura.H PureShimura.H.ArtinGaloisNs2130 PureShimura.H.PolynomialRingsNs296 PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.P
open MatrixLinearNs2372.CurveReduction (mvpolyPolyDef_146)
open MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220 (PolynomialRingsNs1260)
variable {n l : ℕ} {O : ValuationSubring ℂ} {A B : CoreArithmeticNs1920 n ℂ} {D : PolynomialRingsNs280}

theorem log_height_finrank_le_lem {κ : Type} {j : ℕ} {p : Polynomial (MvPolynomial κ ℤ)} (h : IsMvpolyPolyExistsPred160 j p) {t t' : κ → ℂ} {s : ℂ} (e : ∀ i, t' i = s * t i)
    (y : ℂ) : p.eval₂ (mvpolyPolyDef_146 t') (s ^ j * y) = s ^ (j * p.natDegree) * p.eval₂ (mvpolyPolyDef_146 t) y := by
  obtain rfl : t' = s • t := _root_.funext e
  have ev : ∀ (t : κ → ℂ) f, mvpolyPolyDef_146 t f = eval t (MvPolynomial.map (Int.castRingHom ℂ) f) := fun t f => (eval_map _ _ _).symm
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, l⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hi)
  rw [ev, ev, MatrixLinearNs2372.CoreArithmeticNs3844.matrix_linear_eq_lem_136 ((h i).map _), l, Nat.add_sub_cancel_left]
  ring
theorem artin_galois_le_lem_818 (a : ∀ i j, A i j ∈ O) (b : ∀ i j, O.valuation (B i j) < 1) :
    (∀ i j, O.valuation ((A * B) i j) < 1) ∧ ∀ i j, O.valuation ((B * A) i j) < 1 := by
  have k := fun i j i' j' => (map_mul O.valuation _ _).trans_lt (PureShimura.N.combinatorics_graph_lt_lem_574 ((O.valuation_le_one_iff _).2 (a i j)) (b i' j'))
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> rw [Matrix.mul_apply] <;> refine O.valuation.map_sum_lt one_ne_zero fun r _ => ?_
  exacts [k i r r j, mul_comm (A r j) _ ▸ k r j i r]
theorem combinatorics_graph_iff_lem_6 (lp : l.Prime) (h : O.valuation (l : ℂ) < 1) (a : ℤ) : O.valuation (a : ℂ) < 1 ↔ (l : ℤ) ∣ a := by
  refine ⟨fun e => by_contra fun d => e.ne ?_, fun ⟨b, e⟩ => ?_⟩
  · have := MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.val_eq_of_prime_lem_42 O h lp (mt Int.natCast_dvd.2 d)
    obtain ⟨c, rfl | rfl⟩ := a.eq_nat_or_neg <;> simpa using this
  · rw [e, Int.cast_mul, mul_comm, map_mul, Int.cast_natCast]
    exact PureShimura.N.combinatorics_graph_lt_lem_574 ((O.valuation_le_one_iff _).2 (intCast_mem O b)) h
theorem polynomial_rings_eq_lem_5802 (cn : IsDiffAbsExistsPred) {γ : matrixLinearDef_768 D.n} (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : D.mvpoly_poly_coeff_ne_zero_lem (arithmeticAction γ y) = IsAbsPropPred2 D γ * D.mvpoly_poly_coeff_ne_zero_lem y * IsAbsPropPred2 D γ⁻¹ := by
  have e : (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = IsAbsPropPred2 D γ := Matrix.ext fun _ _ => ofReal_intCast _
  have a : IsAbsPropPred2 D γ * D.artinGaloisDef_152 y = D.artinGaloisDef_152 (arithmeticAction γ y) * IsAbsPropPred2 D γ := by
    have := (MatrixLinearNs806.Ab.matrix_det_eq_lem_186 ((cn D).2.2.1 γ h).1).2 (mvpoly_poly_eq_lem_10 y)
    rw [← e, PolynomialRingsNs280.artinGaloisDef_152, this]
    exact congrArg (fun x => ad D.L ℂ x * _) (_root_.funext fun i => (RingHom.map_mulVec ofRealHom _ y i).symm)
  have b : IsAbsPropPred2 D γ * D.mvpoly_poly_coeff_ne_zero_lem y = D.mvpoly_poly_coeff_ne_zero_lem (arithmeticAction γ y) * IsAbsPropPred2 D γ := by
    simp only [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, pow_two, ← mul_assoc, a]
    rw [mul_assoc _ (IsAbsPropPred2 D γ), a, mul_assoc]
  rw [b, mul_assoc, show IsAbsPropPred2 D γ * IsAbsPropPred2 D γ⁻¹ = 1 from (L.matrix_linear_eq_lem_8980 γ).1, mul_one]
theorem complex_analytic_mem_lem {γ : matrixLinearDef_768 D.n} {g : CoreArithmeticNs1920 D.n ℚ} {w s : CoreArithmeticNs1920 D.n ℤ} {P : CoreArithmeticNs1920 D.n ℂ} (u : IsUnit g.det) (e : g * submoduleDef_162 γ⁻¹ * IsZmodLePred10 w = IsZmodLePred10 s * (g * submoduleDef_162 γ⁻¹))
    (h : ∀ i j, O.valuation ((coeff_deg_sum_mem_lem g * P : CoreArithmeticNs1920 D.n ℂ) i j) < 1 ∧ ((1 - P) * coeff_deg_sum_mem_lem g⁻¹ : CoreArithmeticNs1920 D.n ℂ) i j ∈ O) (i j) :
    O.valuation (((1 - IsAbsPropPred2 D γ * P * IsAbsPropPred2 D γ⁻¹) * w.map (Int.cast : ℤ → ℂ) * (IsAbsPropPred2 D γ * P * IsAbsPropPred2 D γ⁻¹) : CoreArithmeticNs1920 D.n ℂ) i j) < 1 := by
  have z : ∀ a : CoreArithmeticNs1920 D.n ℤ, (Rat.castHom ℂ).mapMatrix (IsZmodLePred10 a) = a.map Int.cast := fun a => Matrix.ext fun _ _ => Rat.cast_intCast _
  have e' : coeff_deg_sum_mem_lem g * IsAbsPropPred2 D γ⁻¹ * w.map Int.cast = s.map Int.cast * (coeff_deg_sum_mem_lem g * IsAbsPropPred2 D γ⁻¹) := by
    have := congrArg (Rat.castHom ℂ).mapMatrix e
    rwa [map_mul, map_mul, map_mul, map_mul, z, z, show submoduleDef_162 γ⁻¹ = IsZmodLePred10 (γ⁻¹).1 from rfl, z] at this
  have g1 : coeff_deg_sum_mem_lem g⁻¹ * coeff_deg_sum_mem_lem g = 1 := (map_mul (Rat.castHom ℂ).mapMatrix _ _).symm.trans (by rw [nonsing_inv_mul g u, map_one])
  have g2 : IsAbsPropPred2 D γ * IsAbsPropPred2 D γ⁻¹ = 1 := (L.matrix_linear_eq_lem_8980 γ).1
  have coreArithmeticDef_2204 : IsAbsPropPred2 D γ⁻¹ * IsAbsPropPred2 D γ = 1 := (L.matrix_linear_eq_lem_8980 γ).2
  have : (1 - IsAbsPropPred2 D γ * P * IsAbsPropPred2 D γ⁻¹) * w.map (Int.cast : ℤ → ℂ) * (IsAbsPropPred2 D γ * P * IsAbsPropPred2 D γ⁻¹) =
      IsAbsPropPred2 D γ * ((1 - P) * coeff_deg_sum_mem_lem g⁻¹ * (s.map Int.cast * (coeff_deg_sum_mem_lem g * P * IsAbsPropPred2 D γ⁻¹))) := by
    have k : IsAbsPropPred2 D γ⁻¹ * w.map (Int.cast : ℤ → ℂ) * IsAbsPropPred2 D γ = coeff_deg_sum_mem_lem g⁻¹ * s.map Int.cast * coeff_deg_sum_mem_lem g := by
      rw [← one_mul (IsAbsPropPred2 D γ⁻¹), ← g1, mul_assoc (coeff_deg_sum_mem_lem g⁻¹), mul_assoc (coeff_deg_sum_mem_lem g⁻¹), e', mul_assoc, mul_assoc, mul_assoc, coreArithmeticDef_2204, mul_one, mul_assoc]
    calc _ = IsAbsPropPred2 D γ * (1 - P) * (IsAbsPropPred2 D γ⁻¹ * w.map (Int.cast : ℤ → ℂ) * IsAbsPropPred2 D γ) * (P * IsAbsPropPred2 D γ⁻¹) := by
          nth_rewrite 1 [← g2]; noncomm_ring
      _ = _ := by rw [k]; simp only [mul_assoc]
  rw [this]
  exact (artin_galois_le_lem_818 (fun _ _ => intCast_mem O _) (artin_galois_le_lem_818 (fun i j => (h i j).2) (artin_galois_le_lem_818 (fun _ _ => intCast_mem O _)
    (artin_galois_le_lem_818 (fun _ _ => intCast_mem O _) fun i j => (h i j).1).2).1).1).1 i j

theorem abs_sum_mem_lem_6 : IsPolynomialRingsEqPred986 := by
  intro lv abs_subset_lem norm_exists_lem_134 cn m0 pc hk core polynomial_rings_le_lem_176 cos artin_galois_eq_lem_8370 convexMeasureDef_462 convexMeasureDef_860 mvpoly_poly_le_lem_86 sep ExpStruct28 S D
  generalize S.C D = C
  obtain ⟨c, -⟩ := norm_exists_lem_134 D
  obtain ⟨k, w⟩ := (IsIdealAbsExistsPred C).full
  obtain ⟨ζ, z, G⟩ := convexMeasureDef_860 D C c k w
  obtain ⟨y, -, cm⟩ := Set.Nonempty.of_closure ⟨_, (abs_subset_lem D).2.2 ⊤ D.y₀ ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, L.matrix_linear_mem_lem_2534⟩⟩
  obtain ⟨al, polynomial_rings_le_lem_176⟩ := polynomial_rings_le_lem_176 D y cm
  obtain ⟨N₀, Δ, MatrixLinearNs996, core⟩ := core D y cm.1 al
  obtain ⟨c1, polynomial_rings_le_lem_176⟩ := polynomial_rings_le_lem_176 N₀ MatrixLinearNs996
  obtain ⟨c0, ExpStruct28⟩ := ExpStruct28 D C c k w ζ z y G cm
  have x1 := polynomial_rings_mem_lem_548 c1 MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220.PolynomialRingsNs1260.polynomial_rings_eq_lem_6
  obtain ⟨c2, h2⟩ := (x1.add (polynomial_rings_mem_lem_548 (D.n ^ 2) ((MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220.PolynomialRingsNs1260.const 3).mul (polynomial_rings_mem_lem_548 3 x1)))).add (polynomial_rings_mem_lem_548 c0 (x1.add (MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220.PolynomialRingsNs1260.const 2)))
  refine ⟨ζ, Fintype.card (MatrixLinearNs1568 C c), G.1, c2, fun Z N ArtinGaloisNs2428 n0 h_step_hyp_61738 => ?_⟩
  obtain ⟨l, q, O, lp, PolynomialRingsNs1146, idealNormIdealDiscrDef_2, lq, q0, h_step_hyp_48730, polynomial_rings_eq_lem_1228, finrank_log_ne_zero_of_inf_place_lem, fl⟩ := polynomial_rings_le_lem_176 Z N ArtinGaloisNs2428 n0 h_step_hyp_61738
  obtain ⟨r, p, abelianHeightsDef_526, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := ExpStruct28 q q0
  obtain ⟨_, -, -, cos⟩ := cos D q q0
  replace h2 := h2 Z ArtinGaloisNs2428
  dsimp only at h2
  have mvpoly_poly_eq_lem_1986 : (3 * q ^ 3) ^ D.n ^ 2 ≤ (3 * (Z ^ c1) ^ 3) ^ D.n ^ 2 := by gcongr
  have polynomial_rings_eq_lem_4406 : (q + 2) ^ c0 ≤ (Z ^ c1 + 2) ^ c0 := by gcongr
  have polynomial_rings_eq_lem_3516 := Nat.le_of_dvd q0 lq
  have aut := fun γ h => (((lv D 3).1 γ).1 h).1
  have matrix_linear_eq_zero_of_norm_lem_2 : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ x ∈ D.X, ∀ i, C.θ 3 (arithmeticAction γ x) i = D.detDef_26 (IsAbsPropPred2 D γ) x ^ k * C.θ 3 x i := fun γ a x b i =>
    mul_one k ▸ ((w.2 1 fun y => C.θ 3 y i).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => (eval_X _).symm⟩).2 γ a x b
  generalize hj : (c.N + 1) * k + 1 = j at p2
  have matrix_linear_exists_of_finrank_matrix_lem : ∀ α, D.MatrixLinearNs62 D α → ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ a, ∀ x ∈ D.X, r * (z * matrix_det_ne_zero_of_lin_indep_lem_4 C c k α a (arithmeticAction γ x)) =
      (D.detDef_26 (IsAbsPropPred2 D γ) x ^ k) ^ j * (r * (z * matrix_det_ne_zero_of_lin_indep_lem_4 C c k (α * submoduleDef_162 γ) a x)) := fun α i γ g a x b => by
    have := (schemesCurvesDef_654 cn (aut γ g) b).1
    rw [((mvpoly_poly_le_lem_86 D C c k w α i a).2 γ g x b).2, CombinatoricsGraphNs1064.idealIdealDef, hj, pow_mul]
    field_simp
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : Set (CoreArithmeticNs1920 D.n ℚ), ∀ α, α ∈ 𝒜 ↔ complexAnalyticDef_62 D q α ∧ ∀ a, ∀ x ∈ D.X,
    p.eval₂ (mvpolyPolyDef_146 (C.θ 3 x)) (r * (z * matrix_det_ne_zero_of_lin_indep_lem_4 C c k α a x)) = 0 := ⟨setOf _, fun _ => Iff.rfl⟩
  have h_mem_hyp_1466 : ∀ α ∈ 𝒜, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, α * submoduleDef_162 γ ∈ 𝒜 := fun α h γ g => (h𝒜 _).2 ⟨(cos α ((h𝒜 α).1 h).1).2 γ g, fun a x b => by
    have := ((h𝒜 α).1 h).2 a _ (polynomial_rings_mem_lem_578 (aut γ g) b)
    rw [matrix_linear_exists_of_finrank_matrix_lem α ((h𝒜 α).1 h).1.1.1 γ g a x b, log_height_finrank_le_lem p2 (matrix_linear_eq_zero_of_norm_lem_2 γ g x b)] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (pow_ne_zero _ (schemesCurvesDef_654 cn (aut γ g) b).1))⟩
  refine ⟨l, lp, PolynomialRingsNs1146, by omega, idealNormIdealDiscrDef_2, convexMeasureDef_462 D C ζ l q j _ 𝒜 _ (fun α a x => r * (z * matrix_det_ne_zero_of_lin_indep_lem_4 C c k α ((Fintype.equivFin _).symm a) x))
    ⟨⟨q0, lq, by omega⟩, fun α h => ⟨((h𝒜 α).1 h).1, fun a => (CoreArithmeticNs3660 D).smul_mem ((CoreArithmeticNs3660 D).smul_mem
      (mvpoly_poly_le_lem_86 D C c k w α ((h𝒜 α).1 h).1.1.1 _).1 z) (r : ℂ)⟩, fun α h γ g => ⟨h_mem_hyp_1466 α h γ g, fun a x b => ⟨?_, fun i => ?_⟩⟩,
    fun σ x x' u e mk α h => ?_, ⟨p, PolynomialRingsNs2178.polynomial_rings_eq_lem_1980 p1 (by omega), fun α h i x b t a => ?_⟩, fun α h β h' x b e => ?_, fun v a b d e => ?_⟩⟩
  · rw [((mvpoly_poly_le_lem_86 D C c k w α ((h𝒜 α).1 h).1.1.1 _).2 γ g x b).1]
  · rw [matrix_linear_exists_of_finrank_matrix_lem α ((h𝒜 α).1 h).1.1.1 γ g _ x b, matrix_linear_eq_zero_of_norm_lem_2 γ g x b]; ring
  · obtain ⟨d, h⟩ := (h𝒜 α).1 h
    obtain ⟨x'', v, mk', -⟩ := (C.ex 3 σ three_pos dvd_rfl (artin_galois_eq_lem_9588 G.1 e)).1 _ (d.1.1.2.2.2 x (C.wf _ _ _ _ mk).1)
    obtain ⟨β, i, abs_exists_lem_148, -, un⟩ := hk D D _ _ σ α x x' x'' u v (pc D D C C) d.1.1 mk mk'
    obtain ⟨M, M0, un⟩ := un 1 one_pos
    have g := G.2.2 σ u α β M e d.1.1 i M0 fun a b m => (un a b m).imp fun _ => And.left
    rw [hj] at g
    obtain ⟨⟨u', -, coreArithmeticDef_1202, core_arithmetic_iff_lem_206⟩, -, -, deriv_norm_integral_le_lem_2⟩ := m0 D (MatrixLinearNs806.matrixLinearDef_1564 C) σ x x' u mk
    refine ⟨β, (h𝒜 β).2 ⟨artin_galois_eq_lem_8370 D C σ _ _ u _ _ v α β q mk mk' abs_exists_lem_148 i d, fun a t b => ?_⟩, ⟨_, _, v, mk', abs_exists_lem_148⟩, fun i a => ?_⟩
    · have LinearRecurrenceNs110 := mul_pos three_pos M0
      obtain ⟨t', m⟩ := (MatrixLinearNs806.matrixLinearDef_1564 C).tot (3 * M) _ _ _ u' LinearRecurrenceNs110 (dvd_mul_right _ _) coreArithmeticDef_1202 t b
      obtain ⟨s, -, s1, s2⟩ := g t' t ((deriv_norm_integral_le_lem_2 _ _ _ LinearRecurrenceNs110 (dvd_mul_right _ _) ((core_arithmetic_iff_lem_206 _ LinearRecurrenceNs110 _ _).2 m)).1 M (dvd_mul_left _ _))
      have := congrArg σ.toRingHom (h a t' (m.elim fun _ m => (C.wf _ _ _ _ m.1).2.1))
      rw [Polynomial.hom_eval₂, map_mul, map_natCast, map_zero, show σ.toRingHom.comp (mvpolyPolyDef_146 (C.θ 3 t')) = mvpolyPolyDef_146 fun i => σ (C.θ 3 t' i) from
        RingHom.ext (matrix_linear_eq_lem_3166 σ.toRingHom _)] at this
      rw [s2, mul_left_comm, log_height_finrank_le_lem p2 (t' := C.θ 3 t) (t := fun i => σ (C.θ 3 t' i)) fun i => (s1 i).1]
      exact mul_eq_zero_of_right _ this
    · obtain ⟨s, s0, s1, s2⟩ := g x x' ⟨u, mk, fun _ _ => by simp⟩
      rw [s2, show C.θ 3 x' i = s * σ (C.θ 3 x i) from (s1 i).1, mul_pow, mul_left_comm (r : ℂ) (s ^ j),
        mul_div_mul_left _ _ (pow_ne_zero _ s0), map_div₀, map_mul, map_natCast, map_pow]
  · rw [div_eq_inv_mul, ← inv_pow, log_height_finrank_le_lem p2 (t := C.θ 3 x) (t' := MatrixLinearNs2372.F.linear_recurrence_le_lem (C.θ 3) i x) fun _ => div_eq_inv_mul _ _, ((h𝒜 α).1 h).2 _ x b, mul_zero]
  · exact sep D C c k w q α β ((h𝒜 α).1 h).1 ((h𝒜 β).1 h').1 x b fun a => by
      simpa [abelianHeightsDef_526.ne', G.2.1] using e (Fintype.equivFin _ a)
  have lt := combinatorics_graph_iff_lem_6 lp polynomial_rings_eq_lem_1228
  have mvpolyPolyDef_976 := Int.natCast_dvd_natCast.2 lq
  refine fun i j => (lt _).1 (core O v finrank_log_ne_zero_of_inf_place_lem (((O.valuation_le_one_iff _).2 (intCast_mem O _)).eq_or_lt.resolve_right fun h =>
    (Nat.prime_iff_prime_int.1 lp).not_unit (a.isUnit_of_dvd' ((lt _).1 h) mvpolyPolyDef_976)) (fun a i j => (lt _).2 (mvpolyPolyDef_976.trans (b a i j)))
    (fun a h i => (lt _).2 (mvpolyPolyDef_976.trans (d a h i))) (fun δ _ σ i j => ?_) i j)
  obtain ⟨g, g1, g2, coreArithmeticDef_2204⟩ := fl σ
  obtain ⟨s, hs⟩ := e _ (h_mem_hyp_1466 g ((h𝒜 g).2 ⟨g1, core_arithmetic_ne_zero_lem_70 g g1 g2⟩) _ (inv_mem δ.2))
  have submoduleDef_176 : ∀ γ, (IsAbsPropPred2 D γ).map σ = IsAbsPropPred2 D γ := fun γ => Matrix.ext fun _ _ => map_intCast σ _
  rw [polynomial_rings_eq_lem_5802 cn (aut _ δ.2), Matrix.map_mul, Matrix.map_mul, submoduleDef_176, submoduleDef_176]
  exact complex_analytic_mem_lem ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2
    ((Fintype.card_fin _).trans (g1.1.1.1.symm.trans (rank_eq_finrank_span_row g)))))) hs coreArithmeticDef_2204 i j

end PureShimura.ArtinGaloisNs2080.MatrixLinearNs2338
