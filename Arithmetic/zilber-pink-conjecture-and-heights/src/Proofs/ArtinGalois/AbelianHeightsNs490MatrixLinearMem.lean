import Proofs.SchemesCurves.AbelianHeightsNs490ComputableAbsExists
import Proofs.PolynomialRings.QSumNeZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.AbelianHeightsNs490
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PureShimura.CoreArithmeticNs1734.K Filter
open PureShimura.CoreArithmeticNs1734.A hiding core_arithmetic_le_lem_4040
section
variable {T x y : ℝ} {a b c : ℕ} (h : 2 ≤ T)
theorem ArtinGaloisNs2100.le {z : ℂ} (u : ArtinGaloisNs2100 x z) (l : x ≤ y) : ArtinGaloisNs2100 y z := let ⟨d, a, b, c⟩ := u
  ⟨d, a, ⟨b.1, fun σ => (b.2 σ).trans (Real.exp_le_exp.2 l)⟩, c.1, fun σ => (c.2 σ).trans (Real.exp_le_exp.2 l)⟩
theorem matrix_linear_mem_lem_62 (x0 : 0 ≤ x) (u : x ≤ T ^ a) : x ^ b ≤ T ^ (a * b) := pow_mul T a b ▸ pow_le_pow_left₀ x0 u b
include h
theorem artin_galois_le_lem_3398 (u : x ≤ T ^ a) (l : a ≤ b) : x ≤ T ^ b := u.trans (pow_le_pow_right₀ (by linarith) l)
theorem IsWittSubspaceLtPred2 (u : x ≤ T ^ a) (v : y ≤ T ^ a) : x + y ≤ T ^ (a + 1) := by
  have : 0 ≤ T ^ a := by positivity
  rw [pow_succ]
  nlinarith
theorem artin_galois_le_lem_2028 (x0 : 0 ≤ x) (u : x ≤ T ^ a) : c * x ≤ T ^ (c + a) := pow_add T c a ▸ mul_le_mul
  ((show (c : ℝ) ≤ 2 ^ c by exact_mod_cast c.lt_two_pow_self.le).trans (pow_le_pow_left₀ two_pos.le h c)) u x0 (by positivity)
end
theorem artin_galois_eq_lem_2814 {n l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {R : Type} [CommRing R] {Λ} {A A' : Subring R} (h : A ≤ A') : MatrixLinearNs1452.G H Λ A ≤ MatrixLinearNs1452.G H Λ A' :=
  sup_le (MatrixLinearNs1452.polynomial_rings_le_lem_1844 fun ν _ a b => MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 (MatrixLinearNs1452.matrix_linear_ne_zero_lem_494 ν (h a) (h b))) (MatrixLinearNs1452.core_arithmetic_le_lem_1444 fun _ a b _ c => MatrixLinearNs1452.matrix_linear_le_lem_2054 a b (h c))
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D C p}

theorem artin_galois_prop_lem_266 (E : SchemesCurvesNs264 e) (val_lt_lem_128 : ∀ P P' Q' : ArtinGaloisNs1088 e, CoreArithmeticNs3204 e.v.σ P P' → (CoreArithmeticNs3204 e.v.σ P Q' → CoreArithmeticNs1734.Eq P' Q') ∧
      ∀ g, CoreArithmeticNs3204 e.v.σ (P.matrix_linear_exists_lem g) (P'.matrix_linear_exists_lem (g.map e.σ))) (fr : ∀ (P : ArtinGaloisNs1088 e) h b, MatrixLinearNs2044 P h b → ∀ g ∈ MatrixLinearNs1452.G e.H ⊤ ⊤,
      MatrixLinearNs2044 (P.matrix_linear_exists_lem g) (g * h) (g * b * (g.map e.σ)⁻¹)) {g} (m : g ∈ e.𝒢) {x y F} (o : g.ArtinGaloisNs2186 x y F) (k : H.AlgClosureLoc10)
    (hk : ∀ z ∈ k, e.v.σ z = z ∧ ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, e.v.ν (z - q) < ε) (hx : ∀ r, x r ∈ e.w.V.toSubring ⊓ k.toSubring) {q}
    (witt_subspace_eq_lem_336 : q ∈ MatrixLinearNs1452.G e.H ⊤ (e.w.V.toSubring ⊓ k.toSubring)) (core_arithmetic_exists_lem_182 : CoreArithmeticNs3732 e.H e.μ q) : CoreArithmeticNs1450.CoreArithmeticNs3170 C e.v y ∧
      ∀ (P : ArtinGaloisNs1088 e) b γ, P.y = y → ComplexAnalyticNs18 P b γ → ∃ b', ComplexAnalyticNs18 (⟨y, 1, q * F⟩ : ArtinGaloisNs1088 e) b' γ := by
  obtain ⟨X, -, f, -⟩ := g.fr x y F o
  let convexMeasureDef_152 : g.R →+* e.w.V := x.codRestrict _ fun r => (hx r).1
  constructor
  · have le : ∀ j, e.v.ν (C.θ 3 y j) ≤ e.v.ν (C.θ 3 y g.i) := fun j => by
      rw [← f j, map_mul]; exact mul_le_of_le_one_left (e.v.ν.nonneg _) (matrix_linear_ne_zero_lem_16 (convexMeasureDef_152 _))
    obtain ⟨n0, i, n1⟩ := Q.fin_place_log_lt_lem (C := C) e.v X
    have polynomial_rings_not_lem_24 := (n1.trans_le (le i)).antisymm (Q.polynomial_rings_le_lem_518 e.v y g.i)
    obtain ⟨T, t1, t2⟩ := g.polynomial_rings_prop_of_mvpoly_poly_lem_412
    refine ⟨X, ⟨T, t1, (map_prod _ _ _).trans (Finset.prod_eq_pow_card fun j m => ?_)⟩, fun i j => (hk _ ?_).2⟩
    · rw [← f j, map_mul, polynomial_rings_not_lem_24, show e.v.ν (x (g.f j)) = 1 from (matrix_linear_ne_zero_lem_16 (convexMeasureDef_152 _)).antisymm ((map_one e.v.ν).ge.trans
        (polynomial_rings_iff_of_mvpoly_poly_lem_2.1 (((t2 j m).map convexMeasureDef_152).dvd (a := 1)))), one_mul]
    · rw [← f i, ← f j, mul_div_mul_right _ _ (e.v.ν.pos_iff.1 (polynomial_rings_not_lem_24 ▸ n0))]
      exact div_mem (hx _).2 (hx _).2
  rintro ⟨y, a, MatrixLinearNs776⟩ b γ rfl ⟨rfl, ⟨h, -, -, -, mk⟩, h_step_hyp_17758, h_mem_hyp_2934, c1, -⟩
  obtain ⟨c, G, z, submodule_eq_lem_196⟩ := E.submodule_eq_lem_196 mk
  obtain ⟨a, matrix_eq_lem_2602, j, x', xj, -, den, on⟩ := e.val_fld_2590.cont_mem_lem_26 g m convexMeasureDef_152 y F o
  have o' := (on x' y F).2 (xj ▸ o)
  obtain ⟨κ, rfl⟩ : ∃ κ : CoreArithmeticNs1920 e.s.N ℂ, MatrixLinearNs776 = κ * F := by
    obtain ⟨y₀, a₀, F₀, ⟨d, cd, α, u, rfl, t2, matrix_linear_le_lem_2088⟩, linear_recurrence_eq_lem_476, h_eq_hyp_7248⟩ := schemes_curves_exists_lem_172 submodule_eq_lem_196.2.1
    obtain ⟨δ, g, rfl⟩ := artin_galois_le_lem_2804 u cd three_pos (matrix_linear_eq_lem_12938 E.core_arithmetic_eq_lem_106) (mul_one (matrix_linear_prop_lem_860 p α) ▸ (show a₀ = _ from t2) ▸ linear_recurrence_eq_lem_476)
    obtain ⟨κ, -, w⟩ := e.val_fld_2590.sum_eq_lem_2258 3 3 a matrix_eq_lem_2602 c submodule_eq_lem_196.2.1.1 _ _ _ _ _ _ o' (matrix_mem_lem_166 g (core_arithmetic_eq_lem_4192 δ y ▸ h_eq_hyp_7248))
    exact ⟨coreArithmeticDef_926 e h * κ, by rw [Matrix.mul_assoc, ← w]; exact matrix_linear_le_lem_2088.symm.trans (Matrix.mul_assoc _ _ _)⟩
  have absAbsDef_14 : ∀ κ, ∀ b ∈ matrix_linear_exists_lem_1216 D p 3, ArtinGaloisNs1958 (⟨y, b, κ * F⟩ : ArtinGaloisNs1088 e) a x' κ := fun _ _ k => matrix_linear_exists_lem_586 matrix_eq_lem_2602 matrix_eq_lem_1000 k o'
  have fx : ∀ r, (x' r : ℂ) = e.v.σ (x' r) := fun r => (sub_eq_zero.1 (e.v.ν.nonpos_iff.1 (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (submoduleAbsDef_2 (e := e.toLoc))) fun n => by
      induction n generalizing r with
      | zero => exact matrix_linear_ne_zero_lem_16 (e := e.toLoc) (⟨_, (e.matrixDetDef_36 _).2 ((e.v.fr _).1.trans_le (matrix_linear_ne_zero_lem_16 (x' r)))⟩ - x' r)
      | succ n ih =>
        obtain ⟨r₀, w, hw⟩ := den r
        have : (x' r : ℂ) = p * x' w + x r₀ := by
          rw [eq_add_of_sub_eq hw, map_add, map_mul, map_natCast, show x' (j r₀) = _ from DFunLike.congr_fun xj r₀]; rfl
        rw [this, map_add, map_mul, map_natCast, (hk _ (hx _).2).1, add_sub_add_right_eq_sub, ← mul_sub, map_mul, e.v.hp.2, pow_succ']
        exact mul_le_mul_of_nonneg_left (ih w) (by positivity)))).symm
  have linear_recurrence_eq_lem_486 := matrix_mem_lem_130 core_arithmetic_mem_lem_1244 h_mem_hyp_2934
  have h_eq_hyp_8642 : κ = κ.map e.v.σ := by
    obtain ⟨-, -, -, -, -, -, -, y', u, u', F', mk, li, w⟩ := id c1
    obtain ⟨F'', w'⟩ := schemes_curves_exists_lem_152 (P := (⟨y, 1 * γ, κ.map e.v.σ * F⟩ : ArtinGaloisNs1088 e)) (coprime_eq_lem_38 w :)
    exact (E.matrix_linear_iff_lem_538 (matrix_linear_iff_lem_538 (absAbsDef_14 κ _ linear_recurrence_eq_lem_486) ((val_lt_lem_128 _ _ _ c1).1 ⟨a, x', x', κ, absAbsDef_14 κ 1 core_arithmetic_mem_lem_1244, absAbsDef_14 _ _ linear_recurrence_eq_lem_486, fx, y', u, u', F'', mk, li, w'⟩))
      (absAbsDef_14 _ _ linear_recurrence_eq_lem_486) MatrixLinearNs814.core_arithmetic_eq_lem_114).2
  obtain ⟨w, i, G', rfl, -, h_step_hyp_27342⟩ := E.core_arithmetic_exists_lem_994 submodule_eq_lem_196 matrix_mem_lem_256 (by rw [schemes_curves_mem_lem_272]; exact absAbsDef_14 κ 1 core_arithmetic_mem_lem_1244)
  rw [schemes_curves_mem_lem_272] at h_step_hyp_27342
  generalize h * mvpolyPolyDef_574 e i = h' at h_step_hyp_27342
  obtain rfl := (E.matrix_linear_iff_lem_538 (absAbsDef_14 κ 1 core_arithmetic_mem_lem_1244) h_step_hyp_27342.2.1 MatrixLinearNs814.core_arithmetic_eq_lem_114).2
  have hσ : sum_eq_lem_62 e h' = h' := matrix_linear_eq_of_matrix_lem_498 ((Matrix.ext fun i j => e.hK.1 _).trans h_eq_hyp_8642.symm)
  obtain ⟨_, mvpoly_poly_eq_zero_of_prime_val_lem, core_arithmetic_eq_lem_4108⟩ := E.G
  obtain ⟨t, ht⟩ := (mvpoly_poly_eq_zero_of_prime_val_lem.two (map_natCast e.ι _ ▸ core_arithmetic_eq_lem_4108.map e.ι)).exists_right_inv
  replace ht : 2 * t.1 = 1 := congrArg Subtype.val ht
  have h2 : IsUnit (2 : ↥(e.w.V.toSubring ⊓ k.toSubring)) := .of_mul_eq_one ⟨t, t.2,
    eq_inv_of_mul_eq_one_right ht ▸ (inv_mem (ofNat_mem k 2) : 2⁻¹ ∈ k)⟩ (Subtype.ext ht)
  obtain ⟨q, q0, rfl⟩ := (MatrixLinearNs1452.core_arithmetic_eq_of_inj_lem_56 _ h2 ⊤).ge witt_subspace_eq_lem_336
  obtain ⟨q', matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ : ∃ q' ∈ MatrixLinearNs1452.G e.H ⊤ (⊤ : Subring e.W), (Subring.subtype _).mapMatrix q = coreArithmeticDef_926 e (mvpolyPolyDef_574 e q') :=
    ⟨_, MatrixLinearNs1452.matrix_surj_le_lem (((e.w.V.toSubring ⊓ k.toSubring).subtype.codRestrict e.K fun z => (e.hK.2 _).2 fun ε p => ((hk _ z.2.2).2 ε p).elim fun r u =>
      ⟨r, SubfieldClass.ratCast_mem _ r, u⟩).codRestrict e.W fun z => z.2.1) h2 q0, rfl⟩
  have h_step_hyp_44382 : sum_eq_lem_62 e (mvpolyPolyDef_574 e q') = mvpolyPolyDef_574 e q' := matrix_linear_eq_of_matrix_lem_498 (Matrix.ext fun i j => (e.hK.1 _).trans (by
    have := (hk _ (q i j).2.2).1
    rwa [show (q i j).1 = _ from congrFun₂ core_arithmetic_exists_lem_1208 i j] at this))
  rw [core_arithmetic_exists_lem_1208] at core_arithmetic_exists_lem_182 ⊢
  obtain ⟨a1, a2, a3⟩ := E.polynomial_rings_eq_lem_90 (.id _) matrix_linear_ne_zero_lem_334
  have d := fun {g} (m : g ∈ MatrixLinearNs1452.G e.H ⊤ (⊤ : Subring e.K)) => det_eq_of_matrix_lem_126 (E.polynomial_rings_eq_lem_90 e.W.subtype m).1
  have g1 := mul_mem (a3 e.W.subtype) (E.polynomial_rings_eq_lem_90 e.W.subtype h_step_hyp_27342.1).2.1
  have abs_mem_lem_262 : sum_eq_lem_62 e (mvpolyPolyDef_574 e q' * h'⁻¹) = mvpolyPolyDef_574 e q' * h'⁻¹ := by
    rw [map_mul, h_step_hyp_44382, show sum_eq_lem_62 e h'⁻¹ = (sum_eq_lem_62 e h')⁻¹ from sum_iff_lem_76 (d h_step_hyp_27342.1) _, hσ]
  have mk' := fr _ _ _ h_step_hyp_27342.mk _ g1
  have c2 := (val_lt_lem_128 _ _ (ArtinGaloisNs1088.mk y 1 F) c1).2 (mvpolyPolyDef_574 e q' * h'⁻¹)
  rw [show (mvpolyPolyDef_574 e q' * h'⁻¹).map e.σ = _ from abs_mem_lem_262] at mk' c2
  rw [nonsing_inv_mul_cancel_right _ _ (d h_step_hyp_27342.1)] at mk'
  have combinatorics_graph_eq_lem_5482 : coreArithmeticDef_926 e (mvpolyPolyDef_574 e q') * F = coreArithmeticDef_926 e (mvpolyPolyDef_574 e q' * h'⁻¹) * (coreArithmeticDef_926 e h' * F) := by
    rw [← Matrix.mul_assoc, ← map_mul, nonsing_inv_mul_cancel_right _ _ (d h_step_hyp_27342.1)]
  have f1 : CoreArithmeticNs3732 e.H e.μ q' := fun i j l => Subtype.ext (Subtype.ext (core_arithmetic_exists_lem_182 i j l))
  rw [combinatorics_graph_eq_lem_5482]
  refine ⟨_, rfl, ⟨_, E.convexMeasureDef_860.2 ⟨q', matrix_linear_ne_zero_lem_334, rfl⟩, a1.1.1.map (mvpolyPolyDef_574 e), IsCoreArithmeticEqPred1214 f1 _, mk'⟩, show sum_eq_lem_62 e _ = _ by
    rw [map_mul, map_mul, show sum_eq_lem_62 e _⁻¹ = (sum_eq_lem_62 e _)⁻¹ from sum_iff_lem_76 (d g1) _, abs_mem_lem_262, show sum_eq_lem_62 e b = b from h_step_hyp_17758], h_mem_hyp_2934, c2, ?_⟩
  obtain ⟨_, _, _, m''⟩ := E.submodule_eq_lem_196 mk'
  obtain ⟨l, l1, sqrtNormIntegralDef⟩ := E.coreArithmeticDef_804 m''
  have h_ideal_eq_hyp_20 := (E.K ⊤).tac_step_4 _ _ E.convexMeasureDef_8.2 (Ideal.mem_span_singleton_self _)
  have s1 := h_ideal_eq_hyp_20.witt_subspace_eq_lem_622 (p := p) (det_eq_lem f1 (det_eq_of_matrix_lem_126 a1))
  have s2 : mvpolyPolyDef_574 e (mvpolyPolyDef_12 p e.H e.μ q'⁻¹) * e.H.tensorPower e.μ e.ϖ = e.H.tensorPower e.μ e.ϖ * mvpolyPolyDef_574 e q'⁻¹ := matrix_eq_lem_2352 cardDef_58 (by
    have := congrArg (mvpolyPolyDef_574 e) s1
    rw [map_mul, map_mul, show mvpolyPolyDef_574 e (coeffDef_30 p e.H e.μ e.W) = _ from linear_recurrence_eq_lem_474 _] at this
    obtain ⟨d1, d2⟩ := abs_ne_zero_lem_304 (core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658) e.hϖ
    rw [← smul_one_mul, ← d1, mul_assoc, ← mul_assoc (coeffDef_30 _ _ _ _), ← this, mul_assoc, d2, ← mul_assoc, mul_smul_one])
  have tensorPower : e.H.tensorPower e.μ e.ϖ ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ := MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 (MatrixLinearNs1452.matrix_linear_ne_zero_lem_494 _ trivial trivial)
  have witt_subspace_eq_lem_2272 := E.finrank_exists_of_card_abs_lem (h_ideal_eq_hyp_20.matrix_linear_eq_lem_12074 E.convexMeasureDef_8.1 (linear_recurrence_eq_lem_872 a1) s1) ((E.polynomial_rings_eq_lem_90 e.W.subtype (by
    rw [← mul_nonsing_inv_cancel_right _ (mvpolyPolyDef_574 e _) (d tensorPower), s2]
    exact mul_mem (mul_mem tensorPower ((E.polynomial_rings_eq_lem_90 (.id _) a2).2.2 _)) (E.polynomial_rings_eq_lem_90 e.W.subtype tensorPower).2.1)).2.2 _)
  refine ⟨_, E.convexMeasureDef_860.2 ⟨_, mul_mem matrix_linear_ne_zero_lem_334 (mul_mem l1 witt_subspace_eq_lem_2272), rfl⟩, ?_⟩
  rw [map_mul, map_mul, mul_assoc (mvpolyPolyDef_574 e q') (_ * _), mul_assoc (mvpolyPolyDef_574 e l), s2, ← mul_assoc (mvpolyPolyDef_574 e l), ← sqrtNormIntegralDef, h_step_hyp_44382, mul_assoc _ (mvpolyPolyDef_574 e q'),
    ← map_mul, mul_nonsing_inv _ (det_eq_of_matrix_lem_126 a1), map_one, mul_one, mul_nonsing_inv_cancel_left _ _ (d (a3 _))]

theorem polynomial_rings_exists_lem_648 (ty : IsPolynomialRingsEqPred130) (nat : IsMatrixExistsPred180) (artinGaloisDef_1108 : CoreArithmeticNs1694) (artinGaloisDef_260 : MatrixLinearNs1452.IsArtinGaloisExistsPred448) : IsArtinGaloisEqPred14 := by
  intro S fib _ coeff_nat_deg_sum_iff_lem _ fb red core_arithmetic_eq_lem_1400 core_arithmetic_eq_lem_4600 artin_galois_eq_lem_2130 matrix_linear_eq_lem_6244 artin_galois_prop_lem_2230 hgt val_exists_lem_92 artin_galois_exists_lem_598 D IsCoreArithmeticExistsPred526 convex_measure_eq_lem_564 g ζ z
  obtain ⟨c1, -, h1⟩ := mvpolyPolyDef_862 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red D _ g IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_290, -, h5⟩ := core_arithmetic_eq_lem_1400 D _ g IsCoreArithmeticExistsPred526
  obtain ⟨polynomial_rings_prop_lem_1164, -, core_arithmetic_eq_lem_23628⟩ := core_arithmetic_eq_lem_4600 D _ g IsCoreArithmeticExistsPred526
  obtain ⟨c2, h2⟩ := hgt D g IsCoreArithmeticExistsPred526 (artin_galois_eq_lem_2130 D IsCoreArithmeticExistsPred526 convex_measure_eq_lem_564)
  obtain ⟨matrix_linear_eq_lem_12938, m, h3⟩ := val_exists_lem_92 g.toPolynomialRingsNs1658
  have convexMeasureDef_662 := g.tac_step_26.2.2.2
  have := convexMeasureDef_662.fin.2.1
  choose n c r mvpolyPolySuppDef_90 h0 using fun a : CoreArithmeticNs3762.MatrixDetStruct4 (S.C D) g.s g.K₁ g.N₀ => gen fib a z
  choose combinatoricsGraphDef_634 h4 using artin_galois_exists_lem_598
  obtain ⟨c₀, hc⟩ := (convexMeasureDef_662.fin.1.image fun a => ((c a + c2 + 2) * (matrix_linear_eq_lem_12938 + 1) + 1) * combinatoricsGraphDef_634 (Fintype.card (Option (Fin (n a)) ⊕ Fin m)) +
    ((c1 + combinatoricsGraphDef_290 + polynomial_rings_prop_lem_1164).factorial + 0) + 1 + matrix_linear_eq_lem_12938 * c a).bddAbove
  refine ⟨c₀, fun y k η U t B i ho ge de mvpolyPolyDef_504 => ?_⟩
  obtain ⟨a, matrix_eq_lem_2602, x, F, o⟩ := convexMeasureDef_662.gen y i.1
  replace hc := hc ⟨a, matrix_eq_lem_2602, rfl⟩
  obtain ⟨k', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := h0 a x y F k η o i ho
  obtain ⟨L, l1, sqrtNormIntegralDef⟩ := h2 a matrix_eq_lem_2602 x y F k η U t B o i ho ge de mvpolyPolyDef_504
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, Λ, -, q0, matrix_linear_ne_zero_lem_334⟩ := matrix_linear_eq_lem_6244 D g.toPolynomialRingsNs1658 F y (mvpoly_poly_eq_lem_294.2 ⟨i.1, (a.fr _ _ _ o).2.1⟩) U t ge
  obtain ⟨_, -, submoduleZmodDef_2⟩ := g.hH.1.submoduleZmodDef_2
  have γ := (submoduleZmodDef_2 _ le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit).1
  have val_fld_3528 := ho.1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, Module.finrank ℚ k + η + B + 2 = T := ⟨_, rfl⟩
  have d0 := fun n : ℕ => n.cast_nonneg (α := ℝ)
  obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ : 2 ≤ T ∧ (Module.finrank ℚ k : ℝ) ≤ T ^ 1 ∧ η + 1 ≤ T ^ 1 := by
    have := d0 B; have := d0 (Module.finrank ℚ k); rw [pow_one]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  rw [hT] at l1 ⊢
  have matrix_linear_lt_lem_352 := t1.trans_eq (pow_one T).symm
  have e1 : (Module.finrank ℚ k' : ℝ) ≤ T ^ (c a + 1) := (by exact_mod_cast polynomial_rings_eq_lem_3516 : _ ≤ (c a : ℝ) * _).trans (artin_galois_le_lem_2028 t1 (d0 _) t2)
  obtain ⟨k₂, b, h_eq_hyp_2988, h_le_hyp_13938, h_eq_hyp_6766, h_step_hyp_322, q', core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902⟩ := h3 k' (T ^ (c a + c2 + 1)) L Λ q witt_subspace_eq_lem_336 polynomial_rings_eq_lem_4406 (artin_galois_le_lem_3398 t1 matrix_linear_lt_lem_352 (by omega))
    (fun l i j => ArtinGaloisNs2100.le (l1 l i j) (artin_galois_le_lem_3398 t1 le_rfl (by omega))) (fun σ u z v => (sqrtNormIntegralDef _).1 (artin_galois_prop_lem_2230 D g IsCoreArithmeticExistsPred526 a matrix_eq_lem_2602 x y F U t σ o ge
      (mvpolyPolySuppDef_90 a ((σ.toRingHom.comp x).eqLocus x) fun i => u _ (polynomial_rings_exists_lem_690 (some i)).1) z ((sqrtNormIntegralDef z).2 v))) core_arithmetic_exists_lem_182 fun z => by
      rw [← sqrtNormIntegralDef, ← matrix_linear_ne_zero_lem_334]
      exact exists_congr fun w => and_congr_right fun _ => by
        exact (mulVec_mulVec w q F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.matrix_linear_prop_lem_1686 witt_subspace_eq_lem_336).1).eq_iff
  have e2 : (Module.finrank ℚ k₂ : ℝ) ≤ T ^ (matrix_linear_eq_lem_12938 + (c a + 1)) := (by exact_mod_cast h_eq_hyp_6766 : _ ≤ (matrix_linear_eq_lem_12938 : ℝ) * _).trans (artin_galois_le_lem_2028 t1 (d0 _) e1)
  let b₀ : Option (Fin (n a)) ⊕ Fin m → ℂ := Sum.elim (fun i => i.elim ζ (x ∘ r a)) b
  have hb : ∀ i, b₀ i ∈ k₂ ∧ ArtinGaloisNs2100 (T ^ ((c a + c2 + 2) * (matrix_linear_eq_lem_12938 + 1))) (b₀ i) := Sum.forall.2
    ⟨fun i => ⟨h_eq_hyp_2988 (polynomial_rings_exists_lem_690 i).1, ArtinGaloisNs2100.le (polynomial_rings_exists_lem_690 i).2 (artin_galois_le_lem_3398 t1 (artin_galois_le_lem_2028 t1 (by linarith) matrix_linear_le_lem_2088) (by nlinarith))⟩, fun i => ⟨(h_step_hyp_322 i).1, ArtinGaloisNs2100.le (h_step_hyp_322 i).2
      (artin_galois_le_lem_3398 t1 (matrix_linear_mem_lem_62 (by positivity) (IsWittSubspaceLtPred2 t1 (artin_galois_le_lem_3398 t1 e1 (by omega)) le_rfl)) (Nat.mul_le_mul_left _ matrix_linear_eq_lem_12938.le_succ))⟩⟩
  obtain ⟨r₀, sum_exists_of_lin_indep_lem, abelianHeightsDef_526, r1, r2, matrix_linear_le_lem_238⟩ := h4 _ k₂ _ (b₀ ∘ (Fintype.equivFin _).symm) h_le_hyp_13938 (artin_galois_le_lem_3398 t1 matrix_linear_lt_lem_352 (Nat.succ_le_of_lt (by positivity)))
    fun i => hb _
  have mem := fun i => IntermediateField.subset_adjoin ℚ _ (((Fintype.equivFin _).symm.surjective.range_comp b₀).ge ⟨i, rfl⟩)
  have linear_recurrence_eq_lem_96 := (c1 + combinatoricsGraphDef_290 + polynomial_rings_prop_lem_1164).factorial_pos
  refine ⟨r₀ * _, _, sum_exists_of_lin_indep_lem, mul_pos abelianHeightsDef_526 linear_recurrence_eq_lem_96, mem (.inl none), ?_, ((IntermediateField.finrank_le_of_le_right (sup_le (mvpoly_poly_eq_lem_1986.trans h_eq_hyp_2988)
    (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hb _).1)))).trans h_eq_hyp_6766).trans ((Nat.mul_le_mul_left _ polynomial_rings_eq_lem_3516).trans
      (mul_assoc matrix_linear_eq_lem_12938 _ _ ▸ Nat.mul_le_mul_right _ (le_add_self.trans hc))), fun l u v => (r2 l u v).mul_right _, ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact artin_galois_le_lem_3398 t1 (IsWittSubspaceLtPred2 t1 (artin_galois_le_lem_3398 t1 (r1.trans (matrix_linear_mem_lem_62 (by positivity) (IsWittSubspaceLtPred2 t1 (artin_galois_le_lem_3398 t1 e2 (by nlinarith)) le_rfl))) le_self_add)
      (artin_galois_le_lem_3398 t1 ((Real.log_le_self (d0 _)).trans ((mul_one _).ge.trans (artin_galois_le_lem_2028 t1 one_pos.le (pow_zero T).ge))) le_add_self))
      (le_self_add.trans hc)
  rintro p _ e rfl polynomial_rings_exists_of_coeff_lem_6 fx
  have l : c1 + combinatoricsGraphDef_290 + polynomial_rings_prop_lem_1164 < p := not_le.1 fun u => polynomial_rings_exists_of_coeff_lem_6 ((combinatorics_graph_prop_lem_2.dvd_factorial.2 u).mul_left _)
  obtain ⟨v1, v2⟩ := matrix_linear_le_lem_238 p e.v fun u => polynomial_rings_exists_of_coeff_lem_6 (u.mul_right _)
  have val_lt_lem_128 := core_arithmetic_eq_lem_23628 p e rfl (by omega) 1
  simp only [pow_one] at val_lt_lem_128
  let A := e.w.V.toSubring ⊓ (IntermediateField.adjoin ℚ (Set.range (b₀ ∘ (Fintype.equivFin _).symm))).toSubring
  have coreArithmeticDef_2492 : ∀ i, b₀ i ∈ A := fun i =>
    ⟨(e.matrixDetDef_36 _).2 (by simpa using v1 (Fintype.equivFin _ i)), mem i⟩
  refine (artin_galois_prop_lem_266 (h1 p e rfl (by omega)) (fun P P' Q' u => ⟨fun v => (((val_lt_lem_128 P).2 P' u).1 P Q' v).1 matrix_eq_lem_1000, ((val_lt_lem_128 P).2 P' u).2.2.1⟩)
    (fun P h b u => ((h5 p e rfl (by omega)).2 P h b u).2.2.2.1) matrix_eq_lem_2602 o _ (fun z u => ⟨fx z u, v2 (fun i => fx _ (mem _)) z u⟩)
    (mvpolyPolySuppDef_90 a (A.comap x) fun i => coreArithmeticDef_2492 (.inl (some i))) (artin_galois_eq_lem_2814 (Subring.closure_le.2 (Set.range_subset_iff.2 fun i => coreArithmeticDef_2492 (.inr i))) core_arithmetic_exists_lem_1208)
    polynomial_rings_eq_lem_2634).imp_right fun u P b γ' s bs => (u P b γ' s bs).elim fun b' w => ⟨_, b', Λ, w, Set.ext fun w => ?_⟩
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 (γ.matrix_linear_prop_lem_1686 (matrix_linear_eq_lem_2878 core_arithmetic_exists_lem_1208)).1 w
  refine Iff.trans (exists_congr fun u => and_congr_right fun _ => ?_) ((sqrtNormIntegralDef w).trans (core_arithmetic_eq_lem_8902 w).symm)
  exact (mulVec_mulVec u q' F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.matrix_linear_prop_lem_1686 (matrix_linear_eq_lem_2878 core_arithmetic_exists_lem_1208)).1).eq_iff

end PureShimura.CoreArithmeticNs1968.AbelianHeightsNs490
