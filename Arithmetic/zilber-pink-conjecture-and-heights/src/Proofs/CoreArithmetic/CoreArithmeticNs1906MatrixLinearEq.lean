import Proofs.CoreArithmetic.PolynomialRingsNs1000MatrixLinearNe
import Proofs.CoreArithmetic.PolynomialRingsNs1000NormLe46

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736.CoreArithmeticNs1906
open PureShimura Matrix Complex Filter Topology Metric PureShimura.L PureShimura.Z.PolynomialRingsNs1000
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4)
variable {D : PolynomialRingsNs280} (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (a : D.MatrixLinearNs1498)

theorem matrix_linear_eq_lem_3254 {T : CoreArithmeticNs1920 D.n ℝ} {ε : ℝ} (ε0 : 0 ≤ ε) (linear_recurrence_eq_lem_486 : ∀ j, T *ᵥ (fun i => (a.N j i : ℝ)) = ε • fun i => (a.N j i : ℝ)) : ∃ B : ℝ,
    ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.SchemesCurvesNs116 (a.sumDef_266 fun j => I * t j) x y → ‖T *ᵥ y‖ ≤ B + ε * ‖y‖ := by
  obtain ⟨B, hB⟩ := a.IsMvpolyPolyCardExistsPred10
  obtain ⟨U, hU⟩ : ∃ U : IsPolynomialRingsEqPred490 D.n ℝ →L[ℝ] IsPolynomialRingsEqPred490 D.n ℝ, ∀ v, U v = T *ᵥ v := ⟨LinearMap.toContinuousLinearMap T.mulVecLin, fun _ => rfl⟩
  refine ⟨‖U‖ * B + ε * B, fun x hx t t0 y ht => ?_⟩
  have b := hB t t0 x hx y ht
  have linear_recurrence_eq_lem_500 : U (∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) = ε • ∑ j, (t j / 2) • fun i => (a.N j i : ℝ) := by
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hU, linear_recurrence_eq_lem_486, smul_comm]
  generalize (∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) = S at b linear_recurrence_eq_lem_500
  have e1 : T *ᵥ y = U (y + S) - ε • S := by rw [map_add, linear_recurrence_eq_lem_500, add_sub_cancel_right, hU]
  have e2 := norm_sub_le (y + S) y
  rw [add_sub_cancel_left] at e2
  have matrix_linear_eq_lem_8308 := norm_sub_le (U (y + S)) (ε • S)
  rw [norm_smul, Real.norm_of_nonneg ε0] at matrix_linear_eq_lem_8308
  rw [e1]
  linarith [U.le_opNorm_of_le b, mul_le_mul_of_nonneg_left (e2.trans (add_le_add b le_rfl)) ε0]
theorem top {π : Fin 5 → CoreArithmeticNs1920 D.n ℚ} (p1 : ∀ j, π 4 *ᵥ submoduleDef_248 (a.N j) = submoduleDef_248 (a.N j)) (core_arithmetic_ne_zero_lem_70 : ∀ i j, π i * π j = if i = j then π i else 0) (s : ℚ) (j) :
    submoduleMatrixMatrixDef_2 (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) *ᵥ (fun i => (a.N j i : ℝ)) = ((s : ℝ) * s)⁻¹ • fun i => (a.N j i : ℝ) := by
  have k : (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) * π 4 = (s * s)⁻¹ • π 4 := by
    rw [Finset.sum_mul, Finset.sum_eq_single 4 (fun b _ hb => by rw [smul_mul_assoc, core_arithmetic_ne_zero_lem_70, if_neg hb, smul_zero])
      (fun h => absurd (Finset.mem_univ _) h), smul_mul_assoc, core_arithmetic_ne_zero_lem_70, if_pos rfl,
      show (2 - ((4 : Fin 5).val : ℤ)) = -2 from rfl, _root_.zpow_neg, _root_.zpow_two]
  rw [show (fun i => (a.N j i : ℝ)) = matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (a.N j)) from funext fun i => (Rat.cast_intCast _).symm, matrix_eq_lem_1592, ← p1 j, mulVec_mulVec, k,
    smul_mulVec]
  exact funext fun i => by simp [matrix_linear_prop_of_prime_lem_26]

theorem mvpolyPolyDef_12 (ν : Fin a.m → ℚ) {α : CoreArithmeticNs1920 D.n ℚ} (e : α = 1 + ad D.L ℚ (∑ j, ν j • fun i => (a.N j i : ℚ)) +
    (2 : ℚ)⁻¹ • ad D.L ℚ (∑ j, ν j • fun i => (a.N j i : ℚ)) ^ 2) :
    D.MatrixLinearNs62 D α ∧ ∀ z x y, D.SchemesCurvesNs116 (a.sumDef_266 z) x y → D.SchemesCurvesNs116 (a.sumDef_266 fun j => z j + ν j) x (submoduleMatrixMatrixDef_2 α *ᵥ y) := by
  have artin_galois_le_lem_2152 : ∀ x : IsPolynomialRingsEqPred490 D.n ℚ, (Rat.castHom ℂ).mapMatrix (ad D.L ℚ x) = ad D.L ℂ fun i => x i := fun x => by
    ext i j; simp [ad, Matrix.sum_apply]
  have e1 : (Rat.castHom ℂ).mapMatrix α = D.e2 (a.sumDef_266 fun j => ν j) := by
    rw [e, map_add, map_add, map_one, PolynomialRingsNs280.e2, show (a.sumDef_266 fun j => ν j) = fun i => (((∑ j, ν j • fun i => (a.N j i : ℚ)) i : ℚ) : ℂ) from
      funext fun i => by simp [PolynomialRingsNs280.MatrixLinearNs1498.sumDef_266, Finset.sum_apply], ← artin_galois_le_lem_2152, ← map_pow]
    congr 1
    ext i j; simp
  have e2 : (submoduleMatrixMatrixDef_2 α).map ofReal = D.e2 (a.sumDef_266 fun j => ν j) := .trans (Matrix.ext fun i j => ofReal_ratCast _) e1
  have artinGaloisDef_260 := CombinatoricsGraphNs1064.Y.combinatorics_graph_eq_zero_lem_30 core_arithmetic_mem_lem_478 a fun j => ν j
  have mvpolyPolyProdDef_8 : ∀ y ∈ D.X, submoduleMatrixMatrixDef_2 α *ᵥ y ∈ D.X := fun y hy => by
    obtain ⟨y', h⟩ := a.pos (fun j => ν j) (fun j => by simp) y hy
    exact CombinatoricsGraphNs1064.Y.combinatorics_graph_eq_lem_2154 (g := submoduleMatrixMatrixDef_2 α) (by rw [e2]; exact h) ▸ h.1
  refine ⟨⟨(rank_of_isUnit α ((isUnit_iff_isUnit_det α).2 (Ne.isUnit fun z => artinGaloisDef_260.1.ne_zero ?_))).trans (Fintype.card_fin _), rfl,
    fun x => Matrix.map_injective (Rat.castHom ℂ).injective ?_, mvpolyPolyProdDef_8⟩, fun z x y h => ⟨mvpolyPolyProdDef_8 y h.1, ?_⟩⟩
  · rw [← e1, ← RingHom.map_det, z, map_zero]
  · show (Rat.castHom ℂ).mapMatrix _ = (Rat.castHom ℂ).mapMatrix _
    rw [map_mul, map_mul, artin_galois_le_lem_2152, artin_galois_le_lem_2152, e1, artinGaloisDef_260.2, ← e1]
    exact congrArg (ad D.L ℂ · * _) (funext fun i => ((Rat.castHom ℂ).map_mulVec α x i).symm)
  have c : D.e2 (a.sumDef_266 fun j => ν j) * D.artinGaloisDef_152 y = D.artinGaloisDef_152 (submoduleMatrixMatrixDef_2 α *ᵥ y) * D.e2 (a.sumDef_266 fun j => ν j) := by
    rw [PolynomialRingsNs280.artinGaloisDef_152, PolynomialRingsNs280.artinGaloisDef_152, ← CombinatoricsGraphNs1064.Y.combinatorics_graph_eq_lem_4376, e2]; exact artinGaloisDef_260.2 _
  rw [show (fun j => z j + ν j) = (fun j => (ν j : ℂ)) + z from add_comm z _, (core_arithmetic_mem_lem_478 D).2.1, ← CombinatoricsGraphNs1064.Y.combinatorics_graph_eq_lem_4376, e2, ← mulVec_mulVec,
    ← mulVec_sub, mulVec_mulVec, show D.mvpoly_poly_coeff_ne_zero_lem (submoduleMatrixMatrixDef_2 α *ᵥ y) * D.e2 (a.sumDef_266 fun j => ν j) = D.e2 (a.sumDef_266 fun j => ν j) * D.mvpoly_poly_coeff_ne_zero_lem y by
      rw [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sq, sq,
        ← mul_assoc, c, mul_assoc, mul_assoc, c], ← mulVec_mulVec, h.2]

include cn
theorem norm_abs_exists_lem_4 : ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ D.X, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.SchemesCurvesNs116 (a.sumDef_266 fun j => I * t j) x y →
    ∀ h, CoreArithmeticNs1730 D h → (∀ j, ∃ i, 1 ≤ |(h *ᵥ fun i => (a.N j i : ℝ)) i|) → ∀ j, t j ≤ K * (1 + ‖h *ᵥ y‖) := by
  obtain ⟨C, c', h1, h2⟩ := (cn D).2.2.2.2
  obtain ⟨E, PolynomialRingsNs1206, hE⟩ := norm_eq_zero_lem_24 (D := D)
  have IsCoreArithmeticLtPred24 : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ C := fun y hy => (h1 y hy).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (IsCoreArithmeticLtPred24 _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62)
  have K0 : 0 ≤ D.n * C * (E * C) := by positivity
  refine ⟨1 + D.n * C * (E * C), le_add_of_nonneg_right K0, fun x hx t t0 y ht h matrixLinearDef_284 hi j => ?_⟩
  rcases (t0 j).eq_or_lt with z | z
  · rw [← z]; positivity
  obtain ⟨g, g', mvpoly_poly_tot_deg_exists_lem_18, ra', e, hg⟩ := combinatorics_graph_exists_lem_284 ht.1
  have e' := mul_eq_one_comm.1 e
  have h3 : ad D.L ℝ (g' *ᵥ fun i => (a.N j i : ℝ)) ^ 3 = 0 := by
    rw [MatrixLinearNs2814.matrix_linear_eq_lem_11628 ra'.1.2 e']
    exact core_arithmetic_eq_zero_lem_426 e (by rw [CombinatoricsGraphNs1064.Y.matrix_eq_lem_2770, ← map_pow, pow_three', (a.polynomialRingsDef_124 j j j).2, map_zero])
  have h_step_hyp_19020 : ad D.L ℂ (mvpoly_poly_eq_lem_10 (g' *ᵥ fun i => (a.N j i : ℝ))) ^ 3 = 0 := by
    rw [matrix_eq_lem_400]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans (by rw [h3, map_zero])
  have b := (hE _ h3).trans (mul_le_mul_of_nonneg_left
    (derivDef_12 IsCoreArithmeticLtPred24 h_step_hyp_19020 z (matrix_linear_eq_lem_10600 a t0 hx mvpoly_poly_tot_deg_exists_lem_18 ra' e' (by rw [hg]; exact ht) j)) PolynomialRingsNs1206.le)
  obtain ⟨i, hi⟩ := hi j
  have r := fun i j => (h2 _ (det_eq_lem_216 matrixLinearDef_284 mvpoly_poly_tot_deg_exists_lem_18) i j).1
  rw [← mulVec_mulVec, hg] at r
  have k := matrix_card_abs_le_lem_10 r (g' *ᵥ fun i => (a.N j i : ℝ)) i
  rw [mulVec_mulVec, mul_assoc _ g, e, mul_one] at k
  have linear_recurrence_eq_lem_500 := (hi.trans k).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) D.n.cast_nonneg)
  rw [show D.n * (C * (1 + ‖h *ᵥ y‖) * (E * (C / t j))) = D.n * C * (E * C) * (1 + ‖h *ᵥ y‖) / t j by ring, one_le_div₀ z] at linear_recurrence_eq_lem_500
  linarith [norm_nonneg (h *ᵥ y)]

theorem mvpoly_poly_eq_lem_4 {c : ℝ} (h : ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ c * (z j).im) → ∃ y, D.SchemesCurvesNs116 (a.sumDef_266 z) x y) (t : ℝ) : ∀ᶠ u : ℝ in atTop,
    ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ c * (z j).im) → ‖z‖ ≤ t → ∀ y, D.SchemesCurvesNs116 (a.sumDef_266 z) x y →
      ‖y‖ ≤ u ∧ ‖D.detDef_26 (D.e2 (a.sumDef_266 z)) x‖ ≤ u ∧ 1 ≤ u * ‖D.detDef_26 (D.e2 (a.sumDef_266 z)) x‖ := by
  obtain ⟨C, c', h1, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (h1 _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62).2.2.2.2
  have submoduleDef_248 : Continuous fun z => D.e2 (a.sumDef_266 z) := CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_9996.comp (by unfold PolynomialRingsNs280.MatrixLinearNs1498.sumDef_266; fun_prop)
  have Q : IsCompact (a.K ×ˢ (closedBall 0 t ∩ ⋂ j, {z : Fin a.m → ℂ | -1 ≤ c * (z j).im})) := a.matrix_linear_exists_lem_198.1.prod
    ((isCompact_closedBall 0 t).inter_right (isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)))
  have hQ : ∀ p ∈ a.K ×ˢ (closedBall 0 t ∩ ⋂ j, {z : Fin a.m → ℂ | -1 ≤ c * (z j).im}), p.1 ∈ D.X ∧ ∃ y, D.SchemesCurvesNs116 (a.sumDef_266 p.2) p.1 y :=
    fun p m => ⟨a.matrix_linear_exists_lem_198.2 m.1, h _ m.1 _ (Set.mem_iInter.1 m.2.2)⟩
  have val_lt_lem_128 : ∀ G : IsPolynomialRingsEqPred490 D.n ℂ × (Fin a.m → ℂ) → CoreArithmeticNs1920 D.n ℂ, Continuous G →
      ContinuousOn (fun p : IsPolynomialRingsEqPred490 D.n ℝ × _ => ‖D.detDef_26 (G (D.co D.y₀ p.1, p.2)) p.1‖) _ := fun G g =>
    ((((continuous_const.matrix_mul g).matrix_mul (CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_9996.comp continuous_fst)).matrix_mul continuous_const).add
      continuous_const).matrix_det.norm.comp_continuousOn
        ((((core_arithmetic_eq_lem_4782 D).1 _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62).1.comp continuousOn_fst fun p m => (hQ p m).1).prodMk continuousOn_snd)
  have c1 := val_lt_lem_128 (fun p => D.e2 (a.sumDef_266 p.2)) (submoduleDef_248.comp continuous_snd)
  have c2 := val_lt_lem_128 (fun p => D.e2 (-star p.1) * (D.e2 (a.sumDef_266 (-p.2))).map star * D.e2 (a.sumDef_266 p.2))
    (((CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_9996.comp continuous_fst.star.neg).matrix_mul ((submoduleDef_248.comp continuous_snd.neg).matrix_map continuous_star)).matrix_mul
      (submoduleDef_248.comp continuous_snd))
  have k : ∀ x ∈ D.X, ∀ z y, D.SchemesCurvesNs116 (a.sumDef_266 z) x y → 0 < ‖D.detDef_26 (D.e2 (a.sumDef_266 z)) x‖ ∧ matrixMatrixDef_4 D y * ‖D.detDef_26 (D.e2 (a.sumDef_266 z)) x‖ ^ 2 =
      ‖D.detDef_26 (D.e2 (-star (D.co D.y₀ x)) * (D.e2 (a.sumDef_266 (-z))).map star * D.e2 (a.sumDef_266 z)) x‖ := fun x hx z y q => by
    obtain ⟨u, -, v⟩ := (cn D).1 _ (CombinatoricsGraphNs1064.Y.combinatorics_graph_eq_zero_lem_30 core_arithmetic_mem_lem_478 a z) x hx y q
    have i : (D.e2 (a.sumDef_266 (-z))).map star * (D.e2 (a.sumDef_266 z)).map star = 1 := (Matrix.map_mul (f := starRingEnd ℂ)).symm.trans (by
      rw [← (core_arithmetic_mem_lem_478 D).2.1 a (-z) z, neg_add_cancel, show a.sumDef_266 0 = 0 by simp [PolynomialRingsNs280.MatrixLinearNs1498.sumDef_266], CombinatoricsGraphNs1064.Y.core_arithmetic_eq_lem_1408]
      exact Matrix.map_one _ (map_zero _) (map_one _))
    rw [inv_eq_left_inv i] at v
    exact ⟨norm_pos_iff.2 u, v⟩
  obtain ⟨U, hU⟩ := Q.bddAbove_image (((continuousOn_const (c := C)).mul (c1.pow 2)).div c2 (fun p m => (hQ p m).2.elim fun y q =>
    ((mul_pos (h1 y q.1).1 (pow_pos (k _ (hQ p m).1 _ _ q).1 2)).trans_eq (k _ (hQ p m).1 _ _ q).2).ne') |>.add c1 |>.add
      (c1.inv₀ fun p m => (hQ p m).2.elim fun y q => (k _ (hQ p m).1 _ _ q).1.ne'))
  filter_upwards [eventually_ge_atTop U] with u l x hx z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 y q
  have b : C * _ ^ 2 / _ + _ + _⁻¹ ≤ u := (hU ⟨(x, z), ⟨hx, mem_closedBall_zero_iff.2 matrix_linear_ne_zero_lem_38, Set.mem_iInter.2 matrix_linear_mem_lem_1776⟩, rfl⟩).trans l
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := k x (a.matrix_linear_exists_lem_198.2 hx) z y q
  obtain ⟨g1, -, g2, -⟩ := h1 y q.1
  beta_reduce at b
  rw [← linear_recurrence_eq_lem_500, mul_div_mul_right _ _ (pow_pos linear_recurrence_eq_lem_486 2).ne'] at b
  have := (le_div_iff₀ g1).2 g2
  have i := inv_pos.2 linear_recurrence_eq_lem_486
  exact ⟨by linarith, by linarith [norm_nonneg y], (div_le_iff₀ linear_recurrence_eq_lem_486).1 (by rw [one_div]; linarith [norm_nonneg y])⟩

end PureShimuraBounds.PolynomialRingsNs736.CoreArithmeticNs1906
