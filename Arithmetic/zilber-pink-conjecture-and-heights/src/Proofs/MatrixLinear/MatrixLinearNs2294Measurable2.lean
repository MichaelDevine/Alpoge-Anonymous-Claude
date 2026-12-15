import Proofs.MatrixLinear.SchemesCurvesNs592ArtinGaloisExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.MatrixLinearNs2294
open Matrix PureShimura.L PureShimura.MatrixLinearNs1452 CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A Complex
open PureShimura.LT.A hiding coeff_deg_sum_mem_lem matrix_mem_lem_142 matrix_eq_lem_2252 convex_measure_eq_lem_6694 
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open MatrixLinearNs2 (complex_analytic_eq_lem_4 artin_galois_eq_lem_1714)
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 ArtinGaloisNs3002 IsDisjointExistsPred12)
open PureShimuraBounds.MatrixLinearNs1452 (combinatorics_graph_le_lem_2872 core_arithmetic_exists_lem_1140 core_arithmetic_exists_lem_1098 matrix_eq_lem_1140 det_sum_exists_lem_2 combinatorics_graph_ne_zero_of_sum_lem_8 prime_exists_lem_34 combinatorics_graph_eq_lem_5126 combinatorics_graph_eq_of_matrix_lem_40 combinatorics_graph_eq_zero_lem_636)
theorem _root_.PureShimuraBounds.MatrixLinearNs1452.measurableDef_2 (w : IsNcardAbsExistsPred22) : PureShimuraBounds.MatrixLinearNs1452.MatrixLinearNs2224 (PureShimuraBounds.MatrixLinearNs1452.PolynomialRingsNs922 · 32) IsConvexMeasureIffPred6 rfl := fun D C g IsCoreArithmeticExistsPred526 R₀ h_step_hyp_12872 => by
  have hT := combinatorics_graph_le_lem_2872 h_step_hyp_12872.1
  choose b hb using g.hH.1.base.1
  have u1 : ∀ (t : Fin g.l → _) Q Q', (MatrixLinearNs492 g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → (MatrixLinearNs492 g.H g.H₀ Q' ∧ ∀ j, Q' (b j) (t j) = 1) → Q = Q' :=
    fun t Q Q' a a' => a.1.matrix_linear_eq_of_mvpoly_poly_lem_8 a'.1 hb a.2 a'.2
  have core_arithmetic_eq_lem_20322 : ∀ (t : Fin g.l → _) Q (σ : LinearRecurrenceNs94), (MatrixLinearNs492 g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → MatrixLinearNs492 g.H g.H₀ (Q.map σ) ∧ ∀ j, Q.map σ (b j) (t j) = 1 :=
    fun t Q σ a => ⟨a.1.map σ, fun j => (congrArg σ (a.2 j)).trans (map_one σ)⟩
  obtain ⟨c₁, _, h₁⟩ := matrix_eq_lem_1140 w (fun (t : Fin g.l → _) Q => MatrixLinearNs492 g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) fun t Q a =>
    combinatorics_graph_eq_lem_5126 h_step_hyp_12872.matrix_linear_le_lem_4 h_step_hyp_12872.2.2.1 hT.1 a.1 hb a.2
  obtain ⟨c₂, _, h₂⟩ := matrix_eq_lem_1140 w (fun (t : Fin g.l → _) (S : Matrix (Fin D.n) (Fin g.s.N) ℂ) =>
      ∃ Q, (MatrixLinearNs492 g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) ∧ Q * S = 1 ∧ MatrixLinearNs1998 g.H₀.L (S * Q))
    fun t S ⟨Q, a, c, d⟩ => combinatorics_graph_eq_of_matrix_lem_40 h_step_hyp_12872.2.2.1 hT.1 a.1 (combinatorics_graph_eq_lem_5126 h_step_hyp_12872.matrix_linear_le_lem_4 h_step_hyp_12872.2.2.1 hT.1 a.1 hb a.2) c d
  obtain ⟨c₃, _ : c₃ ≤ PureShimuraBounds.MatrixLinearNs1452.PolynomialRingsNs922 R₀ 31, -, h₃⟩ := PureShimuraBounds.MatrixLinearNs1452.artin_galois_exists_lem_670 w D C g IsCoreArithmeticExistsPred526 R₀ h_step_hyp_12872
  refine ⟨c₁ + c₂ + c₃ + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT h_step_hyp_12872
  refine And.right (a := True) ⟨trivial, fun p _ e u l => ?_⟩
  have s : AbelianHeightsNs16 e := ⟨w, matrix_linear_eq_lem_8002 D C e.toCoreArithmeticNs3436, (h₃ p e u (by omega)).1⟩
  subst u
  obtain ⟨-, -, -, -, ⟨i, ci, -⟩, -⟩ := e.prod_mem_of_submodule_lem_12.polynomial_rings_prop_of_mvpoly_poly_lem_702
  obtain ⟨a, ha, x, E, on⟩ := e.val_fld_2590.cover 1 D.y₀ (Nat.coprime_one_left p) ⟨i, ci⟩
  obtain ⟨g, g1, f, q, t, ht⟩ := s.d.sum_exists_of_lin_indep_lem matrix_linear_eq_lem_4906 ((surj_iff_lem_32 (s := e.toPolynomialRingsNs1658)).1 (a.fr x _ E on).2.1) hb
  obtain ⟨Q, hQ⟩ := h₁ p e.toLoc (by omega) t _ ⟨q, ht⟩
  obtain ⟨S', e1, cd⟩ := q.coeffSumDef_2
  obtain ⟨S, rfl⟩ := h₂ p e.toLoc (by omega) t S' ⟨_, ⟨q, ht⟩, e1, cd⟩
  obtain ⟨P, P', p1, p2⟩ := s.P
  have hF : mvpolyPolyDef_574 e (Q * P') = g * E := by rw [matrix_eq_lem_114, p2, show mvpolyPolyDef_574 e Q = _ from hQ, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
  have sF := u1 t _ _ (core_arithmetic_eq_lem_20322 t _ e.v.σ ⟨q, ht⟩) ⟨q, ht⟩
  obtain ⟨g', g2, e2⟩ := MatrixLinearNs2.matrix_linear_exists_lem_162 (convexMeasureDef_464 e.hH.1).1.toArtinGaloisNs636 g1
  have hE : E = g' * mvpolyPolyDef_574 e (Q * P') := by rw [hF, ← Matrix.mul_assoc, mul_eq_one_comm.1 e2, Matrix.one_mul]
  rw [← hF] at f q e1 cd sF
  refine ⟨Q * P', ?_⟩
  clear hF hQ ht h₁ h₂ h₃ u1 core_arithmetic_eq_lem_20322
  generalize Q * P' = F at *
  obtain ⟨V, IsMvpolyPolyLtPred22⟩ := q.IsMvpolyPolyLtPred22
  obtain ⟨dl, ν', u', finrank_exists_lem_2, mu⟩ := s.core_arithmetic_le_lem_90 f q IsMvpolyPolyLtPred22
  refine ⟨⟨surj_iff_lem_32.2 f, matrix_mem_lem_186 ?_, fun a m => s.d.matrix_linear_exists_of_matrix_lem_4 q (M.matrix_linear_iff_lem_426 (submodule_iff_lem_144 m))⟩, ⟨P * S, matrix_mem_lem_186 ?_, fun d α hk => ?_⟩, fun L a' m x y E' o => ?_, dl,
    fun N τ ⟨h, t, hk, m, z⟩ => ?_, fun N ν IsMvpolyPolyCardExistsPred10 => ?_⟩
  · rw [Matrix.map_mul, s.sumDef_8.1] at sF
    rw [← Matrix.mul_one (mvpolyPolyDef_574 e F), ← s.d.r, ← Matrix.mul_assoc, ← sF, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
    exact Matrix.ext fun i j => core_arithmetic_mem_lem_576 _ _
  · rw [matrix_eq_lem_114, matrix_eq_lem_114, p1, ← Matrix.mul_assoc]
    exact e1.trans (Matrix.map_one _ (map_zero (IsProdLePred14 e.toLoc)) (map_one (IsProdLePred14 e.toLoc))).symm
  · have c := cd.val_lt_lem_128 s.d.artinGaloisDef_58 s.d.r
    rw [mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, s.d.r, Matrix.mul_one, ← Matrix.mul_assoc] at c
    rw [matrix_eq_lem_114, matrix_eq_lem_114, p1]
    rw [Matrix.mul_assoc] at e1
    change Commute _ (e.P₀ * S.map (IsProdLePred14 e.toLoc) * mvpolyPolyDef_574 e F)
    generalize e.P₀ * S.map (IsProdLePred14 e.toLoc) = T at *
    have k : ∀ d β, ArtinGaloisNs3002 D D d β → T * mvpolyPolyDef_574 e F * coeff_deg_sum_mem_lem β * (T * mvpolyPolyDef_574 e F) = T * mvpolyPolyDef_574 e F * coeff_deg_sum_mem_lem β := fun d β hk => ext_iff_mulVec.2 fun x => by
      have := (f.ker _).2 (schemes_curves_eq_zero_lem_78 hk ((f.ker ((T * mvpolyPolyDef_574 e F) *ᵥ x - x)).1 (by
        rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, e1, Matrix.one_mul, sub_self])))
      rw [mulVec_sub, mulVec_sub, sub_eq_zero] at this
      simp only [← mulVec_mulVec] at this ⊢
      rw [this]
    have linear_recurrence_eq_lem_486 := k _ _ (matrix_iff_lem_14 one_pos)
    have linear_recurrence_eq_lem_500 := k _ _ hk
    have linear_recurrence_eq_lem_320 := k _ _ (core_arithmetic_eq_lem_25606 hk)
    rw [matrix_mem_lem_142, mul_one] at linear_recurrence_eq_lem_486
    generalize T * mvpolyPolyDef_574 e F = π at *
    have := MatrixLinearNs1998.mvpoly_poly_eq_lem_20 (det_ne_zero_lem_14 D.mem) (fun y => (c.val_lt_lem_128 (core_arithmetic_eq_lem_794 hk) (matrix_linear_eq_lem_3484 hk) y).sub_left (c y)) (by
      linear_combination (norm := noncomm_ring) coeff_deg_sum_mem_lem α * π * matrix_eq_lem_1966 hk * π * coeff_deg_sum_mem_lem α⁻¹ + coeff_deg_sum_mem_lem α * linear_recurrence_eq_lem_486 * coeff_deg_sum_mem_lem α⁻¹ - coeff_deg_sum_mem_lem α * linear_recurrence_eq_lem_320 - linear_recurrence_eq_lem_500 * coeff_deg_sum_mem_lem α⁻¹ - π * matrix_linear_eq_lem_3484 hk + linear_recurrence_eq_lem_486)
    change coeff_deg_sum_mem_lem α * π = π * coeff_deg_sum_mem_lem α
    linear_combination (norm := noncomm_ring) this * coeff_deg_sum_mem_lem α - coeff_deg_sum_mem_lem α * π * matrix_eq_lem_1966 hk
  · obtain ⟨g₂, log_sum_prod_exists_lem, rfl⟩ := e.val_fld_2590.sum_eq_lem_2258 _ _ a ha a' m _ _ _ _ _ _ on o
    exact ⟨_, mul_mem log_sum_prod_exists_lem g2, by rw [Matrix.mul_assoc, ← hE]⟩
  · obtain ⟨ν, u, dg⟩ := s.matrix_linear_le_lem_12 hk t.2.1
    have IsMvpolyPolyCardExistsPred10 : ∀ i, |e.H.wt i ⬝ᵥ V *ᵥ ν| ≤ N := fun i => let ⟨j, a⟩ := q.row i; IsMvpolyPolyLtPred22.sum_eq_lem_42 a ν ▸ s.IsMvpolyPolyCardExistsPred10 dg hk j
    obtain ⟨t', t1, t2⟩ := dg.fin IsMvpolyPolyLtPred22 s.d.un finrank_exists_lem_2 mu IsMvpolyPolyCardExistsPred10
    exact ⟨s.IsTensorLiouvilleLtPred dg t (M.combinatorics_graph_iff_lem_90 ▸ m) z, _, t', t1, IsMvpolyPolyCardExistsPred10, t2⟩
  · obtain ⟨h_step_hyp_23374, rfl, z, y, co, z'⟩ := q.lift IsMvpolyPolyLtPred22 ν
    have m := (s.d.matrix_linear_le_lem_378 _).2 (neg_mem co.1)
    obtain ⟨τ, t⟩ := e.prod_mem_of_submodule_lem_12.convex_measure_eq_lem_4730 _ (M.combinatorics_graph_iff_lem_90 ▸ m) fun x l o a => by
      obtain ⟨j, r⟩ := Function.ne_iff.1 (show e.P₀⁻¹ *ᵥ x ≠ 0 from fun r => o (by rw [← s.d.IsMatrixDetNeZeroPred8 x, r, mulVec_zero]))
      have := congrFun (congrArg (e.P₀⁻¹ *ᵥ ·) a) j
      simp only [← artin_galois_eq_lem_5694, s.d.artinGaloisDef_58.core_arithmetic_eq_lem_90 s.d.r _ _, s.d.convex_measure_le_lem_54, matrix_linear_mem_lem_36 (neg_mem co.1), mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
      exact ⟨_, by rw [← mul_right_cancel₀ r this, map_neg, co.2, ← Int.cast_neg]⟩
    obtain ⟨j, hk⟩ := t.1
    obtain ⟨ν, u, dg⟩ := s.matrix_linear_le_lem_12 hk t.2.1
    obtain rfl : ν = h_step_hyp_23374 := matrix_linear_eq_lem_10322 s.d.σ fun j => (s.val dg t m (by rw [s.d.convex_measure_le_lem_54, map_neg, co.2, ← Int.cast_neg])).trans (neg_neg _)
    obtain ⟨t', t1, t2⟩ := dg.fin IsMvpolyPolyLtPred22 s.d.un finrank_exists_lem_2 mu IsMvpolyPolyCardExistsPred10
    refine ⟨τ, t', t1, ⟨_, t, s.core_arithmetic_eq_lem_134 dg hk fun j => ?_, M.combinatorics_graph_iff_lem_90 ▸ m, fun x a => ?_⟩, t2⟩
    · by_cases! o : ∃ i, (mvpolyPolyDef_574 e F * e.P₀) i j ≠ 0
      · exact o.elim fun i a => IsMvpolyPolyLtPred22.sum_eq_lem_42 a ν ▸ IsMvpolyPolyCardExistsPred10 i
      · rw [z j (funext fun i => by simpa using o i)]; simp
    · rw [← s.d.IsMatrixDetNeZeroPred8 x, ← artin_galois_eq_lem_5694, ← s.d.artinGaloisDef_58, map_neg, LinearMap.neg_apply, z' _ (by rw [← mulVec_mulVec, s.d.IsMatrixDetNeZeroPred8, (f.ker x).2 a]), neg_zero, mulVec_zero]
end PureShimura.ArtinGaloisNs1838.MatrixLinearNs2294
namespace PureShimura.ArtinGaloisNs1838.MatrixLinearNs2294
open Matrix PureShimura.L PureShimura.MatrixLinearNs1452 CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A Complex IsLocalRing Filter
open PureShimura.LT.A hiding coeff_deg_sum_mem_lem matrix_mem_lem_142 matrix_eq_lem_2252 convex_measure_eq_lem_6694 
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open MatrixLinearNs2 (complex_analytic_eq_lem_4 artin_galois_eq_lem_1714)
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 ArtinGaloisNs3002 IsDisjointExistsPred12)
open PureShimuraBounds.MatrixLinearNs1452 (combinatorics_graph_le_lem_2872 core_arithmetic_exists_lem_1140 core_arithmetic_exists_lem_1098 matrix_eq_lem_1140 det_sum_exists_lem_2 combinatorics_graph_ne_zero_of_sum_lem_8 prime_exists_lem_34 combinatorics_graph_eq_lem_5126 combinatorics_graph_eq_of_matrix_lem_40 combinatorics_graph_eq_zero_lem_636)
theorem _root_.PureShimuraBounds.MatrixLinearNs1452.matrix_linear_eq_lem_12672 (w : IsNcardAbsExistsPred22) : PureShimuraBounds.MatrixLinearNs1452.MatrixLinearNs2224 (PureShimuraBounds.MatrixLinearNs1452.PolynomialRingsNs922 · 33) normSumDef_14 rfl := fun D C g IsCoreArithmeticExistsPred526 R₀ h_step_hyp_12872 => by
  have hT := combinatorics_graph_le_lem_2872 h_step_hyp_12872.1
  have core_arithmetic_eq_lem_20546 := SchemesCurvesNs592.prime_exists_lem_60 w
  have core_arithmetic_ne_zero_lem_632 := SchemesCurvesNs592.core_arithmetic_eq_lem_5364 polynomial_rings_le_lem_2
  have polynomial_rings_eq_lem_2330 := MatrixLinearNs2294.IsCoreArithmeticExistsPred526
  have rk := matrix_linear_eq_lem_2978 polynomial_rings_le_lem_2
  classical
  have d := matrix_linear_eq_lem_8002 D C g
  choose! op m ν hc using fun o (f : g.H₀.wt o ≠ 0) => d.σ.matrix_linear_exists_lem_1036 f
  choose h hh using fun o => matrix_linear_exists_lem_16 d.σ (ν o)
  obtain ⟨c₁, _, h₁⟩ := matrix_eq_lem_1140 w (fun (J : Finset _) π => MatrixLinearNs1998 g.H.L π ∧ ∀ i, g.H.wt i ≠ 0 → π *ᵥ artin_galois_le_lem_2990 i = if i ∈ J then artin_galois_le_lem_2990 i else 0)
    fun J π a => combinatorics_graph_eq_zero_lem_636 h_step_hyp_12872.matrix_linear_le_lem_4 hT.1 g.hH.1 a.1 a.2
  obtain ⟨c₂, _ : c₂ ≤ PureShimuraBounds.MatrixLinearNs1452.PolynomialRingsNs922 R₀ 31, -, h₂⟩ := PureShimuraBounds.MatrixLinearNs1452.artin_galois_exists_lem_670 w D C g IsCoreArithmeticExistsPred526 R₀ h_step_hyp_12872
  obtain ⟨c₃, _ : c₃ ≤ PureShimuraBounds.MatrixLinearNs1452.PolynomialRingsNs922 R₀ 32, -, h₃⟩ := PureShimuraBounds.MatrixLinearNs1452.norm_integral_eq_of_measurable_lem w D C g IsCoreArithmeticExistsPred526 R₀ h_step_hyp_12872
  obtain ⟨ν₁, c₄, _, h₄⟩ := prime_exists_lem_34 h_step_hyp_12872.2.2.1 hT.1 d.σ hc
  obtain ⟨h_step_hyp_20200, _, -, h₅, -⟩ := core_arithmetic_exists_lem_1140 d.σ h_step_hyp_12872.2.2.1 hT.1
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_step_hyp_20200 + 8, by beta_reduce; omega, by omega, ?_⟩
  clear hT h_step_hyp_12872
  refine And.right (a := True) ⟨trivial, fun p _ e u l F measurableDef_2 i f polynomial_rings_iff_lem_218 => ?_⟩
  obtain ⟨a1, a2⟩ := h₂ p e u (by omega)
  have nm : MatrixLinearNs1586 e := h₃ p e u (by omega)
  subst u
  have t : AbelianHeightsNs16 e := ⟨w, d, a1⟩
  replace d := t.d
  replace h₄ := fun a b => h₄ a b _ p e.v.hp.1 (by omega) (val_eq_zero_lem_4 w e.toLoc)
  have fr := (surj_iff_lem_32 (s := e.toPolynomialRingsNs1658)).1 measurableDef_2.fr.1
  have q := d.matrix_linear_eq_lem_13090 fr measurableDef_2.fr.2.2
  obtain ⟨V, IsMvpolyPolyLtPred22⟩ := q.IsMvpolyPolyLtPred22
  obtain ⟨k, a₀⟩ := q.row i
  have f₀ := q.sqrt_norm_le_lem_4 a₀ f
  obtain ⟨s, r, sumDef_80, IsNormAbsLtPred⟩ := d.abelian_heights_le_lem_94 (fun o f => (polynomial_rings_eq_lem_2330 D _ _ _ _ IsCoreArithmeticExistsPred526 d o f).2) ⟨d.σ, hc, hh, by simp, by simp⟩ f₀
  obtain ⟨⟨σ₁, core_arithmetic_le_lem_4224⟩, W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := polynomial_rings_eq_lem_2330 D _ _ _ _ IsCoreArithmeticExistsPred526 d k f₀
  obtain ⟨k₁, r₁⟩ := d.matrix_linear_exists_lem_626 σ₁ k
  have f₁ := (d.sj σ₁).matrix_linear_ne_zero_lem_306 r₁ f₀
  obtain ⟨T, finrankSubmoduleDef_8, hT⟩ := rk D _ _ _ _ s op m ν h k₁ d r f₁ (fun z => core_arithmetic_le_lem_4224 (by rw [d.matrix_linear_exists_lem_1240 r₁ f₀, map_smul, z, smul_zero])) fun a =>
    (IsNormAbsLtPred a).trans ⟨fun ⟨_, u⟩ => ⟨_, d.matrix_linear_ne_zero_lem_776 u (d.matrix_linear_eq_lem_5076 r₁ f₀) f₁⟩, fun ⟨_, u⟩ => ⟨_, d.matrix_linear_ne_zero_lem_776 u r₁ f₀⟩⟩
  obtain ⟨π, cd, h_step_hyp_35446, h_eq_hyp_3556, h_step_hyp_45752⟩ := matrix_linear_iff_of_submodule_lem_24 (det_le_lem_16 e.hH.1) (W := W.map (mvpolyPolyDef_574 e F).mulVecLin) (by
    rintro x _ ⟨y, u, rfl⟩
    obtain ⟨x, rfl⟩ := fr.artin_galois_eq_of_matrix_lem x
    exact ⟨_, abelianHeightsDef_260 x y u, fr.lm x y⟩)
  obtain ⟨π, rfl⟩ := h₁ p e.toLoc (by omega) (Finset.univ.filter fun j => π *ᵥ artin_galois_le_lem_2990 j = artin_galois_le_lem_2990 j) π ⟨cd, fun j u => by
    split_ifs with a
    · exact (Finset.mem_filter.1 a).2
    have b := h_eq_hyp_3556 _ (h_step_hyp_35446 (artin_galois_le_lem_2990 j))
    conv_lhs at b => rw [cd.suppSumDef e.hH.1 u, mulVec_smul]
    exact by_contra fun z => a (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [cd.suppSumDef e.hH.1 u, smul_left_injective ℂ z (b.trans (one_smul _ _).symm), one_smul]⟩)⟩
  have combinatorics_graph_eq_lem_5482 : ∀ j a, IsProdLePred14 e.toLoc ((π *ᵥ Pi.single j 1) a) = (π.map (IsProdLePred14 e.toLoc) *ᵥ artin_galois_le_lem_2990 j) a := fun j a => by simp
  have linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : MatrixLinearNs1762 e.H π i := ⟨matrix_mem_lem_186 ((matrix_eq_lem_114 _ _).trans (ext_iff_mulVec.2 fun x => (mulVec_mulVec _ _ _).symm.trans (h_eq_hyp_3556 _ (h_step_hyp_35446 x)))),
    fun y => matrix_mem_lem_186 (by
      rw [matrix_eq_lem_114, matrix_eq_lem_114, show mvpolyPolyDef_574 e (ad e.H.L e.W y) = ad e.H.L ℂ (IsProdLePred14 e.toLoc ∘ y) from Matrix.ext fun a b =>
        show IsProdLePred14 e.toLoc _ = _ by simp [ad, Matrix.sum_apply]]
      exact (cd _).eq), funext fun a => inj_eq_lem_184 e.toLoc (by
        rw [combinatorics_graph_eq_lem_5482, h_eq_hyp_3556 _ ((Submodule.smul_mem_iff _ a₀).1 ⟨_, complexAnalyticDef_38, (mulVec_mulVec _ _ _).trans (q.suppSumDef a₀ f)⟩)]
        by_cases b : a = i <;> simp [b])⟩
  obtain ⟨h_step_hyp_11688, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := (core_arithmetic_eq_lem_20546.2 p e.toLoc (by omega)).2.2
  obtain ⟨two, absDef_436⟩ := (residue_ne_zero_iff_isUnit (2 : e.W)).1 (by
    simpa [map_ofNat] using matrix_linear_ne_zero_of_prime_lem_6 e.v.hp.1 (val_eq_zero_lem_4 w e.toLoc) two_ne_zero (by omega))
  have card_iff_lem_18 : ∀ (j : ℤ), residue e.W (two ^ j).1 = 2 ^ j ∧ e.artinGaloisDef_1360 (two ^ j).1 = (two ^ j).1 := fun j =>
    ⟨by rw [← map_ofNat (residue e.W) 2, ← absDef_436]; exact (congrArg Units.val (map_zpow (Units.map (residue e.W : e.W →* ResidueField e.W)) two j)).trans
          (Units.val_zpow_eq_zpow_val _ _),
      congrArg Units.val ((map_zpow (Units.map (e.artinGaloisDef_1360 : e.W →* e.W)) two j).trans (congrArg (· ^ j) (Units.ext (by simp [absDef_436, map_ofNat]))))⟩
  obtain ⟨y, artinGaloisDef_632, g, g1, ζ, ε, core_arithmetic_le_lem_1694, y2, e1, e2⟩ := t.IsCoreArithmeticExistsPred22 r IsNormAbsLtPred sumDef_80 core_arithmetic_eq_lem_20546 (by omega) (fun o u => (h₅ (r.artin_galois_exists_lem_268 o (r.IsMvpolyPolyCoeffNeZeroPred o u))).trans_lt (by omega))
    (fun o => if o = k then h_step_hyp_11688 else two ^ (e.H₀.wt o ⬝ᵥ ν₁)) (fun o => if o = k then -1 else 1) (fun o u => by
      split_ifs
      · exact ⟨by simpa using matrix_linear_mem_lem_1776, fun z => ((matrix_linear_ne_zero_lem_38 4 fun a => by have := Int.le_of_dvd four_pos a; omega).map (residue e.W)).ne_zero (by
          simp [zpow_ofNat, z])⟩
      have : schemesCurvesDef_666 e.H₀ ν (o, op o, ∅, 1) = (4 : ℤ) • e.H₀.wt o := by rw [schemesCurvesDef_666, (r.artin_galois_exists_lem_268 o (r.IsMvpolyPolyCoeffNeZeroPred o u)).mvpoly_poly_eq_lem_14, Finset.sum_empty]; module
      exact ⟨by simpa using (card_iff_lem_18 _).2, fun z => h₄ _ (this ▸ smul_ne_zero four_ne_zero (r.IsMvpolyPolyCoeffNeZeroPred o u)) (by
        rw [← z, (card_iff_lem_18 _).1, ← zpow_natCast, ← _root_.zpow_mul, mul_comm]; exact congrArg _ (this ▸ smul_dotProduct _ _ _))⟩) a2
  obtain ⟨θ₁, u₁, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, -⟩ := t.mvpolyPolyDef_720 r IsNormAbsLtPred sumDef_80 hT nm (h_step_hyp_23374 := (2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) (fun a σ u => by
    obtain ⟨o, v, b⟩ := (IsNormAbsLtPred a).2 ⟨σ, u⟩
    have : e.H₀.wt o ⬝ᵥ ((2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) = 0 := by
      rw [dotProduct_sub, dotProduct_sum, Finset.sum_eq_single_of_mem o v fun o' a b => by rw [dotProduct_smul, r.sum_eq_lem_42 v a b.symm, smul_zero],
        dotProduct_smul, dotProduct_smul, (r.artin_galois_exists_lem_268 o (r.IsMvpolyPolyCoeffNeZeroPred o v)).two, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    rcases b with rfl | rfl
    exacts [this, by rw [(r.artin_galois_exists_lem_268 o (r.IsMvpolyPolyCoeffNeZeroPred o v)).mvpoly_poly_eq_lem_14, neg_dotProduct, this, neg_zero]]) (b := two) (by simp [absDef_436, map_ofNat])
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := sum_exists_lem_6 w e.toLoc r sumDef_80 (by omega) h₄ (ε := ε) (ζ := ζ) polynomial_rings_eq_lem_4406 (fun v => ((matrix_linear_iff_lem_78 w e.toLoc).2 (polynomial_rings_eq_lem_3516 v)).trans (card_iff_lem_18 _).1) polynomial_rings_exists_lem_690 matrix_linear_ne_zero_lem_38
    (fun o u b => by simpa [b, (card_iff_lem_18 _).1] using e1 o u) (by simpa using e1 k sumDef_80)
  have γ := (convexMeasureDef_464 d.σ).1
  obtain ⟨g', g2, gg⟩ := MatrixLinearNs2.combinatorics_graph_eq_lem_2150 γ.toArtinGaloisNs636 g1
  have le : U e.H₀ e.w.V.toSubring {v | ∃ a σ, PolynomialRingsNs756 e.P₀ σ a k ∧ e.H₀.wt a = v} ≤ G e.H₀ ⊤ e.w.V.toSubring :=
    core_arithmetic_le_lem_1444 fun i a _ _ c => matrix_linear_le_lem_2054 a (AddSubgroup.mem_top _) c
  have lm := d.artinGaloisDef_58.mul (matrix_iff_lem_156.2 (γ.matrix_linear_prop_lem_1686 (le g1)).2)
  have pp : e.P₀ * g * (g' * e.P₀⁻¹) = 1 := MatrixLinearNs2.matrix_linear_exists_lem_1462 d.r gg
  have h_step_hyp_18796 := mul_eq_one_comm.1 pp
  have mvpoly_poly_tot_deg_exists_lem_18 := fun σ => linear_recurrence_le_lem r lm pp (fun o => Units.map (IsProdLePred14 e.toLoc : e.W →* ℂ) (ζ o)) fun o u => by simpa using e2 σ o u
  rw [show diagonal _ = mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ fun j => ∏ o ∈ s, ζ o ^ ν o j) by
    rw [matrix_linear_eq_lem_13900, artin_galois_eq_lem_1714]; simp only [map_prod, map_zpow, prod_mem_lem_298]] at mvpoly_poly_tot_deg_exists_lem_18
  have ra' : ∀ σ : LinearRecurrenceNs94, (e.P₀ * g * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹)).map σ =
      e.P₀ * g * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹) := fun σ => by
    rw [← MatrixLinearNs2.matrix_linear_eq_lem_1886, matrix_eq_lem_114, ← mul_assoc (_ * g), mul_assoc _ g, ← (core_arithmetic_le_lem_4402 g g1).eq, ← mul_assoc e.P₀, ← mvpoly_poly_eq_lem_1986, mul_assoc (coeff_deg_sum_mem_lem θ₁), mul_assoc (coeff_deg_sum_mem_lem θ₁),
      mul_assoc (coeff_deg_sum_mem_lem θ₁), Matrix.map_mul, mvpoly_poly_tot_deg_exists_lem_18, show (coeff_deg_sum_mem_lem θ₁).map σ = coeff_deg_sum_mem_lem θ₁ from Matrix.ext fun i j => map_ratCast σ (θ₁ i j)]
  generalize (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j) = u at *
  have c := t.artinGaloisDef_934 (A := e.w.V.toSubring) (matrix_exists_lem_114 e.toLoc)
  have core_arithmetic_le_lem_2850 : IsUnit (2 : e.w.V.toSubring) := map_ofNat e.ι 2 ▸ (absDef_436 ▸ two.isUnit).map e.ι
  have en : ∀ u i j, (e.P₀ * g * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ u) * (g' * e.P₀⁻¹)) i j ∈ e.w.V.toSubring := fun u =>
    card_norm_le_of_matrix_lem_2 (card_norm_le_of_matrix_lem_2 (card_norm_le_of_matrix_lem_2 c.1 (matrix_linear_mem_lem_2114 core_arithmetic_le_lem_2850 (le g1))) fun _ _ => matrix_exists_lem_114 e.toLoc _) (card_norm_le_of_matrix_lem_2 (matrix_linear_mem_lem_2114 core_arithmetic_le_lem_2850 (le g2)) c.2)
  obtain ⟨θ', t1, t2, matrix_linear_le_lem_2088⟩ := core_arithmetic_ne_zero_lem_632 D p e.w _ _ y artinGaloisDef_632 e.v.hp.1 (matrix_iff_lem_156.1 ((lm.mul (matrix_iff_lem_156.2 (matrix_linear_eq_lem_13900 e.H₀ u ▸ MatrixLinearNs2.matrix_linear_ne_zero_lem_616 _))).mul (lm.core_arithmetic_eq_lem_90 pp))) (by
    rw [mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), h_step_hyp_18796, one_mul, ← mul_assoc (mvpolyPolyDef_574 e _), ← matrix_eq_lem_114, MatrixLinearNs2.matrix_linear_eq_lem_11394,
      show mvpolyPolyDef_574 e (1 : CoreArithmeticNs1920 D.n e.W) = 1 from map_one (IsProdLePred14 e.toLoc).mapMatrix, one_mul, pp]) ra' (by
    rw [core_arithmetic_le_lem_1694, mulVec_mulVec _ e.P₀, ← mulVec_mulVec _ _ (g' * _), mulVec_mulVec _ (g' * _), h_step_hyp_18796, one_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_13900,
      inj_eq_zero_lem_28 (d.matrix_deriv_coeff_eq_lem (M.matrix_linear_iff_lem_426 e.matrix_linear_mem_of_mvpoly_poly_lem_134.1.2.2))]) fun i j => ⟨en u i j, en u⁻¹ i j⟩
  obtain ⟨g₀, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := q.coreArithmeticDef_134 (core_arithmetic_le_lem_1444 (fun i a b _ _ => matrix_linear_ne_zero_lem_592 a b (Subring.mem_top _)) g2)
  have artin_galois_eq_lem_1364 : g₀ * mvpolyPolyDef_574 e F = mvpolyPolyDef_574 e F * (e.P₀ * (g' * e.P₀⁻¹)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, artin_galois_eq_lem_10278, Matrix.mul_assoc, Matrix.mul_assoc, d.r, Matrix.mul_one]
  have absMeasurableDef : ∀ u, mvpolyPolyDef_574 e F * e.P₀ * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ u) = mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H fun k => complex_analytic_eq_lem_4 u (V k)) * (mvpolyPolyDef_574 e F * e.P₀) := fun u => by
    rw [matrix_linear_eq_lem_13900, matrix_linear_eq_lem_13900, IsMvpolyPolyLtPred22.artin_galois_eq_lem_1714]
    exact congrArg (artin_galois_eq_lem_1714 e.H · * _) (funext fun k => Units.ext (core_arithmetic_eq_lem_6170 _ _ _).symm)
  obtain ⟨i', m', ν', ci⟩ := e.hH.1.matrix_linear_exists_lem_1036 f
  clear h₁ h₂ h₃ h₄ a1 a2 e1 e2 mvpoly_poly_tot_deg_exists_lem_18 ra' en c mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402 card_iff_lem_18 hc hh
  refine ⟨T, θ', fun j => (complex_analytic_eq_lem_4 u (e.H.wt j ᵥ* V)).1, π, y, ⟨artinGaloisDef_632, matrix_linear_iff_lem_1258.2 fun φ => ?_⟩, g₀, coreArithmeticDef_2204, finrankSubmoduleDef_8, linear_recurrence_eq_zero_of_submodule_matrix_lem_4, ⟨t2, matrix_linear_le_lem_2088, surj_iff_lem_32.2 (fr.val_lt_lem_128 ((convexMeasureDef_464 e.hH.1).1.matrix_linear_prop_lem_1686 coreArithmeticDef_2204)
    (matrix_iff_lem_156.1 (lm.mul (d.artinGaloisDef_58.core_arithmetic_eq_lem_90 d.r))) (by rw [mul_assoc, ← mul_assoc _ e.P₀, d.mvpoly_poly_le_of_submodule_lem, one_mul, pp]) (by simp only [core_arithmetic_le_lem_1694, ← mulVec_mulVec]) artin_galois_eq_lem_1364), ?_,
      fun a b ne => ?_, fun a z => by simp [z, MatrixLinearNs2.matrix_linear_eq_lem_5506], fun a => ?_⟩, ⟨i, linear_recurrence_eq_zero_of_submodule_matrix_lem_4, by simpa only [← IsMvpolyPolyLtPred22 i k a₀] using witt_subspace_eq_lem_2272⟩, fun ν₂ b tensorKronecker artin_galois_le_lem_2234 => ?_⟩
  · convert convex_measure_iff_lem_52.1 (hT ▸ y2) (φ.comp (reLm.restrictScalars ℚ)) using 1
    exact funext fun j => by simp [mvpoly_poly_eq_lem_10]
  · rw [artin_galois_eq_lem_1364, t1, Matrix.mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), h_step_hyp_18796, one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, absMeasurableDef]
    simp only [artin_galois_eq_lem_1714, matrix_linear_eq_of_matrix_lem_1292, Matrix.mul_assoc]
  · obtain ⟨a', x1⟩ := q.row a
    obtain ⟨b', core_arithmetic_le_lem_5742⟩ := q.row b
    simpa only [← IsMvpolyPolyLtPred22 _ _ x1, ← IsMvpolyPolyLtPred22 _ _ core_arithmetic_le_lem_5742] using s2 a' b' fun z => ne (q.matrix_linear_eq_lem_4444 x1 core_arithmetic_le_lem_5742 z)
  · obtain ⟨b, x1⟩ := e.hH.1.abs_mem_lem_374 ci ⟨a, rfl⟩
    refine ⟨b, ?_, Fin.ext (Int.natCast_inj.1 ?_)⟩
    · beta_reduce
      rw [s1, x1, core_arithmetic_eq_lem_6166, sub_vecMul, smul_vecMul, ← IsMvpolyPolyLtPred22 i k a₀, ← dotProduct_mulVec, q.polynomial_rings_iff_lem_290 IsMvpolyPolyLtPred22 a₀ ci (r.artin_galois_exists_lem_268 k f₀)]
    · rw [← e.hH.2.2, ← e.hH.2.2, x1, core_arithmetic_eq_lem_22156, polynomial_rings_iff_lem_218, mul_zero, sub_zero]
  obtain ⟨h_step_hyp_23374, rfl, x1, -⟩ := q.lift IsMvpolyPolyLtPred22 ν₂
  obtain ⟨θ, v, v1, v2, v3, matrix_linear_le_lem_1238, -, primeSpectrumIdealPrimeDef_4, v6, h_step_hyp_39770⟩ := t.mvpolyPolyDef_720 r IsNormAbsLtPred sumDef_80 hT nm (h_step_hyp_23374 := h_step_hyp_23374) (fun a σ u => by
    have x0 := (IsMvpolyPolyLtPred22.sum_eq_lem_42 a₀ h_step_hyp_23374).trans tensorKronecker.1
    rcases complexAnalyticDef_128 σ with ⟨o, z, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ | core_arithmetic_le_lem_5742
    · obtain rfl := d.matrix_linear_ne_zero_lem_326 u (d.lin_indep_eq_lem_48 core_arithmetic_le_lem_5916) f₀
      exact core_arithmetic_le_lem_5742.elim (fun core_arithmetic_le_lem_5742 => core_arithmetic_le_lem_5742 ▸ x0) fun core_arithmetic_le_lem_5742 => by rw [MatrixLinearNs2.matrix_linear_eq_zero_lem_1654 core_arithmetic_le_lem_5742, x0, neg_zero]
    by_cases! o : ∃ j, (mvpolyPolyDef_574 e F * e.P₀) j a ≠ 0
    · obtain ⟨j, o⟩ := o
      refine (IsMvpolyPolyLtPred22.sum_eq_lem_42 o h_step_hyp_23374).trans (tensorKronecker.2 j (funext fun b => inj_eq_lem_184 e.toLoc ((combinatorics_graph_eq_lem_5482 j b).trans ((congrFun (h_step_hyp_45752 _ ?_) b).trans (map_zero _).symm))))
      rintro _ ⟨z, core_arithmetic_le_lem_5916, rfl⟩
      have := fr.lm (S σ (e.P₀ *ᵥ artin_galois_le_lem_2990 k)) z
      rw [core_arithmetic_le_lem_5742 z core_arithmetic_le_lem_5916, mulVec_zero, d.matrix_linear_exists_lem_1240 u f₀, mulVec_smul, mulVec_mulVec, q.suppSumDef o (q.matrix_linear_ne_zero_lem_306 o ((d.sj σ).matrix_linear_ne_zero_lem_306 u f₀)), smul_smul, map_smul,
        LinearMap.smul_apply] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (mul_ne_zero u o)
    · exact x1 a (funext fun j => by simpa using o j)) artin_galois_le_lem_2234
  refine ⟨θ, _, MatrixLinearSizeNs (u := fun k => complex_analytic_eq_lem_4 v (V k)) fun k => poly_coeff_val_exists_lem v3 _, v1, ?_, fun a a' => ?_, convex_measure_eq_lem_6694 ?_, v6, h_step_hyp_39770⟩
  · rw [← Matrix.mul_one (_ * coeff_deg_sum_mem_lem θ), ← d.r, ← Matrix.mul_assoc, Matrix.mul_assoc _ (coeff_deg_sum_mem_lem θ), v2, ← Matrix.mul_assoc, absMeasurableDef, matrix_eq_lem_114, Matrix.mul_assoc,
      Matrix.mul_assoc, d.r, Matrix.mul_one]
  · rw [artin_galois_eq_lem_1714, ArtinGaloisNs1828.tensorPower, diagonal_sub, diagonal_apply, pow_one, Ideal.mem_span_singleton]
    split_ifs
    exacts [by rw [matrix_linear_eq_of_matrix_lem_1292, dotProduct_mulVec]; exact matrix_linear_le_lem_1238 _, dvd_zero _]
  · have core_arithmetic_le_lem_5742 : coeff_deg_sum_mem_lem θ = e.P₀ * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ v) * e.P₀⁻¹ := by rw [← v2, mul_assoc, d.r, mul_one]
    have core_arithmetic_le_lem_5916 : Commute (mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ v)) (mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ u)) := by
      change _ * _ = _ * _
      rw [← matrix_eq_lem_114, ← matrix_eq_lem_114, MatrixLinearNs2.matrix_linear_eq_lem_1886, MatrixLinearNs2.matrix_linear_eq_lem_1886, mul_comm]
    have core_arithmetic_le_lem_306 := (((primeSpectrumIdealPrimeDef_4 g g1).mul_right core_arithmetic_le_lem_5916).mul_right (primeSpectrumIdealPrimeDef_4 g' g2)).eq
    rw [matrix_eq_lem_2252, matrix_eq_lem_2252, t1, core_arithmetic_le_lem_5742]
    linear_combination (norm := noncomm_ring) e.P₀ * core_arithmetic_le_lem_306 * e.P₀⁻¹            + e.P₀ * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ v) * d.mvpoly_poly_le_of_submodule_lem * g * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ u) * g' * e.P₀⁻¹ -
      e.P₀ * g * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ u) * g' * d.mvpoly_poly_le_of_submodule_lem * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ v) * e.P₀⁻¹
end PureShimura.ArtinGaloisNs1838.MatrixLinearNs2294
