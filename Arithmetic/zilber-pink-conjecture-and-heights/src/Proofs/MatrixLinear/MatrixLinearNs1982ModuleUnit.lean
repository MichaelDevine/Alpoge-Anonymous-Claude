import Proofs.MatrixLinear.PolynomialRingsNs1000MatrixLinearEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.MatrixLinearNs1982
open Matrix Complex Filter Topology Metric PureShimura.L PureShimura.CombinatoricsGraphNs1064.Y PureShimura.Z.PolynomialRingsNs1000
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open PureShimura.N.CoreArithmeticNs322 (PolynomialRingsRingNs MatrixLinearNs2564 coreArithmeticDef_1116 matrix_linear_eq_lem_2506 matrix_linear_eq_lem_110 core_arithmetic_iff_lem_476)
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2 IsDiffAbsExistsPred idealIdealDef matrixMatrixDef_4)
open PureShimura.CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 core_arithmetic_mem_lem_812)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
variable {D : PolynomialRingsNs280} {ψ : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {k : ℕ} {x : IsPolynomialRingsEqPred490 D.n ℝ} {Z Z' n : IsPolynomialRingsEqPred490 D.n ℂ} {P c S : ℝ} {𝒲 : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ)}

variable (ψ k x Z) in
def val : ℂ := ψ (IsCombinatoricsGraphExistsPred x (D.e2 Z)) / D.detDef_26 (D.e2 Z) x ^ k
variable (x Z) in
def ConvexMeasureSitesNs2 : Prop := ∃ y, IsTensorLiouvilleMemPred2 D (D.e2 Z) x y
variable (𝒲) in
def Ab : Prop := ∀ Z ∈ 𝒲, ∀ Z' ∈ 𝒲, ad D.L ℂ Z * ad D.L ℂ Z' = ad D.L ℂ Z' * ad D.L ℂ Z ∧
  ∀ Z'' ∈ 𝒲, ad D.L ℂ Z * ad D.L ℂ Z' * ad D.L ℂ Z'' = 0
theorem Ab.polynomial_rings_eq_lem_90 (h : Ab 𝒲) (m : Z ∈ 𝒲) : MatrixLinearNs34 D (D.e2 Z) := (core_arithmetic_mem_lem_478 D).1 _ ((pow_three' _).trans ((h Z m Z m).2 Z m))
theorem Ab.add (h : Ab 𝒲) (m : Z ∈ 𝒲) (m' : Z' ∈ 𝒲) : D.e2 (Z + Z') = D.e2 Z * D.e2 Z' := by
  have h1 := (h Z m Z m).2 Z' m'
  have h2 := (h Z m Z' m').2 Z' m'
  have h3 := (h Z' m' Z m).1
  rw [PolynomialRingsNs280.e2, PolynomialRingsNs280.e2, PolynomialRingsNs280.e2, matrix_linear_eq_lem_7480]
  generalize ad D.L ℂ Z = A at h1 h2 h3 ⊢
  generalize ad D.L ℂ Z' = B at h1 h2 h3 ⊢
  simp only [sq, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, ← mul_assoc, h1, h2, h3, zero_mul, smul_zero]
  module
theorem matrix_linear_eq_lem_3778 (hx : x ∈ D.X) : ConvexMeasureSitesNs2 x 0 := ⟨x, by rw [core_arithmetic_eq_lem_1408]; exact N.CoreArithmeticNs322.det_ne_zero_lem_2 hx⟩
variable (ψ k P c n) in
structure ConvexMeasureOrderNs : Prop where
  ok : ∀ x ∈ D.X, ∀ ζ : ℂ, 0 ≤ ζ.im → ConvexMeasureSitesNs2 x (ζ • n)
  convex_measure_exists_lem_240 : ∀ x ∈ D.X, ∀ m : ℤ, val ψ k x (((P * m : ℝ) : ℂ) • n) = ψ x
  IsMatrixLinearLePred76 : ∀ x ∈ D.X, ∀ S, (∀ s : ℝ, ‖val ψ k x ((s : ℂ) • n)‖ ≤ S) → ∀ t : ℝ, 0 ≤ t → ‖val ψ k x ((I * t) • n)‖ ≤ Real.exp (c * t) * S
theorem ConvexMeasureOrderNs.mono (d : ConvexMeasureOrderNs ψ k n P c) {c' : ℝ} (l : c ≤ c') : ConvexMeasureOrderNs ψ k n P c' := ⟨d.ok, d.convex_measure_exists_lem_240, fun x hx S h t t0 =>
  (d.IsMatrixLinearLePred76 x hx S h t t0).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right l t0))
    ((norm_nonneg _).trans (h 0)))⟩
theorem mvpoly_poly_tot_deg_ne_zero_lem (t : ℝ) : (I * t).im = t := by rw [I_mul_im, ofReal_re]
variable (cn : IsDiffAbsExistsPred)
include cn
theorem IsAbsPropPred42 (h : Ab 𝒲) (hx : x ∈ D.X) (m : Z ∈ 𝒲) (m' : Z' ∈ 𝒲) (o : ConvexMeasureSitesNs2 x Z) (o' : ConvexMeasureSitesNs2 (IsCombinatoricsGraphExistsPred x (D.e2 Z)) Z') :
    ConvexMeasureSitesNs2 x (Z' + Z) ∧ val ψ k x (Z' + Z) = val ψ k (IsCombinatoricsGraphExistsPred x (D.e2 Z)) Z' / D.detDef_26 (D.e2 Z) x ^ k := by
  have t := (core_arithmetic_eq_lem_9512 core_arithmetic_mem_lem_478 hx (h.polynomial_rings_eq_lem_90 m) (combinatorics_graph_eq_lem_30 o) (h.polynomial_rings_eq_lem_90 m')).1 (combinatorics_graph_eq_lem_30 o')
  exact ⟨⟨_, by rw [h.add m' m]; exact t⟩, by rw [val, val, h.add m' m, card_exists_lem_116 core_arithmetic_mem_lem_478 hx (matrix_linear_eq_lem_2506 (h.polynomial_rings_eq_lem_90 m') (h.polynomial_rings_eq_lem_90 m)) t,
    ((cn D).1 _ (h.polynomial_rings_eq_lem_90 m) x hx _ (combinatorics_graph_eq_lem_30 o)).2.1, mul_pow, div_div]⟩
theorem val_exists_lem_92 {γ : matrixLinearDef_768 D.n} (g : IsMatrixLinearEqPred634 D.L D.y₀ γ) (l : ∀ y ∈ D.X, ψ (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * ψ y) (hx : x ∈ D.X)
    (IsAbsEqZeroPred22 : MatrixLinearNs34 D (D.e2 Z)) (o : ConvexMeasureSitesNs2 x Z) : ConvexMeasureSitesNs2 (arithmeticAction γ x) (IsAbsPropPred2 D γ *ᵥ Z) ∧
      val ψ k (arithmeticAction γ x) (IsAbsPropPred2 D γ *ᵥ Z) = val ψ k x Z * D.detDef_26 (IsAbsPropPred2 D γ) x ^ k := by
  have artinGaloisDef_260 := core_arithmetic_mem_lem_478
  have a := core_arithmetic_mem_lem_812 g
  have e0 := combinatorics_graph_eq_lem_3176 a.1 (mul_nonsing_inv _ a.1.1) Z
  have aG : MatrixLinearNs34 D (D.e2 (IsAbsPropPred2 D γ *ᵥ Z)) := by rw [e0]; exact matrix_linear_eq_lem_2506 a.1 (matrix_linear_eq_lem_2506 IsAbsEqZeroPred22 (matrix_linear_eq_lem_110 a.1 (mul_nonsing_inv _ a.1.1)))
  have e1 : D.e2 (IsAbsPropPred2 D γ *ᵥ Z) * IsAbsPropPred2 D γ = IsAbsPropPred2 D γ * D.e2 Z := by rw [e0, mul_assoc, mul_assoc, nonsing_inv_mul _ a.1.1, mul_one]
  have t := combinatorics_graph_eq_lem_30 o
  have s := a.2.2 x hx
  have t2 := (core_arithmetic_eq_lem_9512 artinGaloisDef_260 hx a.1 s aG).2 (by rw [e1]; exact (core_arithmetic_eq_lem_9512 artinGaloisDef_260 hx IsAbsEqZeroPred22 t a.1).1 (a.2.2 _ t.1) :
    IsTensorLiouvilleMemPred2 D _ x (arithmeticAction γ (IsCombinatoricsGraphExistsPred x (D.e2 Z))))
  have core_arithmetic_eq_lem_9840 := (cn D).1 _ IsAbsEqZeroPred22 x hx _ t
  have e := congrArg (· ^ k) ((((cn D).1 _ a.1 x hx _ s).2.1 _).symm.trans ((congrArg (D.detDef_26 · x) e1).trans (core_arithmetic_eq_lem_9840.2.1 _)))
  simp only [mul_pow] at e
  refine ⟨⟨_, t2⟩, ?_⟩
  rw [val, val, card_exists_lem_116 artinGaloisDef_260 s.1 aG t2, l _ t.1, div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero _ ((cn D).1 _ aG _ s.1 _ t2).1)
    (pow_ne_zero _ core_arithmetic_eq_lem_9840.1)]
  linear_combination (-ψ (IsCombinatoricsGraphExistsPred x (D.e2 Z))) * e
theorem ConvexMeasureOrderNs.conj (d : ConvexMeasureOrderNs ψ k n P c) (h : Ab 𝒲) (m : n ∈ 𝒲) {γ : matrixLinearDef_768 D.n} (g : IsMatrixLinearEqPred634 D.L D.y₀ γ)
    (l : ∀ y ∈ D.X, ψ (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * ψ y) : ConvexMeasureOrderNs ψ k (IsAbsPropPred2 D γ *ᵥ n) P c := by
  have q := fun x hx (ζ : ℂ) z => val_exists_lem_92 cn g l hx (h.polynomial_rings_eq_lem_90 (𝒲.smul_mem ζ m)) (d.ok x hx ζ z)
  simp only [mulVec_smul] at q
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩ <;> obtain ⟨x, hx, rfl⟩ := g.2.ge hy
  · exact fun ζ z => (q x hx ζ z).1
  · exact fun m => by rw [(q x hx _ (ofReal_im _).ge).2, d.convex_measure_exists_lem_240 x hx, l x hx, mul_comm]
  intro S b t t0
  have j := norm_pos_iff.2 (pow_ne_zero k ((cn D).1 _ (core_arithmetic_mem_lem_812 g).1 x hx _ ((core_arithmetic_mem_lem_812 g).2.2 x hx)).1)
  rw [(q x hx _ (t0.trans_eq (mvpoly_poly_tot_deg_ne_zero_lem t).symm)).2, norm_mul, ← le_div_iff₀ j, mul_div_assoc]
  exact d.IsMatrixLinearLePred76 x hx _ (fun s => (le_div_iff₀ j).2 (by rw [← norm_mul, ← (q x hx _ (ofReal_im _).ge).2]; exact b s)) t t0
theorem matrix_linear_eq_lem_5376 (hψ : D.ComplexAnalyticNs154 ψ) (c : ComplexAnalyticNs30 D) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {F : E → IsPolynomialRingsEqPred490 D.n ℂ}
    {p : E} (matrix_linear_eq_lem_6810 : AnalyticAt ℂ F p) (ga : ∀ q, MatrixLinearNs34 D (D.e2 (F q))) {v : Fin c.N → ℂ} (core_arithmetic_eq_lem_15176 : v ∈ c.Ω) (o : ConvexMeasureSitesNs2 (c.pt v) (F p)) :
    AnalyticAt ℂ (fun q : E × (Fin c.N → ℂ) => val ψ k (c.pt q.2) (F q.1)) (p, v) := by
  have artinGaloisDef_260 := core_arithmetic_mem_lem_478
  have core_arithmetic_eq_lem_4396 : ∀ u, MatrixLinearNs34 D (D.e2 (c.B *ᵥ u)) := fun u => (artinGaloisDef_260 D).1 _ (((artinGaloisDef_260 D).2.2 _ mvpoly_poly_coeff_le_lem_62).2.1 _ (by rw [mulVec_mulVec, c.op.2.2.2.2]))
  have abs_exists_lem_148 : ∀ q : E × (Fin c.N → ℂ), q.2 ∈ c.Ω → ∀ y, IsTensorLiouvilleMemPred2 D (D.e2 (F q.1)) (c.pt q.2) y ↔
      IsTensorLiouvilleMemPred2 D (D.e2 (F q.1) * D.e2 (c.B *ᵥ q.2)) D.y₀ y := fun q hu y => by
    have tr := (((core_arithmetic_eq_lem_4782 D).1 _ mvpoly_poly_coeff_le_lem_62).2 _ (c.bij.1 _ hu).1).2.1
    rw [ComplexAnalyticNs6.MatrixLinearNs984.matrix_linear_eq_lem_13114 c hu] at tr
    exact core_arithmetic_eq_lem_9512 artinGaloisDef_260 mvpoly_poly_coeff_le_lem_62 (core_arithmetic_eq_lem_4396 _) tr (ga _)
  have aG : PolynomialRingsRingNs (coreArithmeticDef_1116 (p, v)) fun q : E × (Fin c.N → ℂ) => D.e2 (F q.1) * D.e2 (c.B *ᵥ q.2) :=
    (MatrixLinearNs2564.e2 (core_arithmetic_iff_lem_476.2 (AnalyticAt.comp (f := Prod.fst) (x := (p, v)) matrix_linear_eq_lem_6810 analyticAt_fst))).mul
      (MatrixLinearNs2564.e2 (core_arithmetic_iff_lem_476.2 (AnalyticAt.comp (f := Prod.snd) (x := (p, v)) (ComplexAnalyticNs6.ComplexAnalyticNs144.matrix_linear_prop_of_mvpoly_poly_lem_16 c.B.mulVecLin v) analyticAt_snd)))
  have t := (abs_exists_lem_148 (p, v) core_arithmetic_eq_lem_15176 _).1 (combinatorics_graph_eq_lem_30 o)
  obtain ⟨m1, -, log_sum_prod_exists_lem⟩ := polynomial_rings_eq_lem_5700 artinGaloisDef_260 IsNormAbsLtPred mvpoly_poly_coeff_le_lem_62 aG (fun q => matrix_linear_eq_lem_2506 (ga _) (core_arithmetic_eq_lem_4396 _)) t
  refine ((combinatorics_graph_eq_lem_4870 hψ (m1.mono fun q h => h.1) log_sum_prod_exists_lem).div (AnalyticAt.pow (combinatorics_graph_mem_lem_288 aG D.y₀) k)
    (pow_ne_zero _ ((cn D).1 _ (matrix_linear_eq_lem_2506 (ga _) (core_arithmetic_eq_lem_4396 _)) _ mvpoly_poly_coeff_le_lem_62 _ t).1)).congr ?_
  filter_upwards [m1, (continuous_snd.tendsto (p, v)).eventually (c.op.1.eventually_mem core_arithmetic_eq_lem_15176)] with q a b
  rw [val, card_exists_lem_116 artinGaloisDef_260 (c.bij.1 _ b).1 (ga _) ((abs_exists_lem_148 q b _).2 a), det_norm_eq_lem_22 _ (c.pt q.2), ComplexAnalyticNs6.MatrixLinearNs984.matrix_linear_eq_lem_13114 c b]
  rfl

end PureShimura.CoreArithmeticNs3740.MatrixLinearNs1982
