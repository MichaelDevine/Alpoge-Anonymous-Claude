import Proofs.ComplexAnalytic.ScConvexMeasure860
import Proofs.PolynomialRings.MatrixLinearNs746MatrixLinearLe
import Proofs.MatrixLinear.ConvexMeasureNs386MvpolyPolyMem

set_option autoImplicit false
noncomputable section
namespace MixedShimura.Sc
open Matrix Complex PureShimura PureShimura.L MixedShimura.PolynomialRingsNs8 MixedShimura.ConvexMeasureNs386 Set Filter Topology CoreArithmeticNs3622
open OptimalSubvarieties (co)
open OptimalSubvarieties.MatrixLinearNs1428 (absProdDef cardProdDef)
theorem prod_ne_zero_lem_46 {A κ : Type} {θ : A → κ → ℂ} (c₀ : κ) (𝒰 : Finset κ) {T T' : A} (h : MatrixLinearNs2372.ConvexMeasureNs1122 (θ T) (θ T')) :
    (∏ k ∈ 𝒰, θ T k ≠ 0 → ∏ k ∈ 𝒰, θ T' k ≠ 0) ∧ cardProdDef θ c₀ 𝒰 T' = cardProdDef θ c₀ 𝒰 T := by
  obtain ⟨s, s0, e⟩ := h
  have p : ∏ k ∈ 𝒰, θ T' k = s ^ 𝒰.card * ∏ k ∈ 𝒰, θ T k := by simp [e, Finset.prod_mul_distrib]
  refine ⟨fun u => p ▸ mul_ne_zero (pow_ne_zero _ s0) u, funext (Option.rec ?_ fun k => ?_)⟩
  · show θ T' c₀ ^ _ / _ = θ T c₀ ^ _ / _
    rw [p, e, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ s0)]
  · show θ T' k / θ T' c₀ = θ T k / θ T c₀
    rw [e]; exact mul_div_mul_left _ _ s0
variable {n g r : ℕ} {B : CoreArithmeticNs3622 g} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {𝔲 : OptimalSubvarieties.Sub r} {A : Set (IsPolynomialRingsEqPred490 n ℂ)}
theorem matrix_linear_mem_lem_786 {Γ k χ} {f : MatrixLinearNs718 D μ₀ → ℂ} (h : IsForm D.IsWittSubspaceLePred2 μ₀ Γ k χ f) : IsForm D μ₀ Γ k χ f := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem artinGaloisDef_132 (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (fx : ArtinGaloisStruct624) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) (e : CoreArithmeticNs40 D μ₀ r B 𝔲) : CoreArithmeticNs2664 D μ₀ :=
  ⟨(artinGaloisDef_260 n D μ₀ h₀).1, fun μ m => ((artinGaloisDef_260 n D μ₀ h₀).2.1 μ m).1, fun μ m => (fx n D μ₀ h₀ g r B 𝔲 e μ m).2.elim fun _ u => ⟨_, u.1⟩,
    fun μ F F' u => (fx n D μ₀ h₀ g r B 𝔲 e μ u.1).1 F F' u⟩
variable (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (surjDef_24 : MvpolyPolyStruct30) (d : IsAbsIffPred12) (t : IsComplexAnalyticExistsPred34) (lc : IsCompactClosedAbsExistsPred) (core_arithmetic_eq_lem_23704 : IsWittSubspaceIffPred12) (al : IsMatrixLinearEqPred1630) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (gp : IsMatrixLinearExistsPred648)
  (deriv_norm_integral_le_lem_2 : MvpolyPolyStruct118) (fx : ArtinGaloisStruct624) (im : IsNormAbsSumExistsPred2)
include a y surjDef_24 d t lc core_arithmetic_eq_lem_23704 al artinGaloisDef_260 gp deriv_norm_integral_le_lem_2 fx im
theorem core_arithmetic_ne_zero_lem_632 (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) (e : CoreArithmeticNs40 D μ₀ r B 𝔲) {l x} (norm_sum_eq_lem_28 : ArtinGaloisNs1668 l x) (s : A ⊆ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (eA : submoduleAbsDef l x = e.σ '' A) :
    ∃ (Γ : _) (G : ComplexAnalyticNs6.CoreArithmeticNs1034) (ν : ComplexAnalyticNs6.complexAnalyticDef_90 G → _), MatrixLinearSpanNs2 D μ₀ Γ A (PolynomialRingsNs1248 D μ₀) ν := by
  obtain ⟨M₀, M0, h⟩ := OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (a.b.val_fld_284 g) (gp n D μ₀ h₀ g r B 𝔲 e))
    (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (core_arithmetic_eq_lem_23704 g) (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (a.b.val_fld_5882 g) (polynomial_rings_mem_lem_68 a d core_arithmetic_eq_lem_23704 al g)))
  obtain ⟨M, M0, LinearRecurrenceNs110, MatrixLinearNs2616⟩ : ∃ M, 0 < M ∧ 3 ∣ M ∧ M₀ ∣ M := ⟨3 * M₀, by omega, dvd_mul_right _ _, dvd_mul_left _ _⟩
  obtain ⟨⟨⟨c, h_step_hyp_5426, tac_step_4⟩, Γ, gp⟩, core_arithmetic_eq_lem_23704, mu, a0⟩ := h M M0 MatrixLinearNs2616
  obtain ⟨𝒟⟩ := mu r 𝔲 e.IsMatrixSumEqPred2.1
  obtain ⟨κ, θ, h_step_hyp_7054, b⟩ := y.base B.D M M0 LinearRecurrenceNs110
  have coreArithmeticDef_2492 := a.b.val_fld_5832 g r M c h_step_hyp_5426 tac_step_4
  obtain ⟨⟨𝒯, finrankDef_12⟩, -⟩ := core_arithmetic_eq_lem_23704 r 𝔲 𝒟 LinearRecurrenceNs110 B _ θ h_step_hyp_7054 b
  obtain ⟨G, Φ, π, artinGaloisDef_1108⟩ := polynomial_rings_eq_lem_2166 a y d t lc surjDef_24.core_arithmetic_eq_lem_9840 M0 LinearRecurrenceNs110 norm_sum_eq_lem_28
  have schemesCurvesDef_666 := (a0 r 𝔲 𝒟 LinearRecurrenceNs110 B _ θ h_step_hyp_7054 b _ _ norm_sum_eq_lem_28).1
  rw [eA] at artinGaloisDef_1108 schemesCurvesDef_666
  obtain ⟨ι, i⟩ : ∃ ι : B.P r → IsPolynomialRingsEqPred490 n ℂ, ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ι (e.σ μ) = μ :=
    let ⟨l, _, i⟩ := im n D μ₀ h₀ g r B 𝔲 e; ⟨fun z => l (OptimalSubvarieties.matrixLinearDef_1292 z.1, mvpoly_poly_eq_lem_10 z.2), fun μ m => (i μ m).1.symm⟩
  have X : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, e.σ μ ∈ B.X r := fun μ m => ((e.pt μ _).1 ⟨m, rfl⟩).1
  have n1 : ∀ v ∈ G.X, ι (Φ v) ∈ A ∧ e.σ (ι (Φ v)) = Φ v := fun v m => by
    obtain ⟨μ, u, w⟩ := artinGaloisDef_1108.im.1.le ⟨v, m, rfl⟩
    rw [← w, i μ (s u)]; exact ⟨u, rfl⟩
  have matrix_linear_le_lem_2040 := fun μ m μ' m' => (gp.2.2 μ m μ' m').1.trans complex_analytic_iff_lem_30
  have c1 : ∀ M k, (fun μ => co M (e.σ μ).1 k) ∈ PolynomialRingsNs1248 D μ₀ := fun M k =>
    let ⟨_, f, u, v⟩ := MatrixLinearNs746.polynomial_rings_exists_lem_374 artinGaloisDef_260 h₀ e a y M k; ⟨f, submodule_mem_lem_178 u, v⟩
  have c2 : ∀ φ ∈ B.D.IsNormAbsExistsPred8, (fun μ => φ (e.σ μ).2) ∈ PolynomialRingsNs1248 D μ₀ := fun φ h =>
    let ⟨f, u, v⟩ := MatrixLinearNs746.polynomial_rings_exists_lem_294 artinGaloisDef_260 h₀ e a y h; ⟨f, submodule_mem_lem_178 u, v⟩
  have matrix_linear_eq_lem_12938 : ∀ k, (fun μ => artin_galois_exists_lem_240 (co M) θ (e.σ μ) k) ∈ PolynomialRingsNs1248 D μ₀ := fun k => mul_mem (c1 M k.1) (c2 _ (b.artin_galois_prop_lem_1672 k.2))
  refine ⟨Γ, G, fun v => ι (Φ v), gp.1, ⟨artinGaloisDef_1108.convex_eq_lem_2, Subset.antisymm (image_subset_iff.2 fun v m => (n1 v m).1) fun p u =>
    let ⟨v, m, w⟩ := artinGaloisDef_1108.im.1.ge ⟨p, u, rfl⟩; ⟨v, m, (congrArg ι w).trans (i p (s u))⟩, s⟩, fun F u v m => ?_, fun q m u => ?_, fun p u => ?_⟩
  · obtain ⟨L, f1, f2⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ (s (n1 v m).1)).2
    have matrix_linear_eq_lem_6810 : AnalyticAt ℂ (fun w i j => MvPolynomial.eval (diff_deriv_eq_lem (Φ w)) (L i j)) v := analyticAt_pi_iff.2 fun _ =>
      analyticAt_pi_iff.2 fun _ => OptimalSubvarieties.MatrixLinearNs1428.P.mvpoly_poly_eq_lem_680 (artinGaloisDef_1108.matrix_linear_eq_lem_6810 v m).1 _
    rw [(n1 v m).2] at f1
    refine complex_analytic_eq_lem_704 u matrix_linear_eq_lem_6810 (((G.op.eventually_mem m).and (matrix_linear_eventually_of_cont_lem_6 matrix_linear_eq_lem_6810.continuousAt f1.2.2)).mono fun w z => ⟨s (n1 w z.1).1, ?_, z.2⟩)
    have := f2 _ (s (n1 w z.1).1)
    rw [(n1 w z.1).2] at this
    exact this
  · obtain ⟨_, ⟨k, P, -, -, rfl⟩, f2, linear_recurrence_eq_lem_228⟩ := (CoreArithmeticNs192.PolynomialRingsNs1144.linear_recurrence_iff_lem_94.1 schemesCurvesDef_666.1).2 _ (X q m) fun ⟨β, u1, δ, core_arithmetic_eq_lem_20322, _, ⟨p, w, rfl⟩, z⟩ =>
      let ⟨γ, v, z⟩ := (matrix_linear_le_lem_2040 p (s w) q m).1 ⟨β, u1, δ, core_arithmetic_eq_lem_20322, _, rfl, z⟩; u ⟨γ, v, p, w, z⟩
    exact ⟨_, matrix_linear_mem_of_coeff_lem matrix_linear_eq_lem_12938 P, f2, fun p' ⟨γ, v, p, w, z⟩ => linear_recurrence_eq_lem_228 _ (matrix_linear_subset_lem_24 (singleton_subset_iff.2 (mem_image_of_mem _ w))
      ((matrix_linear_le_lem_2040 p (s w) p' (z ▸ matrix_exists_lem_68 gp.1 v (s w))).2 ⟨γ, v, z⟩))⟩
  obtain ⟨c₀, 𝒰, c0, core_arithmetic_eq_lem_16174, un⟩ := deriv_norm_eventually_lem a y surjDef_24 M0 tac_step_4 b finrankDef_12 (X p (s u))
  obtain ⟨U, o⟩ := un _ G Φ π artinGaloisDef_1108 schemesCurvesDef_666
  have combinatoricsGraphDef_634 : (fun μ => ∏ k ∈ 𝒰, artin_galois_exists_lem_240 (co M) θ (e.σ μ) k) ∈ PolynomialRingsNs1248 D μ₀ := by
    have := prod_mem (S := PolynomialRingsNs1248 D μ₀) fun k (_ : k ∈ 𝒰) => matrix_linear_eq_lem_12938 k
    rwa [Finset.prod_fn] at this
  obtain ⟨O, matrix_linear_le_lem_604⟩ : ∃ O, O = {μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ | ∏ k ∈ 𝒰, artin_galois_exists_lem_240 (co M) θ (e.σ μ) k ≠ 0} := ⟨_, rfl⟩
  have combinatoricsGraphDef_290 : ∀ μ ∈ O, artin_galois_exists_lem_240 (co M) θ (e.σ μ) c₀ ≠ 0 := fun μ m => Finset.prod_ne_zero_iff.1 (matrix_linear_le_lem_604.le m).2 _ c0
  have polynomial_rings_not_lem_24 := fun v (m : v ∈ U.Ω) => n1 v (o.om.le m).1
  refine ⟨_, _, U, O, fun μ => cardProdDef (artin_galois_exists_lem_240 (co M) θ) c₀ 𝒰 (e.σ μ), matrix_linear_le_lem_604.ge ⟨s u, core_arithmetic_eq_lem_16174.2⟩, ⟨_, combinatoricsGraphDef_634, matrix_linear_le_lem_604⟩, ⟨o.complex_analytic_exists_of_deriv_inj_lem, o.conn, o.om.trans
    (Set.ext fun v => and_congr_right fun m => ?_)⟩, ⟨fun v m => by rw [o.x, (polynomial_rings_not_lem_24 v m).2], Option.rec (complex_analytic_mem_lem_136 (mul_mem (complex_analytic_ne_zero_lem_74 (pow_mem (matrix_linear_eq_lem_12938 c₀) 𝒰.card))
      (complex_analytic_mem_lem_18 combinatoricsGraphDef_634 fun μ m => (matrix_linear_le_lem_604.le m).2)) fun _ _ => div_eq_mul_inv _ _) fun k => complex_analytic_mem_lem_136 (mul_mem (complex_analytic_ne_zero_lem_74 (matrix_linear_eq_lem_12938 k)) (complex_analytic_mem_lem_18 (matrix_linear_eq_lem_12938 c₀) combinatoricsGraphDef_290))
        fun _ _ => div_eq_mul_inv _ _⟩, fun γ v μ m => ?_, fun v m v' m' z => (matrix_linear_le_lem_2040 _ (s (polynomial_rings_not_lem_24 v m).1) _ (s (polynomial_rings_not_lem_24 v' m').1)).1 ?_,
          fun Λ le F ⟨k, S, f, f1, f2⟩ => ?_⟩
  · rw [matrix_linear_le_lem_604, mem_preimage, mem_preimage, mem_sep_iff, (n1 v m).2]
    exact and_congr_left' (iff_of_true ((n1 v m).2 ▸ X _ (s (n1 v m).1)) (s (n1 v m).1))
  · have m' := matrix_exists_lem_68 gp.1 v (matrix_linear_le_lem_604.le m).1
    have := prod_ne_zero_lem_46 c₀ 𝒰 (complex_analytic_prop_lem_50 y coreArithmeticDef_2492 b (X μ (matrix_linear_le_lem_604.le m).1) ((matrix_linear_le_lem_2040 μ (matrix_linear_le_lem_604.le m).1 _ m').2 ⟨γ, v, rfl⟩)).1
    exact ⟨matrix_linear_le_lem_604.ge ⟨m', this.1 (matrix_linear_le_lem_604.le m).2⟩, this.2⟩
  · rw [(polynomial_rings_not_lem_24 v m).2, (polynomial_rings_not_lem_24 v' m').2]; exact o.sep v m v' m' z
  have artinGaloisDef_132 := artinGaloisDef_132 artinGaloisDef_260 fx h₀ e
  have linear_recurrence_eq_lem_228 := fun χ m => matrix_linear_mem_lem_786 (D := D) (f1 χ m).1
  obtain ⟨φ, g1, ⟨q, N, i, j, σ, d1, d2⟩, g2, coreArithmeticDef_2204⟩ := val_exists_lem a artinGaloisDef_260 deriv_norm_integral_le_lem_2 fx im h₀ e gp le y.lv coreArithmeticDef_2492 b linear_recurrence_eq_lem_228 c₀
  obtain ⟨ψ, p1, p2⟩ := IsSuppAbsLePred artinGaloisDef_132 (σ := σ) (q := q) d1 (fun μ F z => (d2 μ F z).1) linear_recurrence_eq_lem_228
  refine ⟨fun μ => φ (e.σ μ), complex_analytic_mem_lem_136 (mul_mem (pow_mem (complex_analytic_ne_zero_lem_74 p1) N) (mul_mem
    (pow_mem (complex_analytic_mem_lem_18 (c1 M c₀.1) fun μ m => left_ne_zero_of_mul (combinatoricsGraphDef_290 μ m)) i)
    (pow_mem (complex_analytic_mem_lem_18 (c2 _ (b.artin_galois_prop_lem_1672 c₀.2)) fun μ m => right_ne_zero_of_mul (combinatoricsGraphDef_290 μ m)) j))) fun μ m => ?_, fun μ m => ?_, g2, fun β xl => ?_⟩
  · obtain ⟨F, z⟩ := artinGaloisDef_132.ex μ (matrix_linear_le_lem_604.le m).1
    exact (d2 μ F z).2.trans (congrArg₂ (· * ·) (congrArg (· ^ N) (p2 μ F z).symm) rfl)
  · obtain ⟨F, z⟩ := artinGaloisDef_132.ex μ (matrix_linear_le_lem_604.le m).1
    exact (g1 μ F z (combinatoricsGraphDef_290 μ m)).trans (f2 μ F z).symm
  · obtain ⟨C, h⟩ := (coreArithmeticDef_2204 _ G Φ π 𝒰 U (image_mono s) artinGaloisDef_1108 c0 o).2 β xl
    exact ⟨C, fun u u1 core_arithmetic_eq_lem_20322 => (congrArg (fun z => ‖φ z‖) (polynomial_rings_not_lem_24 _ (xl.2.1 (show 0 < u.im from one_pos.trans_le core_arithmetic_eq_lem_20322))).2).trans_le (h u u1 core_arithmetic_eq_lem_20322)⟩
theorem matrix_linear_prop_lem_782 (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred12) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) (e : CoreArithmeticNs40 D μ₀ r B 𝔲) {l x} (norm_sum_eq_lem_28 : ArtinGaloisNs1668 l x) (s : A ⊆ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (eA : submoduleAbsDef l x = e.σ '' A)
    (ne : A.Nonempty) (us : IsComplexAnalyticMemPred2 D A) {Γ} (ar : SchemesCurvesGaloisNs D μ₀ Γ) : MatrixLinearNs2372.F.Subvariety (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ) (OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Γ) A) :=
  let ⟨_, _, _, k⟩ := core_arithmetic_ne_zero_lem_632 a y surjDef_24 d t lc core_arithmetic_eq_lem_23704 al artinGaloisDef_260 gp deriv_norm_integral_le_lem_2 fx im h₀ e norm_sum_eq_lem_28 s eA
  let ⟨q, σ, q0, d1, d2⟩ := deriv_norm_integral_le_lem_2 n D μ₀ h₀ g r B 𝔲 e
  gen (artinGaloisDef_132 artinGaloisDef_260 fx h₀ e) (ComplexAnalyticNs6.P.core_arithmetic_eq_lem_7616 a.G.f.val_fld_3952) mvpolyPolyIdealDef_138 h₀ k artinGaloisDef_260 (σ := σ) (q := q) q0 d1 (fun μ F z => (d2 μ F z).1) ne us ar
theorem matrix_linear_eq_lem_11734 (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred12) (em : IsComplexAnalyticExistsPred32) (matrixLinearDef_510 : MatrixLinearNs1186) : IsComplexAnalyticEqPred336 := by
  rintro n D μ₀ h₀ Γ _ ar ⟨U, u1, core_arithmetic_eq_lem_20322, ⟨μ, m⟩, rfl⟩
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := em n D μ₀ h₀
  obtain ⟨ad, -, primeSpectrumIdealPrimeSpectrumDef_10⟩ := (matrixLinearDef_510 n D μ₀ h₀ g r B 𝔲 e).2.2.1 U u1 μ m
  exact matrix_linear_prop_lem_782 a y surjDef_24 d t lc core_arithmetic_eq_lem_23704 al artinGaloisDef_260 gp deriv_norm_integral_le_lem_2 fx im mvpolyPolyIdealDef_138 h₀ e ⟨ad.1.matrix_linear_prop_lem_2132 a.l, abelian_heights_eq_lem_404 ad.2⟩ (fun _ u => u.1) primeSpectrumIdealPrimeSpectrumDef_10 ⟨μ, m⟩
    (fun s u p v => ⟨((artinGaloisDef_260 n D μ₀ h₀).2.1 p v.1).1 s (submodule_mem_lem_122 u), by
      rw [combinatorics_graph_le_lem_2460 v.1 (submodule_mem_lem_122 u)]; exact add_mem v.2 (Submodule.span_mono (image_mono core_arithmetic_eq_lem_20322) u)⟩) ar
end MixedShimura.Sc
