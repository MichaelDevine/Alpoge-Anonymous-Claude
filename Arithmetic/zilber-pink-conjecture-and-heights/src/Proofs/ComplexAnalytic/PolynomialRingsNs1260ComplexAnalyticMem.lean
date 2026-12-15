import Proofs.MatrixLinear.MatrixLinearNs1216MatrixLinearNs2678
import Proofs.ComplexAnalytic.HComplexAnalyticDetPart2
import Proofs.PolynomialRings.MatrixLinearNs1428MvpolyPolyMvpoly
import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsEqPart2
import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsLt
import Proofs.CombinatoricsGraph.ComplexAnalyticNs108MatrixLinearNs2040
import Proofs.ComplexAnalytic.ComplexAnalyticNs108ComplexAnalyticMem
import Proofs.ComplexAnalytic.ComplexAnalyticNs108AnalyticAbsEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260
open Matrix Complex PureShimura.PolynomialRingsNs280 PureShimura.H Filter Topology Metric
open MvPolynomial (eval)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs908 IsMvpolyPolyNormEqZeroPred polynomial_rings_eq_lem_776 matrix_linear_eventually_lem_124 ConvexMeasureNs2124 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 convex_measure_eq_lem_4730 ConvexMeasureNs104 ArtinGaloisClosureNs IsMatrixLinearExistsPred384 CoreArithmeticNs1746 matrix_linear_eq_lem_80 ConvexMeasureNs1758 IsConvexMeasureLePred100 CoreArithmeticNs586 combinatorics_graph_iff_lem_272 combinatorics_graph_iff_lem_448 norm_le_lem_1182 polynomial_rings_prop_of_norm_lem_10 analytic_abs_eq_lem abs_mem_lem_12 complex_analytic_mem_lem_108 analytic_mem_lem_2)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90)

def IsComplexAnalyticMemPred16 {g : CoreArithmeticNs1034} {d e : Type} (S : Set (WittSubspaceNs134 g d e)) : Prop := ∀ p ∈ S, p.2.1 ∈ g.X
theorem complex_analytic_prop_of_mvpoly_poly_lem {g : CoreArithmeticNs1034} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (WittSubspaceNs134 g d e)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)}
    (hc : AnalyticMvpolyPolyStruct h S Γ) : IsComplexAnalyticMemPred16 S := fun p hp => (hc.mem p hp).2 1 Γ.one_mem
theorem complex_analytic_eq_lem_944 : ComplexAnalyticNs6.IsMvpolyPolyAbsNeZeroPred4 := ComplexAnalyticNs6.H.complex_analytic_eq_lem_596 ComplexAnalyticNs6.complex_analytic_mem_lem_50
theorem analytic_eq_lem_38 : ComplexAnalyticNs6.IsMvpolyPolyAnalyticExistsPred2 := ComplexAnalyticNs6.H.complex_analytic_eq_lem_842 ComplexAnalyticNs6.complex_analytic_mem_lem_50 complex_analytic_eq_lem_944
theorem analytic_mem_lem_12 {g : CoreArithmeticNs1034} (γ : IsMultiplicativeSpectrumPoint g) : AnalyticOnNhd ℂ (complexAnalyticDef_36 γ) g.X := fun v h => ((ComplexAnalyticNs6.complex_analytic_mem_lem_50 g v).2 γ h).1
theorem complex_analytic_mem_lem_28 {g : CoreArithmeticNs1034} (γ : IsMultiplicativeSpectrumPoint g) {v : complexAnalyticDef_90 g} (h : v ∈ g.X) : complexAnalyticDef_36 γ v ∈ g.X := (((ComplexAnalyticNs6.complex_analytic_mem_lem_50 g v).2 γ h).2.2.2 1).1
theorem complex_analytic_eq_lem_246 {g : CoreArithmeticNs1034} (γ δ : IsMultiplicativeSpectrumPoint g) {v : complexAnalyticDef_90 g} (h : v ∈ g.X) : complexAnalyticDef_36 (γ * δ) v = complexAnalyticDef_36 γ (complexAnalyticDef_36 δ v) :=
  (((ComplexAnalyticNs6.complex_analytic_mem_lem_50 g v).2 δ h).2.2.2 γ).2
theorem complex_analytic_eq_lem_498 {g : CoreArithmeticNs1034} (v : complexAnalyticDef_90 g) : complexAnalyticDef_36 1 v = v := (ComplexAnalyticNs6.complex_analytic_mem_lem_50 g v).1
def IsMvpolyPolyContMemPred : Prop := ∀ (g : CoreArithmeticNs1034) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 g d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ → ∀ (Y : Type) [TopologicalSpace Y] (D : Set Y) (f : Y → d → ℂ)
  (β β' : Y → TensorLiouvilleUltraNs g e), IsPreconnected D → ContinuousOn f D → ContinuousOn β D → ContinuousOn β' D →
    (∀ u ∈ D, (f u, β u) ∈ S ∧ (f u, β' u) ∈ S) → ∀ u0 ∈ D, β u0 = β' u0 → Set.EqOn β β' D
def IsCoreArithmeticExistsPred514 : Prop := ∀ (g : CoreArithmeticNs1034) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 g d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ → ∀ (c : ℂ) (R : ℝ) (f : ℂ → d → ℂ), 0 < R → AnalyticOnNhd ℂ f (ball c R) →
    (∀ u ∈ ball c R, eval (f u) h ≠ 0) → ∀ q, (f c, q) ∈ S →
      ∃ β : ℂ → TensorLiouvilleUltraNs g e, AnalyticOnNhd ℂ β (ball c R) ∧ β c = q ∧ ∀ u ∈ ball c R, (f u, β u) ∈ S
def IsMvpolyPolyNeZeroPred28 : Prop := ∀ (g : CoreArithmeticNs1034) (d e : Type) [Fintype d] [Fintype e] (h D : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 g d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (b o : d → ℂ), AnalyticMvpolyPolyStruct h S Γ → IsComplexAnalyticMemPred16 S → IsPreconnected S → (∀ o, eval o D ≠ 0 → ConvexMeasureNs2124 h b o) →
  eval o D ≠ 0 → ∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (matrix_linear_eventually_lem_124 S b o Set.univ) (0, q) (0, q')
def IsMvpolyPolyExistsPred26 : Prop := ∀ (g : CoreArithmeticNs1034) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 g d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (b o : d → ℂ), AnalyticMvpolyPolyStruct h S Γ → IsComplexAnalyticMemPred16 S → (polynomial_rings_eq_lem_776 h b o).Finite → (polynomial_rings_eq_lem_776 h b o).Nonempty →
  ∃ σ : ℂ × TensorLiouvilleUltraNs g e → ℂ → TensorLiouvilleUltraNs g e, let P := polynomial_rings_eq_lem_776 h b o
    let el : ℂ × TensorLiouvilleUltraNs g e → MatrixLinearNs2678 g := fun p => ⟨p.1, infDist p.1 P, fun t => (σ p t).1⟩
    let r : ℂ × TensorLiouvilleUltraNs g e → ℂ × TensorLiouvilleUltraNs g e → Prop := fun p q => CoreArithmeticNs586 P p.1 q.1 ∧ σ p q.1 = q.2
    (∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, r p p ∧ (∀ t ∈ ball p.1 (infDist p.1 P), (b + t • o, σ p t) ∈ S) ∧
      (∀ q, r p q → r q p ∧ MatrixLinearNs42 (el p) (el q) ∧ ∀ γ ∈ Γ, r (p.1, IsAbsEqPred26 γ p.2) (q.1, IsAbsEqPred26 γ q.2)) ∧
      ∀ γ ∈ Γ, MatrixLinearNs42 (el (p.1, IsAbsEqPred26 γ p.2)) ((el p).matrix_linear_eq_lem_120 γ)) ∧
    ∀ A p q, JoinedIn (matrix_linear_eventually_lem_124 S b o A) p q →
      Relation.ReflTransGen (fun x y => r x y ∧ x ∈ matrix_linear_eventually_lem_124 S b o A ∧ y ∈ matrix_linear_eventually_lem_124 S b o A) p q
def IsMvpolyPolyExpExistsPred8 : Prop := ∃ C : ℕ, ∀ (g : CoreArithmeticNs1034) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (b o : d → ℂ) (ρ Y : ℝ), AnalyticMvpolyPolyStruct h S Γ → IsComplexAnalyticMemPred16 S → (polynomial_rings_eq_lem_776 h b o).Finite →
  (polynomial_rings_eq_lem_776 h b o).Nonempty → IsMvpolyPolyNormEqZeroPred (polynomial_rings_eq_lem_776 h b o) ρ → 1 ≤ Y → ((polynomial_rings_eq_lem_776 h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  IsCardExistsPred20 Y S Γ → (∃ q, (b, q) ∈ S) →
  (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (matrix_linear_eventually_lem_124 S b o Set.univ) (0, q) (0, q')) →
  ∃ (a : MatrixLinearNs2678 g) (k : ℕ), a.IsAnalyticLtPred ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧
    Submonoid.closure {γ : Γ | CoreArithmeticNs908 MatrixLinearNs42 k a (a.matrix_linear_eq_lem_120 γ.1)} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', CoreArithmeticNs908 MatrixLinearNs42 k a a' ∧ a'.β a'.c = complexAnalyticDef_36 γ q.1

theorem matrix_linear_eq_of_mvpoly_poly_lem_8 : IsMvpolyPolyContMemPred := by
  intro g d e _ _ h S Γ hc Y _ D f β β' hD hf hβ hβ' hm u0 hu0 h0 u hu
  have key := hD.induction₂ (fun x y => β x = β' x ↔ β y = β' y) (fun x hx => ?_)
    (fun x y z _ _ _ h1 h2 => h1.trans h2) (fun x y _ _ h1 => h1.symm) hu0 hu
  · exact key.1 h0
  by_cases hx0 : β x = β' x
  · obtain ⟨W, hW, hinj⟩ := hc.inj _ (hm x hx).1
    have h1 : ∀ᶠ y in 𝓝[D] x, (f y, β y) ∈ W := ((hf x hx).prodMk (hβ x hx)) hW
    have h2 : ∀ᶠ y in 𝓝[D] x, (f y, β' y) ∈ W := ((hf x hx).prodMk (hβ' x hx)) (by rw [hx0] at hW; exact hW)
    filter_upwards [h1, h2, self_mem_nhdsWithin] with y a1 a2 hy
    have := hinj ⟨(hm y hy).1, a1⟩ ⟨(hm y hy).2, a2⟩ rfl
    exact ⟨fun _ => congrArg Prod.snd this, fun _ => hx0⟩
  · have h1 : ∀ᶠ y in 𝓝[D] x, β y - β' y ≠ 0 :=
      ((hβ x hx).sub (hβ' x hx)).eventually_ne (sub_ne_zero.2 hx0)
    filter_upwards [h1] with y hy
    exact ⟨fun a => absurd a hx0, fun a => absurd a (sub_ne_zero.1 hy)⟩

theorem lift : IsCoreArithmeticExistsPred514 := by
  intro g d e _ _ h S Γ hc c R f hR hf coeff_ne_zero_of_val_lem q hq
  have hI : ∀ u ∈ MatrixLinearNs4, u + I ≠ 0 := by
    intro u hu h0
    have := congrArg Complex.im h0
    have hu' : 0 < u.im := hu
    simp at this
    linarith
  have hφ : ∀ u ∈ MatrixLinearNs4, c + R * ((u - I) / (u + I)) ∈ ball c R := by
    intro u hu
    have hu' : 0 < u.im := hu
    have h1 : ‖u - I‖ < ‖u + I‖ := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
      simp [Complex.normSq_apply]
      nlinarith
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    have h2 : ‖u - I‖ / ‖u + I‖ < 1 := (div_lt_one (norm_pos_iff.2 (hI u hu))).2 h1
    nlinarith
  have h_step_hyp_14068 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hden : ∀ t ∈ ball c R, (R : ℂ) - (t - c) ≠ 0 := by
    intro t ht h0
    rw [mem_ball, dist_eq_norm, ← sub_eq_zero.1 h0, Complex.norm_real, Real.norm_of_nonneg hR.le] at ht
    exact lt_irrefl _ ht
  have hψ : ∀ t ∈ ball c R, I * ((R + (t - c)) / (R - (t - c))) ∈ MatrixLinearNs4 := by
    intro t ht
    have hd := hden t ht
    rw [mem_ball, dist_eq_norm] at ht
    generalize t - c = s at ht hd
    have h1 : s.re * s.re + s.im * s.im < R * R := by
      have := (sq_lt_sq₀ (norm_nonneg _) hR.le).2 ht
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      nlinarith
    show 0 < (I * ((R + s) / (R - s))).im
    have h2 : 0 < normSq (R - s) := normSq_pos.2 hd
    rw [I_mul_im, div_re, ← add_div]
    refine div_pos ?_ h2
    simp
    nlinarith
  have hinv : ∀ t ∈ ball c R, c + R * ((I * ((R + (t - c)) / (R - (t - c))) - I) /
      (I * ((R + (t - c)) / (R - (t - c))) + I)) = t := by
    intro t ht
    have hd := hden t ht
    have h2 := hI _ (hψ t ht)
    rw [← eq_sub_iff_add_eq', ← mul_div_assoc, div_eq_iff h2]
    field_simp
    ring
  have h_mem_hyp_962 : I ∈ MatrixLinearNs4 := by show 0 < I.im; simp
  obtain ⟨β, hβ, h_ne_zero_hyp_1696, h_eq_hyp_2298⟩ := analytic_eq_lem_38 g d e h S Γ hc (fun u => f (c + R * ((u - I) / (u + I))))
    (fun u hu => (hf _ (hφ u hu)).comp_of_eq (f := fun u => c + R * ((u - I) / (u + I)))
      (analyticAt_const.add (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).div
        (analyticAt_id.add analyticAt_const) (hI u hu)))) rfl)
    (fun u hu => coeff_ne_zero_of_val_lem _ (hφ u hu)) I h_mem_hyp_962 q (by simpa using hq)
  refine ⟨fun t => β (I * ((R + (t - c)) / (R - (t - c)))), fun t ht => ?_, by simpa [h_step_hyp_14068] using h_ne_zero_hyp_1696,
    fun t ht => ?_⟩
  · exact (hβ _ (hψ t ht)).comp_of_eq (f := fun t => I * ((R + (t - c)) / (R - (t - c))))
      (analyticAt_const.mul ((analyticAt_const.add (analyticAt_id.sub analyticAt_const)).div
        (analyticAt_const.sub (analyticAt_id.sub analyticAt_const)) (hden t ht))) rfl
  · have := h_eq_hyp_2298 _ (hψ t ht)
    simp only [hinv t ht] at this
    exact this

theorem complex_analytic_prop_of_det_lem {g : CoreArithmeticNs1034} {e E : Type} [Fintype e] [NormedAddCommGroup E] [NormedSpace ℂ E] (γ : IsMultiplicativeSpectrumPoint g)
    {σ : E → TensorLiouvilleUltraNs g e} {x : E} (hσ : AnalyticAt ℂ σ x) (hx : (σ x).1 ∈ g.X) :
    AnalyticAt ℂ (fun y => IsAbsEqPred26 γ (σ y)) x :=
  ((analytic_mem_lem_12 γ _ hx).comp_of_eq (f := fun y => (σ y).1) (analyticAt_fst.comp hσ) rfl).prod
    (analyticAt_snd.comp hσ)

theorem analytic_mem_of_mvpoly_poly_lem_2 {g : CoreArithmeticNs1034} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (WittSubspaceNs134 g d e)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} (hc : AnalyticMvpolyPolyStruct h S Γ) (hH : IsComplexAnalyticMemPred16 S) {b : d → ℂ} (hb : eval b h ≠ 0) :
    ∃ r > 0, ∀ p ∈ S, p.1 ∈ ball b r → ∃ σ : (d → ℂ) → TensorLiouvilleUltraNs g e, AnalyticOnNhd ℂ σ (ball b r) ∧
      (∀ x ∈ ball b r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 := by
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hc.loc b hb
  refine ⟨r, hr, fun p hp hpb => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := h2 p hp hpb
  exact ⟨fun x => IsAbsEqPred26 γ (σ x), fun x hx => complex_analytic_prop_of_det_lem γ ((h1 σ hσ).1 x hx) (hH _ ((h1 σ hσ).2 x hx)),
    fun x hx => hc.schemes_curves_eq_lem_248 γ hγ _ ((h1 σ hσ).2 x hx), e1.symm⟩

theorem move : MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct36 := MatrixLinearNs2372.ComplexAnalyticNs108.polynomial_rings_eq_lem_4294 MatrixLinearNs2372.ComplexAnalyticNs108.polynomial_rings_eq_lem_3208 MatrixLinearNs2372.ComplexAnalyticNs108.polynomial_rings_lt_lem_60

theorem matrixLinearDef_1552 : IsMvpolyPolyNeZeroPred28 := by
  have h_step_hyp_28986 := MatrixLinearNs2372.ComplexAnalyticNs108.polynomial_rings_ne_zero_lem_114 MatrixLinearNs2372.MatrixLinearNs1428.mvpoly_poly_ne_zero_lem_158 MatrixLinearNs2372.ComplexAnalyticNs108.card_ncard_eq_lem_6 MatrixLinearNs2372.ComplexAnalyticNs108.artin_galois_eq_zero_lem_700 move
  have h_step_hyp_27110 := MatrixLinearNs2372.ComplexAnalyticNs108.combinatorics_graph_eq_lem_676
  have h_step_hyp_16652 := MatrixLinearNs2372.ComplexAnalyticNs108.polynomial_rings_eq_lem_1744 MatrixLinearNs2372.ComplexAnalyticNs108.polynomial_rings_eq_lem_3208 MatrixLinearNs2372.ComplexAnalyticNs108.card_ncard_eq_lem_6
  intro g d e _ _ h D S Γ b o hc hH hS hD ho q q' hq hq'
  have IsNormLePred22 : ConvexMeasureNs1758 h S := ⟨fun p hp => (hc.mem p hp).1, complex_analytic_eq_lem_944 g d e h S Γ hc⟩
  have hb : eval b h ≠ 0 := IsNormLePred22.1 (b, q) hq
  have hD0 : D ≠ 0 := by rintro rfl; simp at ho
  have sec : ∀ p ∈ S, ∃ r > 0, ∃ σ : (d → ℂ) → TensorLiouvilleUltraNs g e, ContinuousOn σ (ball p.1 r) ∧
      (∀ x ∈ ball p.1 r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 ∧ Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) ∧
      ∀ᶠ p' in 𝓝[S] p, σ p'.1 = p'.2 := by
    intro p hp
    obtain ⟨r, hr, H⟩ := analytic_mem_of_mvpoly_poly_lem_2 hc hH (IsNormLePred22.1 p hp)
    obtain ⟨σ, h1, h2, h3⟩ := H p hp (mem_ball_self hr)
    have ht : Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [ball_mem_nhds _ hr] using h2⟩
      have := (continuousAt_id.prodMk (h1 _ (mem_ball_self hr)).continuousAt).tendsto
      simpa [h3] using this
    refine ⟨r, hr, σ, h1.continuousOn, h2, h3, ht, ?_⟩
    obtain ⟨W, hW, hinj⟩ := hc.inj p hp
    have hW' : S ∩ W ∈ 𝓝[S] p := inter_mem_nhdsWithin S hW
    have h5 : Tendsto Prod.fst (𝓝[S] p) (𝓝 p.1) := continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hW', (ht.comp h5) hW'] with p' a1 a2
    exact congrArg Prod.snd (hinj a2 a1 rfl)
  let CoreArithmeticTypeclass2 : WittSubspaceNs134 g d e → TensorLiouvilleUltraNs g e → Prop := fun p witt_subspace_eq_lem_336 =>
    ∀ᶠ p' in 𝓝[S] p, JoinedIn (matrix_linear_eventually_lem_124 S b (p'.1 - b) Set.univ) (1, p'.2) (0, witt_subspace_eq_lem_336)
  have A1 : ∀ p ∈ S, ∃ witt_subspace_eq_lem_336, CoreArithmeticTypeclass2 p witt_subspace_eq_lem_336 := by
    intro p hp
    obtain ⟨r, hr, σ, h1, h2, -, -, h5⟩ := sec p hp
    obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_eq_lem_23628⟩ := h_step_hyp_16652 d _ h S b p.1 r σ IsNormLePred22 hb hr h1 h2
    refine ⟨witt_subspace_eq_lem_336, ?_⟩
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually core_arithmetic_eq_lem_23628] with p' a1 a2
    rwa [a1] at a2
  have MatrixLinearNs2338 : ∀ p ∈ S, ∀ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182, CoreArithmeticTypeclass2 p witt_subspace_eq_lem_336 → CoreArithmeticTypeclass2 p core_arithmetic_exists_lem_182 → JoinedIn (matrix_linear_eventually_lem_124 S b o Set.univ) (0, witt_subspace_eq_lem_336) (0, core_arithmetic_exists_lem_182) := by
    intro p hp witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 a1 a2
    obtain ⟨r, hr, σ, -, -, -, h4, -⟩ := sec p hp
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 ((h_step_hyp_27110 d D b b 1 hD0).2 p.1) _ (h4.eventually (a1.and a2))
    exact h_step_hyp_28986 d _ h D S b witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 IsNormLePred22 hb hD _ _ hx' ho (hx.1.symm.trans hx.2)
  have MatrixLinearNs224 : ∀ q, (b, q) ∈ S → CoreArithmeticTypeclass2 (b, q) q := by
    intro q hq
    obtain ⟨r, hr, σ, h1, h2, h3, -, h5⟩ := sec _ hq
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds _ hr)]
      with p' a1 a2
    have hs : ∀ t : matrix_linear_eq_lem_80, b + ((t : ℝ) : ℂ) • (p'.1 - b) ∈ ball b r := fun t =>
      (convex_ball b r).add_smul_sub_mem (mem_ball_self hr) a2 t.2
    refine JoinedIn.symm ⟨⟨⟨fun t => (((t : ℝ) : ℂ), σ (b + ((t : ℝ) : ℂ) • (p'.1 - b))), ?_⟩, ?_, ?_⟩,
      fun t => ⟨trivial, h2 _ (hs t)⟩⟩
    · exact Continuous.prodMk (by fun_prop) (h1.comp_continuous (by fun_prop) hs)
    · simpa using h3
    · simpa using a1
  refine hS.induction₂ (fun p p' => ∀ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182, CoreArithmeticTypeclass2 p witt_subspace_eq_lem_336 → CoreArithmeticTypeclass2 p' core_arithmetic_exists_lem_182 → JoinedIn (matrix_linear_eventually_lem_124 S b o Set.univ) (0, witt_subspace_eq_lem_336) (0, core_arithmetic_exists_lem_182))
    (fun x hx => ?_) (fun x y z _ hy _ h1 h2 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 a1 a2 => ?_) (fun x y _ _ h1 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 a1 a2 => (h1 _ _ a2 a1).symm)
    hq hq' q q' (MatrixLinearNs224 q hq) (MatrixLinearNs224 q' hq')
  · obtain ⟨q0, h0⟩ := A1 x hx
    filter_upwards [eventually_eventually_nhdsWithin.2 h0, self_mem_nhdsWithin] with y a0 hy witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 a1 a2
    exact (MatrixLinearNs2338 x hx _ _ a1 h0).trans (MatrixLinearNs2338 y hy _ _ a0 a2)
  · obtain ⟨q0, h0⟩ := A1 y hy
    exact (h1 _ _ a1 h0).trans (h2 _ _ h0 a2)

theorem complex_analytic_mem_lem_96 : IsMvpolyPolyExistsPred26 := by
  intro g d e _ _ h S Γ b o hc hH hP hn
  have hnot : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, p.1 ∉ polynomial_rings_eq_lem_776 h b o := fun p hp h0 => (hc.mem _ hp.2).1 h0
  have hR : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, 0 < infDist p.1 (polynomial_rings_eq_lem_776 h b o) := fun p hp => norm_le_lem_1182 hP hn (hnot p hp)
  have hf : Continuous fun t : ℂ => b + t • o := by fun_prop
  have ex : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, ∃ β : ℂ → TensorLiouvilleUltraNs g e, AnalyticOnNhd ℂ β (ball p.1 (infDist p.1 (polynomial_rings_eq_lem_776 h b o))) ∧
      β p.1 = p.2 ∧ ∀ u ∈ ball p.1 (infDist p.1 (polynomial_rings_eq_lem_776 h b o)), (b + u • o, β u) ∈ S := fun p hp =>
    lift g d e h S Γ hc p.1 _ (fun t => b + t • o) (hR p hp)
      (fun t _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (fun u hu h0 => ball_infDist_subset_compl hu h0) p.2 hp.2
  choose! σ h1 h2 h3 using ex
  refine ⟨σ, ?_⟩
  intro P el r
  have coreArithmeticDef_224 : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, ∀ q, r p q → q ∈ matrix_linear_eventually_lem_124 S b o Set.univ := fun p hp q hr =>
    ⟨trivial, hr.2 ▸ h3 p hp _ (hr.1.complex_analytic_mem_lem_6 hP hn)⟩
  have agree : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, ∀ q, r p q →
      Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) := fun p hp q hr =>
    have hq := coreArithmeticDef_224 p hp q hr
    matrix_linear_eq_of_mvpoly_poly_lem_8 g d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      hf.continuousOn ((h1 p hp).continuousOn.mono Set.inter_subset_left)
      ((h1 q hq).continuousOn.mono Set.inter_subset_right) (fun u hu => ⟨h3 p hp u hu.1, h3 q hq u hu.2⟩) q.1
      ⟨hr.1.complex_analytic_mem_lem_6 hP hn, mem_ball_self (hR q hq)⟩ (hr.2.trans (h2 q hq).symm)
  have IsMatrixSumEqPred2 : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, ∀ q, r p q → r q p := fun p hp q hr =>
    ⟨hr.1.symm _ _, (agree p hp q hr ⟨mem_ball_self (hR p hp), (hr.1.symm _ _).complex_analytic_mem_lem_6 hP hn⟩).symm.trans (h2 p hp)⟩
  have st : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, ∀ γ ∈ Γ, (p.1, IsAbsEqPred26 γ p.2) ∈ matrix_linear_eventually_lem_124 S b o Set.univ := fun p hp γ hγ =>
    ⟨trivial, hc.schemes_curves_eq_lem_248 γ hγ _ hp.2⟩
  have matrix_linear_eq_lem_6810 : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, ∀ γ : IsMultiplicativeSpectrumPoint g,
      AnalyticOnNhd ℂ (fun t => IsAbsEqPred26 γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ t ht =>
    complex_analytic_prop_of_det_lem γ (h1 p hp t ht) (hH _ (h3 p hp t ht))
  have inv : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, ∀ γ ∈ Γ,
      Set.EqOn (σ (p.1, IsAbsEqPred26 γ p.2)) (fun t => IsAbsEqPred26 γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ hγ =>
    matrix_linear_eq_of_mvpoly_poly_lem_8 g d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ (convex_ball _ _).isPreconnected hf.continuousOn
      (h1 _ (st p hp γ hγ)).continuousOn (matrix_linear_eq_lem_6810 p hp γ).continuousOn
      (fun u hu => ⟨h3 _ (st p hp γ hγ) u hu, hc.schemes_curves_eq_lem_248 γ hγ _ (h3 p hp u hu)⟩) p.1 (mem_ball_self (hR p hp))
      ((h2 _ (st p hp γ hγ)).trans (congrArg (IsAbsEqPred26 γ) (h2 p hp).symm))
  have ok : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, (el p).IsAnalyticLtPred := fun p hp =>
    ⟨hR p hp, fun t ht => analyticAt_fst.comp (h1 p hp t ht), fun t ht => hH _ (h3 p hp t ht)⟩
  refine ⟨fun p hp => ⟨⟨polynomial_rings_prop_of_norm_lem_10 hP hn (hnot p hp) ?_, h2 p hp⟩, h3 p hp, fun q hr => ⟨IsMatrixSumEqPred2 p hp q hr,
    ⟨ok p hp, ok q (coreArithmeticDef_224 p hp q hr), hr.1.2.2, ?_, fun t ht => congrArg Prod.fst (agree p hp q hr ht)⟩,
    fun γ hγ => ⟨hr.1, (inv p hp γ hγ (hr.1.complex_analytic_mem_lem_6 hP hn)).trans (congrArg (IsAbsEqPred26 γ) hr.2)⟩⟩,
    fun γ hγ => ⟨ok _ (st p hp γ hγ), ⟨hR p hp, fun t ht => analyticAt_fst.comp (matrix_linear_eq_lem_6810 p hp γ t ht),
      fun t ht => hH _ (hc.schemes_curves_eq_lem_248 γ hγ _ (h3 p hp t ht))⟩, ?_, ?_,
      fun t ht => congrArg Prod.fst (inv p hp γ hγ ht.1)⟩⟩, ?_⟩
  · rw [sub_self, norm_zero]; exact div_nonneg infDist_nonneg (by norm_num)
  · have := (lipschitz_infDist_pt P).dist_le_mul p.1 q.1
    rwa [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at this
  · show ‖p.1 - p.1‖ ≤ min (infDist p.1 P) (infDist p.1 P) / 10
    rw [sub_self, norm_zero, min_self]; exact div_nonneg infDist_nonneg (by norm_num)
  · show |infDist p.1 P - infDist p.1 P| ≤ ‖p.1 - p.1‖
    simp
  rintro A p q ⟨c, abs_eq_lem_1044⟩
  have hu : ∀ t, c t ∈ matrix_linear_eventually_lem_124 S b o Set.univ := fun t => ⟨trivial, (abs_eq_lem_1044 t).2⟩
  have := PreconnectedSpace.induction₂' (fun s t : matrix_linear_eq_lem_80 =>
    Relation.ReflTransGen (fun x y => r x y ∧ x ∈ matrix_linear_eventually_lem_124 S b o A ∧ y ∈ matrix_linear_eventually_lem_124 S b o A) (c s) (c t)) (fun s => ?_)
    ⟨fun _ _ _ a1 a2 => a1.trans a2⟩ 0 1
  · rwa [c.source, c.target] at this
  have c1 : Continuous fun t => (c t).1 := by fun_prop
  have a1 : ∀ᶠ t in 𝓝 s, ‖(c s).1 - (c t).1‖ < infDist (c s).1 P / 11 :=
    (continuous_const.sub c1).norm.continuousAt.eventually_lt continuousAt_const
      (by rw [Pi.sub_apply, sub_self, norm_zero]; exact div_pos (hR _ (hu s)) (by norm_num))
  obtain ⟨W, hW, hinj⟩ := hc.inj _ (hu s).2
  have c2 : Continuous fun t => (b + (c t).1 • o, (c t).2) := by fun_prop
  have matrix_linear_eq_lem_12938 : ContinuousAt (fun t => (b + (c t).1 • o, σ (c s) (c t).1)) s :=
    (hf.comp c1).continuousAt.prodMk
      (ContinuousAt.comp (f := fun t => (c t).1) (h1 _ (hu s) _ (mem_ball_self (hR _ (hu s)))).continuousAt
        c1.continuousAt)
  have a2 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, (c t).2) ∈ W := c2.continuousAt.eventually_mem hW
  have a3 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, σ (c s) (c t).1) ∈ W :=
    matrix_linear_eq_lem_12938.eventually_mem (by rw [h2 _ (hu s)]; exact hW)
  filter_upwards [a1, a2, a3] with t mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516
  have complex_analytic_eq_lem_858 := polynomial_rings_prop_of_norm_lem_10 hP hn (hnot _ (hu s)) mvpoly_poly_eq_lem_1986.le
  have hr : r (c s) (c t) :=
    ⟨complex_analytic_eq_lem_858, congrArg Prod.snd (hinj ⟨h3 _ (hu s) _ (complex_analytic_eq_lem_858.complex_analytic_mem_lem_6 hP hn), polynomial_rings_eq_lem_3516⟩ ⟨(hu t).2, polynomial_rings_eq_lem_4406⟩ rfl)⟩
  exact ⟨.single ⟨hr, abs_eq_lem_1044 s, abs_eq_lem_1044 t⟩, .single ⟨IsMatrixSumEqPred2 _ (hu s) _ hr, abs_eq_lem_1044 t, abs_eq_lem_1044 s⟩⟩

theorem complex_analytic_mem_lem_152 {g : CoreArithmeticNs1034} {e : Type} {q : TensorLiouvilleUltraNs g e} : IsAbsEqPred26 1 q = q := by
  rw [IsAbsEqPred26, complex_analytic_eq_lem_498]
theorem complex_analytic_eq_lem_780 {g : CoreArithmeticNs1034} {e : Type} {q : TensorLiouvilleUltraNs g e} (hq : q.1 ∈ g.X) (γ δ : IsMultiplicativeSpectrumPoint g) :
    IsAbsEqPred26 (γ * δ) q = IsAbsEqPred26 γ (IsAbsEqPred26 δ q) := by
  rw [IsAbsEqPred26, IsAbsEqPred26, IsAbsEqPred26, complex_analytic_eq_lem_246 γ δ hq]

@[reducible] def mvpolyPolyDef_496 {g : CoreArithmeticNs1034} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (WittSubspaceNs134 g d e)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} (hc : AnalyticMvpolyPolyStruct h S Γ) (hH : IsComplexAnalyticMemPred16 S) (b o : d → ℂ) :
    MulAction Γ (matrix_linear_eventually_lem_124 S b o Set.univ) where
  smul γ x := ⟨(x.1.1, IsAbsEqPred26 γ.1 x.1.2), trivial, hc.schemes_curves_eq_lem_248 γ.1 γ.2 _ x.2.2⟩
  one_smul x := Subtype.ext (show (x.1.1, IsAbsEqPred26 1 x.1.2) = x.1 by rw [complex_analytic_mem_lem_152])
  mul_smul γ δ x := Subtype.ext (show (x.1.1, IsAbsEqPred26 (γ.1 * δ.1) x.1.2) = (x.1.1, IsAbsEqPred26 γ.1 (IsAbsEqPred26 δ.1 x.1.2)) by
    rw [complex_analytic_eq_lem_780 (q := x.1.2) (hH _ x.2.2)])

theorem matrix_linear_exists_lem_10 : IsMvpolyPolyExpExistsPred8 := by
  classical
  obtain ⟨C, two⟩ := MatrixLinearNs2372.ComplexAnalyticNs108.polynomial_rings_le_lem_1424 MatrixLinearNs2372.ComplexAnalyticNs108.combinatorics_graph_eq_lem_5314 MatrixLinearNs2372.ComplexAnalyticNs108.polynomial_rings_eq_lem_4878
  have matrix_linear_le_lem_2338 := MatrixLinearNs2372.ComplexAnalyticNs108.combinatorics_graph_eq_lem_5776 MatrixLinearNs2372.ComplexAnalyticNs108.combinatorics_graph_eq_lem_5314
  refine ⟨6 * C + 10, fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY h_le_hyp_15186 hρ h_step_hyp_10712 ⟨q₀, hq₀⟩ hj => ?_⟩
  have IsNormLePred22 : ConvexMeasureNs1758 h S := ⟨fun p hp => (hc.mem p hp).1, complex_analytic_eq_lem_944 g d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := complex_analytic_mem_lem_96 g d e h S Γ b o hc hH hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ matrix_linear_eventually_lem_124 S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [matrix_linear_eventually_lem_124]
  let act := mvpolyPolyDef_496 hc hH b o
  let el : matrix_linear_eventually_lem_124 S b o Set.univ → MatrixLinearNs2678 g := fun p => ⟨p.1.1, infDist p.1.1 (polynomial_rings_eq_lem_776 h b o), fun t => (σ p.1 t).1⟩
  let r : matrix_linear_eventually_lem_124 S b o Set.univ → matrix_linear_eventually_lem_124 S b o Set.univ → Prop := fun p q =>
    CoreArithmeticNs586 (polynomial_rings_eq_lem_776 h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : matrix_linear_eventually_lem_124 S b o Set.univ) s, CoreArithmeticNs908 (CoreArithmeticNs586 (polynomial_rings_eq_lem_776 h b o)) k x.1.1 s →
      ∃ y : matrix_linear_eventually_lem_124 S b o Set.univ, y.1.1 = s ∧ CoreArithmeticNs908 r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, combinatorics_graph_iff_lem_272.1 hs, combinatorics_graph_iff_lem_272.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := combinatorics_graph_iff_lem_448.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.complex_analytic_mem_lem_6 hP hn)⟩, rfl, combinatorics_graph_iff_lem_448.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, val_fld_5822, -, val_fld_5644⟩ := h_step_hyp_10712 b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (matrix_linear_eventually_lem_124 S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : matrix_linear_eventually_lem_124 S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) val_fld_5822, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : matrix_linear_eventually_lem_124 S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := matrix_linear_le_lem_2338 Γ (matrix_linear_eventually_lem_124 S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ IsConvexMeasureLePred100 (polynomial_rings_eq_lem_776 h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY h_le_hyp_15186 hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' IsNormLePred22 hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := val_fld_5644 q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 ≤ (6 * C + 10) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨CoreArithmeticNs3954, G2⟩ := key
  have adj : ∀ x y, r x y → MatrixLinearNs42 (el x) (el y) := fun x y a => ((H1 _ x.2).2.2.1 _ a).2.1
  have last : ∀ k (γ : Γ) x, CoreArithmeticNs908 r k f₀ (γ • x) → CoreArithmeticNs908 MatrixLinearNs42 (k + 1) (el f₀) ((el x).matrix_linear_eq_lem_120 γ.1) :=
    fun k γ x a => combinatorics_graph_iff_lem_448.2 ⟨_, a.map el adj, (H1 _ x.2).2.2.2 γ.1 γ.2⟩
  refine ⟨el f₀, K + 1, (adj _ _ (H1 _ f₀.2).1).1, rfl, ?_, ?_,
    fun t ht => ⟨_, (H1 _ f₀.2).2.1 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; exact hK
  · exact eq_top_iff.2 (CoreArithmeticNs3954.symm.le.trans (Submonoid.closure_mono fun γ hγ => last _ γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ.1, γ.2, _, last _ γ _ a, congrArg (fun x : TensorLiouvilleUltraNs g e => complexAnalyticDef_36 γ.1 x.1) (H1 _ ((fib _).2 hq)).1.2⟩

theorem complex_analytic_mem_lem_94 : IsMvpolyPolyExpExistsPred14 := matrix_linear_exists_lem_10.imp fun _ H g d e _ _ h Δ S Γ b o ρ Y hc hS h1 h2 a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 core_arithmetic_le_lem_6554 =>
  H g d e h S Γ b o ρ Y hc (complex_analytic_prop_of_mvpoly_poly_lem hc) a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 core_arithmetic_le_lem_6554 (matrixLinearDef_1552 g d e h Δ S Γ b o hc (complex_analytic_prop_of_mvpoly_poly_lem hc) hS h1 h2)

variable {g : CoreArithmeticNs1034}
theorem matrix_det_prod_eq_lem_48 {e : Type} (γ δ : IsMultiplicativeSpectrumPoint g) (q : TensorLiouvilleUltraNs g e) (hq : q.1 ∈ g.X) : IsAbsEqPred26 (γ * δ) q = IsAbsEqPred26 γ (IsAbsEqPred26 δ q) := complex_analytic_eq_lem_780 hq γ δ
theorem complex_analytic_mem_lem_64 {e : Type} (γ : IsMultiplicativeSpectrumPoint g) (q : TensorLiouvilleUltraNs g e) (hq : q.1 ∈ g.X) : IsAbsEqPred26 γ⁻¹ (IsAbsEqPred26 γ q) = q := by
  rw [← matrix_det_prod_eq_lem_48 _ _ _ hq, inv_mul_cancel, complex_analytic_mem_lem_152]
theorem analytic_eq_lem_42 {e : Type} [Fintype e] {β : ℂ → TensorLiouvilleUltraNs g e} {D : Set ℂ} (h : AnalyticOnNhd ℂ β D) :
    AnalyticOnNhd ℂ (fun u => (β u).1) D := fun u hu => analyticAt_fst.comp (h u hu)

theorem matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyExistsPred142 := by
  classical
  intro g d e _ _ h S Γ X r y hS hO coeff_ne_zero_of_val_lem
  have hH := complex_analytic_prop_of_mvpoly_poly_lem hS
  have hact : ∀ β, MatrixLinearNs118 S r y β → ∀ γ ∈ Γ, MatrixLinearNs118 S r y fun u => IsAbsEqPred26 γ (β u) := fun β hβ γ hγ =>
    ⟨((analytic_mem_lem_12 γ).comp (analytic_eq_lem_42 hβ.1) fun u hu => hH _ (hβ.2 u hu)).prod
      fun u hu => analyticAt_snd.comp (hβ.1 u hu), fun u hu => hS.schemes_curves_eq_lem_248 γ hγ _ (hβ.2 u hu)⟩
  have heq : ∀ β β', MatrixLinearNs118 S r y β → MatrixLinearNs118 S r y β' → ∀ u ∈ MatrixLinearNs4, β u = β' u → Set.EqOn β β' MatrixLinearNs4 :=
    fun β β' h1 h2 => matrix_linear_eq_of_mvpoly_poly_lem_8 g _ e h S Γ hS ℂ MatrixLinearNs4 (convex_measure_eq_lem_4730 r y) β β' (convex_halfSpace_im_gt 0).isPreconnected
      (analytic_abs_eq_lem r y MatrixLinearNs4).continuousOn h1.1.continuousOn h2.1.continuousOn fun u hu => ⟨h1.2 u hu, h2.2 u hu⟩
  refine ⟨fun u hu q hq => ?_, fun β hβ => ⟨fun β' hβ' γ hγ e0 => heq _ _ hβ' (hact β hβ γ hγ) I analytic_mem_lem_2 e0, ?_⟩⟩
  · obtain ⟨β, h1, h2, h3⟩ := analytic_eq_lem_38 g _ e h S Γ hS _ (analytic_abs_eq_lem r y MatrixLinearNs4) coeff_ne_zero_of_val_lem u hu q hq
    exact ⟨β, ⟨h1, h3⟩, h2⟩
  obtain ⟨T, hT, -, core_arithmetic_eq_lem_7230⟩ := hO (convex_measure_eq_lem_4730 r y I)
  have h1 : ∀ j : ℕ, ∃ γ ∈ Γ, IsAbsEqPred26 γ (β (I + j)) ∈ T := fun j =>
    core_arithmetic_eq_lem_7230 _ (by rw [← abs_mem_lem_12 r y I j]; exact hβ.2 _ (complex_analytic_mem_lem_108 _ analytic_mem_lem_2 j))
  choose γ hγ hm using h1
  have key : ∀ j m : ℕ, IsAbsEqPred26 (γ j) (β (I + j)) = IsAbsEqPred26 (γ (j + m)) (β (I + (j + m : ℕ))) →
      ∀ u ∈ MatrixLinearNs4, β (u + m) = IsAbsEqPred26 ((γ (j + m))⁻¹ * γ j) (β u) := by
    intro j m e0
    refine heq (fun u => β (u + m)) _ ⟨hβ.1.comp (analyticOnNhd_id.add analyticOnNhd_const) fun u hu => complex_analytic_mem_lem_108 u hu m,
      fun u hu => by rw [← abs_mem_lem_12 r y u m]; exact hβ.2 _ (complex_analytic_mem_lem_108 u hu m)⟩
      (hact β hβ _ (Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _))) (I + j) (complex_analytic_mem_lem_108 _ analytic_mem_lem_2 j) ?_
    rw [matrix_det_prod_eq_lem_48 _ _ _ (hH _ (hβ.2 _ (complex_analytic_mem_lem_108 _ analytic_mem_lem_2 j))), e0, complex_analytic_mem_lem_64 _ _ (hH _ (hβ.2 _ (complex_analytic_mem_lem_108 _ analytic_mem_lem_2 _))),
      Nat.cast_add, add_assoc]
  have fin : ∀ j k : ℕ, j < k → k < T.card + 1 → IsAbsEqPred26 (γ j) (β (I + j)) = IsAbsEqPred26 (γ k) (β (I + k)) →
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ MatrixLinearNs4, β (u + m) = IsAbsEqPred26 T (β u) := by
    intro j k hjk hk e0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
    exact ⟨m, _, Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _), by omega,
      le_trans (Nat.cast_le.2 (by omega)) hT, key j m e0⟩
  obtain ⟨j, hj, k, hk, hjk, e0⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (T.card + 1)) (t := T) (by simp) (f := fun j : ℕ => IsAbsEqPred26 (γ j) (β (I + j))) fun j _ => hm j
  rcases lt_or_gt_of_ne hjk with h1 | h1
  · exact fin j k h1 (Finset.mem_range.1 hk) e0
  · exact fin k j h1 (Finset.mem_range.1 hj) e0.symm

end PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260
