import Proofs.PolynomialRings.EffectiveAbcEnginePrimeZmodExists
import Proofs.ConvexMeasure.GPrimePrimeZmodStruct

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (CoreArithmeticNs2718 ConvexMeasureNs1122 ArtinGaloisNs2300 artinGaloisDef_1574 InjSurjStruct polynomial_rings_prop_of_mvpoly_poly_lem_412 absDef_456 abs_le_lem_2314)
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 (ConvexMeasureNs106 CoreArithmeticNs16 submoduleDef_258 wittDef_82 IsSubmoduleAbsLePred IsSubmoduleAbsLtPred2 submoduleDef_36 wittSubspaceDef_564 ev supp_iff_lem_50 supp_iff_lem_40 supp_iff_lem_16)

section Spaces
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem matrix_linear_le_lem_2072 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ < γ') :
    IsSubmoduleAbsLePred p dep (CoreArithmeticNs2718 p) ω γ ≤ IsSubmoduleAbsLtPred2 p dep (CoreArithmeticNs2718 p) ω γ' :=
  fun _ hQ => supp_iff_lem_40.2 fun a ha => lt_of_le_of_lt (supp_iff_lem_50.1 hQ a ha) h

private theorem matrix_linear_le_lem_932 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    IsSubmoduleAbsLtPred2 p dep (CoreArithmeticNs2718 p) ω γ ≤ IsSubmoduleAbsLtPred2 p dep (CoreArithmeticNs2718 p) ω γ' :=
  fun _ hQ => supp_iff_lem_40.2 fun a ha => lt_of_lt_of_le (supp_iff_lem_40.1 hQ a ha) h

private theorem matrix_linear_le_lem_1508 {y : MatrixLinearNs1650.WittSubspaceNs1048.ArtinGaloisNs1088 p ι (CoreArithmeticNs2718 p)} {ω : ι → ℝ} {θ θ' : ℝ}
    (h : θ' ≤ θ) :
    submoduleDef_36 dep (CoreArithmeticNs2718 p) y ω θ ≤ submoduleDef_36 dep (CoreArithmeticNs2718 p) y ω θ' :=
  fun _ hQ => supp_iff_lem_16.2 fun a ha => lt_of_le_of_lt h (supp_iff_lem_16.1 hQ a ha)

private theorem schemes_curves_eq_lem_1770 {n : ℕ} (h_lin_indep_not_hyp : ∀ l, dep l ≤ n) (z : ι → ℤ) :
    ev (CoreArithmeticNs2718 p) dep (wittDef_82 p (CoreArithmeticNs2718 p) fun l => (((z l : ZMod (p ^ n))).val : ℤ)) =
      ev (CoreArithmeticNs2718 p) dep (wittDef_82 p (CoreArithmeticNs2718 p) z) :=
  MatrixLinearNs1650.WittSubspaceNs1048.combinatorics_graph_eq_of_supp_zmod_lem_2 fun l =>
    MatrixLinearNs1650.WittSubspaceNs1048.witt_eq_lem_16 (G.ConvexMeasureFiniteNs.zmod_eq_lem_426 (h_lin_indep_not_hyp l) _)

private theorem abs_le_lem_836 [DecidableEq ι] (N N' : ℝ) :
    ∀ x : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι (ι → ℤ)), submoduleAbsPrimeDef p dep N N' x ≤ IsSubmoduleAbsLtPred2 p dep (CoreArithmeticNs2718 p) 1 N'
  | .atom (.t _ _ _) => inf_le_right
  | .atom (.c _ _) => inf_le_right
  | .sup x _ => inf_le_left.trans (abs_le_lem_836 N N' x)
  | .inf x y => sup_le (abs_le_lem_836 N N' x) (abs_le_lem_836 N N' y)
end Spaces

section CMFieldProperties
variable {ι : Type}

private theorem matrix_linear_eq_lem_4624 {V V' : Type} (e : ℝ) (g : V → V') (w : V) (ws : List V)
    (T : Finset ι) (c : ℝ) :
    ((convexMeasureDef_214 w ws T c).map (absDef_202 e)).map (G.absDef_576 g) =
      convexMeasureDef_214 (g w) (ws.map g) T ((1 - e) * c - e) := by
  induction ws with
  | nil => rfl
  | cons v ws ih =>
    simp only [convexMeasureDef_214, ArtinGaloisJoinNs.coreArithmeticDef_30, List.map_cons, List.foldr_cons] at ih ⊢
    exact congrArg (ArtinGaloisJoinNs.sup _) ih

private theorem matrix_linear_prop_lem_372 {V : Type} (e : ℝ) (g : V → ι → ℤ) {k : ℕ} {K : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)}
    (hK : K.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k)) : ((K.map (absDef_202 e)).map (G.absDef_576 g)).CoreArithmeticNs186 MatrixLinearNs106 := by
  have h : (K.map (absDef_202 e)).CoreArithmeticNs186 fun a => MatrixLinearNs106 (G.absDef_576 g a) :=
    ArtinGaloisJoinNs.CoreArithmeticNs186.polynomial_rings_eq_lem_4 (fun a ha => by
      cases a with
      | t z T θ => exact ha.1
      | c ω γ => exact ha.1) hK
  exact ArtinGaloisJoinNs.CoreArithmeticNs186.polynomial_rings_eq_lem_4 (fun _ ha => ha) h
end CMFieldProperties

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : Heights.SchemesCurvesNs758 W n} {κ : ℝ}
  {X : G.MatrixLinearNs1586 dep → MatrixLinearNs370.towerBound → ZMod (p ^ n)}

private theorem zmod_eq_lem_780 (d : ArtinGaloisNs2300 ζ κ (artinGaloisDef_1574 dep) X) (Y : MeasurableExpAbsStruct p W.M (artinGaloisDef_1574 dep) κ)
    (hY : Y.toCoreArithmeticNs1034 = d.polynomial_rings_eq_lem_2166) {s : CoreArithmeticNs3364} {P : ConvexMeasureNs1122} {σ : ℝ} (coeff_ne_zero_of_val_lem : Nonempty (G.WittSubspaceNs122 dep))
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {V : Type} (y : V → ι → ℤ)
    (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) :
    G.zmodDef_250 s ζ X σ y x =
      (x.map (G.absDef_576 fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))).eval (coreArithmeticDef_646 Y.toCoreArithmeticNs1034 P) := by
  unfold G.zmodDef_250
  rw [ArtinGaloisJoinNs.matrix_linear_eq_lem_13820, ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12, hY]
  congr 1
  funext a
  cases a with
  | t z T θ => exact G.convex_measure_eq_lem_5864.card_eq_of_zmod_lem_24 d coeff_ne_zero_of_val_lem hA hN hΔ _ T θ
  | c ω γ => exact G.convex_measure_eq_lem_5864.convex_measure_prop_lem_432 d coeff_ne_zero_of_val_lem hA hN hΔ ω γ
end Prime

theorem core_arithmetic_eq_lem_2428 : IsPolynomialRingsEqPred548 := by
  intro scale polynomial_rings_eq_lem_2166 IsMatrixLinearIffPred80 cells upper lower unit abs_le_lem_320 bound ι _ _ dep n c E coeff_ne_zero_of_val_lem h_lin_indep_not_hyp hc hE
  obtain ⟨polynomial_rings_eq_lem_5864, matrix_linear_eq_lem_5150, h_sum_hyp_258, h_step_hyp_11026⟩ := bound ι dep n c E (coreArithmeticDef_2584 (c * n))
    (Fintype.card (ConvexMeasureNs106 dep)) (coreArithmeticDef_2604 c n E) coeff_ne_zero_of_val_lem h_lin_indep_not_hyp hc hE rfl rfl rfl
  set b : ℝ := (Fintype.card (ConvexMeasureNs106 dep) : ℝ) with hb
  set a : ℝ := (coreArithmeticDef_2584 (c * n) : ℝ) with ha
  set F : ℝ := (coreArithmeticDef_2604 c n E : ℝ) with hF
  have h_nonempty_hyp_12 : Nonempty (G.WittSubspaceNs122 dep) := ⟨⟨(coeff_ne_zero_of_val_lem.some, 0), (h_lin_indep_not_hyp coeff_ne_zero_of_val_lem.some).1⟩⟩
  have hb1 : 1 ≤ Fintype.card (ConvexMeasureNs106 dep) := Fintype.card_pos_iff.2 h_nonempty_hyp_12
  have h_le_hyp_7696 : (1 : ℝ) ≤ b := by rw [hb]; exact_mod_cast hb1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (h_lin_indep_not_hyp coeff_ne_zero_of_val_lem.some).1.trans_le (h_lin_indep_not_hyp coeff_ne_zero_of_val_lem.some).2
  have val_fld_2596 : (4 : ℝ) ≤ E := by exact_mod_cast hE
  set e : ℝ := 1 / (E : ℝ) with he
  have he0 : 0 < e := by positivity
  have h_lt_hyp_2108 : e ≤ 1 / 4 := by rw [he]; exact one_div_le_one_div_of_le (by norm_num) val_fld_2596
  have h_le_hyp_11748 : (E : ℝ) = 1 / e := by rw [he, one_div_one_div]
  have hna : 0 < (n : ℝ) * a := by positivity
  let s : CoreArithmeticNs3364 := ⟨n * a, e / (2 * b), hna, by positivity⟩
  have hsN : s.N = e / (2 * b) / (n * a) := rfl
  have h_mem_hyp_4052 : b ≤ b ^ 3 := le_self_pow₀ h_le_hyp_7696 (by norm_num)
  have h_le_hyp_2868 : 3 ≤ (n : ℝ) * a := by nlinarith only [hn1, polynomial_rings_eq_lem_5864]
  have val_fld_1674 : (E : ℝ) ≤ (E : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have h_le_hyp_11656 : 0 ≤ b ^ 3 * ((n : ℝ) * a) * (E : ℝ) := by positivity
  have h_le_hyp_7922 : 5 * b ≤ F := by
    have h_norm_lt_hyp_22 : (16 : ℝ) ≤ (E : ℝ) ^ 2 := by nlinarith only [val_fld_2596]
    have h1 := mul_le_mul h_le_hyp_2868 h_norm_lt_hyp_22 (by norm_num) hna.le
    have hx := mul_le_mul h_mem_hyp_4052 h1 (by norm_num) (by positivity)
    linarith only [hx, h_step_hyp_11026, h_le_hyp_7696]
  have val_fld_1424 : 1 ≤ F := by linarith
  have h_step_hyp_25332 : 2 * b * (n * a) ≤ F * e := by
    rw [he, mul_one_div, le_div_iff₀ (by positivity)]
    have h_eq_hyp_6258 :=
      mul_le_mul_of_nonneg_left (mul_le_mul h_mem_hyp_4052 val_fld_1674 (by positivity) (by positivity)) hna.le
    have h0 : 0 ≤ (n : ℝ) * a * (b * E) := by positivity
    linarith only [h_eq_hyp_6258, h0, h_step_hyp_11026]
  refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
  · change (n : ℝ) * a ≤ F
    linarith only [h_step_hyp_25332, mul_nonneg hna.le (by linarith : 0 ≤ 2 * b - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ F) (by linarith : 0 ≤ 1 - e)]
  · change e / (2 * b) ≤ 1
    rw [div_le_one (by positivity)]
    linarith
  · change e / (2 * b) / (n * a) ≤ 1
    rw [div_le_one hna, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul h_le_hyp_2868 h_le_hyp_7696 zero_le_one hna.le, h_lt_hyp_2108]
  · change 1 ≤ F * (e / (2 * b) / (n * a))
    rw [← mul_div_assoc, ← mul_div_assoc, div_div, le_div_iff₀ (by positivity)]
    linarith
  intro p _ _ W ζ σ X V y k hk ex deriv_norm_eventually_lem hσ hp
  have hσ' : ((k : ℝ) + 1) * F ^ 2 ≤ σ := by rw [hF]; exact_mod_cast hσ
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_hyp_18 : (k : ℝ) * F * F ≤ σ := by linarith only [hσ', sq_nonneg F]
  have h_mem_hyp_2840 : F ≤ k * F * F := by
    have := mul_le_mul schemes_curves_mem_lem_272 (le_mul_of_one_le_left (by linarith) val_fld_1424 : F ≤ F * F) (by linarith)
      (by linarith)
    linarith only [this]
  have h_le_hyp_14210 : 5 ≤ σ := by linarith only [h_mem_hyp_2840, h_le_hyp_18, h_le_hyp_7922, h_le_hyp_7696]
  have h_le_hyp_11494 : 0 < σ := by linarith
  have h_eq_hyp_6426 : 320 * b ^ 3 * n * a / e ^ 2 ≤ σ := by
    have matrix_linear_eq_lem_6442 : e ^ 2 = 1 / (E : ℝ) ^ 2 := by rw [he, div_pow, one_pow]
    rw [matrix_linear_eq_lem_6442, div_div_eq_mul_div, div_one]
    linarith only [h_step_hyp_11026, h_mem_hyp_2840, h_le_hyp_18]
  have sizes : ConvexMeasureNs2232 (Fintype.card (ConvexMeasureNs106 dep)) n a e σ :=
    ⟨hb1, (h_lin_indep_not_hyp coeff_ne_zero_of_val_lem.some).1.trans_le (h_lin_indep_not_hyp coeff_ne_zero_of_val_lem.some).2, ⟨he0, h_lt_hyp_2108⟩, ⟨polynomial_rings_eq_lem_5864, matrix_linear_eq_lem_5150⟩, h_eq_hyp_6426⟩
  set P := IsMatrixCoeffMatrixEqZeroPred (Fintype.card (ConvexMeasureNs106 dep)) n a e σ with hP
  obtain ⟨h80, -, -, -, -, -, -, h_eq_hyp_4572⟩ := scale _ n a e σ P sizes rfl
  have h_le_hyp_4296 : (125 : ℝ) ≤ p := by
    have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) h_le_hyp_14210 3
    norm_num at h5
    linarith only [h5, hp]
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at h_le_hyp_4296
  have h_le_hyp_1278 : ∀ l, dep l ≤ n := fun l => (h_lin_indep_not_hyp l).2
  have lt : ∀ β : ConvexMeasureNs106 dep, artinGaloisDef_1574 dep β < n := fun β => lt_of_lt_of_le β.2 (h_lin_indep_not_hyp β.1.1).2
  obtain ⟨matrixLinearDef_486⟩ := ex.blocks (artinGaloisDef_1574 dep) X lt deriv_norm_eventually_lem
  let d : ArtinGaloisNs2300 ζ (σ ^ 2) (artinGaloisDef_1574 dep) X := ⟨ex, lt, deriv_norm_eventually_lem, matrixLinearDef_486⟩
  obtain ⟨Y, hY⟩ := polynomial_rings_eq_lem_2166 p W n ζ (σ ^ 2) (ConvexMeasureNs106 dep) (artinGaloisDef_1574 dep) X d
  obtain ⟨mvpolyPolyDef_574, h_step_hyp_22396⟩ := d.convex_measure_eventually_lem_110 hp2
  obtain ⟨D, ⟨wd⟩, hD⟩ :=
    (h_step_hyp_22396.and (IsMatrixLinearIffPred80 p (ConvexMeasureNs106 dep) (artinGaloisDef_1574 dep) W.M (σ ^ 2) Y.toCoreArithmeticNs1034 P mvpolyPolyDef_574 (1 / (4 * σ))
      (by positivity))).exists
  obtain ⟨M⟩ := hD (by rw [hY]; exact wd)
  obtain ⟨π, coreArithmeticDef_660, hdist, hcell⟩ := cells p ι dep
  have h_le_hyp_5508 : 0 ≤ P.R + P.Δ := by
    have hR : P.R = σ ^ 2 := rfl
    rw [hR]
    linarith only [sq_nonneg σ, h80, h_le_hyp_7696]
  obtain ⟨Z⟩ := hcell W.M (σ ^ 2) Y.toCoreArithmeticNs1034 P D (1 / (4 * σ)) h_le_hyp_5508 (h_eq_hyp_4572.trans_le hp) M
  let S : PrimeStruct122 p dep n a e σ := ⟨h_lin_indep_not_hyp, sizes, hp, W.M, Y, coreArithmeticDef_660, ⟨π, hdist⟩, Z⟩
  have h_step_hyp_15192 : P.A = s.A * σ := rfl
  have hPN : P.N = s.N * σ := rfl
  have h_step_hyp_25468 : P.Δ = s.ε * P.N := rfl
  have h_lt_hyp_938 : 0 < P.N := by rw [hPN]; exact mul_pos s.convex_measure_le_lem_744 h_le_hyp_11494
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := zmod_eq_lem_780 d Y hY h_nonempty_hyp_12 h_step_hyp_15192 hPN h_step_hyp_25468 y
  have hF0 : 0 ≤ F := by linarith
  refine ⟨fun _ _ => mul_nonneg hF0 (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _), fun _ _ _ => ?_,
    fun _ _ _ => ?_, ?_, ?_⟩
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (ConvexMeasureNs2062.convex_measure_le_lem_2974 _ _ _) hF0
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (ConvexMeasureNs2062.core_arithmetic_le_lem_3182 _ _ _) hF0
  · intro z w ws T T' a' c' hT hTT' hyp
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_lem_4624]
    have key := upper p ι dep n a e σ S (fun l => (((y z l : ZMod (p ^ n))).val : ℤ))
      (fun l => (((y w l : ZMod (p ^ n))).val : ℤ))
      (ws.map fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))
      T T' ((1 - e) * (c' - a') - e) ((1 - e) * a' - e) hT hTT' (fun Q hQ core_arithmetic_eq_lem_15176 => ?_)
    · rw [show (1 - e) * (c' - a') - e + ((1 - e) * a' - e) + e = (1 - e) * c' - e by ring] at key
      calc F * ConvexMeasureNs2062.rel _ _ ≤ F * (5 * b / σ) := mul_le_mul_of_nonneg_left key hF0
        _ ≤ 1 / k := by
          rw [mul_div_assoc', div_le_div_iff₀ h_le_hyp_11494 (by positivity)]
          have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_hyp_7922 hF0)
            (by linarith : (0 : ℝ) ≤ k)
          linarith only [h5, h_le_hyp_18]
    · have hQ' : Q ∈ IsSubmoduleAbsLtPred2 p dep (CoreArithmeticNs2718 p) 1 ((1 + 3 * e) * ((1 - e) * (s.N * σ))) := by
        refine matrix_linear_le_lem_932 ?_ hQ
        rw [← hPN]
        linarith only [mul_nonneg (mul_nonneg he0.le h_lt_hyp_938.le) (by linarith : 0 ≤ 1 - 3 * e)]
      have h0 := hyp Q hQ' fun v hv' => by
        refine matrix_linear_le_lem_1508 (θ := ((1 - e) * (c' - a') - e) * P.N) ?_ ?_
        · rw [← hPN]
          linarith only [mul_nonneg (mul_nonneg he0.le h_lt_hyp_938.le) (by linarith : 0 ≤ 1 - 2 * e)]
        · rw [G.convex_measure_eq_lem_5864.zmod_eq_lem_72 h_le_hyp_1278]
          refine core_arithmetic_eq_lem_15176 _ ?_
          rcases List.mem_cons.1 hv' with rfl | h
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem h)
      rw [← schemes_curves_eq_lem_1770 h_le_hyp_1278] at h0
      exact h0
  · intro z T a' K Q hT ha' hK hwK hQ hA
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12]
    have hx : e ≤ (1 - e) * a' - e := by
      linarith only [mul_nonneg (by linarith : 0 ≤ 1 - e) (by linarith : 0 ≤ a' - 3 * e),
        mul_nonneg he0.le (by linarith : 0 ≤ 1 - 3 * e)]
    have key := lower p ι dep n a e σ S (fun l => (((y z l : ZMod (p ^ n))).val : ℤ)) T
      ((1 - e) * a' - e)
      ((K.map (absDef_202 e)).map (G.absDef_576 fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))) hT hx
      (matrix_linear_prop_lem_372 e _ hK) (fun G' hG' => ?_)
    · set K' := (K.map (absDef_202 e)).map (G.absDef_576 fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))
        with hK'
      have hw : (absDef_456 K' : ℝ) ≤ k := by
        rw [hK', abs_le_lem_2314, abs_le_lem_2314]
        exact_mod_cast hwK
      have h_sum_hyp_8 : F * ((absDef_456 K' + 1) * (5 * b / σ)) ≤ 1 := by
        rw [← mul_div_assoc, mul_div_assoc', div_le_one h_le_hyp_11494]
        have h1 : ((absDef_456 K' : ℝ) + 1) * (5 * b) ≤ ((k : ℝ) + 1) * F :=
          mul_le_mul (by linarith) h_le_hyp_7922 (by positivity) (by positivity)
        linarith only [mul_le_mul_of_nonneg_left h1 hF0, hσ']
      calc (1 : ℝ) ≤ F * expCardProdDef dep n a e - F * ((absDef_456 K' + 1) * (5 * b / σ)) := by linarith
        _ = F * (expCardProdDef dep n a e - (absDef_456 K' + 1) * (5 * b / σ)) := by ring
        _ ≤ F * ConvexMeasureNs2062.rel _ _ := mul_le_mul_of_nonneg_left key hF0
    · have hQ' :
          ev (CoreArithmeticNs2718 p) dep (wittDef_82 p (CoreArithmeticNs2718 p) fun l => (((y z l : ZMod (p ^ n))).val : ℤ)) Q ≠ 0 := by
        rw [schemes_curves_eq_lem_1770 h_le_hyp_1278]
        exact hQ
      obtain ⟨H, hH, hGH⟩ := unit p ι dep _ Q G' (2 * e * P.N) hQ'
      obtain ⟨h, hmem⟩ := hA H (matrix_linear_le_lem_2072 (by
        rw [← hPN]
        linarith only [mul_pos (mul_pos he0 h_lt_hyp_938) (show 0 < 1 - 3 * e by linarith)]) hH)
      have hFH := abs_le_lem_320 p ι V dep (s.N * σ) e y
        (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) K
        (fun v l => (G.ConvexMeasureFiniteNs.zmod_eq_lem_426 (h_lin_indep_not_hyp l).2 _).symm) ⟨Q * H, h⟩ hmem
      rw [show G' = Q * H + (G' - Q * H) by ring]
      exact Submodule.add_mem_sup hFH ⟨hGH, Submodule.sub_mem _ hG' (abs_le_lem_836 _ _ _ hFH)⟩

end Arithmetic2.EffectiveAbcEngine
