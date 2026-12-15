import Proofs.MatrixLinear.MatrixLinearNs2068CoreArithmeticEq
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826
open Matrix Complex Filter Topology MatrixLinearNs636 MatrixLinearNs1556
open PureShimura.CombinatoricsGraphNs1064.P (CoreArithmeticNs3660 schemesCurvesDef_654 core_arithmetic_eq_lem_24950 core_arithmetic_eq_lem_248 polynomial_rings_mem_lem_578 core_arithmetic_mem_lem_812)
open ComplexAnalyticNs6.WittSubspaceNs1056 (combinatorics_graph_le_lem_676)
open CombinatoricsGraphNs1064 (IsAbsPropPred2)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs1220 (matrix_linear_eq_lem_4650 matrix_linear_eq_lem_10238 mvpoly_poly_eq_zero_lem_236 core_arithmetic_exists_lem_526)
def IsCoreArithmeticExistsPred406 : Prop := ∀ (D : PolynomialRingsNs280) (K : CoreArithmeticNs812 D), ∃ (C : D.LinearRecurrenceNs6) (w : ℕ → ℕ), (∀ M, 0 < M → 3 ∣ M → w 3 ∣ w M ∧ ComplexAnalyticNs18 M (w M) (C.θ M)) ∧
  ∀ σ y y' u, C.SchemesCurvesNs244 σ y y' u → σ (C.ζ 3) = C.ζ 3 ∧ ∃ c : CoreArithmeticNs3204 D, c.σ = σ ∧ c.y = y ∧ c.y' = y' ∧ K.CombinatoricsGraphNs80 c (w 3) (C.θ 3) (C.θ 3)
namespace MatrixLinearNs2068
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} {Y : PolynomialRingsNs2078 D} {N w : ℕ} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {c d : CoreArithmeticNs3204 D} {f g : IsMatrixDetPrimeExistsPred2 D} {ζ : ℂ} {e : CoreArithmeticNs1920 D.n ℝ}
  {u v : ℕ → CoreArithmeticNs1920 D.n ℤ} (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (artinGaloisDef_132 : IsArtinGaloisEqPred1432) (det_deriv_eq_lem_6 : IsBijIffPred) (it : IsDiffAnalyticSubmoduleNeZeroPred) (polynomialRingsDef_692 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (c2 : F.ArtinGaloisNs674) (un : MatrixStruct100) (primeDef_258 : AbelianHeightsNs16.IsMatrixLinearLtPred70)
theorem polynomial_rings_eq_lem_3516 (Y : PolynomialRingsNs2078 D) : ComplexAnalyticNs18 3 (Y.w 3) (Y.η 3) := (Y.bs 3 three_pos dvd_rfl).2.1
theorem core_arithmetic_eq_lem_320 {κ : Type} {a b : κ → ℂ} : ConvexMeasureNs1122 a b → ConvexMeasureNs1122 b a := fun ⟨s, h, e⟩ => ⟨s⁻¹, inv_ne_zero h, by rw [e, inv_smul_smul₀ h]⟩
theorem core_arithmetic_exists_lem_256 {κ : Type} {a b c : κ → ℂ} : ConvexMeasureNs1122 a b → ConvexMeasureNs1122 b c → ConvexMeasureNs1122 a c := fun ⟨s, h, e⟩ ⟨t, h', e'⟩ =>
  ⟨t * s, mul_ne_zero h' h, by rw [e', e, mul_smul]⟩
include det_deriv_eq_lem_6
include it in
theorem move (mvpoly_poly_le_of_submodule_lem : IsPolynomialRingsExistsPred372) (poly_prop_of_coeff_lem_4 : IsMatrixLinearExistsPred546) (j : K.CombinatoricsGraphNs80 c (Y.w 3) (Y.η 3) (Y.η 3)) (T : WittSubspaceNs134 c.σ (K.CombinatoricsGraphNs80 · (Y.w 3) (Y.η 3) (Y.η 3))) {ι : Type}
    [Fintype ι] (w : ι → ℕ) (F F' : ι → IsMatrixDetPrimeExistsPred2 D) (h : ∀ i, Y.w 3 ∣ w i ∧ F i ∈ D.IsNormAbsExistsPred8 ∧ PolynomialRingsNs2058 D (w i) (F' i) ∧ K.J c (w i) (F i) (F' i))
    (hx : x ∈ D.X) : ∃ d : CoreArithmeticNs3204 D, d.σ = c.σ ∧ d.y = x ∧ K.CombinatoricsGraphNs80 d (Y.w 3) (Y.η 3) (Y.η 3) ∧ ∀ i, K.J d (w i) (F i) (F' i) := by
  choose n hn using fun i => (h i).1
  obtain rfl : w = fun i => Y.w 3 * n i := funext hn
  obtain ⟨b, mvpoly_poly_eq_lem_1986, -, h_mvpoly_poly_hyp_104, -, -, i⟩ := (det_deriv_eq_lem_6 D K c).2.2.2.2.2.2.1
  obtain ⟨G, g1, g2⟩ := mvpoly_poly_le_of_submodule_lem D K _ _ _ (polynomial_rings_eq_lem_3516 Y) b _ D.X ι n F' MatrixLinearNs1220.polynomial_rings_ne_zero_lem_456 (poly_prop_of_coeff_lem_4 D x hx).2.1 (fun x m => by
    obtain ⟨a, a1, a2, a3⟩ := (T x m).1
    obtain ⟨a', polynomial_rings_le_lem_1128, -, polynomial_rings_le_lem_1056, -, -, polynomial_rings_exists_lem_148⟩ := (det_deriv_eq_lem_6 D K a).2.2.2.2.2.2.1
    exact ⟨a', by rw [polynomial_rings_le_lem_1128, a1, mvpoly_poly_eq_lem_1986], polynomial_rings_le_lem_1056.trans a2, fun l => (polynomial_rings_exists_lem_148 _ _ _).1 (a3 l)⟩) b.ok.2.1 (fun l => (i _ _ _).1 (j l)) fun l => (h l).2.2.1
  obtain ⟨a, ⟨a1, a2, a3⟩, polynomial_rings_le_lem_1128⟩ := g2 x hx
  obtain ⟨d, d1, d2, -, -, -, d3⟩ := (det_deriv_eq_lem_6 D K a).2.2.2.2.2.2.1
  refine ⟨d, by rw [d1, a1, mvpoly_poly_eq_lem_1986]; rfl, d2.trans a2, fun l => (d3 _ _ _).1 (a3 l), fun l => matrix_linear_eq_lem_4650 det_deriv_eq_lem_6 ((d3 _ _ _).1 (polynomial_rings_le_lem_1128 l))
    ((it D _).2.2 _ _ MatrixLinearNs1220.polynomial_rings_ne_zero_lem_456 isPreconnected_connectedComponentIn (fun y m => ⟨(g2 y m).elim fun _ k => k.1.2.1 ▸ CoreArithmeticNs2178.artin_galois_prop_lem_1672 det_deriv_eq_lem_6 (k.2 l),
      (it D _).1.1 (h l).2.1.1 y m⟩) _ b.ok.2.1 ((CoreArithmeticNs2178.cont_eq_zero_lem det_deriv_eq_lem_6 (g1 l)).1 ((i _ _ _).1 (h l).2.2.2))) fun _ _ => rfl⟩
theorem core_arithmetic_exists_lem_32 (a : K.CombinatoricsGraphNs80 c (Y.w 3) (Y.η 3) (Y.η 3)) (hx : x ∈ D.X) (b : ConvexMeasureNs1122 (Y.η 3 x) (c.σ ∘ Y.η 3 c.y)) : ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, c.y' = arithmeticAction δ x :=
  (polynomial_rings_eq_lem_3516 Y).1.elim fun _ k => (k.1.sep _ hx _ c.ok.2.1).1 (core_arithmetic_exists_lem_256 b (core_arithmetic_eq_lem_320 (mvpoly_poly_eq_zero_lem_236 det_deriv_eq_lem_6 a)))
include cn c2
include un in
theorem statement_type_bridge (he : IsSubmoduleEqZeroPred6 D e) (a : K.CombinatoricsGraphNs80 c (Y.w 3) (Y.η 3) (Y.η 3)) (b : K.CombinatoricsGraphNs80 d (Y.w 3) (Y.η 3) (Y.η 3)) (e1 : d.σ = c.σ) (e2 : d.y = c.y)
    (matrix_linear_eq_lem_9940 : d.y' = c.y') (k : Y.w 3 ∣ w) (h : K.J d w f g) : K.J c w f g := by
  obtain ⟨j, rfl⟩ := k
  obtain ⟨-, β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -, polynomial_rings_exists_lem_690⟩ := un D K _ _ _ (polynomial_rings_eq_lem_3516 Y) e c d _ he a e1 matrix_linear_eq_lem_9940 b
  obtain rfl := ncard_supp_eq_zero_of_lin_indep_lem c2 mvpoly_poly_eq_lem_1986 c.ok.1 (polynomial_rings_eq_lem_4406.symm.trans e2)
  exact matrix_linear_eq_lem_4650 det_deriv_eq_lem_6 ((polynomial_rings_exists_lem_690 j f g).1 h) (fun x m => by rw [MatrixLinearNs826.K.matrix_eq_lem_332, L.matrix_eq_lem_1670, MatrixLinearNs826.K.ideal_iff_lem_122 cn m]) fun _ _ => rfl
include it polynomialRingsDef_692
theorem schemes_curves_eq_lem_2204 (MatrixLinearNs996 : 0 < N) (MatrixLinearNs1366 : 3 ∣ N) (h : MatrixLinearNs2044 K Y ζ d v) {A γ β} (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (m' : β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (a : SchemesCurvesNs116 K Y d N 1 1 A 1)
    (b : SchemesCurvesNs116 K Y d N 1 γ A β) : matrixMatrixDef_106 (ZMod N) (v N) * matrixMatrixDef_106 (ZMod N) γ.1 = matrixMatrixDef_106 (ZMod N) β.1 * matrixMatrixDef_106 (ZMod N) (v N) := by
  obtain ⟨A', l, -⟩ := h.abs_exists_lem_148 N MatrixLinearNs996 MatrixLinearNs1366
  obtain ⟨β₁, p1, p2⟩ := l 1 (one_mem _)
  obtain rfl := propIndicator cn MatrixLinearNs996 MatrixLinearNs1366 (one_mem _) (a.r det_deriv_eq_lem_6 it polynomialRingsDef_692 MatrixLinearNs996 MatrixLinearNs1366 (one_mem _) (one_mem _) (p2.mvpoly_poly_eq_lem cn det_deriv_eq_lem_6 MatrixLinearNs996 MatrixLinearNs1366 (det_eq_lem_154 (h.wr N MatrixLinearNs996).1) p1))
  obtain ⟨β', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := l γ m
  rw [core_arithmetic_exists_lem_182.1, sum_exists_lem_6 cn c2 MatrixLinearNs996 MatrixLinearNs1366 m' witt_subspace_eq_lem_336 d.ok.1 (b.det cn det_deriv_eq_lem_6 it polynomialRingsDef_692 MatrixLinearNs996 MatrixLinearNs1366 m) (b.r det_deriv_eq_lem_6 it polynomialRingsDef_692 MatrixLinearNs996 MatrixLinearNs1366 m' witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182.2 _ d.ok.1)]
include primeDef_258
theorem tot_deg_le_lem_164 (el : IsAbsExistsPred82) (convexMeasureDef_662 : IsSchemesCurvesExistsPred116) (hk : IsPolynomialRingsIffPred40) (mk : PolynomialRingsNs526) (he : IsSubmoduleEqZeroPred6 D e) : ∃ N₀, 0 < N₀ ∧ ∀ M (c : CoreArithmeticNs3204 D), 0 < M → 3 ∣ M → c.σ ζ = ζ →
    (∀ i j, c.σ (e i j) = e i j) → WittSubspaceNs134 c.σ (K.CombinatoricsGraphNs80 · (Y.w 3) (Y.η 3) (Y.η 3)) → ArtinGaloisNs636 K Y (N₀ * M) c → ∃ u, MatrixLinearNs2044 K Y ζ c u ∧ MatrixLinearNs774 M (u M) 1 := by
  obtain ⟨N₀, MatrixLinearNs996, H⟩ := mk D e he
  refine ⟨N₀, MatrixLinearNs996, fun M c M0 LinearRecurrenceNs110 z s T G => ?_⟩
  obtain ⟨ν, t, hν⟩ := hk D K _ _ _ (polynomial_rings_eq_lem_3516 Y) e c he s G.1 T
  have nu : ∀ N, 0 < N → 3 ∣ N → ∀ f f', PolynomialRingsNs2058 D (Y.w N) f → D.ArtinGaloisNs1316 N (Y.w N) f' → K.J c (Y.w N) f f' → ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ β,
      ν N (submoduleDef_162 γ) = submoduleDef_162 β → K.J c (Y.w N) (CombinatoricsGraphNs1064.idealIdealDef D γ (Y.w N) f) (CombinatoricsGraphNs1064.idealIdealDef D β (Y.w N) f') := fun N a b f f' => by
    obtain ⟨j, k⟩ := (Y.bs N a b).1
    rw [k]
    intro p q r γ m β i
    have := hν N j f f' _ a b ((el D).2.2.1 γ m) p q r
    rwa [i, MatrixLinearNs1220.matrix_exists_lem_174, MatrixLinearNs1220.matrix_exists_lem_174] at this
  have mvpoly_poly_eq_lem_1152 : ∀ N, 0 < N → 3 ∣ N → ∀ A B, SchemesCurvesNs116 K Y c N A 1 B 1 → ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ν N (submoduleDef_162 γ) = submoduleDef_162 β → SchemesCurvesNs116 K Y c N A γ B β :=
    fun N a b A B p γ m β m' i l => matrix_linear_eq_lem_4650 det_deriv_eq_lem_6 (nu N a b _ _ (MatrixLinearNs1220.artinGaloisDef_56 cn polynomialRingsDef_692 primeDef_258 a (polynomial_rings_iff_lem_218 polynomialRingsDef_692 a b (one_mem _) A l) m).2
      (polynomial_rings_iff_lem_218 polynomialRingsDef_692 a b (one_mem _) B l) (p l) γ m β i) (fun x q => by rw [matrix_linear_eq_lem_446 cn m q, one_mul]) fun x q => by rw [matrix_linear_eq_lem_446 cn m' q, one_mul]
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := H M ν M0 LinearRecurrenceNs110 t fun γ m => by
    have a := mul_pos MatrixLinearNs996 M0
    have b := LinearRecurrenceNs110.mul_left N₀
    obtain ⟨τ, h_lt_hyp_930, p⟩ := G.2 _ b dvd_rfl
    have q : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, SchemesCurvesNs116 K Y c (N₀ * M) 1 γ (τ • 1) γ := fun γ m l =>
      matrix_linear_eq_lem_4650 det_deriv_eq_lem_6 (p γ m l) (fun x _ => by rw [one_mulVec]; rfl) fun x _ => by rw [smul_mulVec, one_mulVec]; rfl
    obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (t.int _ a b γ m).1
    have := sum_exists_lem_6 cn c2 a b m mvpoly_poly_eq_lem_1986 c.ok.1 ((q γ m).det cn det_deriv_eq_lem_6 it polynomialRingsDef_692 a b m)
      ((q γ m).r det_deriv_eq_lem_6 it polynomialRingsDef_692 a b m mvpoly_poly_eq_lem_1986 (mvpoly_poly_eq_lem_1152 _ a b _ _ (q 1 (one_mem _)) γ m β mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406) _ c.ok.1)
    exact ⟨β * γ⁻¹, artin_galois_le_lem_2804 (mul_mem mvpoly_poly_eq_lem_1986 (inv_mem m)) (by
      rw [Units.val_mul, map_mul, ← this, ← map_mul, Units.mul_inv, map_one]), by rw [inv_mul_cancel_right, polynomial_rings_eq_lem_4406]⟩
  have wr : ∀ N, 0 < N → ArtinGaloisNs2734 (matrixMatrixDef_106 (ZMod N) (u N)) := fun N a => zmod_iff_lem_66.2 ⟨(wittMvpolyPolyDef_84 N a).2.1.elim fun v k =>
    (isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse ((map_mul _ _ _).symm.trans ((matrix_zmod_iff_lem_18.1 k).trans (map_one _)))), (wittMvpolyPolyDef_84 N a).1⟩
  refine ⟨u, ⟨z, G.1, matrix_zmod_iff_lem_18.2 ((matrix_zmod_iff_lem_18.1 (core_arithmetic_eq_lem_20322 3 M M0 LinearRecurrenceNs110)).trans (ideal_prime_eq_zero_lem LinearRecurrenceNs110 (matrix_zmod_iff_lem_18.1 u1))), core_arithmetic_eq_lem_20322, wr, fun N a b => ?_⟩, u1⟩
  have cg : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ β, ν N (submoduleDef_162 γ) = submoduleDef_162 β → matrixMatrixDef_106 (ZMod N) (u N) * matrixMatrixDef_106 (ZMod N) γ.1 = matrixMatrixDef_106 (ZMod N) β.1 * matrixMatrixDef_106 (ZMod N) (u N) := fun γ m β i => by
    rw [← map_mul, ← map_mul]; exact matrix_zmod_iff_lem_18.1 ((wittMvpolyPolyDef_84 N a).2.2 γ m β b i)
  have linear_recurrence_eq_lem_96 := (Y.bs N a b).2.1.2.2.1
  have : ∀ i, ∃ F, D.ArtinGaloisNs1316 N (Y.w N) F ∧ K.J c (Y.w N) F (Y.η N · i) := fun i => by
    obtain ⟨j, k⟩ := (Y.bs N a b).1
    have := (convexMeasureDef_662 D K _ _ _ (polynomial_rings_eq_lem_3516 Y) e c he s G.1 T).1 j (Y.η N · i)
    rw [← k] at this
    obtain ⟨F, p, q⟩ := (this (MatrixLinearNs1220.artinGaloisDef_56 cn polynomialRingsDef_692 primeDef_258 a (linear_recurrence_eq_lem_96 i) (one_mem _)).2).2
    refine ⟨F, ⟨p.1, fun γ m y hy => ?_⟩, q⟩
    have abelian_heights_eq_lem_2914 := core_arithmetic_le_lem_6248 b m
    obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (t.int N a b γ abelian_heights_eq_lem_2914).1
    have := tac_step_26 it p.1 (((polynomialRingsDef_692 D).2.2 γ _ _ (combinatorics_graph_le_lem_676 m)).1 p.1) c.ok.1 ((Ab.core_arithmetic_iff_lem_472 K det_deriv_eq_lem_6 q).1 (matrix_linear_eq_lem_4650 det_deriv_eq_lem_6 (nu N a b _ _ p (linear_recurrence_eq_lem_96 i) q γ abelian_heights_eq_lem_2914 β polynomial_rings_eq_lem_4406)
      (fun _ _ => rfl) fun x r => core_arithmetic_exists_lem_526 cn (linear_recurrence_eq_lem_96 i) (artin_galois_le_lem_2804 mvpoly_poly_eq_lem_1986 ((det_eq_lem_154 (wr N a).1).mul_right_cancel (by
        rw [← cg γ abelian_heights_eq_lem_2914 β polynomial_rings_eq_lem_4406, core_arithmetic_mem_lem_1012 m, mul_one, one_mul]))) r)) y hy
    rw [this]; exact (mul_div_cancel₀ _ (pow_ne_zero _ (schemesCurvesDef_654 cn (combinatorics_graph_le_lem_676 m) hy).1)).symm
  choose F f1 f2 using this
  obtain ⟨A, hA⟩ := matrixDef a b f1
  have p : SchemesCurvesNs116 K Y c N A 1 1 1 := fun l => matrix_linear_eq_lem_4650 det_deriv_eq_lem_6 (f2 l) (fun x q => by rw [zmod_mem_lem_6 cn a b (one_mem _) q, hA x q])
    fun x q => by rw [zmod_mem_lem_6 cn a b (one_mem _) q, one_mulVec]
  have q := mvpoly_poly_eq_lem_1152 N a b _ _ ((p.matrix_linear_eq_lem_7476 cn det_deriv_eq_lem_6 it polynomialRingsDef_692 a b (one_mem _)).2 _ _ p)
  refine ⟨_, fun γ m => (t.int N a b γ m).1.imp fun β r => ⟨r.1, cg γ m β r.2, q γ m β r.1 r.2⟩, fun β m => ?_⟩
  obtain ⟨γ, g1, δ, g2, coreArithmeticDef_2204⟩ := (t.int N a b β m).2
  have r : matrixMatrixDef_106 (ZMod N) (δ * β).1 = matrixMatrixDef_106 (ZMod N) β.1 := by rw [Units.val_mul, map_mul, core_arithmetic_mem_lem_1012 g2, one_mul]
  have m' := mul_mem (core_arithmetic_le_lem_6248 b g2) m
  exact ⟨γ, g1, r ▸ cg γ g1 _ coreArithmeticDef_2204, fun l => matrix_linear_eq_lem_4650 det_deriv_eq_lem_6 (q γ g1 _ m' coreArithmeticDef_2204 l) (fun _ _ => rfl) fun x hx => by rw [matrix_linear_mem_of_zmod_lem_8 cn a b m' m r hx]⟩

include artinGaloisDef_132 un
theorem core_arithmetic_prop_lem_3834 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (IsMvpolyPolyCardExistsPred10 : MatrixLinearNs2868.IsTensorLiouvilleExistsPred64) (tensor_liouville_eq_lem : MatrixLinearNs1772) (matrix_linear_eq_lem_10350 : IsPolynomialRingsEventuallyPred8) (el : IsAbsExistsPred82) (mvpoly_poly_le_of_submodule_lem : IsPolynomialRingsExistsPred372) (poly_prop_of_coeff_lem_4 : IsMatrixLinearExistsPred546) (nm : MatrixLinearNs2598) (val_lt_lem_128 : IsComplexAnalyticExistsPred68) (convexMeasureDef_662 : IsSchemesCurvesExistsPred116)
    (hk : IsPolynomialRingsIffPred40) (mk : PolynomialRingsNs526) : IsCoreArithmeticExistsPred406 := fun D K => by
  obtain ⟨Y⟩ := nm D
  obtain ⟨e, he, matrix_linear_eq_lem_13958, -⟩ := tensor_liouville_eq_lem D
  obtain ⟨N₁, ι, _, γ, n1, h_mem_hyp_2934, submoduleDef_248⟩ := matrix_linear_iff_lem_946 core_arithmetic_le_lem_6338 IsMvpolyPolyCardExistsPred10 tensor_liouville_eq_lem matrix_linear_eq_lem_10350 D
  choose N₀ n0 X using fun ζ => tot_deg_le_lem_164 (K := K) (Y := Y) (ζ := ζ) cn det_deriv_eq_lem_6 it polynomialRingsDef_692 c2 primeDef_258 el convexMeasureDef_662 hk mk he
  choose! ξ h_eq_hyp_4026 h_step_hyp_150 using val_lt_lem_128 D K Y
  obtain ⟨h_step_hyp_47706, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := deriv_val_exists_of_mvpoly_poly_lem (insert (ξ (N₀ 0 * 3)) (Set.range fun p : Fin D.n × Fin D.n => (e p.1 p.2 : ℂ)))
    ((Set.finite_range _).insert _) (by
      rintro _ (rfl | ⟨p, rfl⟩)
      exacts [h_eq_hyp_4026 _ (mul_pos (n0 0) three_pos), (matrix_linear_eq_lem_13958 _ _).algebraMap])
  have hz : ∀ M, ∃ ζ, (M = 3 → ζ = h_step_hyp_47706) ∧ (0 < M → IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → σ h_step_hyp_47706 = h_step_hyp_47706 ∧ σ (ξ (N₀ 0 * M)) = ξ (N₀ 0 * M)) :=
    fun M => by
      by_cases h : M = 3
      · exact ⟨h_step_hyp_47706, fun _ => rfl, fun _ => ⟨matrix_linear_mem_lem_1776, fun σ k => ⟨k, h ▸ matrix_linear_ne_zero_lem_38 σ k _ (.inl rfl)⟩⟩⟩
      rcases M.eq_zero_or_pos with rfl | M0
      · exact ⟨0, fun k => absurd k h, fun k => absurd k (lt_irrefl 0)⟩
      obtain ⟨ζ, a, b⟩ := deriv_val_exists_of_mvpoly_poly_lem {h_step_hyp_47706, ξ (N₀ 0 * M)} (Set.toFinite _) (by
        rintro _ (rfl | rfl)
        exacts [matrix_linear_mem_lem_1776, h_eq_hyp_4026 _ (mul_pos (n0 0) M0)])
      exact ⟨ζ, fun k => absurd k h, fun _ => ⟨a, fun σ k => ⟨b σ k _ (.inl rfl), b σ k _ (.inr rfl)⟩⟩⟩
  choose ζ matrix_linear_mem_lem_616 polynomialRingsDef_754 using hz
  obtain rfl := matrix_linear_mem_lem_616 3 rfl
  have tt : ∀ {σ N}, WittSubspaceNs134 σ (ArtinGaloisNs636 K Y N) → WittSubspaceNs134 σ (K.CombinatoricsGraphNs80 · (Y.w 3) (Y.η 3) (Y.η 3)) := fun T y m =>
    ⟨(T y m).1.imp fun _ k => ⟨k.1, k.2.1, k.2.2.1⟩, (T y m).2.imp fun _ k => ⟨k.1, k.2.1, k.2.2.1⟩⟩
  have IsArtinGaloisExistsPred496 : ∀ M (σ : ℂ ≃+* ℂ), 0 < M → 3 ∣ M → σ (ζ M) = ζ M → ∀ y ∈ D.X, ∃ c u, c.σ = σ ∧ c.y = y ∧ MatrixLinearNs2044 K Y (ζ 3) c u ∧ MatrixLinearNs774 M (u M) 1 ∧
      ConvexMeasureNs1122 (σ ∘ Y.η M y) (Y.η M c.y') := fun M σ a b s y m => by
    have T := h_step_hyp_150 _ (mul_pos (n0 0) a) σ ((polynomialRingsDef_754 M a).2 σ s).2
    obtain ⟨c, rfl, rfl, G⟩ := (T y m).1
    obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := X 0 M c a b (map_zero _) (fun i j => matrix_linear_ne_zero_lem_38 _ ((polynomialRingsDef_754 M a).2 _ s).1 _ (.inr ⟨(i, j), rfl⟩)) (tt T) G
    obtain ⟨t, t0, p⟩ := G.2 M b (dvd_mul_left _ _)
    have linear_recurrence_eq_lem_96 := (Y.bs M a b).2.1.2.2.1
    exact ⟨c, u, rfl, rfl, { u1 with fix := ((polynomialRingsDef_754 M a).2 _ s).1 }, core_arithmetic_eq_lem_20322, core_arithmetic_eq_lem_320 (core_arithmetic_exists_lem_256 ⟨t, t0, rfl⟩ (mvpoly_poly_eq_zero_lem_236 det_deriv_eq_lem_6 (θ' := fun x => t • Y.η M x)
      fun i => matrix_linear_eq_lem_4650 det_deriv_eq_lem_6 (p 1 (one_mem _) i) (fun x q => core_arithmetic_exists_lem_526 cn (linear_recurrence_eq_lem_96 i) (one_mem _) q) fun x q =>
        congrArg (t * ·) (core_arithmetic_exists_lem_526 cn (linear_recurrence_eq_lem_96 i) (one_mem _) q)))⟩
  have TensorLiouvilleNs176 : ∀ {c d u v} M, 0 < M → 3 ∣ M → MatrixLinearNs2044 K Y (ζ 3) c u → MatrixLinearNs2044 K Y (ζ 3) d v → ∀ A (β : ι → matrixLinearDef_768 D.n), SchemesCurvesNs116 K Y d (N₁ * M) 1 1 A 1 →
      (∀ i, β i ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ PolynomialRingsNs756 K Y c _ (u (N₁ * M)) A (γ i) (β i) ∧ SchemesCurvesNs116 K Y d _ 1 (γ i) A (β i)) → MatrixLinearNs774 M (u M) (v M) :=
    fun M a b p q A β r s => have a' := mul_pos n1 a
      matrix_zmod_iff_lem_18.2 (((matrix_zmod_iff_lem_18.1 (p.co M _ a' (dvd_mul_left _ _))).trans (matrix_zmod_iff_lem_18.1 (submoduleDef_248 M _ _ (p.wr _ a') (q.wr _ a') fun i => ⟨_, (s i).2.1.1,
        schemes_curves_eq_lem_2204 cn det_deriv_eq_lem_6 it polynomialRingsDef_692 c2 a' (b.mul_left _) q (h_mem_hyp_2934 i) (s i).1 r (s i).2.2⟩))).trans (matrix_zmod_iff_lem_18.1 (q.co M _ a' (dvd_mul_left _ _))).symm)
  have PolynomialRingsNs1684 : ∀ {c u} N, 0 < N → 3 ∣ N → MatrixLinearNs2044 K Y (ζ 3) c u → ∃ A, ∃ β : ι → matrixLinearDef_768 D.n, SchemesCurvesNs116 K Y c N 1 1 A 1 ∧
      ∀ i, β i ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ PolynomialRingsNs756 K Y c N (u N) A (γ i) (β i) := fun N a b p => by
    obtain ⟨A, l, -⟩ := p.abs_exists_lem_148 N a b
    choose β hβ using fun i => l _ (h_mem_hyp_2934 i)
    exact ⟨A, β, (l 1 (one_mem _)).elim fun _ k => k.2.mvpoly_poly_eq_lem cn det_deriv_eq_lem_6 a b (det_eq_lem_154 (p.wr N a).1) k.1, hβ⟩
  have IsMatrixLinearNeZeroPred4 : ∀ {c u}, c.σ = .refl ℂ → MatrixLinearNs2044 K Y (ζ 3) c u → ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, c.y' = arithmeticAction δ c.y ∧ ∀ N, 0 < N → MatrixLinearNs774 N (u N) δ.1 :=
    fun {c u} s p => by
      obtain ⟨δ, d1, d2⟩ := core_arithmetic_exists_lem_32 det_deriv_eq_lem_6 p.combinatoricsGraphDef_306 c.ok.1 ⟨1, one_ne_zero, by rw [s, one_smul]; rfl⟩
      obtain ⟨d, e1, e2, matrix_linear_eq_lem_9940, q⟩ := mk_one (K := K) (Y := Y) (ζ := ζ 3) (u := fun _ => δ.1) cn artinGaloisDef_132 det_deriv_eq_lem_6 it polynomialRingsDef_692 el c d1 c.ok.1
        fun _ _ => matrix_zmod_iff_lem_18.2 rfl
      refine ⟨δ, d1, d2, fun N a => ?_⟩
      have a' := mul_pos three_pos a
      have b := dvd_mul_right 3 N
      obtain ⟨A, β, r, t⟩ := PolynomialRingsNs1684 _ (mul_pos n1 a') (b.mul_left N₁) p
      have k := fun {f g} => statement_type_bridge (f := f) (g := g) cn det_deriv_eq_lem_6 c2 un he q.combinatoricsGraphDef_306 p.combinatoricsGraphDef_306 (s.trans e1.symm) e2.symm (d2.trans matrix_linear_eq_lem_9940.symm)
        (Y.bs _ (mul_pos n1 a') (b.mul_left N₁)).1
      exact matrix_zmod_iff_lem_18.2 ((matrix_zmod_iff_lem_18.1 (p.co N _ a' (dvd_mul_left _ _))).trans (ideal_prime_eq_zero_lem (dvd_mul_left _ _) (matrix_zmod_iff_lem_18.1
        (TensorLiouvilleNs176 _ a' b p q A β (fun l => k (r l)) fun i => ⟨(t i).1, (t i).2, fun l => k ((t i).2.2 l)⟩))))
  have MeasurableExpNormStruct : ∀ {c d u v} M, 0 < M → 3 ∣ M → d.σ = c.σ → d.y = c.y → MatrixLinearNs2044 K Y (ζ 3) c u → MatrixLinearNs2044 K Y (ζ 3) d v → MatrixLinearNs774 M (v M) (u M) →
      ConvexMeasureNs1122 (Y.η M c.y') (Y.η M d.y') := fun {c d u v} M a b s t p q k => by
    obtain ⟨i, u', core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, core_arithmetic_le_lem_5312⟩ := p.core_arithmetic_eq_lem_90 cn det_deriv_eq_lem_6 it polynomialRingsDef_692
    obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, prop_fld_1064⟩ := core_arithmetic_le_lem_3792.mul det_deriv_eq_lem_6 q (t.trans core_arithmetic_le_lem_3670.symm)
    obtain ⟨δ, d1, d2, d3⟩ := IsMatrixLinearNeZeroPred4 (by rw [mvpolyPolyDef_950, core_arithmetic_le_lem_4728, s]; exact c.σ.symm_trans_self) prop_fld_1064
    exact (Y.bs M a b).2.1.1.elim fun _ r => (r.1.sep _ c.ok.2.1 _ d.ok.2.1).2 ⟨δ, artin_galois_le_lem_2804 d1 (by
      rw [← matrix_zmod_iff_lem_18.1 (d3 M a), map_mul, matrix_zmod_iff_lem_18.1 k, mul_eq_one_comm.1 (core_arithmetic_le_lem_5312 M a)]), by rw [← prop_fld_68, d2, core_arithmetic_eq_lem_9840, core_arithmetic_le_lem_2850]⟩
  choose! 𝒯 h_step_hyp_14498 using fun M a b => (Y.bs M a b).2.1.1
  refine ⟨⟨Y.r, Y.η, 𝒯, ζ, fun σ y y' u => ∃ c : CoreArithmeticNs3204 D, c.σ = σ ∧ c.y = y ∧ c.y' = y' ∧ MatrixLinearNs2044 K Y (ζ 3) c u,
    fun M a b => ⟨(h_step_hyp_14498 M a b).1, (polynomialRingsDef_754 M a).1⟩, ?_, fun M σ a b s => ⟨fun y m => ?_, ?_⟩, fun y m y' u => ⟨?_, ?_⟩, ?_, ?_, ?_⟩, Y.w,
    fun M a b => ⟨(Y.bs M a b).1, (Y.bs M a b).2.1⟩, ?_⟩
  · rintro _ _ _ u ⟨c, rfl, rfl, rfl, p⟩
    exact ⟨c.ok.1, c.ok.2.1, p.one, p.co, fun N a => (zmod_iff_lem_66.1 (p.wr N a)).2⟩
  · obtain ⟨c, u, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, -⟩ := IsArtinGaloisExistsPred496 M σ a b s y m
    exact ⟨_, u, ⟨c, p1, p2, rfl, core_arithmetic_ne_zero_lem_70⟩, matrix_linear_le_lem_512⟩
  · rintro _ _ v ⟨d, rfl, rfl, rfl, q⟩ k
    obtain ⟨c, u, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := IsArtinGaloisExistsPred496 M _ a b s _ d.ok.1
    exact ⟨d.ok.1, d.ok.2.1, core_arithmetic_exists_lem_256 core_arithmetic_iff_lem_736 (MeasurableExpNormStruct M a b p1.symm p2.symm core_arithmetic_ne_zero_lem_70 q (matrix_zmod_iff_lem_18.2 ((matrix_zmod_iff_lem_18.1 k).trans (matrix_zmod_iff_lem_18.1 matrix_linear_le_lem_512).symm)))⟩
  · rintro ⟨c, s, rfl, rfl, p⟩
    exact IsMatrixLinearNeZeroPred4 s p
  · rintro ⟨δ, d1, rfl, d2⟩
    obtain ⟨c, -⟩ := IsArtinGaloisExistsPred496 3 (.refl ℂ) three_pos dvd_rfl rfl y m
    exact mk_one cn artinGaloisDef_132 det_deriv_eq_lem_6 it polynomialRingsDef_692 el c d1 m d2
  · rintro _ _ _ u ⟨c, rfl, rfl, rfl, p⟩
    obtain ⟨d, v, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, core_arithmetic_le_lem_5312⟩ := p.core_arithmetic_eq_lem_90 cn det_deriv_eq_lem_6 it polynomialRingsDef_692
    exact ⟨v, ⟨d, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792⟩, fun N a => matrix_zmod_iff_lem_18.2 (by rw [map_mul, map_one, core_arithmetic_le_lem_5312 N a])⟩
  · rintro _ _ _ _ _ u v ⟨c, rfl, rfl, rfl, p⟩ ⟨d, rfl, t, rfl, q⟩
    exact p.mul det_deriv_eq_lem_6 q t
  · rintro M _ _ _ u a b ⟨c, rfl, rfl, rfl, p⟩
    have a' := mul_pos n1 a
    have b' := b.mul_left N₁
    obtain ⟨A₀, -, r₀, -⟩ := PolynomialRingsNs1684 M a b p
    obtain ⟨A, β, r, t⟩ := PolynomialRingsNs1684 _ a' b' p
    refine ⟨A₀, ((isUnit_iff_isUnit_det _).1 (r₀.det cn det_deriv_eq_lem_6 it polynomialRingsDef_692 a b (one_mem _))).ne_zero, fun x m => ?_⟩
    have o := one_mem (D.core_arithmetic_eq_of_matrix_lem_476 3)
    obtain ⟨d, d1, d2, d3, core_arithmetic_le_lem_3474⟩ := move det_deriv_eq_lem_6 it mvpoly_poly_le_of_submodule_lem poly_prop_of_coeff_lem_4 p.combinatoricsGraphDef_306 (tt (h_step_hyp_150 _ (mul_pos (n0 0) three_pos) _ (matrix_linear_ne_zero_lem_38 _ p.fix _ (.inl rfl))))
      (ι := Fin (Y.r M) ⊕ Option ι × Fin (Y.r (N₁ * M))) (Sum.elim (fun _ => Y.w M) fun _ => Y.w (N₁ * M))
      (Sum.elim (fun l x => ((1 : CoreArithmeticNs1920 _ ℂ) *ᵥ core_arithmetic_eq_lem_9548 Y M 1 x) l) fun l x => ((1 : CoreArithmeticNs1920 _ ℂ) *ᵥ core_arithmetic_eq_lem_9548 Y _ (l.1.elim 1 γ) x) l.2)
      (Sum.elim (fun l x => (A₀ *ᵥ core_arithmetic_eq_lem_9548 Y M 1 x) l) fun l x => (A *ᵥ core_arithmetic_eq_lem_9548 Y _ (l.1.elim 1 β) x) l.2) (by
        rintro (l | ⟨_ | i, l⟩)
        · exact ⟨(Y.bs M a b).1, (polynomial_rings_iff_lem_218 polynomialRingsDef_692 a b o 1 l).1, (MatrixLinearNs1220.artinGaloisDef_56 cn polynomialRingsDef_692 primeDef_258 a (polynomial_rings_iff_lem_218 polynomialRingsDef_692 a b o _ l) o).2, r₀ l⟩
        · exact ⟨(Y.bs _ a' b').1, (polynomial_rings_iff_lem_218 polynomialRingsDef_692 a' b' o 1 l).1, (MatrixLinearNs1220.artinGaloisDef_56 cn polynomialRingsDef_692 primeDef_258 a' (polynomial_rings_iff_lem_218 polynomialRingsDef_692 a' b' o _ l) o).2, r l⟩
        · exact ⟨(Y.bs _ a' b').1, (polynomial_rings_iff_lem_218 polynomialRingsDef_692 a' b' (h_mem_hyp_2934 i) 1 l).1, (MatrixLinearNs1220.artinGaloisDef_56 cn polynomialRingsDef_692 primeDef_258 a' (polynomial_rings_iff_lem_218 polynomialRingsDef_692 a' b' (t i).1 _ l) o).2, (t i).2.2 l⟩) m
    obtain ⟨c₁, v₁, p1, p2, core_arithmetic_ne_zero_lem_70, -⟩ := IsArtinGaloisExistsPred496 3 _ three_pos dvd_rfl p.fix x m
    obtain ⟨δ, e1, e2⟩ := core_arithmetic_exists_lem_32 det_deriv_eq_lem_6 d3 c₁.ok.2.1 (by rw [d1, d2, ← p1, ← p2]; exact mvpoly_poly_eq_zero_lem_236 det_deriv_eq_lem_6 core_arithmetic_ne_zero_lem_70.combinatoricsGraphDef_306)
    obtain ⟨n, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ := mk_one (K := K) (Y := Y) (ζ := ζ 3) (u := fun _ => δ.1) cn artinGaloisDef_132 det_deriv_eq_lem_6 it polynomialRingsDef_692 el c e1 c₁.ok.2.1
      fun _ _ => matrix_zmod_iff_lem_18.2 rfl
    obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, prop_fld_1064⟩ := core_arithmetic_ne_zero_lem_70.mul det_deriv_eq_lem_6 polynomial_rings_le_lem_1756 convexMeasureDef_106
    replace mvpolyPolyDef_950 : j.σ = c.σ := by rw [mvpolyPolyDef_950, polynomial_rings_not_lem_24, p1]; rfl
    replace prop_fld_68 : d.y' = j.y' := e2.trans (prop_fld_68.trans polynomial_rings_le_lem_1608).symm
    have k := fun {f g} => statement_type_bridge (f := f) (g := g) cn det_deriv_eq_lem_6 c2 un he prop_fld_1064.combinatoricsGraphDef_306 d3 (d1.trans mvpolyPolyDef_950.symm) (d2.trans (core_arithmetic_eq_lem_9840.trans p2).symm) prop_fld_68
      (Y.bs _ a' b').1
    have q := matrix_zmod_iff_lem_18.1 (TensorLiouvilleNs176 M a b p prop_fld_1064 A β (fun l => k (core_arithmetic_le_lem_3474 (.inr (none, l)))) fun i => ⟨(t i).1, (t i).2, fun l => k (core_arithmetic_le_lem_3474 (.inr (some i, l)))⟩)
    refine ⟨⟨_, _, ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840.trans p2, rfl, prop_fld_1064⟩, matrix_zmod_iff_lem_18.2 q.symm⟩, ?_⟩
    rintro _ v ⟨i, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, rfl, core_arithmetic_le_lem_3670⟩ core_arithmetic_le_lem_3792
    obtain ⟨s, s0, s1⟩ := MeasurableExpNormStruct M a b (core_arithmetic_le_lem_4728.trans mvpolyPolyDef_950.symm) (core_arithmetic_le_lem_2850.trans (core_arithmetic_eq_lem_9840.trans p2).symm) prop_fld_1064 core_arithmetic_le_lem_3670 (matrix_zmod_iff_lem_18.2 ((matrix_zmod_iff_lem_18.1 core_arithmetic_le_lem_3792).trans q))
    have := mvpoly_poly_eq_zero_lem_236 det_deriv_eq_lem_6 (θ := fun x => (1 : CoreArithmeticNs1920 _ ℂ) *ᵥ core_arithmetic_eq_lem_9548 Y M 1 x) (θ' := fun x => A₀ *ᵥ core_arithmetic_eq_lem_9548 Y M 1 x) fun l => core_arithmetic_le_lem_3474 (.inl l)
    simp only [one_mulVec, zmod_mem_lem_6 cn a b (one_mem _) d.ok.1, zmod_mem_lem_6 cn a b (one_mem _) d.ok.2.1] at this
    rw [d1, d2, prop_fld_68] at this
    exact core_arithmetic_exists_lem_256 (core_arithmetic_eq_lem_320 this) ⟨s, s0, by rw [s1, mulVec_smul]⟩
  · rintro _ _ _ u ⟨c, rfl, rfl, rfl, p⟩
    exact ⟨p.fix, c, rfl, rfl, rfl, p.combinatoricsGraphDef_306⟩
omit cn artinGaloisDef_132 det_deriv_eq_lem_6 it polynomialRingsDef_692 c2 un primeDef_258 in
theorem abelianHeightsDef_12 (ch : IsPolynomialRingsEqPred1016) (h : IsCoreArithmeticExistsPred406) : IsComplexAnalyticEqPred288 := fun D => (ch D).elim fun K => (h D K).elim fun C _ => ⟨C⟩

end MatrixLinearNs2068
end PureShimura.MatrixLinearNs826
