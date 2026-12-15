import Proofs.ArtinGalois.ArtinGaloisNs1548ArtinGalois1580
import Proofs.ArtinGalois.IArtinGaloisMem
import Proofs.ArtinGalois.MatrixLinearNs1842SumStruct60

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.K
open Matrix Complex MatrixLinearNs2372 MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548 MvPolynomial
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
open MatrixLinearNs2372.ComplexAnalyticNs108.I (card_prod_mem_lem_46)
variable {g r M m : ℕ}

theorem artin_galois_prop_lem_1366 {𝔲 : Sub r} {Y Y' : ℝ} {B B' : ℕ} {T T' : ArtinGaloisNs1088 (g + r)} {t : MatrixLinearSizeNs2 g r M} (h : CoreArithmeticNs96 𝔲 Y B T T' t)
    (hY : Y ≤ Y') (hB : B ≤ B') : CoreArithmeticNs96 𝔲 Y' B' T T' t := by
  rcases t with a | a
  · obtain ⟨⟨q, N, h1, h2⟩, 𝔫, a1, a2, ⟨γ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩, a3⟩ := h
    exact ⟨⟨q, N, h1.trans hY, h2⟩, 𝔫, a1, a2, ⟨γ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406.trans (Submodule.span_mono fun A ⟨c1, B₀, c2, matrix_linear_eq_lem_12938⟩ =>
      ⟨c1, B₀, fun i j => (c2 i j).trans (by exact_mod_cast hB), matrix_linear_eq_lem_12938⟩)⟩, a3⟩
  · obtain ⟨γ, N, h1, h2, h3⟩ := h
    exact ⟨γ, N, h1, h2.trans hY, h3⟩

theorem polynomial_rings_eq_lem_4416 {E F : Type} [CommRing E] [CommRing F] (φ : E →+* F) {I : MatrixLinearNs1768 g r M m} {C C' X X' : ℕ}
    {ξ : Fin m → E} {t : MatrixLinearSizeNs2 g r M} (h : Is I C X ξ t) (hC : C' ≤ C) (hX : X ≤ X') :
    Is I C' X' (fun i => φ (ξ i)) t := by
  rcases t with ⟨T, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using congrArg φ h2
    · simpa using congrArg φ h3
    · simpa using congrArg φ h4
    · simpa using congrArg φ (h5 c)
  · obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32, N₀, h0⟩ := h
    refine ⟨h1, h2, fun c => (h3 c).trans hX, congrArg φ h4, fun c => congrArg φ (h5 c), fun c hc => ?_,
      fun c hc => ⟨?_, ?_⟩, h_dvd_hyp_98, h_eq_hyp_32, N₀, fun c hc =>
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hC) (abs_nonneg _)).trans (h0 c hc)⟩
    · simpa using congrArg φ (core_arithmetic_eq_lem_23628 c hc)
    · simpa using congrArg φ (h7 c hc).1
    · simpa using congrArg φ (h7 c hc).2

theorem artin_galois_eq_lem_8610 (h : MatrixLinearNs2372.ComplexAnalyticNs108.MvpolyPolyStruct108) (g r M m : ℕ) : ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L]
    [IsAlgClosed L] (S : Fin m → ℂ) (C X Z : ℕ) (T : σ → L) ξ ev N (I : MatrixLinearNs1768 g r M m) t, ArtinGaloisNs80 S X Z T ξ ev N → 2 ≤ X →
    X ^ c ≤ Z → Is I C X S t → Is I C X ξ t := by
  obtain ⟨c, H⟩ := h m
  obtain ⟨c', hc⟩ := ((PolynomialRingsNs1260.polynomial_rings_eq_lem_6.add (PolynomialRingsNs1260.const (Fintype.card (tensorLiouvilleDef_74 g r M) + 1))).pow c)
  refine ⟨c', fun σ _ L _ _ _ S C X Z T ξ ev N I t h core_arithmetic_le_lem_5742 IsConvexMeasureExistsPred82 => ?_⟩
  obtain ⟨Y, core_arithmetic_le_lem_1694, h_val_hyp_172⟩ : ∃ Y, Y = X + (Fintype.card (tensorLiouvilleDef_74 g r M) + 1) ∧ Y ^ c ≤ Z := ⟨_, rfl, (hc X core_arithmetic_le_lem_5742).trans IsConvexMeasureExistsPred82⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, MatrixLinearNs1270 f D B → MatrixLinearNs1270 f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) h_val_hyp_172 _ (((p.mono d le_rfl).core_arithmetic_prop_lem_12 (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := MatrixLinearNs1270.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := Finset.card_le_univ T
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (card_prod_mem_lem_46 T I.u)) MatrixLinearNs1270.mvpoly_poly_eq_lem (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (card_prod_mem_lem_46 T I.u')) MatrixLinearNs1270.mvpoly_poly_eq_lem (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).core_arithmetic_prop_lem_12 (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).core_arithmetic_prop_lem_12 (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, h1, h2, h3, h4, q⟩
    refine ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u (none, c₁))) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (MatrixLinearNs1270.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := matrix_linear_ne_zero_lem_334 c
      have := matrix_linear_ne_zero_lem_334 (none, c₁)
      simpa using K ((x (I.u c)).pow (a (none, c₁))) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) MatrixLinearNs1270.mvpoly_poly_eq_lem (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)

theorem combinatorics_graph_le_lem_994 {k : AlgClosureLoc10} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {s t : ℝ} (h : ConvexMeasureNs1494 k P s)
    (h1 : ∀ O, Q O → P O) (h2 : s ≤ t) : ConvexMeasureNs1494 k Q t := fun S hS =>
  (h S fun v core_arithmetic_eq_lem_15176 => (hS v core_arithmetic_eq_lem_15176).imp fun O a => ⟨h1 O a.1, a.2⟩).trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))

theorem artin_galois_prop_of_prime_val_lem_2 (hW : CoreArithmeticNs3752) {k : AlgClosureLoc10} [NumberField k] {P P' Q : ValuationSubring ℂ → Prop} {s s' : ℝ} (h : ConvexMeasureNs1494 k P s)
    (h' : ConvexMeasureNs1494 k P' s') (h1 : ∀ O, Q O → ¬ P O → P' O) : ConvexMeasureNs1494 k Q (s + s') := by
  simpa using (hW k).1 Bool Finset.univ (fun b => cond b P P') (fun b => cond b s s') Q
    (fun b _ => by cases b; exacts [h', h]) fun O _ q => by
      by_cases p : P O
      exacts [⟨true, Finset.mem_univ _, p⟩, ⟨false, Finset.mem_univ _, h1 O q p⟩]

theorem log_height_le_lem_88 {k : AlgClosureLoc10} [NumberField k] {κ : Type} [Fintype κ] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun i _ => by rw [Height.logHeight₁_eq_logHeight]; exact Height.logHeight_nonneg _)
    (Nat.cast_nonneg _)

def convexMeasureDef_680 (n c X : ℕ) : ℕ := X ^ c * (artinGaloisDef_1580 n X * (n + 4 + (X ^ c + 1) * artinGaloisDef_1580 n X) ^ n) + 1
def mvpolyPolyDef_312 (n c X : ℕ) : ℕ := (X + convexMeasureDef_680 n c X) ^ c + X ^ c + X
def diffOnDiffProdDef (n c c' X l W N : ℕ) : ℕ := N * ((n + 3) * (N * W)) + N * (artinGaloisDef_1418 n c' X W N + 1) +
  (artinGaloisDef_1418 n c' X W N + X * ((n + 3) * (N * W)) + 2 * X + l) + X ^ c

theorem artin_galois_le_lem_1948 (n c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 : ℕ) : ∃ c : ℕ, ∀ X, 2 ≤ X → ∀ l N, l ≤ mvpolyPolyDef_312 n c2 X ^ polynomial_rings_prop_lem_1164 → N ≤ (X + l) ^ matrix_linear_eq_lem_12938 →
    diffOnDiffProdDef n c2 combinatoricsGraphDef_290 X l ((X + l) ^ matrix_linear_eq_lem_12938) N ≤ X ^ c := by
  have hR : PolynomialRingsNs1260 (artinGaloisDef_1580 n) := ((PolynomialRingsNs1260.const _).mul PolynomialRingsNs1260.polynomial_rings_eq_lem_6).mul PolynomialRingsNs1260.polynomial_rings_eq_lem_6
  have hK : PolynomialRingsNs1260 (convexMeasureDef_680 n c2) := ((PolynomialRingsNs1260.polynomial_rings_eq_lem_6.pow c2).mul (hR.mul (((PolynomialRingsNs1260.const (n + 4)).add
    (((PolynomialRingsNs1260.polynomial_rings_eq_lem_6.pow c2).add (PolynomialRingsNs1260.const 1)).mul hR)).pow n))).add (PolynomialRingsNs1260.const 1)
  have hY : PolynomialRingsNs1260 (mvpolyPolyDef_312 n c2) := (((PolynomialRingsNs1260.polynomial_rings_eq_lem_6.add hK).pow c2).add (PolynomialRingsNs1260.polynomial_rings_eq_lem_6.pow c2)).add PolynomialRingsNs1260.polynomial_rings_eq_lem_6
  have hl : PolynomialRingsNs1260 fun X => mvpolyPolyDef_312 n c2 X ^ polynomial_rings_prop_lem_1164 := hY.pow polynomial_rings_prop_lem_1164
  have hW := (PolynomialRingsNs1260.polynomial_rings_eq_lem_6.add hl).pow matrix_linear_eq_lem_12938
  have hE := ((((hW.add hW).add (hW.mul hW)).add ((hW.mul hW).mul hR)).add (PolynomialRingsNs1260.const 2)).pow combinatoricsGraphDef_290
  have hD := (PolynomialRingsNs1260.const (n + 3)).mul (hW.mul hW)
  obtain ⟨c, hc⟩ := (((hW.mul hD).add (hW.mul (hE.add (PolynomialRingsNs1260.const 1)))).add
    (((hE.add (PolynomialRingsNs1260.polynomial_rings_eq_lem_6.mul hD)).add ((PolynomialRingsNs1260.const 2).mul PolynomialRingsNs1260.polynomial_rings_eq_lem_6)).add hl)).add (PolynomialRingsNs1260.polynomial_rings_eq_lem_6.pow c2)
  refine ⟨c, fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h4 : (X + l) ^ matrix_linear_eq_lem_12938 ≤ (X + mvpolyPolyDef_312 n c2 X ^ polynomial_rings_prop_lem_1164) ^ matrix_linear_eq_lem_12938 := by gcongr
  have h3 := h2.trans h4
  generalize (X + l) ^ matrix_linear_eq_lem_12938 = W at h4
  unfold diffOnDiffProdDef artinGaloisDef_1418
  beta_reduce
  gcongr

theorem matrix_linear_prop_of_matrix_lem (h_log_hyp_334 : CurveReduction.IsMvpolyPolyFinrankExistsPred16) (hST : CurveReduction.PolynomialRingsStruct424) (h_step_hyp_53104 : IsMvpolyPolyFinrankExistsPred12) (hH : IsFinrankExistsPred162) (h_step_hyp_34814 : IsValNeZeroPred2) (h_step_hyp_12670 : MatrixLinearNs2372.ComplexAnalyticNs108.IsValExistsPred78) (h_step_hyp_4426 : MatrixLinearNs2372.ComplexAnalyticNs108.IsFinrankLogAbsExistsPred)
    (h_step_hyp_20466 : IsValNormNeZeroPred) (hW : CoreArithmeticNs3752) (hP : MatrixLinearNs2372.ComplexAnalyticNs108.IsMvpolyPolyTotDegExistsPred32) (g r M m n : ℕ) (lv : Lw g M) (M0 : 0 < M) : ∃ C c : ℕ, ∀ X : ℕ, ∃ B : ℕ,
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : MatrixLinearNs1768 g r M m) (c₀ : MatrixLinearNs1568 g M) (t : MatrixLinearSizeNs2 g r M)
    (T₁ T₂ : ArtinGaloisNs1088 (g + r)) (𝔲 : Sub r) (k : AlgClosureLoc10) [NumberField k] (y : Fin m → k) (Z : ℕ) (T : Fin (n + 1) → L)
    (ξ : Fin m → L) (ev : mvpolyPolyDef_588 T →+* ℂ) (N : ℕ), PolynomialRingsNs280 I C t (fun i => y i) X Z T ξ ev N → ArtinGaloisNs1958 I c₀ T₁ T₂ (fun i => y i) →
    X ^ c ≤ Z → M ≤ X → PolynomialRingsNs2078 𝔲 → Module.finrank ℚ (combinatorics_graph_mem_lem_360 𝔲 T₁) = Module.finrank ℚ (combinatorics_graph_mem_lem_360 𝔲 T₂) → CoreArithmeticNs96 𝔲 (X ^ c) B T₁ T₂ t ∨
    ConvexMeasureNs1494 k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → X < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → CoreArithmeticNs3660 (l ^ n) (submoduleMatrixDef (l ^ n) 𝔲 T₁ T₂ t) (y I.ζ : ℂ) (y I.z : ℂ) (matrix_linear_le_lem_562 (l ^ n) c₀ T₁)
          (matrix_linear_le_lem_562 (l ^ n) c₀ T₂) O' t) (ht y / X + X ^ c) := by
  classical
  obtain ⟨C, c2, h_step_hyp_53104⟩ := h_step_hyp_53104 g r M m n lv
  obtain ⟨matrix_linear_eq_lem_12938, hH⟩ := hH g r M m n lv
  obtain ⟨combinatoricsGraphDef_290, h_log_hyp_334⟩ := h_log_hyp_334 n
  obtain ⟨polynomial_rings_prop_lem_1164, hP⟩ := hP
  obtain ⟨c, hc⟩ := artin_galois_le_lem_1948 n c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164
  refine ⟨C, c, fun X => ?_⟩
  obtain ⟨B₀, h_step_hyp_53104⟩ := h_step_hyp_53104 X
  refine ⟨B₀, fun L _ _ _ I c₀ t T₁ T₂ 𝔲 k _ y Z T ξ ev N hd hat IsConvexMeasureExistsPred82 MX IsMatrixSumEqPred2 rk => ?_⟩
  have PolynomialRingsNs1210 := hd.two
  have norm_le_lem_26 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X PolynomialRingsNs1210 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases h_step_hyp_53104 L I c₀ t T₁ T₂ _ Z T ξ ev N 𝔲 (convexMeasureDef_680 n c2 X) hd hat (norm_le_lem_26.trans IsConvexMeasureExistsPred82) IsMatrixSumEqPred2 rk with h | ⟨J, CoreArithmeticNs1070, matrix_eq_zero_lem_168, h_disjoint_hyp_26, h_step_hyp_13798, h_le_hyp_4398, hl⟩
  · exact .inl (artin_galois_prop_lem_1366 h (by exact_mod_cast norm_le_lem_26) le_rfl)
  right
  obtain ⟨l, lp, abelianHeightsDef_498, val_fld_2586, idealNormIdealDiscrDef_2⟩ := hP (mvpolyPolyDef_312 n c2 X) CoreArithmeticNs1070 (PolynomialRingsNs1210.trans (Nat.le_add_left _ _)) h_step_hyp_13798
    (h_le_hyp_4398.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have prop_fld_274 : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) abelianHeightsDef_498
  obtain ⟨n₀, e, G, matrix_linear_ne_zero_of_mvpoly_poly_lem_16, O, B, n0, hd', ok, hto, hU, sep, matrix_linear_eventually_lem_124, hBc, sat, hB⟩ := hl l lp idealNormIdealDiscrDef_2
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) abelianHeightsDef_498)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, fd, hN, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ C t _ X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N G l hd' odd ok
  obtain ⟨-, -, h_finite_hyp_108, -, up, -⟩ := hH L I c₀ C t _ X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N G (l ^ n₀) hd' odd.pow ok
  replace up := up l (dvd_pow_self l n0.ne')
  have hF := hc X PolynomialRingsNs1210 l _ val_fld_2586 hN
  have MatrixLinearNs996 : 0 < Module.finrank (CoreArithmeticNs98 T) (G.K l T ξ) := Module.finrank_pos
  have CoreArithmeticNs2152 : 0 < (X + l) ^ matrix_linear_eq_lem_12938 := pow_pos (by omega) _
  have TensorLiouvilleNs132 : X ^ matrix_linear_eq_lem_12938 ≤ (X + l) ^ matrix_linear_eq_lem_12938 := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, polynomial_rings_eq_lem_1186, hψ, h_step_hyp_15252⟩ := h_log_hyp_334 L T hd'.mod.basis κ x ((X + l) ^ matrix_linear_eq_lem_12938) (X ^ c2) _ _ _ J O (G.K l T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono TensorLiouvilleNs132 (pow_le_pow_right₀ one_le_two TensorLiouvilleNs132)) matrix_eq_zero_lem_168 h_disjoint_hyp_26 sep matrix_linear_eventually_lem_124 sat
    (artin_galois_lt_lem_474 MatrixLinearNs996 CoreArithmeticNs2152 hBc)
  have IsPolyCoeffNatDegLePred6 : CurveReduction.deg_ne_lem T (ψ : L) ≤ Module.finrank (CoreArithmeticNs98 T) (G.K l T ξ) := convex_measure_le_lem_1108 _ ψ
  generalize Module.finrank (CoreArithmeticNs98 T) (G.K l T ξ) = N₁ at hF MatrixLinearNs996 hψ h_step_hyp_15252 IsPolyCoeffNatDegLePred6
  generalize (X + l) ^ matrix_linear_eq_lem_12938 = W at hF CoreArithmeticNs2152 hψ h_step_hyp_15252
  have coreArithmeticDef_430 : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have core_arithmetic_le_lem_5014 : N₁ * W * artinGaloisDef_1580 n X = X * ((n + 3) * (N₁ * W)) * X := by unfold artinGaloisDef_1580; ring
  rw [coreArithmeticDef_430] at hψ
  change CoreArithmeticNs1650 T (ψ : L) _ (2 ^ artinGaloisDef_1418 n combinatoricsGraphDef_290 X W N₁) at hψ
  rw [core_arithmetic_le_lem_5014] at h_step_hyp_15252
  unfold diffOnDiffProdDef at hF
  have CoreArithmeticNs646 : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ h_step_hyp_15252 CoreArithmeticNs646
  generalize artinGaloisDef_1418 n combinatoricsGraphDef_290 X W N₁ = E at hF hψ
  have x0 : val matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (ψ : L) ≠ 0 := fun e => polynomial_rings_eq_lem_1186 (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 ψ D E N₁ Z hd'.mod.indep hψ IsPolyCoeffNatDegLePred6 (by omega) (by omega) e))
  have z0 : val matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (T 0) ≠ 0 := fun e => MvPolynomial.X_ne_zero (R := ℤ) (0 : Fin (n + 1))
    (hd'.mod.indep _ ((MatrixLinearNs1270.X 0).mono (by omega) (one_le_pow₀ one_le_two)) (by simpa using e))
  have WittSubspaceNs1172 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := h_step_hyp_4426 m _ L _ X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N ψ D _ hd'.mod WittSubspaceNs1172 hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have h_lt_hyp_310 : 0 < X * D := Nat.mul_pos (by omega) CoreArithmeticNs646
  have p0 : 0 < M * N * l := Nat.mul_pos (Nat.mul_pos M0 hd'.mod.pos) lp.pos
  refine combinatorics_graph_le_lem_994 (artin_galois_prop_of_prime_val_lem_2 hW ((hW k).2.1 _ p0) (h_step_hyp_20466 k (Fin m) y (y I.z) (val matrix_linear_ne_zero_of_mvpoly_poly_lem_16 ψ) (X * D) (X * D * X)
    (2 ^ E * 2 ^ (X * D)) x0 (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le WittSubspaceNs1172 (one_le_pow₀ one_le_two)) (Nat.mul_pos h_lt_hyp_310 (by omega)) v2 v3) ?_)
    (fun _ h => h) ?_
  · rintro h_step_hyp_54108 ⟨wittSubspaceDef_1018, wz, hM⟩ hn
    refine ⟨wz, fun O' e => ?_⟩
    have u : ∀ a : ℕ, a ∣ M * N * l → O'.valuation (a : ℂ) = 1 := by
      rintro a ⟨b, hb⟩
      refine ((O'.valuation_le_one_iff _).2 (natCast_mem O' a)).eq_or_lt.resolve_right fun lt => hn ?_
      have : O'.valuation (algebraMap k ℂ (M * N * l : ℕ)) < 1 := by
        rw [map_natCast, hb, Nat.cast_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O'.valuation_le_one_iff _).2 (natCast_mem O' b))) lt
      rwa [← val_iff_lem_312, e, val_iff_lem_312, map_natCast] at this
    have h_step_hyp_40882 : ∀ i, (y i : ℂ) ∈ O' := fun i => (show y i ∈ O'.comap (algebraMap k ℂ) from e ▸ wittSubspaceDef_1018 i)
    refine h_step_hyp_12670 m n L _ X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N I.z Q (G.K (l ^ n₀) T ξ) O O' ψ _ hd'.mod hT
      (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) (up ψ.2) hψ.1 matrix_linear_eventually_lem_124
      (u N ((Dvd.intro_left _ rfl).mul_right _)) h_step_hyp_40882 fun σ h1 h2 => ?_
    exact h_step_hyp_15252 _ ((hB σ h1).2 (h_step_hyp_34814 g r M m n lv L I c₀ C t T₁ T₂ _ X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N (l ^ n₀) _ G _ O' (MatrixLinearNs2372.ComplexAnalyticNs108.mvpoly_poly_coeff_ne_zero_lem O σ) hd'
      hat odd.pow ok hto hU z0 (by exact_mod_cast u (M * N) (Dvd.intro _ rfl)) h_step_hyp_40882
      (hM O' e l n₀ lp prop_fld_274 n0 (u l (Dvd.intro_left _ rfl))) (polynomial_rings_prop_lem_1022 matrix_linear_eventually_lem_124 σ) ((val_iff_lem_312 _ O _).2 h1) h2 (hB σ h1).1))
  have sqrtNormIntegralDef : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have diff_on_diff_exists_lem_8 : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) sqrtNormIntegralDef
  have a1 : (1 : ℝ) ≤ (X * D : ℕ) := Nat.one_le_cast.2 h_lt_hyp_310
  have a2 : (1 : ℝ) ≤ X := Nat.one_le_cast.2 (by omega)
  have s1 := artin_galois_le_lem_3794 (s := (Real.log (2 ^ E * 2 ^ (X * D)) + (X * D : ℕ) * ht y) / (X * D * X : ℕ)) (h := ht y)
    a1 a2 (Nat.cast_nonneg (E + X * D)) (by
      rw [Nat.cast_mul (X * D), mul_div_cancel₀ _ (by positivity)]; linarith)
  have witt_subspace_eq_lem_2272 := log_le_lem_1356 (a := X + X + l) p0 (by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (MX.trans Nat.lt_two_pow_self.le) hd'.mod.le) Nat.lt_two_pow_self.le)
  have witt_subspace_eq_lem_3180 : ((E + X * D : ℕ) : ℝ) + (X + X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : E + X * D + (X + X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  linarith

theorem artin_galois_eq_lem_7676 (pos : ∀ g M, Lw g M → 0 < M) : IsArtinGaloisEqPred642 := by
  intro h2 h_log_hyp_334 hST h_step_hyp_28308 h_step_hyp_53104 hH h_step_hyp_34814 h_step_hyp_12670 h_step_hyp_4426 h_step_hyp_20466 hW hP g r M m lv
  choose ArtinGaloisNs2926 cn ArtinGaloisNs2372 core_arithmetic_mem_lem_832 using fun n => matrix_linear_prop_of_matrix_lem h_log_hyp_334 hST h_step_hyp_53104 hH h_step_hyp_34814 h_step_hyp_12670 h_step_hyp_4426 h_step_hyp_20466 hW hP g r M m n lv (pos g M lv)
  obtain ⟨c1, hR⟩ := artin_galois_eq_lem_8610 h_step_hyp_28308 g r M m
  obtain ⟨C, val_fld_5610, hC⟩ : ∃ C, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨c1 + ∑ n ∈ Finset.range m, cn n, Nat.le_add_right _ _,
    fun n hn => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hn)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨C', h2⟩ := h2 m C
  obtain ⟨c, hc⟩ := (((PolynomialRingsNs1260.polynomial_rings_eq_lem_6.add (PolynomialRingsNs1260.const M)).add (PolynomialRingsNs1260.const (2 * (g + r)))).pow C').pow (C + 1)
  refine ⟨(Finset.range m).sup ArtinGaloisNs2926, c, fun P BinaryPolynomial => ⟨(Finset.range m ×ˢ Finset.range ((P + M + 2 * (g + r)) ^ C' + 1)).sup
    fun p => ArtinGaloisNs2372 p.1 p.2, fun I c₀ t T₁ T₂ 𝔲 k _ y hat his hz IsMatrixSumEqPred2 rk => ?_⟩⟩
  replace hc : ((P + M + 2 * (g + r)) ^ C') ^ (C + 1) ≤ P ^ c := hc P BinaryPolynomial
  have h0 := log_height_le_lem_88 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have z0 : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  rcases h2 ℂ (fun i => y i) I.z (P + M + 2 * (g + r)) z0 (by omega) with ⟨G, Q, MatrixLinearNs1222, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, complexAnalyticDef_64, MatrixLinearNs2232, mod, log_height_le_lem_26⟩
  · have CoreArithmeticNs3954 : 0 < G.natAbs := Int.natAbs_pos.2 MatrixLinearNs1222
    refine .inr (combinatorics_graph_le_lem_994 ((hW k).2.1 _ CoreArithmeticNs3954) (fun O ⟨wittSubspaceDef_1018, wz, _⟩ => ?_) ?_)
    · have a2 : O.valuation (G : ℂ) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (CurveReduction.artin_galois_mem_of_mvpoly_poly_lem_90 O wittSubspaceDef_1018 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simpa only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg] using a2
    · have s2 := log_le_lem_1356 (a := P ^ c) CoreArithmeticNs3954 (by
        rw [Int.abs_eq_natAbs] at hG
        exact le_trans (by exact_mod_cast hG) (Nat.pow_le_pow_right two_pos ((Nat.le_self_pow (by omega) _).trans hc)))
      have := div_nonneg h0 P0.le
      push_cast at s2 ⊢
      linarith
  have PolynomialRingsNs1210 : 2 ≤ X := by omega
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ c := by
    exact_mod_cast ((Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans
      (Nat.pow_le_pow_left MatrixLinearNs2232 _)).trans hc
  rcases core_arithmetic_mem_lem_832 n X L I c₀ t T₁ T₂ 𝔲 k y (X ^ C) T ξ ev N' ⟨PolynomialRingsNs1210, mod, log_height_le_lem_26, hR _ L _ _ X _ T ξ ev N' I t mod PolynomialRingsNs1210 (up _ val_fld_5610)
    (polynomial_rings_eq_lem_4416 (algebraMap k ℂ) his (Finset.le_sup (f := ArtinGaloisNs2926) (Finset.mem_range.2 nm)) (by omega)), z0⟩ hat
    (up _ (hC n nm)) (by omega) IsMatrixSumEqPred2 rk with h | h
  · exact .inl (artin_galois_prop_lem_1366 h top (Finset.le_sup (f := fun p : ℕ × ℕ => ArtinGaloisNs2372 p.1 p.2) (b := (n, X))
      (Finset.mem_product.2 ⟨Finset.mem_range.2 nm, Finset.mem_range.2 (Nat.lt_succ_of_le MatrixLinearNs2232)⟩)))
  · exact .inr (combinatorics_graph_le_lem_994 h (fun O ⟨a, b, d⟩ => ⟨a, b, fun O' e l n lp hl => d O' e l n lp (lt_of_le_of_lt complexAnalyticDef_64 hl)⟩)
      (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 (by omega))) top))

theorem polynomial_rings_lt_lem_180 {g M : ℕ} (h : Lw g M) : 0 < M := by
  obtain ⟨c, 𝒯, G, -⟩ := h.2.1 g (.inl rfl)
  exact G.polynomial_rings_prop_lem_952.1

theorem artin_galois_eq_lem_818 : IsArtinGaloisEqPred642 := artin_galois_eq_lem_7676 fun _ _ => polynomial_rings_lt_lem_180

end OptimalSubvarieties.MatrixLinearNs1842.K
