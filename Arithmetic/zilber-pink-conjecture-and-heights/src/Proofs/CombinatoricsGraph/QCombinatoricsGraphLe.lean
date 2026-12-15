import Proofs.MatrixLinear.QCoreArithmetic2896
import Proofs.MatrixLinear.CombinatoricsGraphNs948MvpolyPoly1138
set_option autoImplicit false
noncomputable section

namespace PureShimura.MatrixLinearNs1772.Q
open Matrix Complex PureShimura.Z.ConvexMeasureSitesNs
open PolynomialRingsNs1684 (ArtinGaloisNs2550 ConvexMeasureSitesNs CoreArithmeticNs28 CoreArithmeticNs24 matrixMatrixDef_106)
open W (coreArithmeticDef_224 CoreArithmeticNs86)
open PolynomialRingsNs606 (MatrixLinearNs898 CoreArithmeticNs2236 MatrixLinearNs2362)

def IsCombinatoricsGraphLePred42 {R : Type} [CommSemiring R] (c : ℕ) (U : R) : R :=
  U * (4 * U ^ 2 * U + (U * ((4 * U ^ 2) ^ c + 4 * U ^ 2 * (3 * U)) + 4 * U ^ 2 * U)) * U
def combinatoricsGraphDef_404 {R : Type} [CommSemiring R] (w P : R) : R := (1 + ((1 + w) * P + w)) * P + ((1 + w) * P + w)
open Classical in
def matrix_linear_nonempty_lem_12 {D₀ D : PolynomialRingsNs280} (A : Finset (MatrixLinearNs898 D₀ D)) (s t : Finset (CoreArithmeticNs1920 D₀.n ℚ)) (u : IsPolynomialRingsEqPred490 D₀.n ℝ) : Finset (IsPolynomialRingsEqPred490 D.n ℝ) :=
  (A ×ˢ s ×ˢ t).image fun q => coreArithmeticDef_224 (q.1 * q.2.1 * q.2.2) u
theorem convex_measure_iff_lem_96 {D₀ D : PolynomialRingsNs280} {A : Finset (MatrixLinearNs898 D₀ D)} {s t u b} :
    b ∈ matrix_linear_nonempty_lem_12 A s t u ↔ ∃ α ∈ A, ∃ g ∈ s, ∃ g' ∈ t, coreArithmeticDef_224 (α * g * g') u = b := by
  classical
  exact Finset.mem_image.trans ⟨fun ⟨q, m, e⟩ => let ⟨a, c⟩ := Finset.mem_product.1 m
    ⟨_, a, _, (Finset.mem_product.1 c).1, _, (Finset.mem_product.1 c).2, e⟩, fun ⟨α, a, g, c, g', d, e⟩ =>
      ⟨(α, g, g'), Finset.mem_product.2 ⟨a, Finset.mem_product.2 ⟨c, d⟩⟩, e⟩⟩
theorem card_le_lem_984 {D₀ D : PolynomialRingsNs280} (A : Finset (MatrixLinearNs898 D₀ D)) (s t u) : (matrix_linear_nonempty_lem_12 A s t u).card ≤ A.card * (s.card * t.card) := by
  classical
  exact Finset.card_image_le.trans_eq (by rw [Finset.card_product, Finset.card_product])
theorem polynomial_rings_le_lem_48 {U n k' w₁ w₂ J T r : ℝ} {c : ℕ} (PolynomialRingsNs2000 : 2 ≤ U) (ConvexMeasureNs1902 : 0 < J) (linear_recurrence_eq_lem_476 : 0 ≤ k') (a1 : 0 ≤ w₁) (a2 : 0 ≤ w₂) (MatrixLinearNs2180 : 0 ≤ T)
    (abelianHeightsDef_526 : 0 ≤ r) (hn : n ≤ U) (hk : k' ≤ J * (4 * U ^ 2)) (h1 : w₁ ≤ U) (h2 : w₂ ≤ U) (hT : T ≤ U) (hr : r ≤ U) :
    n * (k' * w₂ + (w₁ * (J * (4 * U ^ 2) ^ c + k' * (U + 2 * r)) + k' * U)) * T < J * (⌊IsCombinatoricsGraphLePred42 c U⌋₊ + 1) :=
  calc _ ≤ U * (J * (4 * U ^ 2) * U + (U * (J * (4 * U ^ 2) ^ c + J * (4 * U ^ 2) * (U + 2 * U)) + J * (4 * U ^ 2) * U)) * U := by
        gcongr
    _ = J * IsCombinatoricsGraphLePred42 c U := by rw [IsCombinatoricsGraphLePred42]; ring
    _ < _ := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) ConvexMeasureNs1902

theorem combinatorics_graph_eq_lem_4714 (S : WittSubspaceNs1120) : CombinatoricsGraphNs948.IsMatrixLinearEqPred1458 S := by
  intro core_arithmetic_eq_lem_15206 aux linear_recurrence_eq_lem_990 h_step_hyp_57446 pl lp cls IsHasSumEqPred D₀ cr n
  classical
  by_cases al : WittSubspaceNs1056 (S.C D₀)
  swap
  · exact ⟨0, fun _ X _ _ _ _ _ x _ _ _ _ _ _ _ _ _ _ _ _ polynomialRingsDef_452 => (al ⟨x, polynomialRingsDef_452.1.1, X, mvpoly_poly_mem_lem_274 polynomialRingsDef_452.1.1 polynomialRingsDef_452.2.1⟩).elim⟩
  obtain ⟨c₁, core_arithmetic_eq_lem_15206⟩ := core_arithmetic_eq_lem_15206 D₀ cr al n
  obtain ⟨c₂, aux⟩ := aux n
  obtain ⟨c₃, lp⟩ := lp D₀ cr
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨h_step_hyp_14816, -⟩, -⟩, -⟩ := cr
  obtain ⟨e, he⟩ : ∃ e : ℕ, ∀ U : ℝ, 2 ≤ U → (4 * U ^ 2 + U + combinatoricsGraphDef_404 U (IsCombinatoricsGraphLePred42 c₂ U + 1)) ^ c₂ ≤ U ^ e := by
    refine (core_arithmetic_prop_lem_2896 ((4 * .X ^ 2 + .X + combinatoricsGraphDef_404 .X (IsCombinatoricsGraphLePred42 c₂ .X + 1)) ^ c₂)).imp fun e h U q => le_of_eq_of_le ?_ (h U q)
    simp only [combinatoricsGraphDef_404, IsCombinatoricsGraphLePred42, map_pow, map_add, map_mul, map_one, Polynomial.aeval_X,
      show Polynomial.aeval U (4 : Polynomial ℕ) = 4 from map_natCast _ 4,
      show Polynomial.aeval U (3 : Polynomial ℕ) = 3 from map_natCast _ 3]
  replace cls := cls D₀
  generalize 2 * D₀.n ^ 2 = a at cls
  refine ⟨(2 * a + 4 + 1) * (c₁ + a + c₃ + 1) * e, ?_⟩
  intro D X Γ M A 𝒢 k x y x' p p' v v' E Z d R s0 artin_galois_eq_lem_4852 polynomialRingsDef_452 polynomial_rings_eq_of_mvpoly_poly_lem_1356 h_eq_hyp_2506 _ cp hX st st' matrixLinearDef_184 mvpoly_poly_ideal_mem_lem_2
  obtain ⟨h_step_hyp_36044, deriv_norm_integral_le_lem_2, lv, PolynomialRingsNs1210, MvpolyPolyCardStruct14, abelianHeightsDef_64, ι, Y₀, h_step_hyp_17070, val_fld_2586, hA⟩ := id s0
  have core_arithmetic_lt_lem_134 : ∀ q, M.Coprime q → ConvexMeasureSitesNs q (M ^ 3) := fun q c =>
    ⟨pow_pos lv.1 3, lv.2.1.trans (dvd_pow_self M three_ne_zero), c.pow_left 3⟩
  have matrix_linear_iff_lem_902 := core_arithmetic_lt_lem_134 p (Nat.coprime_mul_iff_right.1 cp).1
  have h_step_hyp_16296 := core_arithmetic_lt_lem_134 p' (Nat.coprime_mul_iff_right.1 cp).2
  have PolynomialRingsNs1206 := matrix_linear_lt_lem_456 st
  obtain ⟨IsArtinGaloisExistsPred496, ZX⟩ : (E : ℝ) ≤ X ∧ (Z : ℝ) ≤ X := by
    constructor <;> linarith [E.cast_nonneg (α := ℝ), Z.cast_nonneg (α := ℝ), p.cast_nonneg (α := ℝ), p'.cast_nonneg (α := ℝ)]
  obtain ⟨linearRecurrenceDef_190, s₁, n₁, m₁, e₁⟩ := cls p E _ v.hp.1 matrix_linear_iff_lem_902.2.2
  obtain ⟨-, s₂, n₂, m₂, e₂⟩ := cls p' E _ v'.hp.1 h_step_hyp_16296.2.2
  have fin : ∀ Q : IsPolynomialRingsEqPred490 D.n ℝ → Prop, (∀ α ∈ A, ∃ g ∈ s₁, ∃ g' ∈ s₂, Q (coreArithmeticDef_224 (α * g * g') x')) →
      ∃ Ξ : Finset _, R ≤ Ξ.card ∧ CoreArithmeticNs2236 D Γ Z Ξ ∧ ∀ b ∈ Ξ, Q b ∧ b ∈ matrix_linear_nonempty_lem_12 A s₁ s₂ x' := fun Q h => by
    choose! g a g' a' q using h
    refine (mvpoly_poly_ideal_mem_lem_2 (fun α => if α ∈ A then g α * g' α else 1 * 1) fun α => ?_).imp fun Ξ o => ⟨o.1, o.2.1, fun b m => ?_⟩
    · split_ifs with i
      exacts [log_height_finrank_exists_lem_10 (m₁ (a α i)) (m₂ (a' α i)), log_height_finrank_exists_lem_10 (matrix_linear_exists_lem_464 PolynomialRingsNs1206) (matrix_linear_exists_lem_464 PolynomialRingsNs1206)]
    · obtain ⟨α, i, rfl⟩ := o.2.2 b m
      rw [if_pos i, ← Matrix.mul_assoc]
      exact ⟨q α i, convex_measure_iff_lem_96.2 ⟨α, i, _, a α i, _, a' α i, rfl⟩⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨α₀, a₀⟩
  · obtain ⟨Ξ, l, -, q⟩ := fin (fun _ => False) fun _ m => (Finset.notMem_empty _ m).elim
    rw [Finset.eq_empty_of_forall_notMem fun b m => (q b m).1, Finset.card_empty, Nat.le_zero] at l
    rw [l, Nat.cast_zero]
    positivity
  by_contra! matrix_linear_mem_of_mvpoly_poly_lem_134
  have sumDef_606 : ∀ (t : ℝ) (j : ℕ), 0 ≤ t → t ≤ (2 * a + 4 : ℕ) * X + 2 → j ≤ c₁ + a + c₃ + 1 →
      t ^ j ≤ (X ^ (2 * a + 4 + 1)) ^ (c₁ + a + c₃ + 1) := fun t j t0 l l' => (pow_le_pow_left₀ t0 (l.trans (by
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right (artin_galois_prop_lem_222 PolynomialRingsNs1210 (2 * a + 4)) (show 0 ≤ X by linarith)])) j).trans
      (pow_le_pow_right₀ (one_le_pow₀ (one_le_two.trans PolynomialRingsNs1210)) l')
  rw [pow_mul, pow_mul] at matrix_linear_mem_of_mvpoly_poly_lem_134
  generalize (X ^ (2 * a + 4 + 1)) ^ (c₁ + a + c₃ + 1) = U at matrix_linear_mem_of_mvpoly_poly_lem_134 sumDef_606
  push_cast at sumDef_606
  have mvpolyPolyDef_596 : 0 ≤ a * X := by positivity
  have matrixLinearDef_1072 : X ≤ U := (pow_one X).symm.trans_le (sumDef_606 X 1 (by linarith) (by linarith) (by omega))
  have PolynomialRingsNs2000 := PolynomialRingsNs1210.trans matrixLinearDef_1072
  have UY : U ≤ 4 * U ^ 2 := by nlinarith
  obtain ⟨r, w, z, em, IsSchemesCurvesNeZeroPred10, ch, w₁, w₂, lw, pb⟩ := core_arithmetic_eq_lem_15206 D ι Y₀ h_step_hyp_36044 deriv_norm_integral_le_lem_2 h_step_hyp_17070
  have wittSubspaceDef_592 : ∀ m : ℕ, m ≤ (Y₀ + 2) ^ c₁ → (m : ℝ) ≤ U := fun m l => le_trans (by exact_mod_cast l)
    (sumDef_606 (Y₀ + 2) c₁ (by positivity) (by linarith) (by omega))
  have abs_exists_lem_394 := wittSubspaceDef_592 w (le_self_add.trans em.pos.2.2.2.2)
  have IsSubmoduleIffPred36 := wittSubspaceDef_592 r (le_add_self.trans em.pos.2.2.2.2)
  have h_eq_hyp_4218 := wittSubspaceDef_592 w₂ (le_add_self.trans lw)
  replace pb : ∀ α ∈ A, ∀ g ∈ ConvexMeasureGenNs D₀ p E (M ^ 3), PolynomialRingsNs1260 ((S.C D₀).θ 3) z (α * g) w₁ w₂ U := fun α i g q => by
    obtain ⟨j, l, dg⟩ := q.2.1
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_dvd_lem_50 (hA α i).1 lv.1 (hA α i).2.1 (combinatorics_graph_mem_lem_178 q) dg
    obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, -, f, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, matrix_linear_eq_lem_10522⟩ := pb _ _ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 (mul_pos lv.1 dg.1)
    have := Real.log_natCast_nonneg (M * p ^ j)
    refine ⟨p1, p2, core_arithmetic_ne_zero_lem_70, by linarith, f, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, fun i => artin_galois_eq_lem_3634 (matrix_linear_eq_lem_10522 i) (sumDef_606 _ _ (by positivity) ?_ (by omega)) fun _ _ => rfl⟩
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 lv.1.ne') (Nat.cast_ne_zero.2 dg.1.ne')]
    linarith [(Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 l)]
  have mvpolyPolyIdealDef_20 : ∀ {q} {s t : Finset _} {u}, ↑s ⊆ ConvexMeasureGenNs D₀ p E (M ^ 3) → ↑t ⊆ ConvexMeasureGenNs D₀ q E (M ^ 3) → u ∈ D₀.X → ↑(matrix_linear_nonempty_lem_12 A s t u) ⊆ D.X := fun a b c _ m => by
    obtain ⟨α, i, g, j, g', l, rfl⟩ := convex_measure_iff_lem_96.1 m
    rw [matrix_linear_eq_of_matrix_lem_776]
    exact (pb α i g (a j)).1.2 _ ((b l).1.2 _ c)
  have matrix_linear_le_lem_2040 : ↑({1} : Finset (CoreArithmeticNs1920 D₀.n ℚ)) ⊆ ConvexMeasureGenNs D₀ p E (M ^ 3) := fun g m => Finset.mem_singleton.1 m ▸ matrix_linear_exists_lem_464 PolynomialRingsNs1206
  obtain ⟨Ξ, h_step_hyp_53858, i0, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, h_card_eq_hyp_56⟩ : ∃ Ξ : Finset _, ↑Ξ ⊆ D.X ∧ A.image (coreArithmeticDef_224 · x) ⊆ Ξ ∧ matrix_linear_nonempty_lem_12 A {1} s₁ y ⊆ Ξ ∧ matrix_linear_nonempty_lem_12 A s₁ s₂ x' ⊆ Ξ ∧
      Real.log (1 + Ξ.card) ≤ (2 * a + 3 : ℕ) * X := ⟨A.image (coreArithmeticDef_224 · x) ∪ matrix_linear_nonempty_lem_12 A {1} s₁ y ∪ matrix_linear_nonempty_lem_12 A s₁ s₂ x', fun b m =>
    (Finset.mem_union.1 m).elim (fun m => (Finset.mem_union.1 m).elim (fun m => let ⟨α, i, e⟩ := Finset.mem_image.1 m
      e ▸ (hA α i).1.2.2.2.1 x polynomialRingsDef_452.1.1) fun m => mvpolyPolyIdealDef_20 matrix_linear_le_lem_2040 m₁ polynomial_rings_eq_of_mvpoly_poly_lem_1356.1.1 m) fun m => mvpolyPolyIdealDef_20 m₁ m₂ h_eq_hyp_2506.1.1 m,
    Finset.subset_union_left.trans Finset.subset_union_left, Finset.subset_union_right.trans Finset.subset_union_left,
    Finset.subset_union_right, log_le_lem_386 PolynomialRingsNs1210 abelianHeightsDef_64 IsArtinGaloisExistsPred496 n₁ n₂ ((Finset.card_union_le _ _).trans (add_le_add
      ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le (card_le_lem_984 _ _ _ _))) (card_le_lem_984 _ _ _ _)))⟩
  obtain ⟨s, 𝔇, β, h, matrix_linear_le_lem_368, wr⟩ := ch Ξ h_step_hyp_53858
  have convexMeasureDef_642 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
  push_cast at h_card_eq_hyp_56
  replace matrix_linear_le_lem_368 := exp_le_lem_670 matrix_linear_le_lem_368 (sumDef_606 _ _ (by positivity) (by linarith) (by omega))
  obtain ⟨sz, hs⟩ := matrix_linear_mem_lem_2614 matrix_linear_le_lem_368
  have hp : ∀ b ∈ A.image (coreArithmeticDef_224 · x), CoreArithmeticNs86 (4 * U ^ 2) (s b) := fun b m => by
    obtain ⟨α, i, rfl⟩ := Finset.mem_image.1 m
    have := (pl _ _ _ _ _ _ _ _ _ _ (pb α i 1 (matrix_linear_exists_lem_464 PolynomialRingsNs1206))).1 x polynomialRingsDef_452.1.1 X (by linarith)
    rw [Matrix.mul_one] at this
    exact polynomial_rings_ne_zero_lem_172 (hs _ (h_step_hyp_53858 (i0 m)) _ (this (core_arithmetic_eq_lem_22044 em (h_step_hyp_53858 (i0 m))) (mvpoly_poly_mem_lem_274 polynomialRingsDef_452.1.1 polynomialRingsDef_452.2.1)))
      (by nlinarith [mul_le_mul h_eq_hyp_4218 matrixLinearDef_1072 (by linarith) (by linarith)])
  obtain ⟨K, K0, F, IsArtinGaloisExistsPred252, artin_galois_eq_lem_252, log_eventually_lem_8, deriv_sum_eq_of_coeff_lem, -⟩ := aux D Γ M w Ξ (4 * U ^ 2) s 𝔇 β h deriv_norm_integral_le_lem_2 ⟨⟨r, _, z, (wittSubspaceDef_592 _ le_rfl).trans UY, em, IsSchemesCurvesNeZeroPred10,
    exp_le_lem_670 matrix_linear_le_lem_368 UY⟩, wr, lv, by linarith, by linarith, h_step_hyp_53858, _, i0 (Finset.mem_image_of_mem _ a₀),
      hp _ (Finset.mem_image_of_mem _ a₀)⟩ _ i0 (matrix_linear_nonempty_lem_12 A s₁ s₂ x') d Z R (combinatoricsGraphDef_404 w (⌊IsCombinatoricsGraphLePred42 c₂ U⌋₊ + 1)) 0 hp
    (matrixLinearDef_184.imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ o => ⟨o.1, o.2.1, fun b m => o.2.2 b
      ((Finset.mem_image.1 m).imp fun _ e => ⟨e.1, e.2.symm⟩)⟩) (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans (by
        have := Nat.floor_le (show 0 ≤ IsCombinatoricsGraphLePred42 c₂ U by rw [IsCombinatoricsGraphLePred42]; positivity)
        have := ZX.trans matrixLinearDef_1072
        have : 0 ≤ IsCombinatoricsGraphLePred42 c₂ U := by rw [IsCombinatoricsGraphLePred42]; positivity
        simp only [combinatoricsGraphDef_404]
        push_cast
        gcongr) (he U PolynomialRingsNs2000)) d.cast_nonneg) matrix_linear_mem_of_mvpoly_poly_lem_134)
  have coreArithmeticDef_1672 : ∀ α ∈ A, ∀ δ ∈ D₀.core_arithmetic_eq_of_matrix_lem_476 (M ^ 3), ∃ γ ∈ Γ, ∀ (g : CoreArithmeticNs1920 D₀.n ℚ) u, coreArithmeticDef_224 (α * (matrixMatrixDef_106 δ.1 * g)) u = arithmeticAction γ (coreArithmeticDef_224 (α * g) u) :=
    fun α i δ q => ((linear_recurrence_eq_lem_990 D₀ D n X Γ M A h_step_hyp_14816 s0 α i).1 δ q).imp fun γ o => ⟨lv.2.2.1 o.1, fun g u => by
      rw [← Matrix.mul_assoc, o.2, Matrix.mul_assoc, matrix_linear_eq_of_matrix_lem_776, matrix_linear_eq_lem_4966]⟩
  have matrix_linear_eq_lem_3834 := (h_step_hyp_57446 D).2.2 Γ lv.2.2.2 _ F IsArtinGaloisExistsPred252
  have abs_sum_eq_lem_10 : ∀ {q} (u : ArtinGaloisNs2550 q) (t₀ t₁ : Finset (CoreArithmeticNs1920 D₀.n ℚ)) u₀ u₁ (j : ℕ), ConvexMeasureSitesNs q (M ^ 3) → MatrixLinearNs2362 S M 𝒢 k X u₀ → MatrixLinearNs2362 S M 𝒢 k X u₁ →
      CoreArithmeticNs24 (S.C D₀) u E (M ^ 3) u₀ u₁ → ↑t₀ ⊆ ConvexMeasureGenNs D₀ p E (M ^ 3) → t₀.card ≤ E ^ a → (∀ g ∈ t₀, ∀ γ ∈ D₀.core_arithmetic_eq_of_matrix_lem_476 3,
        ∃ δ ∈ D₀.core_arithmetic_eq_of_matrix_lem_476 (M ^ 3), ∃ g' ∈ t₀, matrixMatrixDef_106 γ.1 * g * matrixMatrixDef_106 γ⁻¹.1 = matrixMatrixDef_106 δ.1 * g') →
      (∀ g ∈ ConvexMeasureGenNs D₀ q E (M ^ 3), ∃ δ ∈ D₀.core_arithmetic_eq_of_matrix_lem_476 (M ^ 3), ∃ g' ∈ t₁, g = matrixMatrixDef_106 δ.1 * g') → matrix_linear_nonempty_lem_12 A t₀ t₁ u₁ ⊆ Ξ →
      (∀ α ∈ A, ∃ g ∈ t₀, CoreArithmeticNs28 D F (coreArithmeticDef_224 (α * g) u₀) ((K + j) * (⌊IsCombinatoricsGraphLePred42 c₂ U⌋₊ + 1) + j)) →
      ∀ α ∈ A, ∃ g ∈ t₀, ∃ g' ∈ t₁, CoreArithmeticNs28 D F (coreArithmeticDef_224 (α * g * g') u₁) j := by
    intro q u t₀ t₁ u₀ u₁ j lq p0 p1 st m0 n0 val_lt_lem_128 IsMvpolyPolyCoeffEventuallyPred sub o α i
    by_contra! no
    obtain ⟨k', G, abs_exists_lem_148, mvpolyPolyAbsDef_50, derivSumDef_2, h_le_hyp_672, h_step_hyp_17594⟩ := deriv_sum_eq_of_coeff_lem j (matrix_linear_nonempty_lem_12 {α} t₀ t₁ u₁) (fun b m => let ⟨_, a, c⟩ := convex_measure_iff_lem_96.1 m
      sub (convex_measure_iff_lem_96.2 ⟨_, Finset.mem_singleton.1 a ▸ i, c⟩)) fun b m => by
        obtain ⟨_, a, g, c, g', c', rfl⟩ := convex_measure_iff_lem_96.1 m
        exact Finset.mem_singleton.1 a ▸ no g c g' c'
    choose! ψ h1 h2 h3 using fun g (m : g ∈ t₀) => (pl _ _ _ _ _ _ _ _ _ _ (pb α i g (m0 m))).2 _ _ G mvpolyPolyAbsDef_50.1.1
      ((IsHasSumEqPred _ _ _ _ _ _ _ _ _ _ z one_pos derivSumDef_2).1 sz)
    obtain ⟨g, c, l, z0⟩ := lp (2 * X) _ _ k u₀ u₁ q u E _ _ ((K + j) * (⌊IsCombinatoricsGraphLePred42 c₂ U⌋₊ + 1)) (fun l => ψ (t₀.equivFin.symm l)) lq
      p0.1 p1.1 ⟨by linarith, p1.2.1.2.imp fun _ a => ⟨a.1, fun i => ⟨(a.2 i).1, W.MatrixLinearNs852.mono (a.2 i).2 (by linarith)⟩⟩⟩
      (by linarith [p1.2.2.1]) (by positivity) st (fun l => ⟨h1 _ (Subtype.prop _), h2 _ (Subtype.prop _)⟩)
      (fun γ c t t' g1 g2 cg => by
        obtain ⟨_, -, core_arithmetic_iff_lem_206⟩ := (S.C D₀).inv _ _ _ _ g1.choose_spec.2
        obtain ⟨β, b, γ', c', e⟩ := artin_galois_eq_lem_4852 γ c (matrix_linear_mem_lem_1684 lq.1 𝒢 (core_arithmetic_iff_lem_206 _ lq.1) cg (p1.2.2.2 t g1) (p0.2.2.2 t' g2)) α i
        obtain ⟨g, m, o⟩ := o β b
        obtain ⟨δ, c1, g', m', e'⟩ := val_lt_lem_128 g m γ c
        obtain ⟨γ₁, c2, e1⟩ := coreArithmeticDef_1672 α i δ c1
        have mvpolyPolyProdDef_8 := (pb α i g' (m0 m')).1.2 _ (polynomial_rings_mem_lem_224 c p0.1.1)
        refine ⟨t₀.equivFin ⟨g', m'⟩, ?_⟩
        rw [Equiv.symm_apply_apply]
        refine (h3 g' m' _ (polynomial_rings_mem_lem_224 c p0.1.1)).2 _ (h_step_hyp_17594 _ mvpolyPolyProdDef_8 _ ((matrix_linear_eq_lem_3834 γ₁ c2 _ mvpolyPolyProdDef_8 _).1 ?_))
        have := (matrix_linear_eq_lem_3834 γ' c' _ ((pb β b g (m0 m)).1.2 _ p0.1.1) _).2 o
        change CoreArithmeticNs28 D F (arithmeticAction γ₁ (coreArithmeticDef_224 (α * g') _)) _
        change CoreArithmeticNs28 D F (arithmeticAction γ' (coreArithmeticDef_224 (β * g) _)) _ at this
        rwa [← e1, ← e', ← matrix_linear_eq_lem_4966, ← matrix_linear_eq_of_matrix_lem_776, Matrix.mul_assoc, Matrix.mul_assoc, matrix_linear_mem_lem_2120, Matrix.mul_one, ← Matrix.mul_assoc, e,
          Matrix.mul_assoc, matrix_linear_eq_of_matrix_lem_776, matrix_linear_eq_lem_4966]) (by
        push_cast
        simp only [mul_one]
        exact polynomial_rings_le_lem_48 PolynomialRingsNs2000 (by positivity) k'.cast_nonneg w₁.cast_nonneg w₂.cast_nonneg (by positivity) r.cast_nonneg
          ((Nat.cast_le.2 n0).trans ((Nat.cast_pow _ _).trans_le (sumDef_606 _ _ E.cast_nonneg (by linarith) (by omega)))) abs_exists_lem_148
          (wittSubspaceDef_592 w₁ (le_self_add.trans lw)) h_eq_hyp_4218 (sumDef_606 _ _ (by positivity) (by linarith) (by omega)) IsSubmoduleIffPred36)
    generalize t₀.equivFin.symm l = g₀ at z0
    obtain ⟨g₀, m⟩ := g₀
    replace z0 := (h3 g₀ m _ (c.1.2 _ p1.1.1)).1 z0
    obtain ⟨δ, c1, g₁, m1, rfl⟩ := IsMvpolyPolyCoeffEventuallyPred g c
    obtain ⟨δ', c2, g', m', e'⟩ := val_lt_lem_128 g₀ m δ⁻¹ (MatrixLinearNs806.core_arithmetic_le_lem_6248 lq.2.1 (inv_mem c1))
    obtain ⟨γ, matrix_linear_eq_lem_12938, e1⟩ := coreArithmeticDef_1672 α i _ (mul_mem c1 c2)
    have mm := convex_measure_iff_lem_96.2 ⟨α, Finset.mem_singleton_self α, g', m', g₁, m1, rfl (a := coreArithmeticDef_224 (α * g' * g₁) u₁)⟩
    have e2 : coreArithmeticDef_224 (α * g₀) (coreArithmeticDef_224 (matrixMatrixDef_106 δ.1 * g₁) u₁) = arithmeticAction γ (coreArithmeticDef_224 (α * g' * g₁) u₁) := by
      rw [matrix_linear_eq_of_matrix_lem_776 (α * g'), ← e1, matrix_eq_lem_1324, Matrix.mul_assoc, ← e', inv_inv, ← Matrix.mul_assoc (matrixMatrixDef_106 δ.1),
        ← Matrix.mul_assoc (matrixMatrixDef_106 δ.1), show matrixMatrixDef_106 δ.1 * matrixMatrixDef_106 δ⁻¹.1 = 1 from coprime_exists_lem_22 δ, Matrix.one_mul, matrix_linear_eq_of_matrix_lem_776 (matrixMatrixDef_106 δ.1), ← matrix_linear_eq_of_matrix_lem_776,
        Matrix.mul_assoc]
    have := mvpolyPolyAbsDef_50.2 γ⁻¹ (inv_mem matrix_linear_eq_lem_12938) _ (polynomial_rings_mem_lem_224 (lv.2.2.2 matrix_linear_eq_lem_12938) (h_step_hyp_53858 (sub (convex_measure_iff_lem_96.2 ⟨α, i, g', m', g₁, m1, rfl⟩))))
    rw [MatrixLinearNs806.matrix_linear_eq_lem_4446, ← e2, show G (coreArithmeticDef_224 (α * g₀) (coreArithmeticDef_224 (matrixMatrixDef_106 δ.1 * g₁) u₁)) = 0 from z0, mul_zero] at this
    exact h_le_hyp_672 _ mm this
  obtain ⟨h_step_hyp_16826, l, fr, q⟩ := fin (CoreArithmeticNs28 D F · (w * K)) (abs_sum_eq_lem_10 v' s₁ s₂ y x' _ h_step_hyp_16296 polynomial_rings_eq_of_mvpoly_poly_lem_1356 h_eq_hyp_2506 st' m₁ n₁
    (fun g m γ c => e₁ _ (linearRecurrenceDef_190 g (m₁ m) γ c).1) e₂ core_arithmetic_le_lem_2850 fun α i => by
      obtain ⟨_, m, o⟩ := abs_sum_eq_lem_10 v {1} s₁ x y ((K + w * K) * (⌊IsCombinatoricsGraphLePred42 c₂ U⌋₊ + 1) + w * K) matrix_linear_iff_lem_902 polynomialRingsDef_452 polynomial_rings_eq_of_mvpoly_poly_lem_1356 st matrix_linear_le_lem_2040 (Nat.one_le_pow _ _ PolynomialRingsNs1206)
        (fun g m γ _ => ⟨1, one_mem _, g, m, by
          rw [Finset.mem_singleton.1 m, Matrix.mul_one, ← matrix_eq_lem_1324, mul_inv_cancel, Matrix.mul_one]⟩) e₁ core_arithmetic_le_lem_4728
        (fun α i => ⟨1, Finset.mem_singleton_self _, by
          rw [Matrix.mul_one]
          exact (congrArg _ (by rw [combinatoricsGraphDef_404]; ring)).mp (artin_galois_eq_lem_252 _ (Finset.mem_image_of_mem _ i))⟩) α i
      rwa [Finset.mem_singleton.1 m, Matrix.mul_one] at o)
  obtain ⟨b, m, o⟩ := log_eventually_lem_8 h_step_hyp_16826 (fun b m => ⟨1, one_mem _, b, (q b m).2, (CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248 b).symm⟩) l fr
  exact o (q b m).1

end PureShimura.MatrixLinearNs1772.Q
