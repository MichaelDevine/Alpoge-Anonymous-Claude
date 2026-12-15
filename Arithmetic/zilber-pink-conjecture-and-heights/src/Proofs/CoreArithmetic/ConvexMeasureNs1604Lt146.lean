import Proofs.ArtinGalois.ConvexMeasureNs1604PolynomialRingsExists
import Proofs.ArtinGalois.MatrixLinearNs2068NcardSuppEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.ConvexMeasureNs1604
open PureShimura.MatrixLinearNs806 hiding k
open Matrix PureShimura.L PureShimura.MatrixLinearNs806.CoreArithmeticNs170 PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.TensorLiouvilleNs16.T PureShimura.SchemesCurvesNs
open PureShimura.CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 IsSumEqZeroPred4 CoreArithmeticNs226 IsArtinGaloisExistsPred334 CoreArithmeticNs812 IsMultiplicativeSpectrumPoint ArtinGaloisNs2378 ZetaLSeriesNs44)
variable {T : CombinatoricsGraphNs618} {D D' E : PolynomialRingsNs280} {o : ArtinGaloisNs300 T D} {m m' : T.MatrixLinearNs1644} {x x' : T.X} {g : T.G} {V : ValuationSubring ℂ} {A A' : Subgroup T.G} {d M p : ℕ}

theorem val_lt_lem_146 (a : m.ArtinGaloisNs1088 V x) {t : ℂˣ} (u : V.valuation (t.1 - 1) < 1) : m.MatrixLinearNs774 V A (t • x) x := ⟨a.tensor_liouville_prop_lem_2 (matrix_lt_lem_42 V u), a, fun f b => by
  have k : ∀ j : ℕ, V.valuation (t.1 ^ j - 1) < 1 := fun j => by
    induction j with
    | zero => simp
    | succ j i => rw [pow_succ]; exact val_lt_lem_276 V i u
  have e := artin_galois_eq_lem_920 f x 1
  rw [one_smul] at e
  rw [← e, ← artin_galois_eq_lem_920, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
  rw [← mul_sub, map_mul, Units.val_one, one_pow]
  exact mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff _).2 (val_lt_lem_84 a.1 (coeff_mem_lem_16 b j))) zero_le (k j)⟩
theorem core_arithmetic_exists_lem_1254 (le : A ≤ m.Γ) (a : g ∈ m.Γ) {s s' : ℂˣ} (c : m.MatrixLinearNs774 V A (s • g • x) (s' • x)) : m.MatrixLinearNs774 V A (g • s' • x) (s' • x) := by
  rw [show s • g • x = (s * s'⁻¹) • g • s' • x by rw [T.polynomialRingsDef_124, mul_smul, inv_smul_smul]] at c
  obtain ⟨_, k, u⟩ := (supp_val_iff_lem.1 c.2.1).2
  obtain ⟨i, r⟩ := coreArithmeticDef_100 k
  have e := c.2.2 _ (m.artin_galois_le_lem_568 le (m.core_arithmetic_mem_lem_880 V i))
  rw [schemes_curves_eq_lem_1672 (s * s'⁻¹), combinatorics_graph_mem_lem_82 a, ← sub_one_mul, map_mul, u i r, mul_one] at e
  exact ⟨c.2.1.smul a, c.2.1, fun f b => by
    simpa only [sub_sub_sub_cancel_left] using Valuation.map_sub_lt _ (c.2.2 f b) ((val_lt_lem_146 (c.2.1.smul a) e).2.2 f b)⟩
theorem core_arithmetic_eq_lem_20724 (i : m.MatrixLinearNs62 V m' g) (val_lt_lem_128 : ∀ a ∈ A, g * a * g⁻¹ ∈ A') (c : m.MatrixLinearNs774 V A x x') : m'.MatrixLinearNs774 V A' (g • x) (g • x') :=
  ⟨(i.2 x).2 c.1, (i.2 x').2 c.2.1, fun f b => by
    have := c.2.2 (T.ρ g⁻¹ f) (m.val_exists_lem_148.2 ⟨fun a r => by
      rw [← artin_galois_exists_lem_764, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, artin_galois_exists_lem_764, (m'.val_exists_lem_148.1 b).1 _ (val_lt_lem_128 a r)], (m.val_exists_lem_148.1 ((i.1 _).1 (by
        rw [artin_galois_eq_lem_12]; exact m'.val_exists_lem_148.2 ⟨fun t r => by simp [Subgroup.mem_bot.1 r], (m'.val_exists_lem_148.1 b).2⟩))).2⟩)
    rwa [artin_galois_eq_lem_146, artin_galois_eq_lem_146, inv_inv] at this⟩
theorem matrix_linear_mem_lem_924 {α : CombinatoricsGraphNs978 D'.n D.n ℚ} {γ : matrixLinearDef_768 D.n} (h : ArtinGaloisNs3002 D D' d α) (a : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * d ^ 2)) :
    ∃ γ' ∈ D'.core_arithmetic_eq_of_matrix_lem_476 M, α * matrixMatrixDef_106 γ.1 = matrixMatrixDef_106 γ'.1 * α := by
  obtain ⟨β, k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := core_arithmetic_exists_lem_1094 h
  obtain ⟨A, eA⟩ := core_arithmetic_exists_lem_394 h
  obtain ⟨B, eB⟩ := core_arithmetic_exists_lem_394 k
  choose Z IsConvexMeasureExistsPred82 using core_arithmetic_mem_lem_1012 a
  have e0 : matrixMatrixDef_106 γ.1 = 1 + ((M : ℚ) * d ^ 2) • matrixMatrixDef_106 (of Z) := Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℚ) (IsConvexMeasureExistsPred82 i j)
    by_cases c : i = j <;> simp [c, one_apply] at this ⊢ <;> linear_combination this
  have e : matrixMatrixDef_106 (1 + (M : ℤ) • (A * (of Z * B))) = α * (matrixMatrixDef_106 γ.1 * β) := by
    rw [matrix_eq_lem_684, matrix_eq_lem_300, matrix_eq_lem_1918, Int.cast_natCast, matrix_eq_lem_1324, matrix_eq_lem_1324, eA, eB, e0]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, linear_recurrence_eq_lem_500, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
  obtain ⟨γ', b, c⟩ := artin_galois_le_lem_2804 (M := M) (e ▸ core_arithmetic_eq_lem_7758 (complex_analytic_prop_lem_10 (complex_analytic_prop_lem_10 k (core_arithmetic_exists_lem_732 a).choose_spec).choose_spec h).choose_spec)
    fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl
  exact ⟨γ', b, by rw [c, e, Matrix.mul_assoc, Matrix.mul_assoc, linear_recurrence_eq_lem_486, Matrix.mul_one]⟩
theorem core_arithmetic_mem_lem_524 {α : CombinatoricsGraphNs978 D'.n D.n ℚ} {β : CombinatoricsGraphNs978 E.n D.n ℚ} {δ : CombinatoricsGraphNs978 E.n D'.n ℚ} (h : β * o.mat g = δ * α) (k : ArtinGaloisNs3002 D' E d δ)
    (l : ConvexMeasureCellNs8 o α (M * d ^ 2) A) (l' : ConvexMeasureCellNs8 o β M A') : ∀ a ∈ A, g * a * g⁻¹ ∈ A' := fun a r => by
  obtain ⟨γ, b, e⟩ := (l a).1 r
  obtain ⟨γ', b', e'⟩ := matrix_linear_mem_lem_924 k b
  refine (l' _).2 ⟨γ', b', ?_⟩
  rw [map_mul, map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc δ, e, ← Matrix.mul_assoc δ, e', Matrix.mul_assoc _ δ,
    ← h, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
theorem val_prod_exists_lem_2 (c2 : F.ArtinGaloisNs674) : IsCoreArithmeticMemPred62 := fun _ _ a _ b => MatrixLinearNs826.MatrixLinearNs2068.ncard_supp_eq_zero_of_lin_indep_lem c2 a b

theorem complex_analytic_prop_lem_44 : IsPolynomialRingsEqPred1590 := by
  classical
  intro artinGaloisDef_260 abs_subset_lem mvpoly_poly_le_of_submodule_lem matrixDetMatrixDef_20 sg fr ta bv h2 matrix_linear_le_of_matrix_lem_2 polynomial_rings_eq_lem_4406 mvpolyPolyDef_182 mvpoly_poly_ideal_mem_lem_34 val_eq_of_prime_lem_22 dl S D D'
  have IsMvpolyPolyCardExistsPred10 : ∀ D D' : PolynomialRingsNs280, IsPrimeValExistsPred4 fun p V => ∀ h d α y, ArtinGaloisNs3002 D D' d α → WittSubspaceNs1056 (S.C D) y → IsArtinGaloisExistsPred334 (p := p) ⟨V, h⟩ (S.C D) y →
      IsArtinGaloisExistsPred334 (p := p) ⟨V, h⟩ (S.C D') (mvpoly_poly_eq_lem_4 α y) := fun D D' => by
    obtain ⟨Q, q, k⟩ := dl D' (S.C D')
    refine matrix_linear_eq_of_prime_val_lem_2 (matrix_linear_eq_lem_4194 (val_eq_of_prime_lem_22 D (S.C D)) (matrix_linear_eq_lem_4194 k (card_prod_zmod_mem_lem D.n q))) fun p V _ _ ⟨a, b, c⟩ h d α y e al it => ?_
    obtain ⟨s, u⟩ := a h y al it
    have core_arithmetic_ne_zero_lem_70 := Nat.mul_pos three_pos (pow_pos e.1 2)
    refine b h (insert ((S.C D').ζ 3) (s ∪ core_arithmetic_le_lem_6802 (S.C D) (3 * d ^ 2) y)) _ (core_arithmetic_prop_lem_1610 artinGaloisDef_260 mvpolyPolyDef_182 e q (Finset.mem_insert_self _ _)
      (combinatorics_graph_le_of_card_lem (fun a t => by simp [t]) (u Q c)) fun σ w f n _ => ?_)
    obtain ⟨w', n', c'⟩ := core_arithmetic_exists_lem_1206 artinGaloisDef_260 core_arithmetic_ne_zero_lem_70 (Dvd.intro _ rfl) al fun a t => f a (by simp [t])
    exact core_arithmetic_dvd_lem_168 (tensor_liouville_iff_lem_72 mvpoly_poly_le_of_submodule_lem n' n core_arithmetic_ne_zero_lem_70) c'
  have lv : ∀ {T D D' o α C m}, (∃ d, ArtinGaloisNs3002 D D' d α) → Is (T := T) (D := D) (D' := D') o α C 3 m → ∀ {p} (v : CoreArithmeticNs226 p) {N}, ArtinGaloisNs636 m v.V p →
      N ∈ IsSumEqZeroPred4 D'.n p → 3 ∣ N → ∃ A, ConvexMeasureCellNs8 o α N A ∧ m.ConvexMeasureSitesNs A ∧ m.SchemesCurvesNs856 v.V A ∧ ∀ x x', IsMultiplicativeSpectrumPoint v C N 0 (IsConvexMeasureExistsPred2 o α x) (IsConvexMeasureExistsPred2 o α x') ↔
        ∃ s s' : ℂˣ, m.MatrixLinearNs774 v.V A (s • x) (s' • x') := fun h is p v N tac_step_4 al t =>
    let ⟨A, a, b, c⟩ := (matrix_linear_le_of_matrix_lem_2 _ _ _ _ _ _ _ h is).2.2.2.2 N al.1 t
    have e := ta _ _ _ _ tac_step_4 A b (c p tac_step_4.1 al)
    ⟨A, a, b, e, polynomial_rings_eq_lem_4406 _ _ _ _ _ _ _ h is p v N A tac_step_4 al.1 t a e⟩
  have t1 : IsPrimeValExistsPred4 fun p V => ∀ h, ∀ M ∈ IsSumEqZeroPred4 D.n p, ArtinGaloisNs2378 (p := p) ⟨V, h⟩ (S.C D) (3 * M) 0 := by
    obtain ⟨T, o, m, is⟩ := tower matrixDetMatrixDef_20 (S.C D)
    obtain ⟨c1, -, matrix_linear_eq_lem_12938, -⟩ := matrix_linear_le_of_matrix_lem_2 T D D o 1 _ m (schemes_curves_mem_lem_272 D) is
    refine matrix_linear_eq_of_prime_val_lem_2 (matrix_linear_eq_lem_4194 (sg T m o.can.1) (card_prod_zmod_mem_lem D.n three_pos)) fun p V _ _ ⟨tac_step_4, a3⟩ h M al y y' sp => ?_
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    obtain ⟨A₀, l₀, -, -, k₀⟩ := lv (schemes_curves_mem_lem_272 D) is ⟨V, h⟩ tac_step_4 a3 dvd_rfl
    obtain rfl : A₀ = m.Γ := Subgroup.ext fun g => (l₀ g).trans (is.core_arithmetic_eq_of_matrix_lem_476 g).symm
    obtain ⟨A, l, n, measurableDef_2, k⟩ := lv (schemes_curves_mem_lem_272 D) is ⟨V, h⟩ tac_step_4 (card_sum_le_lem_134 a3 al) (Dvd.intro _ rfl)
    refine ⟨?_, fun γ a sp => ⟨?_, fun z i _ j => ⟨∑ r, CoreArithmeticNs3762.coeff_deg_sum_mem_lem (matrixMatrixDef_106 γ.1 - 1) j r * z r, sum_mem fun r _ => mul_mem ?_ (i r), by
      rw [pow_zero, one_mul]; rfl⟩⟩⟩
    · obtain ⟨s, s', c⟩ := (k₀ x x').1 sp
      obtain ⟨g, a, c⟩ := (fr T m V p tac_step_4 A).2 n _ _ c
      obtain ⟨γ, b, e⟩ := (is.core_arithmetic_eq_of_matrix_lem_476 g).1 a
      exact ⟨γ, b, polynomial_rings_nonempty_lem e x ▸ (k _ _).2 ⟨s, s', T.polynomialRingsDef_124 g s x ▸ c⟩⟩
    · obtain ⟨g, e⟩ := matrix_linear_eq_lem_12938 _ _ (core_arithmetic_exists_lem_732 a).choose_spec
      have b := (is.core_arithmetic_eq_of_matrix_lem_476 g).2 ⟨γ, a, e⟩
      obtain ⟨s, s', c⟩ := (k (g • x) x).1 ((polynomial_rings_nonempty_lem e x).symm ▸ sp)
      exact artin_galois_mem_lem_970 l e ((fr T m V p tac_step_4 A).1 n.op n.le measurableDef_2 g b _ (core_arithmetic_exists_lem_1254 n.le b c))
    · by_cases c : j = r <;> simp [c, one_apply, sub_mem]
  have t2 : IsPrimeValExistsPred4 fun p V => ∀ h, ∀ y ∈ D.X, D.sd y = 0 → IsArtinGaloisExistsPred334 (p := p) ⟨V, h⟩ (S.C D) y := by
    obtain ⟨Q, q, k⟩ := dl D (S.C D)
    exact matrix_linear_eq_of_prime_val_lem_2 (matrix_linear_eq_lem_4194 k (card_prod_zmod_mem_lem D.n q)) fun p V hp _ ⟨a, b⟩ h y i z =>
      let ⟨s, u⟩ := mvpoly_poly_ideal_mem_lem_34 D (S.C D) y p ⟨V, h⟩ (((abs_subset_lem D).2.1 y i).2 z) hp; a h s y (u Q b)
  have matrix_linear_le_lem_2088 : IsPrimeValExistsPred4 fun p V => ∀ h d α, ArtinGaloisNs3002 D D' d α → (∀ y, IsArtinGaloisExistsPred334 (p := p) ⟨V, h⟩ (S.C D) y → IsArtinGaloisExistsPred334 (p := p) ⟨V, h⟩ (S.C D') (mvpoly_poly_eq_lem_4 α y)) ∧
      ∀ M ∈ IsSumEqZeroPred4 D.n p, d ∈ IsSumEqZeroPred4 D.n p → ∀ y y', IsMultiplicativeSpectrumPoint (p := p) ⟨V, h⟩ (S.C D) (3 * M * d ^ 2) 0 y y' →
        IsMultiplicativeSpectrumPoint (p := p) ⟨V, h⟩ (S.C D') (3 * M) 0 (mvpoly_poly_eq_lem_4 α y) (mvpoly_poly_eq_lem_4 α y') := by
    by_cases ex : ∃ α d, ArtinGaloisNs3002 D D' d α
    swap
    · exact matrix_linear_eq_lem_8618 fun _ _ _ d α k => absurd ⟨α, d, k⟩ ex
    obtain ⟨α₀, h₀⟩ := ex
    let P : Fin 2 → Σ E : PolynomialRingsNs280, CombinatoricsGraphNs978 E.n D.n ℚ := ![⟨D, 1⟩, ⟨D', α₀⟩]
    obtain ⟨T, o, k⟩ := matrixDetMatrixDef_20 D 2 (fun i => (P i).1) (fun i => S.C _) (fun i => (P i).2) (fun _ => 3) two_pos
      (Fin.forall_fin_two.2 ⟨⟨schemes_curves_mem_lem_272 D, three_pos, dvd_rfl⟩, h₀, three_pos, dvd_rfl⟩)
    obtain ⟨m, is⟩ : ∃ m, Is o 1 (S.C D) 3 m := k 0
    obtain ⟨m', is'⟩ : ∃ m, Is o α₀ (S.C D') 3 m := k 1
    clear k P
    obtain ⟨c1, c2, -⟩ := matrix_linear_le_of_matrix_lem_2 T D D o 1 _ m (schemes_curves_mem_lem_272 D) is
    obtain ⟨-, h_le_hyp_13938, -⟩ := matrix_linear_le_of_matrix_lem_2 T D D' o α₀ _ m' h₀ is'
    refine matrix_linear_eq_of_prime_val_lem_2 (matrix_linear_eq_lem_4194 (matrix_linear_eq_lem_4194 (sg T m o.can.1) (sg T m' o.can.1)) (matrix_linear_eq_lem_4194 (matrix_linear_eq_lem_4194 (IsMvpolyPolyCardExistsPred10 D D') (IsMvpolyPolyCardExistsPred10 D' D)) (card_prod_zmod_mem_lem D.n three_pos)))
      fun p V _ _ ⟨⟨tac_step_4, matrix_linear_prop_of_submodule_val_lem⟩, ⟨f, f'⟩, a3⟩ h d α k => ?_
    obtain ⟨β₀, k₀, -, j₀⟩ := core_arithmetic_exists_lem_1094 h₀.choose_spec
    obtain ⟨β, k', j, -⟩ := core_arithmetic_exists_lem_1094 k
    obtain ⟨g, e⟩ := (o.inj.2 _).2 (complex_analytic_prop_lem_10 k k₀)
    have e1 : α₀ * o.mat g = α * (1 : CoreArithmeticNs1920 D.n ℚ) := by rw [e, ← Matrix.mul_assoc, j₀, Matrix.one_mul, Matrix.mul_one]
    have e2 : (1 : CoreArithmeticNs1920 D.n ℚ) * o.mat g⁻¹ = β * α₀ := by
      rw [← j, ← Matrix.mul_one α, ← e1, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
    have w := (bv T m m' V p g tac_step_4 fun x r a => ((h_le_hyp_13938 _).2.2.2 p ⟨V, h⟩).2 ((combinatorics_graph_mem_lem_208 e1 x).symm ▸ f h d α _ k ((c2 x).2.1 r)
      (((c2 x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have w' := (bv T m' m V p g⁻¹ matrix_linear_prop_of_submodule_val_lem fun x r a => ((c2 _).2.2.2 p ⟨V, h⟩).2 ((combinatorics_graph_mem_lem_208 e2 x).symm ▸ f' h d β _ k' ((h_le_hyp_13938 x).2.1 r)
      (((h_le_hyp_13938 x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have q : ∀ x, (∃ s : ℂˣ, m.ArtinGaloisNs1088 V (s • x)) ↔ ∃ s : ℂˣ, m'.ArtinGaloisNs1088 V (s • g • x) := fun x =>
      ⟨fun ⟨s, a⟩ => let ⟨t, b⟩ := w _ a; ⟨t * s, by rwa [mul_smul, ← T.polynomialRingsDef_124 g s]⟩,
        fun ⟨s, a⟩ => let ⟨t, b⟩ := w' _ a; ⟨t * s, by rwa [T.polynomialRingsDef_124, inv_smul_smul, ← mul_smul] at b⟩⟩
    refine ⟨fun y it => ?_, fun M al ad y y' sp => ?_⟩
    · obtain ⟨x, rfl, -⟩ := c1 y it.choose_spec.1
      exact combinatorics_graph_mem_lem_208 e1 x ▸ ((h_le_hyp_13938 _).2.2.2 p ⟨V, h⟩).1 ((q x).1 (((c2 x).2.2.2 p ⟨V, h⟩).2 it))
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    have n := (core_arithmetic_eq_lem_7758 k).2.1
    obtain ⟨A, l, n1, measurableDef_2, core_arithmetic_le_lem_4728⟩ := lv (schemes_curves_mem_lem_272 D) is ⟨V, h⟩ tac_step_4 (card_sum_le_lem_134 (card_sum_le_lem_134 a3 al) (core_arithmetic_lt_lem_556 ad 2)) ((Dvd.intro _ rfl).mul_right _)
    obtain ⟨A', l', polynomial_rings_not_lem_24, -, core_arithmetic_le_lem_2850⟩ := lv h₀ is' ⟨V, h⟩ matrix_linear_prop_of_submodule_val_lem (n ▸ card_sum_le_lem_134 a3 al) (Dvd.intro _ rfl)
    obtain ⟨B, l'', convexMeasureDef_106, et', -⟩ := lv h₀ is' ⟨V, h⟩ matrix_linear_prop_of_submodule_val_lem (n ▸ card_sum_le_lem_134 a3 (core_arithmetic_lt_lem_556 ad 2)) (Dvd.intro _ rfl)
    obtain ⟨s, s', c⟩ := (core_arithmetic_le_lem_4728 x x').1 sp
    rw [← combinatorics_graph_mem_lem_208 e1, ← combinatorics_graph_mem_lem_208 e1]
    refine (core_arithmetic_le_lem_2850 _ _).2 ⟨s, s', ?_⟩
    rw [← T.polynomialRingsDef_124, ← T.polynomialRingsDef_124]
    exact core_arithmetic_eq_lem_20724 (h2 T m m' V p g A B o.can.1 tac_step_4 matrix_linear_prop_of_submodule_val_lem n1.le convexMeasureDef_106.le measurableDef_2 et' (fun a r => polynomial_rings_not_lem_24.le (core_arithmetic_mem_lem_524 e1 k l l' a r))
      (by simpa only [inv_inv] using core_arithmetic_mem_lem_524 e2 k' l'' is.core_arithmetic_eq_of_matrix_lem_476) q) (core_arithmetic_mem_lem_524 e1 k l l') c
  obtain ⟨N, a, b⟩ := matrix_linear_eq_lem_4194 t1 (matrix_linear_eq_lem_4194 t2 matrix_linear_le_lem_2088)
  refine ⟨N, a, fun p hp n v => ?_⟩
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := b p hp n v.V v.lt
  exact ⟨fun M al => ⟨mvpoly_poly_eq_lem_1986 v.lt M al, fun d ad α y y' k => (polynomial_rings_eq_lem_3516 v.lt d α k).2 M al ad y y'⟩, fun d α y k => (polynomial_rings_eq_lem_3516 v.lt d α k).1 y, polynomial_rings_eq_lem_4406 v.lt⟩

end PureShimura.ConvexMeasureNs1604
