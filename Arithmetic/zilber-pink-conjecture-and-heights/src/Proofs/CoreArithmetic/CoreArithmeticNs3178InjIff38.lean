import Proofs.CoreArithmetic.CoreArithmeticNs3178PolyAbsEq
import Proofs.CoreArithmetic.CoreArithmeticNs300CoreArithmeticExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs3178
open Matrix CoreArithmeticNs170 MatrixLinearNs2118
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 CoreArithmeticNs4008 SchemesCurvesNs450 IsMatrixMatrixExistsPred24 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4)
open CoreArithmeticNs3740 (AbelianHeightsNs490 MatrixLinearNs974 SchemesCurvesNs922 matrixMatrixDef_106 IsMvpolyPolyAbsExistsPred12)
variable {m X Y B : ℕ} {D D₀ : PolynomialRingsNs280} {ρ : Fin D.n → CoreArithmeticNs1920 m ℚ} {ψ a : CoreArithmeticNs1920 m ℚ} {z : CoreArithmeticNs1920 m ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {e : Fin 2 → CoreArithmeticNs1920 m ℚ}
  {y : IsPolynomialRingsEqPred490 D.n ℝ} {q : ℚ} {α : CoreArithmeticNs1920 D.n ℚ} {γ : matrixLinearDef_768 D.n} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ}
theorem inj_iff_lem_38 (R : CoreArithmeticNs3162 ρ ψ a z y t e X q) (l : X ≤ Y) : CoreArithmeticNs3162 ρ ψ a z y t e Y q :=
  let ⟨b, c, d, f, g, h⟩ := R.den
  { R with
    cut := ⟨R.cut.1, R.cut.2.1, R.cut.2.2.1.trans (Nat.cast_le.2 l), R.cut.2.2.2⟩
    den := ⟨fun k => tensor_liouville_le_lem_152 (b k) l, tensor_liouville_le_lem_152 c l, tensor_liouville_le_lem_152 d l, f, g.trans (Nat.cast_le.2 l), fun i => ⟨tensor_liouville_le_lem_152 (h i).1 l, tensor_liouville_le_lem_152 (h i).2 l⟩⟩
    mvpoly_poly_tot_deg_le_lem_20 := ⟨R.mvpoly_poly_tot_deg_le_lem_20.1, R.mvpoly_poly_tot_deg_le_lem_20.2.1, fun v => (R.mvpoly_poly_tot_deg_le_lem_20.2.2 v).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (MatrixLinearNs2072.matrix_linear_le_lem_2120 R.cut.2.1 v))⟩ }
theorem core_arithmetic_le_lem_2792 {m₀ ρ₀ h_eq_hyp_6376 a₀ z₀ e₀} (h : PolynomialRingsNs1332 (m₀ := m₀) ρ ψ a z ι ρ₀ h_eq_hyp_6376 a₀ z₀ e₀ e X) (l : X ≤ Y) : PolynomialRingsNs1332 ρ ψ a z ι ρ₀ h_eq_hyp_6376 a₀ z₀ e₀ e Y :=
  h.imp fun _ k => ⟨fun b => ⟨(k.1 b).1, fun d => tensor_liouville_le_lem_152 ((k.1 b).2.1 d) l, (k.1 b).2.2⟩, k.2⟩
theorem det_lt_lem_14 (h : IsMatrixPrimeNormExistsPred4 D₀ D ι X X) (l : X ≤ Y) : IsMatrixPrimeNormExistsPred4 D₀ D ι Y Y :=
  ⟨tensor_liouville_le_lem_152 h.1 l, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Nat.cast_le.2 l), h.2.2.2.2.2⟩
theorem core_arithmetic_eq_lem_17118 (sum_eq_lem_2258 : IsCoprimeMemPred4) (s : IsPolynomialRingsNeZeroPred D) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (n : MatrixLinearNs974 D B α) : MatrixLinearNs974 D B (matrixMatrixDef_106 γ * α) := by
  choose A hA using (((L.card_abs_eq_lem_4 D 3).1 γ).1 h).2
  refine ⟨MatrixLinearNs2072.det_eq_lem_328 (core_arithmetic_eq_of_matrix_lem_184 h) n.1, card_exists_lem_12 _ α ▸ CoreArithmeticNs3740.A.matrix_linear_mem_lem_2124 (sum_eq_lem_2258 D _ 1 s (core_arithmetic_eq_of_matrix_lem_184 h) (Nat.coprime_one_left 3) ?_) n.2.1,
    one_mul B ▸ matrix_eq_lem_466 (MatrixLinearNs2072.mvpoly_poly_mem_lem_126 _) n.2.2⟩
  convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
  ext i j
  have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
  simp only [Matrix.sub_apply, Matrix.one_apply] at this
  push_cast at this
  simp [matrixMatrixDef_106, Matrix.one_apply, this]
theorem zmodZmodDef_10 (sum_eq_lem_2258 : IsCoprimeMemPred4) (s : IsPolynomialRingsNeZeroPred D) (B : ℕ) (t : CoreArithmeticNs1920 D.n ℚ) : ∃ α : CoreArithmeticNs1920 D.n ℚ → CoreArithmeticNs1920 D.n ℚ, ∀ l, SchemesCurvesNs922 D B t l → MatrixLinearNs974 D B (α l) ∧
    l * α l = α l * t ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ γ' ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, matrixMatrixDef_106 γ * α l = matrixMatrixDef_106 γ' * α (matrixMatrixDef_106 γ * l * matrixMatrixDef_106 γ⁻¹) := by
  let P := fun l α => MatrixLinearNs974 D B α ∧ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, l * (matrixMatrixDef_106 γ * α) = matrixMatrixDef_106 γ * α * t
  have c : ∀ γ (M : CoreArithmeticNs1920 D.n ℚ), matrixMatrixDef_106 γ⁻¹ * (matrixMatrixDef_106 γ * M) = M := fun γ M => by rw [← mul_assoc, (matrix_linear_mem_lem_2120 γ).2, one_mul]
  have p : ∀ l, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, P (matrixMatrixDef_106 γ * l * matrixMatrixDef_106 γ⁻¹) = P l := fun l γ h => funext fun α => propext (and_congr_right fun _ =>
    ⟨fun ⟨δ, u, v⟩ => ⟨γ⁻¹ * δ, mul_mem (inv_mem h) u, by simpa only [matrix_eq_lem_1324, mul_assoc, c] using congrArg (matrixMatrixDef_106 γ⁻¹ * ·) v⟩,
      fun ⟨δ, u, v⟩ => ⟨γ * δ, mul_mem h u, by simpa only [matrix_eq_lem_1324, mul_assoc, c] using congrArg (matrixMatrixDef_106 γ * ·) v⟩⟩)
  have k : ∀ l, SchemesCurvesNs922 D B t l → P l (Classical.epsilon (P l)) := fun l ⟨α, u, v⟩ => Classical.epsilon_spec (p := P l)
    ⟨α, u, 1⁻¹ * 1, mul_mem (inv_mem (one_mem _)) (one_mem _), by rwa [matrix_eq_lem_1324, mul_assoc, c]⟩
  choose! δ u v using fun l h => (k l h).2
  exact ⟨fun l => matrixMatrixDef_106 (δ l) * Classical.epsilon (P l), fun l h => ⟨core_arithmetic_eq_lem_17118 sum_eq_lem_2258 s (u l h) (k l h).1, v l h, fun γ m =>
    ⟨γ * δ l * (δ _)⁻¹, mul_mem (mul_mem m (u l h)) (inv_mem (u _ (matrix_linear_eq_lem_13144 CoreArithmeticNs3740.A.mvpolyPolySumDef sum_eq_lem_2258 s m h))), by
      simp only [p l γ m]; simp only [matrix_eq_lem_1324, mul_assoc, c]⟩⟩⟩
theorem tower (C : ℕ) : ∃ (u : ℕ → ℕ) (c : ℕ), C ≤ c ∧ Monotone u ∧ (∀ Y, C ≤ u Y ∧ Y + Y ≤ u Y ∧ Y * (Y * Y) * Y ≤ u Y ∧
    u (u (u (u Y))) ≤ (Y + 2) ^ c) ∧ ∀ {A Y c'}, A ≤ Y + Y → c' ≤ C → (A + 2) ^ c' ≤ u Y := by
  have p : ∀ {Y Y' a : ℕ}, Y' ≤ (Y + 2) ^ a → (Y' + Y' + 2) ^ (C + 4) ≤ (Y + 2) ^ ((a + 2) * (C + 4)) := fun {Y Y' a} h => by
    have : 0 < (Y + 2) ^ a := by positivity
    rw [pow_mul, pow_add (Y + 2) a]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (Y * Y), Nat.zero_le ((Y + 2) ^ a * (Y * Y + 4 * Y))]) _
  refine ⟨fun Y => (Y + Y + 2) ^ (C + 4), _, ?_, fun a b h => Nat.pow_le_pow_left (by omega) _, fun Y => ⟨le_trans (by omega) (MatrixLinearNs2072.matrix_linear_exists_lem_1464 _ _),
    le_trans (by omega) (Nat.le_self_pow (by omega) _), le_trans ?_ (Nat.pow_le_pow_right (i := 4) (by omega) (by omega)),
    p (p (p (p (a := 1) (by rw [pow_one]; omega))))⟩, fun h k => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
  · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  · exact le_trans (le_of_eq (by ring)) (Nat.pow_le_pow_left (show Y ≤ _ by omega) 4)
theorem core_arithmetic_prop_lem_3660 (sum_eq_lem_2258 : IsCoprimeMemPred4) (IsMatrixSumEqPred2 : IsMvpolyPolyAbsExistsPred12) (core_arithmetic_eq_lem_16174 : MatrixStruct18) (IsCoreArithmeticEqPred2272 : IsMatrixExistsPred128) (artin_galois_eq_lem_6632 : CoreArithmeticNs2176) (matrix_linear_eq_lem_4902 : IsMatrixLinearExistsPred8) (core_arithmetic_eq_lem_18274 : IsPolynomialRingsIffPred30) (artin_galois_eq_lem_7742 : IsArtinGaloisEqPred1722) (matrix_linear_eq_lem_3886 : IsSubmoduleExistsPred8) (matrixLinearDef_1608 : CoreArithmeticNs300.IsCoreArithmeticExistsPred344) :
    IsMatrixLinearExistsPred402 := by
  rintro D₀ y₀ t₀ ⟨m₀, ρ₀, h_eq_hyp_6376, a₀, z₀, e₀, matrix_linear_eq_lem_14106⟩
  choose H φ₀ c₀ y' s₀ h1 h2 H₁ φ₁ c₁ e₁ h4 h5 core_arithmetic_eq_lem_23628 h7 using matrix_linear_eq_lem_14106.sub
  refine ⟨⟨H, φ₀, c₀, y', s₀, fun i => ⟨h1 i, h2 i, fun j => ⟨_, _, _, h4 i j⟩⟩⟩, fun n => ?_⟩
  obtain ⟨c1, q, IsCoreArithmeticEqPred2272⟩ := IsCoreArithmeticEqPred2272 _ _ _ _ _ _ _ _ _ matrix_linear_eq_lem_14106 (core_arithmetic_eq_lem_16174 _ _ _ _ _ _ _ _ _ matrix_linear_eq_lem_14106) n
  obtain ⟨η, val_fld_3528, matrix_linear_eq_lem_4902⟩ := matrix_linear_eq_lem_4902 _ _ _ _ _ _ _ _ _ matrix_linear_eq_lem_14106
  obtain ⟨c2, _, -, matrix_linear_eq_lem_3886⟩ := matrix_linear_eq_lem_3886 _ _ _ matrix_linear_eq_lem_14106.cut n
  choose matrix_linear_eq_lem_12938 artin_galois_eq_lem_6632 using artin_galois_eq_lem_6632 n
  choose combinatoricsGraphDef_634 artin_galois_eq_lem_7742 using artin_galois_eq_lem_7742
  choose combinatoricsGraphDef_290 IsMatrixSumEqPred2 using sym IsMatrixSumEqPred2
  choose polynomial_rings_prop_lem_1164 matrixLinearDef_1608 using fun i j => matrixLinearDef_1608 _ _ _ _ _ _ _ _ _ i _ _ _ _ _ j _ _ _ _ matrix_linear_eq_lem_14106 (h1 i) (h2 i) (h4 i j) (h5 i j) (core_arithmetic_eq_lem_23628 i j) (h7 i j) n
  obtain ⟨C, hC⟩ := Finite.exists_le fun x : Fin (m₀ * n + 1) × Fin 2 × Fin 2 =>
    c1 + c2 + matrix_linear_eq_lem_12938 x.1 + combinatoricsGraphDef_634 x.1 + combinatoricsGraphDef_290 x.1 + polynomial_rings_prop_lem_1164 x.2.1 x.2.2 + (2 * (x.1 * (1 + x.1) + x.1) + 6) + 8 * x.1
  obtain ⟨u, c, CoreArithmeticNs966, mvpolyPolyDef_182, u1, core_arithmetic_eq_lem_20322⟩ := tower C
  refine ⟨c, q, η, val_fld_3528, fun D ι X t B s l complexAnalyticDef_134 ex => ?_⟩
  obtain ⟨m, ρ, ψ, a, z, e, R, abs_exists_lem_148⟩ := IsCoreArithmeticEqPred2272 D ι X t s l complexAnalyticDef_134 ex
  replace hC := fun i j => hC (⟨m, Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero fun z => matrix_linear_eq_lem_14106.cut.matrix_linear_eq_lem_14106.1.1
    (funext fun i => (i.cast z).elim0))).trans (abs_exists_lem_148.elim fun _ k => k.2.le.trans (Nat.mul_le_mul_left _ l)))⟩, i, j)
  have hc := hC 0 0
  simp only at hC hc
  obtain ⟨-, -, absMeasurableDef, matrix_linear_eq_lem_3886⟩ := matrix_linear_eq_lem_3886 D ι X t s l complexAnalyticDef_134 ex
  have core_arithmetic_le_lem_1694 := (u1 (X + B)).2.1
  have y2 := (u1 (u (X + B))).2.1
  have h_val_hyp_172 := (u1 (u (u (X + B)))).2.1
  have IsWittSubspaceLtPred50 := (u1 (u (X + B))).1
  have fin : ∀ T {k}, k ≤ C → (u (u (u (X + B))) + 2) ^ k ≤ (X + B + T + 2) ^ c := fun T k h => (core_arithmetic_eq_lem_20322 (Nat.le_add_right _ _) h).trans
    ((mvpolyPolyDef_182 (mvpolyPolyDef_182 (mvpolyPolyDef_182 (mvpolyPolyDef_182 (Nat.le_add_right _ T))))).trans (u1 _).2.2.2)
  replace R := inj_iff_lem_38 R (core_arithmetic_eq_lem_20322 (Y := X + B) (by omega) (by omega))
  replace abs_exists_lem_148 := core_arithmetic_le_lem_2792 abs_exists_lem_148 (core_arithmetic_eq_lem_20322 (Y := X + B) (by omega) (by omega))
  replace complexAnalyticDef_134 := det_lt_lem_14 complexAnalyticDef_134 (show X ≤ u (X + B) by omega)
  have p := R.pair.1
  obtain ⟨-, -, h_step_hyp_27784, h_step_hyp_5584⟩ := artin_galois_eq_lem_6632 m D _ _ _ _ _ _ _ _ _ l R
  obtain ⟨w, abelianHeightsDef_260, core_arithmetic_eq_lem_18274⟩ := (core_arithmetic_eq_lem_18274 n m).choose_spec D _ _ _ _ _ _ _ _ _ l R absMeasurableDef
  obtain ⟨g', artinGaloisDef_1108, σ, Z, matrix_linear_mem_lem_1776, artin_galois_eq_lem_7742⟩ := artin_galois_eq_lem_7742 m ψ a _ w p.cm.1 p.cm.2.1 p.cm.2.2.1 p.cm.2.2.2.1 R.den.2.1 R.den.2.2.1 R.den.2.2.2.1
    R.den.2.2.2.2.1 abelianHeightsDef_260 ⟨_, mvpolyPolyIdealDef_138 R R.cut.2.1, (artin_galois_le_lem_2152 R R.cut.2.1).trans (mul_neg _ _)⟩
  obtain ⟨g, hg⟩ := witt_subspace_eq_lem_30 (p.inv 0).2.2.2.1 p.cm.1 p.cm.2.1 (p.inv 0).2.2.2.2.1
  have rk : ∀ i, (e i).rank = 2 * g := Fin.forall_fin_two.2 ⟨by omega, by rw [← p.cross.1]; omega⟩
  have IsMatrixLinearIffPred132 := rank_le_width (e 0)
  choose α hα using fun i => zmodZmodDef_10 sum_eq_lem_2258 s B (t i)
  have key : ∀ i l, SchemesCurvesNs922 D B (t i) l → ∃ e' S S', SchemesCurvesNs116 ρ ψ a (artin_galois_iff_lem_86 (α i l)) (e i) e' ∧ IsMatrixMatrixExistsPred24 (u (u (X + B))) e' ∧ (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3,
      matrixMatrixDef_106 γ * α i l * t i * (α i l)⁻¹ = α i l * t i * (α i l)⁻¹ * matrixMatrixDef_106 γ → SchemesCurvesNs116 ρ ψ a (artin_galois_iff_lem_86 (matrixMatrixDef_106 γ * α i l)) (e i) e') ∧
      ConvexMeasureSitesNs ρ ψ a e' z e (coreArithmeticDef_224 ι y₀) q i l ∧ CoreArithmeticNs2796 (g := g + g') (g' := g') ψ e' S S' ∧ AbelianHeightsNs490 (u (u (u (X + B)))) S ∧ AbelianHeightsNs490 (u (u (u (X + B)))) S' :=
    fun i l h => by
    obtain ⟨e', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := h_step_hyp_27784 B _ i (hα i l h).1
    have o := ((matrix_linear_eq_lem_3886 i).2.2.2.2 B l h).1
    have V := convex_measure_le_lem_54 R (hα i l h).1 (hα i l h).2.1 ⟨⟨isUnit_det_of_right_inverse (MatrixLinearNs2072.prod_exists_lem o).e, (MatrixLinearNs2072.prod_exists_lem o).h⟩, o.2.2.2⟩ mvpoly_poly_eq_lem_1986
    replace polynomial_rings_eq_lem_4406 := tensor_liouville_le_lem_152 polynomial_rings_eq_lem_4406 (core_arithmetic_eq_lem_20322 (Y := u (X + B)) (by omega) (by omega))
    obtain ⟨S, S', F, d, d'⟩ := IsMatrixSumEqPred2 m ψ e' g g' _ p.cm.1 p.cm.2.1 (tensor_liouville_le_lem_152 R.den.2.1 (by omega)) (tensor_liouville_le_lem_152 R.den.2.2.1 (by omega)) polynomial_rings_eq_lem_4406 V.id.1
      V.id.2.1 (V.id.2.2.2.trans (rk i))
    exact ⟨e', S, S', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, V, F, tensor_liouville_le_lem_152 d (core_arithmetic_eq_lem_20322 (by omega) (by omega)), tensor_liouville_le_lem_152 d' (core_arithmetic_eq_lem_20322 (by omega) (by omega))⟩
  choose! e' S S' linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 V F linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372 using key
  refine ⟨g + g', by omega, α, fun i l k => mvpolyPolyDef_720 (S i l) (S' i l) (ρ k, 0), fun i l => core_arithmetic_eq_lem_246 ρ z (S i l) (S' i l) (σ i), fun l T x h k => ?_,
    fun i l h => ⟨(hα i l h).1, (hα i l h).2.1, ?_, fun γ convexMeasureDef_662 T y f k => ?_, fun H' φ ι' s' B' j l' mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402 val_fld_2500 => ?_⟩⟩
  · have hx : ∀ i, x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 (l i)) := fun i => ⟨k.1.1.1, k.2.1 i⟩
    have r := matrix_linear_eq_lem_4902 D ι _ t m ρ ψ a z e q complexAnalyticDef_134 ex R abs_exists_lem_148 B T (fun i => α i (l i)) l (fun i => e' i (l i)) x
      (fun i => ⟨(hα i _ (h i)).1, (hα i _ (h i)).2.1, linear_recurrence_eq_lem_486 i _ (h i)⟩) k
    choose f f1 using fun i => ((V i _ (h i)).mv x (hx i)).1
    obtain ⟨φ, φ', a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := artin_galois_eq_lem_7742 _ _ (fun i => e' i (l i)) _ (mvpolyPolyIdealDef_138 R k.1.1.1) (matrix_linear_eq_lem_7920 p (.refl _) (matrix_linear_eq_lem_3282 p x).symm).symm
      (matrix_iff_lem_128.1 (matrix_linear_eq_lem_700 p x)) (fun i => let ⟨_, b, c, d, _⟩ := (V i _ (h i)).mv x (hx i); let ⟨b', c', d', _⟩ := (V i _ (h i)).id
        ⟨b', c', d', linear_recurrence_eq_lem_500 i _ (h i), c.symm, b, d⟩) (by rw [(V _ _ (h 0)).id.2.2.2, (V _ _ (h 1)).id.2.2.2, rk, rk]) r (core_arithmetic_eq_lem_18274 f _ x f1 r)
    have complexAnalyticDef_42 : ∀ i, fromBlocks (e' i (l i)) 0 0 (1 : MatrixLinearNs2372.AbelianHeightsNs14 g' ℚ) * fromBlocks (e' i (l i)) 0 0 1 = fromBlocks (e' i (l i)) 0 0 1 :=
      fun i => by simp [fromBlocks_multiply, (V i _ (h i)).id.1]
    have b := core_arithmetic_eq_lem_20322 (A := u (X + B) + u (u (X + B))) (Y := u (u (X + B))) (c' := combinatoricsGraphDef_634 m) (by omega) (by omega)
    refine ⟨_, det_abs_exists_lem_2 R (V _ _ (h 0)) (F _ _ (h 0)) (matrix_linear_mem_lem_1776 0).1 (V _ _ (h 1)) (F _ _ (h 1)) (matrix_linear_mem_lem_1776 1).1 (hx 0) (hx 1) (linear_recurrence_eq_lem_844 _ _ (h 1)) (linear_recurrence_eq_lem_372 _ _ (h 0))
      (tensor_liouville_le_lem_152 a1 b) a2 (by rw [a3, ← mul_assoc, ← mul_assoc, complexAnalyticDef_42]) (by rw [a3, mul_assoc, complexAnalyticDef_42]) polynomial_rings_le_lem_1128 ?_
      (polynomial_rings_le_lem_1056.trans (by exact_mod_cast b)) (fin T (by omega))⟩
    rw [MatrixLinearNs1012, mul_assoc, mul_nonsing_inv_cancel_left _ _ (by
      rw [det_fromBlocks_zero₂₁, ← J_transpose, det_transpose]; exact p.cm.2.1.isUnit.mul (isUnit_det_J _ _))]
  · obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ := (matrix_linear_eq_lem_3886 i).2.2.2.2 B l h
    have := core_arithmetic_eq_lem_20322 (A := X + B) (Y := X + B) (c' := c2) (by omega) (by omega)
    have b := core_arithmetic_eq_lem_20322 (A := u (X + B)) (Y := u (u (X + B))) (c' := combinatoricsGraphDef_634 m) (by omega) (by omega)
    exact IsNormLePred22 R (V i l h) (F i l h) (matrix_linear_mem_lem_1776 i).1 ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, tensor_liouville_le_lem_152 core_arithmetic_le_lem_1400 (by omega)⟩ (linear_recurrence_eq_lem_844 i l h) (linear_recurrence_eq_lem_372 i l h) (by omega) (matrix_linear_mem_lem_1776 i).2.1
      (fun A v => ⟨((matrix_linear_mem_lem_1776 i).2.2 A v).1.trans (by exact_mod_cast b), ((matrix_linear_mem_lem_1776 i).2.2 A v).2⟩) (fin 0 (by omega))
  · have h' := matrix_linear_eq_lem_13144 CoreArithmeticNs3740.A.mvpolyPolySumDef sum_eq_lem_2258 s convexMeasureDef_662 h
    obtain ⟨γ', m', v⟩ := (hα i l h).2.2 γ convexMeasureDef_662
    obtain ⟨A, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := h_step_hyp_5584 γ convexMeasureDef_662
    have o := MatrixLinearNs2072.artinGaloisDef_752 (hα i _ h').1.1
    have b := core_arithmetic_eq_lem_20322 (A := u (X + B)) (Y := u (X + B)) (c' := matrix_linear_eq_lem_12938 m) (by omega) (by omega)
    have := linear_recurrence_eq_lem_320 i _ h' γ' m' (by
      rw [← (hα i _ h').2.1, mul_assoc _ (α i _) _⁻¹, o, mul_one, ← v, mul_assoc (matrixMatrixDef_106 γ) (α i l), ← (hα i l h).2.1, ← mul_one (matrixMatrixDef_106 γ'), ← o,
        ← mul_assoc (matrixMatrixDef_106 γ'), ← v]
      simp only [mul_assoc, ← mul_assoc (matrixMatrixDef_106 γ⁻¹), (matrix_linear_mem_lem_2120 γ).2, one_mul])
    rw [← v, card_exists_lem_12] at this
    have hy := core_arithmetic_mem_lem_44 convexMeasureDef_662 (show y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) from ⟨k.1, f⟩)
    rw [← matrix_eq_lem_1854] at hy ⊢
    exact artinGaloisDef_1432 R (V i l h) (F i l h) (matrix_linear_mem_lem_1776 i).1 (V i _ h') (F i _ h') ⟨k.1, f⟩ hy (linear_recurrence_eq_lem_844 i _ h') (linear_recurrence_eq_lem_372 i l h) (tensor_liouville_le_lem_152 (linear_recurrence_eq_lem_500 i l h) (by omega)) a1
      ((add_le_add_left a2 _).trans (by exact_mod_cast (by omega : (u (X + B) + 2) ^ matrix_linear_eq_lem_12938 m + (g' + g') ≤ u (u (u (X + B)))))) a3
      (fun x => (polynomial_rings_le_lem_1128 x).trans (by rw [← matrix_eq_lem_1854]; rfl)) (linear_recurrence_eq_lem_486 i l h) this (fin T (by omega))
  obtain ⟨d₀, d0, d1, matrixLinearDef_1608⟩ := matrixLinearDef_1608 i j D ι (u (u (X + B)) + B') t m ρ ψ a z e q _ l _ H' φ ι' s' l' ‹_› (det_lt_lem_14 complexAnalyticDef_134 (by omega)) ex
    (inj_iff_lem_38 R (by omega)) (core_arithmetic_le_lem_2792 abs_exists_lem_148 (by omega)) ⟨(hα i l h).1.1, (hα i l h).1.2.1, tensor_liouville_le_lem_152 (hα i l h).1.2.2 (by omega)⟩ (hα i l h).2.1
    (linear_recurrence_eq_lem_486 i l h) (tensor_liouville_le_lem_152 (linear_recurrence_eq_lem_500 i l h) (by omega)) mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 (det_lt_lem_14 polynomial_rings_exists_lem_690 (by omega)) core_arithmetic_le_lem_4402 (matrix_linear_le_lem_2302 val_fld_2500 (by omega))
  obtain ⟨d, d2, d3⟩ := sum_exists_lem_6 R (V i l h) (F i l h) (matrix_linear_mem_lem_1776 i).1 (linear_recurrence_eq_lem_844 i l h) (linear_recurrence_eq_lem_372 i l h) ((Set.image_mono fun _ v => And.left v).trans mvpoly_poly_eq_lem_1986.IsAbsExistsPred156.le) d0
    fun N G n0 => matrixLinearDef_1608 N G _ n0 rfl
  have v1 := mvpolyPolyDef_182 (mvpolyPolyDef_182 (Nat.le_add_right (X + B) B'))
  have v2 := (u1 (X + B + B')).2.1
  have v3 := (u1 (u (X + B + B'))).2.1
  have matrix_linear_le_lem_1238 := (u1 (u (u (X + B + B')))).1
  have := hC i j
  exact ⟨d, d2.trans ((Nat.mul_le_mul (Nat.mul_le_mul (d1.trans (core_arithmetic_eq_lem_20322 (by omega) (by omega))) (Nat.mul_le_mul (mvpolyPolyDef_182 v1) (mvpolyPolyDef_182 v1)))
    (by omega)).trans ((u1 _).2.2.1.trans (u1 _).2.2.2)), d3⟩

end PureShimura.MatrixLinearNs1676.CoreArithmeticNs3178
