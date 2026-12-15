import Proofs.CoreArithmetic.CoreArithmeticNs3178InjIff38
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.PolynomialRings.PolynomialRingsNs632PolyAbsLe
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearNs1018
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearPred2
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs300CoreArithmeticNs694
import Proofs.CoreArithmetic.CoreArithmeticNs3178DetExists32
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs3178
open Matrix CoreArithmeticNs170 MatrixLinearNs2118
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 CoreArithmeticNs4008 SchemesCurvesNs450 IsMatrixMatrixExistsPred24 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4)
open CoreArithmeticNs3740 (AbelianHeightsNs490 MatrixLinearNs974 SchemesCurvesNs922 matrixMatrixDef_106 IsMvpolyPolyAbsExistsPred12 MatrixLinearNs2558)
variable {m X Y B : ℕ} {D D₀ : PolynomialRingsNs280} {ρ : Fin D.n → CoreArithmeticNs1920 m ℚ} {ψ a : CoreArithmeticNs1920 m ℚ} {z : CoreArithmeticNs1920 m ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {e : Fin 2 → CoreArithmeticNs1920 m ℚ}
  {y : IsPolynomialRingsEqPred490 D.n ℝ} {q : ℚ} {α : CoreArithmeticNs1920 D.n ℚ} {γ : matrixLinearDef_768 D.n} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ}
theorem mono_exists_lem_6 (C : ℕ) : ∃ (u : ℕ → ℕ), PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 C) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 3) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => C ≤ c ∧ Monotone u ∧ (∀ Y, C ≤ u Y ∧ Y + Y ≤ u Y ∧ Y * (Y * Y) * Y ≤ u Y ∧
    u (u (u (u Y))) ≤ (Y + 2) ^ c) ∧ ∀ {A Y c'}, A ≤ Y + Y → c' ≤ C → (A + 2) ^ c' ≤ u Y := by
  have p : ∀ {Y Y' a : ℕ}, Y' ≤ (Y + 2) ^ a → (Y' + Y' + 2) ^ (C + 4) ≤ (Y + 2) ^ ((a + 2) * (C + 4)) := fun {Y Y' a} h => by
    have : 0 < (Y + 2) ^ a := by positivity
    rw [pow_mul, pow_add (Y + 2) a]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (Y * Y), Nat.zero_le ((Y + 2) ^ a * (Y * Y + 4 * Y))]) _
  refine ⟨fun Y => (Y + Y + 2) ^ (C + 4), ((((1 + 2) * (C + 4) + 2) * (C + 4) + 2) * (C + 4) + 2) * (C + 4), ?_, fun a b h => Nat.pow_le_pow_left (by omega) _, fun Y => ⟨le_trans (by omega) (MatrixLinearNs2072.matrix_linear_exists_lem_1464 _ _),
    le_trans (by omega) (Nat.le_self_pow (by omega) _), le_trans ?_ (Nat.pow_le_pow_right (i := 4) (by omega) (by omega)),
    p (p (p (p (a := 1) (by rw [pow_one]; omega))))⟩, fun h k => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
  · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  · exact le_trans (le_of_eq (by ring)) (Nat.pow_le_pow_left (show Y ≤ _ by omega) 4)
theorem core_arithmetic_prop_lem_2684 (sum_eq_lem_2258 : IsCoprimeMemPred4) (IsMatrixSumEqPred2 : MatrixLinearNs2558) (core_arithmetic_eq_lem_16174 : MatrixStruct18) (IsCoreArithmeticEqPred2272 : MatrixLinearNs522) (artin_galois_eq_lem_6632 : MatrixLinearNs1546) (matrix_linear_eq_lem_4902 : MatrixLinearNs1032) (core_arithmetic_eq_lem_18274 : IsPolynomialRingsIffPred30) (artin_galois_eq_lem_7742 : MatrixLinearNs734) (matrix_linear_eq_lem_3886 : MatrixLinearNs2184) (matrixLinearDef_1608 : CoreArithmeticNs300.CoreArithmeticNs694) :
    MatrixLinearNs1106 := by
  intro D₀ y₀ t₀ cr
  obtain ⟨m₀, ρ₀, h_eq_hyp_6376, a₀, z₀, e₀, matrix_linear_eq_lem_14106, h_ne_zero_hyp_1158, sub⟩ := PureShimuraBounds.CoreArithmeticNs3752.artin_galois_exists_lem_682 cr
  choose H φ₀ c₀ y' s₀ h1 h2 h_le_hyp_11092 H₁ φ₁ c₁ e₁ h4 h5 core_arithmetic_eq_lem_23628 h7 h_le_hyp_1686 using sub
  replace h_ne_zero_hyp_1158 := h_ne_zero_hyp_1158.le
  replace h_le_hyp_11092 := fun i => (h_le_hyp_11092 i).le
  replace h_le_hyp_1686 := fun i j => (h_le_hyp_1686 i j).le
  refine .intro ⟨H, φ₀, c₀, y', s₀, fun i => ⟨h1 i, h2 i, fun j => ⟨_, _, _, h4 i j⟩⟩⟩ (b := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.mono (j := 0) ⟨fun R s i =>
    ⟨h_le_hyp_11092 i R s.2, fun j => ⟨R, le_rfl, _, _, _, h4 i j, (h_le_hyp_1686 i j R s.2).1⟩⟩⟩ (Nat.zero_le _)) fun n => ?_
  have h_det_ne_zero_hyp_26 : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs1934 D₀ y₀ t₀).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n)) (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs2588 ρ₀ h_eq_hyp_6376 a₀ y₀ z₀ t₀ e₀) 0 := ⟨fun R s => h_ne_zero_hyp_1158 R s.1.2⟩
  have h_mem_hyp_2934 : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs1934 D₀ y₀ t₀).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n)) (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 m₀) 0 := ⟨fun R s => (h_ne_zero_hyp_1158 R s.1.2).2.1⟩
  obtain ⟨c1, q, IsCoreArithmeticEqPred2272⟩ := IsCoreArithmeticEqPred2272 _ _ _ _ _ _ _ _ _ matrix_linear_eq_lem_14106 (core_arithmetic_eq_lem_16174 _ _ _ _ _ _ _ _ _ matrix_linear_eq_lem_14106) n
  obtain ⟨η, val_fld_3528, matrix_linear_eq_lem_4902⟩ := matrix_linear_eq_lem_4902 _ _ _ _ _ _ _ _ _ matrix_linear_eq_lem_14106
  obtain ⟨c2, _, -, matrix_linear_eq_lem_3886⟩ := matrix_linear_eq_lem_3886 _ _ _ matrix_linear_eq_lem_14106.cut n
  choose matrix_linear_eq_lem_12938 h_step_hyp_29354 artin_galois_eq_lem_6632 using fun m => (artin_galois_eq_lem_6632 n m).ex
  choose combinatoricsGraphDef_634 h_eq_hyp_5336 artin_galois_eq_lem_7742 using fun m => (artin_galois_eq_lem_7742 m).ex
  choose combinatoricsGraphDef_290 h_step_hyp_37526 IsMatrixSumEqPred2 using fun m => (det_exists_lem_32 IsMatrixSumEqPred2 m).ex
  choose polynomial_rings_prop_lem_1164 h_eq_hyp_5898 matrixLinearDef_1608 using fun i j => (matrixLinearDef_1608 _ _ _ _ _ _ _ _ _ i _ _ _ _ _ j _ _ _ _ matrix_linear_eq_lem_14106 (h1 i) (h2 i) (h4 i j) (h5 i j) (core_arithmetic_eq_lem_23628 i j) (h7 i j) n).ex
  replace h_eq_hyp_5898 : ∀ i j, PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs1934 D₀ y₀ t₀).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n)) (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (polynomial_rings_prop_lem_1164 i j)) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 72) := fun i j => ⟨fun R s => (h_eq_hyp_5898 i j).le R
    ⟨h_ne_zero_hyp_1158 R s.1.2, (h_le_hyp_11092 i R s.1.2).1, (h_le_hyp_11092 i R s.1.2).2.2.1, (h_le_hyp_1686 i j R s.1.2).1.1, (h_le_hyp_1686 i j R s.1.2).1.2.1, (h_le_hyp_1686 i j R s.1.2).2, s.2⟩⟩
  obtain ⟨C, hC⟩ := PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs632.witt_subspace_le_of_fin_place_lem_126 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs1934 D₀ y₀ t₀).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n)) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 73) (fun x : Fin (m₀ * n + 1) × Fin 2 × Fin 2 =>
    c1 + c2 + matrix_linear_eq_lem_12938 x.1 + combinatoricsGraphDef_634 x.1 + combinatoricsGraphDef_290 x.1 + polynomial_rings_prop_lem_1164 x.2.1 x.2.2 + (2 * (x.1 * (1 + x.1) + x.1) + 6) + 8 * x.1) fun _ => inferInstance
  obtain ⟨u, c, CoreArithmeticNs966, mvpolyPolyDef_182, u1, core_arithmetic_eq_lem_20322⟩ := mono_exists_lem_6 C
  refine ⟨c, q, η, val_fld_3528, fun D ι X t B s l complexAnalyticDef_134 ex => ?_⟩
  clear h_ne_zero_hyp_1158 h_le_hyp_11092 h_le_hyp_1686 h_det_ne_zero_hyp_26 h_mem_hyp_2934 h_step_hyp_29354 h_eq_hyp_5336 h_step_hyp_37526 h_eq_hyp_5898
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
