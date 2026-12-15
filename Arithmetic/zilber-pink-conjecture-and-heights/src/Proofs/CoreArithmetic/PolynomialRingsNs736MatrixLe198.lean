import Proofs.ComplexAnalytic.PolynomialRingsNs736ComplexAnalyticExists
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe
import Proofs.MatrixLinear.KCoreArithmeticNs2824
import Proofs.CoreArithmetic.JMatrixLinearNs718

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736
open PureShimura PureShimura.PolynomialRingsNs280 Filter K
variable {D : PolynomialRingsNs280} {R a a' b i j k n : ℕ} {F : ℕ → ℕ}

theorem matrix_le_lem_198 {K β : Type} [Field K] [MatrixLinearNs44 K β] {x : β} (h : IsArtinGaloisEqPred1018 K a x) (l : a ≤ b) : IsArtinGaloisEqPred1018 K b x := fun j => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (h j) l
theorem matrix_linear_le_lem_2262 (h : ArtinGaloisNs818 D a) (l : a ≤ b) : ArtinGaloisNs818 D b :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, matrix_le_lem_198 h.2.2 l⟩
theorem combinatorics_graph_le_lem_3198 {σ τ : Type} {α : Matrix σ τ ℚ} (h : MatrixLinearNs1734 a α) (l : a ≤ b) : MatrixLinearNs1734 b α := fun i j => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (h i j) l
theorem polynomial_rings_le_lem_834 {γ : matrixLinearDef_768 n} (h : MatrixLinearNs1282 a γ) (l : a ≤ b) : MatrixLinearNs1282 b γ := fun i j => (h i j).imp (·.trans (Nat.cast_le.2 l)) (·.trans (Nat.cast_le.2 l))
theorem core_arithmetic_le_lem_2576 {α : CoreArithmeticNs1920 D.n ℚ} (h : ArtinGaloisNs2100 D a α) (l : a ≤ b) : ArtinGaloisNs2100 D b α := ⟨h.1, combinatorics_graph_le_lem_3198 h.2 l⟩
theorem artin_galois_prop_lem_1860 (l : a ≤ b) : IsCoreArithmeticEqPred2670 D a ⊆ IsCoreArithmeticEqPred2670 D b := fun _ h => ⟨h.1, h.2.trans (Nat.cast_le.2 l)⟩
theorem artin_galois_exists_lem_44 {c : D.MatrixLinearNs1498} (h : LinearRecurrenceNs138 a c) (l : a ≤ b) : LinearRecurrenceNs138 b c := ⟨fun j i => (h.N j i).trans (Nat.cast_le.2 l),
  h.K.imp fun _ k => ⟨k.1.trans l, k.2⟩, h.matrixLinearDef_1292.imp fun _ k => ⟨fun i => combinatorics_graph_le_lem_3198 (k.1 i) l, k.2⟩⟩

theorem core_arithmetic_le_lem_846 (g : PolynomialRingsNs712 F) (h : ArtinGaloisNs818 D R) (j : ℕ) : ArtinGaloisNs818 D (F^[j] R) := matrix_linear_le_lem_2262 h (J.abs_le_of_mono_lem_12 g j.zero_le R)
theorem artin_galois_le_lem_1066 (g : PolynomialRingsNs712 F) (R : ℕ) (h : j + 9 * i ≤ 9 * k := by omega) : A j (F^[i] R) ≤ F^[k] R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : i ≤ k)
  rw [Function.iterate_add_apply]
  exact core_arithmetic_le_lem_2526 g (by omega) _
theorem artin_galois_le_lem_1132 (g : PolynomialRingsNs712 F) (l : IsCombinatoricsGraphLePred60 F R ≤ b) (h : j ≤ 99 := by omega) : F^[j] R ≤ b := (J.abs_le_of_mono_lem_12 g h R).trans l
theorem ComplexAnalyticNs36.at {P} (h : ComplexAnalyticNs36 F P) (g : PolynomialRingsNs712 F) (s : ArtinGaloisNs818 D R) (i j : ℕ) (l : i < j := by omega) : P D (F^[i] R) (F^[j] R) :=
  h D _ _ (core_arithmetic_le_lem_846 g s i) ((Function.iterate_succ_apply' F i R).ge.trans (J.abs_le_of_mono_lem_12 g l R))

section
variable {E E' : Type} [SeminormedAddGroup E] [SeminormedAddGroup E'] {y : E} {y' : E'}
theorem norm_le_lem_1206 (h : 1 ≤ b) : 1 ≤ b * (1 + ‖y‖) := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 h) (le_add_of_nonneg_right (norm_nonneg _))
theorem core_arithmetic_le_lem_1252 : 1 ≤ mvpoly_poly_coeff_ne_zero_lem b y := b.eq_zero_or_pos.elim (· ▸ (pow_zero _).ge) fun h => one_le_pow₀ (norm_le_lem_1206 h)
theorem norm_le_lem_444 : 0 < mvpoly_poly_coeff_ne_zero_lem b y := one_pos.trans_le core_arithmetic_le_lem_1252
theorem norm_le_lem_866 (l : k ≤ b) : (b * (1 + ‖y‖)) ^ k ≤ mvpoly_poly_coeff_ne_zero_lem b y :=
  b.eq_zero_or_pos.elim (fun h => by subst h; rw [Nat.le_zero.1 l]; rfl) fun h => pow_le_pow_right₀ (norm_le_lem_1206 h) l
theorem norm_le_lem_624 (l : a ≤ b) : mvpoly_poly_coeff_ne_zero_lem a y ≤ (b * (1 + ‖y‖)) ^ a := by unfold mvpoly_poly_coeff_ne_zero_lem; gcongr
theorem norm_le_lem_670 (l : a ≤ b) : mvpoly_poly_coeff_ne_zero_lem a y ≤ mvpoly_poly_coeff_ne_zero_lem b y := (norm_le_lem_624 l).trans (norm_le_lem_866 l)
theorem norm_le_lem_900 (h : 1 ≤ b) : b * (1 + ‖y‖) ≤ mvpoly_poly_coeff_ne_zero_lem b y := (pow_one _).ge.trans (norm_le_lem_866 h)
theorem core_arithmetic_le_lem_3840 (h : 1 ≤ b) : b ≤ mvpoly_poly_coeff_ne_zero_lem b y := (le_mul_of_one_le_right b.cast_nonneg (le_add_of_nonneg_right (norm_nonneg _))).trans (norm_le_lem_900 h)
theorem artin_galois_eq_lem_318 (l : a + a' ≤ b) : mvpoly_poly_coeff_ne_zero_lem a y * mvpoly_poly_coeff_ne_zero_lem a' y ≤ mvpoly_poly_coeff_ne_zero_lem b y :=
  (mul_le_mul (norm_le_lem_624 (by omega)) (norm_le_lem_624 (by omega)) norm_le_lem_444.le (by positivity)).trans ((pow_add _ _ _).ge.trans (norm_le_lem_866 l))
theorem norm_le_lem_62 (l : a * (k + 1) ≤ b) : mvpoly_poly_coeff_ne_zero_lem a y ^ k ≤ mvpoly_poly_coeff_ne_zero_lem b y :=
  (pow_le_pow_left₀ norm_le_lem_444.le (norm_le_lem_624 (by nlinarith)) k).trans ((pow_mul _ _ _).ge.trans (norm_le_lem_866 (by nlinarith)))
theorem norm_le_lem_1142 (h : ‖y'‖ ≤ ‖y‖) : mvpoly_poly_coeff_ne_zero_lem b y' ≤ mvpoly_poly_coeff_ne_zero_lem b y := by unfold mvpoly_poly_coeff_ne_zero_lem; gcongr
theorem core_arithmetic_le_of_norm_lem_10 (h : ‖y'‖ ≤ mvpoly_poly_coeff_ne_zero_lem a y) (l : (a + 2 * a' + 1) * (a' + 1) ≤ b) : mvpoly_poly_coeff_ne_zero_lem a' y' ≤ mvpoly_poly_coeff_ne_zero_lem b y := by
  refine le_trans (pow_le_pow_left₀ (by positivity) (le_trans ?_ (artin_galois_eq_lem_318 (a := 2 * a' + 1) (a' := a) (by omega))) a') (norm_le_lem_62 l)
  have := core_arithmetic_le_lem_3840 (y := y) (b := 2 * a' + 1) (by omega)
  have u := core_arithmetic_le_lem_1252 (y := y) (b := a)
  push_cast at this
  nlinarith [mul_le_mul_of_nonneg_left h a'.cast_nonneg, mul_le_mul_of_nonneg_left u a'.cast_nonneg]
theorem artin_galois_le_lem_3524 (h : ‖y‖ ≤ a) (l : (a' * (1 + a)) ^ a' ≤ b) : mvpoly_poly_coeff_ne_zero_lem a' y ≤ b :=
  le_trans (by unfold mvpoly_poly_coeff_ne_zero_lem; push_cast; gcongr) (Nat.cast_le.2 l)
end

variable (B : ContainsSpecialLinear R)
include B
theorem core_arithmetic_eventually_lem_98 {S : ℝ → Prop} (h : MatrixLinearNs1698 R S) (e : ∀ᶠ u in atTop, S u) (l : A 1 R ≤ b) {u : ℝ} (k : b ≤ u := by rfl) : S u :=
  (CoreArithmeticNs186.convex_measure_eq_lem_4730 R B).1 S h e.frequently u ((Nat.cast_le.2 l).trans k)
theorem core_arithmetic_prop_lem_1082 {S : ℝ × ℝ → Prop} (h : MatrixLinearNs1698 R S) (e : ∀ t, ∀ᶠ u in atTop, S (t, u)) (m : ∀ t t' u, 0 ≤ t → t ≤ t' → S (t', u) → S (t, u))
    (l : A 1 R ≤ b) {t u : ℝ} (t0 : 0 ≤ t) (k : (b * (1 + t)) ^ b ≤ u) : S (t, u) := by
  have mvpoly_poly_eq_lem_1986 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 ((ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by omega)).trans l)
  refine m t (b * (1 + t)) u t0 (by nlinarith) ((CoreArithmeticNs186.convex_measure_eq_lem_4730 R B).2 S h _ ((Nat.cast_le.2 l).trans (by nlinarith)) (e _).frequently u ?_)
  exact (pow_le_pow_right₀ (by nlinarith) l).trans k
theorem abs_exists_lem_80 {K β : Type} [Field K] [MatrixLinearNs44 K β] {T : CoreArithmeticNs1748 K} (w : IsNcardAbsExistsPred22 T) (v : T.W) (c : diff_deriv_eq_lem K β ≤ R) {S : β → Prop} (h : IsArtinGaloisEqPred256 T R fun _ => S)
    (r : ∀ x : β, ArtinGaloisNs2632 K (A 4 R) () x → IsArtinGaloisEqPred1018 K (A 5 R) x) {x : β} (m : S x) :
    (∃ x', S x' ∧ IsArtinGaloisEqPred1018 K (A 5 R) x') ∧ ({x | S x}.Countable → IsArtinGaloisEqPred1018 K (A 5 R) x ∧ {x | S x}.ncard ≤ A 5 R) := by
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 B) (diff_deriv_eq_lem K β) 0 := ⟨c⟩
  obtain ⟨⟨x', p, q⟩, u⟩ := w Unit β _ (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) (absDef (coreArithmeticDef_2880 B) _ 2) (absDef (coreArithmeticDef_2880 B) _ 2) (fun _ p => S p.2)
    ((CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 B) h).comp (Unit × β) Prod.snd _).up.h v () x m
  exact ⟨⟨x', p, r _ q⟩, fun k => ⟨r _ (u k).1, ArtinGaloisNs2270.up (j := 4) (u k).2⟩⟩
theorem ncard_abs_exists_lem_8 {β : Type} [MatrixLinearNs44 ℝ β] (c : diff_deriv_eq_lem ℝ β ≤ R) {S : β → Prop} (h : MatrixLinearNs1698 R S) {x : β} (m : S x) :
    (∃ x', S x' ∧ IsArtinGaloisEqPred1018 ℝ (A 5 R) x') ∧ ({x | S x}.Countable → IsArtinGaloisEqPred1018 ℝ (A 5 R) x ∧ {x | S x}.ncard ≤ A 5 R) :=
  abs_exists_lem_80 B CoreArithmeticNs186.core_arithmetic_eq_lem_9448 () c h (fun x => CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.2.1 Unit β _ (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) (absDef (coreArithmeticDef_2880 B) _ 4) (ArtinGaloisNs2270.IsIdealAbsExistsPred c) () x (·.elim)) m
theorem ncard_abs_exists_lem_6 {β : Type} [MatrixLinearNs44 ℂ β] (c : diff_deriv_eq_lem ℂ β ≤ R) {S : β → Prop} (h : IsArtinGaloisEqPred1512 R S) {x : β} (m : S x) :
    (∃ x', S x' ∧ IsArtinGaloisEqPred1018 ℂ (A 5 R) x') ∧ ({x | S x}.Countable → IsArtinGaloisEqPred1018 ℂ (A 5 R) x ∧ {x | S x}.ncard ≤ A 5 R) :=
  abs_exists_lem_80 B CoreArithmeticNs186.polynomial_rings_eq_lem_1386 () c h (fun x => CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 Unit β _ (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) (absDef (coreArithmeticDef_2880 B) _ 4) (ArtinGaloisNs2270.IsIdealAbsExistsPred c) () x (·.elim)) m

end PureShimuraBounds.PolynomialRingsNs736
