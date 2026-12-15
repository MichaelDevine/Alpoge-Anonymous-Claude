import Proofs.CoreArithmetic.HCoreArithmetic490
import Proofs.MatrixLinear.AbMatrixLinearNs2738

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.H
open PureShimura PureShimura.H ArtinGaloisNs2270 Matrix
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314)
open MatrixLinearNs2372.ComplexAnalyticNs108.G (artin_galois_le_lem_50 norm_le_lem_362 artin_galois_le_lem_500 matrix_eq_lem_1328 matrix_eq_lem_958)
variable {R R' j k a : ℕ} {P : ℕ → Prop}
theorem abs_le_lem_1170 (k x : ℕ) : CoreArithmeticNs1418.absDef_436 k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, CoreArithmeticNs1418.artin_galois_eq_lem_8892, pow_add]
    have h1 : 2 ^ CoreArithmeticNs1418.absDef_436 k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    omega
theorem matrix_linear_le_lem_2194 (k R : ℕ) : CoreArithmeticNs1418.E k R ≤ A k R := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [CoreArithmeticNs1418.core_arithmetic_eq_lem_20330, core_arithmetic_eq_lem_4466]
    refine (abs_le_lem_1170 _ _).trans ((ack_mono_right 4 (show _ ≤ ack 2 (A k R) by rw [ack_two]; omega)).trans
      (ack_ack_lt_ack_max_add_two 4 2 _).le)
theorem abelianHeightsDef_230 (h : ∃ c, c ≤ CoreArithmeticNs1418.E j R ∧ P c) : ∃ c ≤ A j R, P c := h.imp fun _ h => ⟨h.1.trans (matrix_linear_le_lem_2194 j R), h.2⟩
theorem sum_le_lem_8 (h : ∃ c ≤ R, P c) (e : R ≤ R') : ∃ c ≤ R', P c := h.imp fun _ h => ⟨h.1.trans e, h.2⟩
theorem witt_subspace_eq_of_mvpoly_poly_lem {K : ℝ} (h : K ≤ a) (k : ℕ) (B : ℝ) (b : 2 ≤ B) : K * B ^ k ≤ B ^ (a + k) := by
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (h.trans (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two b a)))
    (by positivity)
theorem CombinatoricsGraphNs140.up {D : PolynomialRingsNs280} (h : CombinatoricsGraphNs140 D R) (e : R ≤ R') : CombinatoricsGraphNs140 D R' :=
  have c : (R : ℝ) ≤ R' := Nat.cast_le.2 e
  ⟨h.matrix_linear_mem_of_mvpoly_poly_lem_134.trans e, ⟨h.sz.1.trans e, fun i j k => (h.sz.2 i j k).trans e⟩, h.sumDef_200.trans c, fun y m => (h.co y m).trans c, sum_le_lem_8 h.us e⟩
theorem combinatorics_graph_le_lem_2430 {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} (h : PolynomialRingsNs768.IsMvpolyPolyIffPred28 C R) (e : R ≤ R') : PolynomialRingsNs768.IsMvpolyPolyIffPred28 C R' := fun c₀ =>
  (h c₀).imp fun _ h => ⟨fun p m => ⟨(h.1 p m).1.trans e, fun ν => core_arithmetic_eq_lem_17296 ((h.1 p m).2 ν) e⟩, h.2⟩
theorem MatrixLinearNs942.up {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {ζ : ℂ} (h : MatrixLinearNs942 R C ζ) (e : R ≤ R') : MatrixLinearNs942 R' C ζ :=
  ⟨h.mvpoly_poly_tot_deg_le_lem_236.up e, h.hasDerivDef_8, ⟨h.submoduleDef_248.1.trans e, h.submoduleDef_248.2.1.trans e, core_arithmetic_eq_lem_17296 h.submoduleDef_248.2.2.1 e, combinatorics_graph_le_lem_2430 h.submoduleDef_248.2.2.2 e⟩, sum_le_lem_8 h.artin_galois_le_lem_818 e, sum_le_lem_8 h.norm_le_lem_740 e, fun c₀ =>
    (h.eqn c₀).imp fun _ h => ⟨fun f m t ρ r s => (h.1 f m t ρ r s).trans (by gcongr; exact one_le_two), h.2⟩⟩

section
variable {n c c' : ℕ} {X K : Type} [NormedField K] (w : X → ℝ → Prop) (m : X → ℝ)
def MatrixLinearNs1840 (c : ℕ) (M : X → CoreArithmeticNs1920 n K) : Prop := ∀ x B, 2 ≤ B → w x B → AbelianHeightsNs314 (B ^ c * |m x|) (M x)
variable {w m} {M M' : X → CoreArithmeticNs1920 n K}
theorem MatrixLinearNs1840.convexMeasureDef_16 (a c : ℕ) (h : ∀ x B, 2 ≤ B → w x B → AbelianHeightsNs314 (a * B ^ c * |m x|) (M x)) : MatrixLinearNs1840 w m (a + c) M :=
  fun x B b p => artin_galois_le_lem_50 (h x B b p) (mul_le_mul_of_nonneg_right (witt_subspace_eq_of_mvpoly_poly_lem le_rfl c B b) (abs_nonneg _))
theorem MatrixLinearNs1840.up (h : MatrixLinearNs1840 w m c M) (l : c ≤ c') : MatrixLinearNs1840 w m c' M := fun x B b p => artin_galois_le_lem_50 (h x B b p)
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two.trans b) l) (abs_nonneg _))
theorem MatrixLinearNs1840.core_arithmetic_mem_lem_6 (h : MatrixLinearNs1840 w 1 c M) (h' : MatrixLinearNs1840 w m c' M') : MatrixLinearNs1840 w m (n + (c + c')) fun x => M x * M' x :=
  .convexMeasureDef_16 n _ fun x B b p => artin_galois_le_lem_50 (norm_le_lem_362 (h x B b p) (h' x B b p)) (le_of_eq (by rw [Pi.one_apply, abs_one, Fintype.card_fin]; ring))
theorem MatrixLinearNs1840.r (h : MatrixLinearNs1840 w m c M) (h' : MatrixLinearNs1840 w 1 c' M') : MatrixLinearNs1840 w m (n + (c + c')) fun x => M x * M' x :=
  .convexMeasureDef_16 n _ fun x B b p => artin_galois_le_lem_50 (norm_le_lem_362 (h x B b p) (h' x B b p)) (le_of_eq (by rw [Pi.one_apply, abs_one, Fintype.card_fin]; ring))
theorem MatrixLinearNs1840.add (h : MatrixLinearNs1840 w m c M) (k : MatrixLinearNs1840 w m c' M') : MatrixLinearNs1840 w m (2 + (c + c')) fun x => M x + M' x :=
  .convexMeasureDef_16 2 _ fun x B b p => artin_galois_le_lem_50 (artin_galois_le_lem_500 (h.up (Nat.le_add_right c c') x B b p) (k.up (Nat.le_add_left c' c) x B b p))
    (le_of_eq (by push_cast; ring))
theorem MatrixLinearNs1840.mvpoly_poly_eq_lem_14 (h : MatrixLinearNs1840 w m c M) : MatrixLinearNs1840 w m c fun x => -M x := fun x B b p => matrix_eq_lem_1328 (h x B b p)
theorem MatrixLinearNs1840.mvpoly_poly_eq_lem_4 (h : MatrixLinearNs1840 w m c M) : MatrixLinearNs1840 w m c fun x => (M x)ᵀ := fun x B b p => matrix_eq_lem_958 (h x B b p)
theorem MatrixLinearNs1840.core_arithmetic_prop_lem_12 (h : MatrixLinearNs1840 w m c M) (k : MatrixLinearNs1840 w m c' M') : MatrixLinearNs1840 w m (2 + (c + c')) fun x => M x - M' x := by
  simpa only [sub_eq_add_neg] using h.add k.mvpoly_poly_eq_lem_14
theorem MatrixLinearNs1840.smul (r : K) (s : ‖r‖ ≤ a) (h : MatrixLinearNs1840 w m c M) : MatrixLinearNs1840 w m (a + c) fun x => r • M x := .convexMeasureDef_16 a c fun x B b p i j =>
  (norm_mul_le r _).trans ((mul_le_mul s (h x B b p i j) (norm_nonneg _) a.cast_nonneg).trans_eq (mul_assoc _ _ _).symm)
theorem MatrixLinearNs1840.const {C : CoreArithmeticNs1920 n K} (h : AbelianHeightsNs314 a C) : MatrixLinearNs1840 w 1 (a + 0) fun _ => C := .convexMeasureDef_16 a 0 fun _ _ _ _ i j => (h i j).trans_eq (by simp)
theorem MatrixLinearNs1840.mvpoly_poly_eq_lem : MatrixLinearNs1840 w 1 0 fun _ => (1 : CoreArithmeticNs1920 n K) := fun _ _ _ _ i j => by
  change ‖(1 : CoreArithmeticNs1920 n K) i j‖ ≤ _
  rw [one_apply]; split_ifs <;> simp
theorem MatrixLinearNs1840.polynomialRingsDef_42 (h : ∀ x B, w x B → AbelianHeightsNs314 B (M x)) : MatrixLinearNs1840 w 1 1 M := fun x B _ p => artin_galois_le_lem_50 (h x B p) (by simp)
theorem MatrixLinearNs1840.wt (h : ∀ x B, w x B → AbelianHeightsNs314 (m x) (M x)) : MatrixLinearNs1840 w m 0 M :=
  fun x B _ p => artin_galois_le_lem_50 (h x B p) (by rw [pow_zero, one_mul]; exact le_abs_self _)
theorem MatrixLinearNs1840.matrix_linear_eventually_lem_2 {D : PolynomialRingsNs280} (s : ArtinGaloisNs2270.MatrixLinearNs466 D R) {v : X → IsPolynomialRingsEqPred490 D.n K} (a : ℕ) (h : ∀ x B, 2 ≤ B → w x B → ‖v x‖ ≤ a * B) :
    MatrixLinearNs1840 w 1 (D.n * (a * R) + 1) fun x => ad D.L K (v x) := by
  have hC : ∀ i j k, ‖(D.L.c i j k : K)‖ ≤ R := fun i j k => by
    have : ‖(D.L.c i j k : K)‖ ≤ (D.L.c i j k).natAbs := by
      rw [← mul_one (D.L.c i j k : K), ← zsmul_eq_mul]
      refine (norm_zsmul_le _ _).trans (le_of_eq ?_)
      rw [norm_one, mul_one, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
    exact this.trans (Nat.cast_le.2 (s.2 i j k))
  refine .convexMeasureDef_16 _ 1 fun x B b p i j => ?_
  rw [PureShimura.ad, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * B * R) fun l _ => (norm_mul_le (v x l) _).trans
    (mul_le_mul ((norm_le_pi_norm _ l).trans (h x B b p)) (hC l i j) (norm_nonneg _)
      ((norm_nonneg _).trans (h x B b p)))).trans_eq ?_)
  rw [Finset.card_fin, nsmul_eq_mul, Pi.one_apply, abs_one]
  push_cast
  ring
end
end PureShimuraBounds.H
