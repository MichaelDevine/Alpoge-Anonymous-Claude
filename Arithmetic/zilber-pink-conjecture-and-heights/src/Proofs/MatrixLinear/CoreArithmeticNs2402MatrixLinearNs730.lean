import Proofs.MatrixLinear.CoreArithmeticNs2402MatrixLinearNs2444
import Proofs.ConvexMeasure.CoreArithmeticNs3740CoreArithmeticNs42
set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.CoreArithmeticNs2402
open Matrix Set PureShimura.MatrixLinearNs1452.MatrixLinearNs1444
open IsNilpotent (exp)
variable {n : ℕ} {K : Type} [Field K] [CharZero K] {A : CoreArithmeticNs632 n K} {g g' ω ω' ε : CoreArithmeticNs1920 n K} {h s x y : IsPolynomialRingsEqPred490 n K} {c d : Fin n → ℤ}
variable (A) in
def MatrixLinearNs730 : Subalgebra K (CoreArithmeticNs1920 n K) := .centralizer K (range A)
theorem mvpoly_poly_eq_lem_914 : ω ∈ MatrixLinearNs730 A ↔ ∀ x, A x * ω = ω * A x := forall_mem_range
theorem matrix_eq_lem_1010 (w : ω ∈ MatrixLinearNs730 A) (x y) : A x *ᵥ ω *ᵥ y = ω *ᵥ A x *ᵥ y := by rw [mulVec_mulVec, mvpoly_poly_eq_lem_914.1 w, mulVec_mulVec]
theorem MatrixLinearNs2444.submodule_matrix_mem_lem_6 (l : MatrixLinearNs2444 A) (w : ω ∈ MatrixLinearNs730 A) (x) : A (ω *ᵥ x) = ω * A x := Matrix.ext_of_mulVec_single fun b => by
  rw [l.alt, matrix_eq_lem_1010 w, ← mulVec_neg, ← l.alt, mulVec_mulVec]
theorem MatrixLinearNs2444.matrix_linear_eq_lem_2360 (l : MatrixLinearNs2444 A) (w : ω ∈ MatrixLinearNs730 A) (w' : ω' ∈ MatrixLinearNs730 A) (x) : ω *ᵥ ω' *ᵥ x = ω' *ᵥ ω *ᵥ x := sub_eq_zero.1 (l.inj (by
  rw [map_sub, l.submodule_matrix_mem_lem_6 w, ← mvpoly_poly_eq_lem_914.1 w, l.submodule_matrix_mem_lem_6 w', l.submodule_matrix_mem_lem_6 w', l.submodule_matrix_mem_lem_6 w, mul_assoc, mvpoly_poly_eq_lem_914.1 w, sub_self]))
theorem matrix_linear_mem_lem_2044 (e : mvpoly_poly_tot_deg_le_lem_236 K c * g = g * mvpoly_poly_tot_deg_le_lem_236 K c) : g ∈ CoreArithmeticNs3798 K c {0} := fun a b f => by
  have := artinGaloisDef_934 e a b
  rw [mvpoly_poly_tot_deg_le_lem_236, diagonal_mul, mul_diagonal] at this
  exact (mul_eq_zero.1 (show ((c a - c b : ℤ) : K) * g a b = 0 by push_cast; linear_combination this)).resolve_left (Int.cast_ne_zero.2 f)
theorem matrix_linear_iff_lem_868 {k : ℤ} : y ∈ LinearRecurrenceNs128 K c {k} ↔ mvpoly_poly_tot_deg_le_lem_236 K c *ᵥ y = (k : K) • y := ⟨fun a => funext fun b => by
    rw [mvpoly_poly_tot_deg_le_lem_236, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases f : c b = k
    · rw [f]
    · rw [a b f, mul_zero, mul_zero], fun e b f => by
  have := congrFun e b
  rw [mvpoly_poly_tot_deg_le_lem_236, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left fun z => f (Int.cast_injective z)⟩
theorem matrix_linear_eq_lem_10416 (r : MatrixLinearRingNs4 A d) {k : ℤ} (a : y ∈ LinearRecurrenceNs128 K d {k}) (e : k ≠ 0) : IsNilpotent (A y) :=
  e.lt_or_gt.elim (fun c => matrix_linear_mem_lem_2726 (submodule_mem_lem_392 r fun b f => a b fun z => f (lt_of_eq_of_lt z c))) fun c =>
    matrix_linear_mem_lem_2726 (d := -d) (submodule_mem_lem_392 (fun i a b z => by simp only [Pi.neg_apply, r i a b z, neg_add]) fun b f => a b fun z =>
      f (neg_neg_of_pos (lt_of_lt_of_eq c z.symm)))
theorem MatrixLinearNs2444.matrix_linear_le_lem_12 (l : MatrixLinearNs2444 A) (r : MatrixLinearRingNs4 A c) : ∃ s, A s = mvpoly_poly_tot_deg_le_lem_236 K c := (l.tot_deg_ne_zero_lem_2 fun x => by
  rw [sum_eq_lem_1748 x, sum_eq_lem_1748, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Matrix.ext fun a b => ?_
  simp only [mvpoly_poly_tot_deg_le_lem_236, mulVec_diagonal, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases z : A (Pi.single i 1) a b = 0
  · simp [z]
  · rw [r i a b z]; push_cast; ring).imp fun _ => Eq.symm
abbrev MatrixLinearNs1262 (B : CoreArithmeticNs1920 n K) : Prop := ⨆ i : ℤ, Module.End.eigenspace B.mulVecLin i = ⊤
theorem submodule_eq_lem_30 {B : CoreArithmeticNs1920 n K} (e : g * g' = 1) (f : g * mvpoly_poly_tot_deg_le_lem_236 K c = B * g) : MatrixLinearNs1262 B := eq_top_iff.2 fun v _ => by
  rw [← one_mulVec v, ← e, ← mulVec_mulVec, pi_eq_sum_univ' (g' *ᵥ v), mulVec_sum]
  refine sum_mem fun b _ => Submodule.mem_iSup_of_mem (c b) (Module.End.mem_eigenspace_iff.2 ?_)
  rw [mulVecLin_apply, mulVec_mulVec, ← f, ← mulVec_mulVec, mulVec_smul, mvpoly_poly_tot_deg_le_lem_236, matrix_linear_eq_lem_9580, smul_comm, mulVec_smul]
theorem low {E X Y : CoreArithmeticNs1920 n K} (z : IsNilpotent E) (r1 : E * X = X * E + Y) (r2 : E * Y = Y * E - (2 : K) • E) {v w : IsPolynomialRingsEqPred490 n K} (k i : ℕ)
    (p : 0 < k + i) (a : E *ᵥ v = 0) (b : Y *ᵥ v = -((k : K) • v)) (e : E ^ i *ᵥ w = v) : v = 0 := by
  have : ∀ j : ℕ, ∃ w, E ^ (i + j) *ᵥ w = v := fun j => by
    induction j with
    | zero => exact ⟨w, e⟩
    | succ j ih =>
      obtain ⟨w, hw⟩ := ih
      have := congrArg (· *ᵥ w) (matrix_linear_eq_lem_2618 r1 r2 (i + j))
      have a' : E ^ (i + j + 1) *ᵥ w = 0 := by rw [pow_succ', ← mulVec_mulVec, hw, a]
      simp only [sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, a', hw, mulVec_zero, b] at this
      have q : (i + j + 1 : K) ≠ 0 := by exact_mod_cast (i + j).succ_ne_zero
      have q' : (k + i + j : K) ≠ 0 := by exact_mod_cast (show k + i + j ≠ 0 by omega)
      refine ⟨(-((i + j + 1) * (k + i + j) : K)⁻¹) • X *ᵥ w, ?_⟩
      rw [mulVec_smul, ← add_assoc, this]
      match_scalars; field_simp; ring
  obtain ⟨j, hj⟩ := z
  obtain ⟨w, hw⟩ := this j
  rw [← hw, pow_add, hj, mul_zero, zero_mulVec]
variable (A d) in
def PolynomialRingsNs64 : AddSubgroup (Fin n → ℤ) where
  carrier := {c | MatrixLinearRingNs4 A c ∧ ∀ a, d a = 0 → c a = 0}
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  add_mem' := fun p q => ⟨fun i a b z => by simp only [Pi.add_apply, p.1 i a b z, q.1 i a b z]; ring, fun a z => by simp [p.2 a z, q.2 a z]⟩
  neg_mem' := fun p => ⟨fun i a b z => by simp only [Pi.neg_apply, p.1 i a b z, neg_add], fun a z => by simp [p.2 a z]⟩
variable (A h) in
def PolynomialRingsNs1066 (s : IsPolynomialRingsEqPred490 n K) : Prop := MatrixLinearNs1262 (A s) ∧ ∀ b, A h *ᵥ b = 0 → A s *ᵥ b = 0
variable (A d) in
def ConvexMeasureNs1494 (χ : (Fin n → ℤ) → ℤ) : Submodule K (IsPolynomialRingsEqPred490 n K) := ⨅ c ∈ PolynomialRingsNs64 A d, LinearRecurrenceNs128 K c {χ c}
variable {χ χ' h_step_hyp_20420 : (Fin n → ℤ) → ℤ}
theorem coeff_iff_lem_68 : y ∈ ConvexMeasureNs1494 A d χ ↔ ∀ c ∈ PolynomialRingsNs64 A d, y ∈ LinearRecurrenceNs128 K c {χ c} := by simp only [ConvexMeasureNs1494, Submodule.mem_iInf]
theorem matrix_linear_ne_zero_lem_444 (a : x ∈ ConvexMeasureNs1494 A d χ) (b : y ∈ ConvexMeasureNs1494 A d χ') (e : ∀ c ∈ PolynomialRingsNs64 A d, χ c + χ' c = h_step_hyp_20420 c) : A x *ᵥ y ∈ ConvexMeasureNs1494 A d h_step_hyp_20420 :=
  coeff_iff_lem_68.2 fun c p => val_lt_lem_226 (submodule_mem_lem_392 p.1 (coeff_iff_lem_68.1 a c p)) (coeff_iff_lem_68.1 b c p) (by rintro _ rfl _ rfl; exact e c p)
theorem matrix_linear_mem_lem_1236 (a) : (Pi.single a 1 : IsPolynomialRingsEqPred490 n K) ∈ ConvexMeasureNs1494 A d (· a) := coeff_iff_lem_68.2 fun _ _ => matrix_linear_mem_lem_1318 rfl
theorem matrix_linear_mem_lem_2230 (k : ∀ c ∈ PolynomialRingsNs64 A d, g ∈ CoreArithmeticNs3798 K c {0}) (b : y ∈ ConvexMeasureNs1494 A d χ) : g *ᵥ y ∈ ConvexMeasureNs1494 A d χ :=
  coeff_iff_lem_68.2 fun c p => val_lt_lem_226 (k c p) (coeff_iff_lem_68.1 b c p) (by rintro _ rfl _ rfl; exact zero_add _)
theorem MatrixLinearNs2444.matrix_linear_mem_lem_470 (l : MatrixLinearNs2444 A) (w : ω ∈ MatrixLinearNs730 A) (r : MatrixLinearRingNs4 A c) : ω ∈ CoreArithmeticNs3798 K c {0} := let ⟨s, e⟩ := l.matrix_linear_le_lem_12 r; matrix_linear_mem_lem_2044 (e ▸ mvpoly_poly_eq_lem_914.1 w s)
variable (A) in
def PolynomialRingsNs654 : Submonoid (CoreArithmeticNs1920 n K) := .closure {g | ∃ z, IsNilpotent (A z) ∧ g = exp (A z)}
theorem matrix_linear_mem_lem_2034 (z : IsNilpotent (A x)) (t : K) : exp (t • A x) ∈ PolynomialRingsNs654 A := Submonoid.subset_closure ⟨t • x, by
  rw [map_smul]; exact ⟨z.smul t, rfl⟩⟩
theorem matrix_linear_prop_lem_208 {P : CoreArithmeticNs1920 n K → Prop} (o : P 1) (r : ∀ z, IsNilpotent (A z) → P (exp (A z))) (m : ∀ a b, P a → P b → P (a * b)) (k : g ∈ PolynomialRingsNs654 A) :
    P g := Submonoid.closure_induction (motive := fun g _ => P g) (by rintro _ ⟨z, a, rfl⟩; exact r z a) o (fun a b _ _ => m a b) k
theorem linear_recurrence_ne_zero_lem_20 (k : g ∈ PolynomialRingsNs654 A) : ∃ g' ∈ PolynomialRingsNs654 A, g * g' = 1 := matrix_linear_prop_lem_208 (P := fun g => ∃ g' ∈ PolynomialRingsNs654 A, g * g' = 1) ⟨1, one_mem _, one_mul _⟩
  (fun z a => ⟨_, matrix_linear_mem_lem_2034 a (-1), by rw [neg_one_smul, a.exp_mul_exp_neg_self]⟩)
  (fun a b ⟨_, p, q⟩ ⟨_, r, t⟩ => ⟨_, mul_mem r p, by rw [mul_assoc, ← mul_assoc b, t, one_mul, q]⟩) k
theorem matrix_linear_mem_lem_1672 (k : g ∈ PolynomialRingsNs654 A) (w : ω ∈ MatrixLinearNs730 A) : Commute ω g :=
  matrix_linear_prop_lem_208 (.one_right _) (fun z _ => matrix_linear_exists_lem_704 (mvpoly_poly_eq_lem_914.1 w z).symm) (fun _ _ => .mul_right) k
theorem MatrixLinearNs2444.core_arithmetic_le_lem_90 (l : MatrixLinearNs2444 A) (k : g ∈ PolynomialRingsNs654 A) : MatrixLinearNs2814 A g := matrix_linear_prop_lem_208 (fun x => by simp) (fun _ => l.matrix_linear_eq_lem_5150) (fun _ _ => MatrixLinearNs2814.mul) k
theorem MatrixLinearNs2814.core_arithmetic_le_lem_90 (a : MatrixLinearNs2814 A g) (e : g * g' = 1) {u} (k : u ∈ PolynomialRingsNs654 A) : ∃ v ∈ PolynomialRingsNs654 A, g * u = v * g :=
  matrix_linear_prop_lem_208 (P := fun u => ∃ v ∈ PolynomialRingsNs654 A, g * u = v * g) ⟨1, one_mem _, by simp⟩
    (fun z b => ⟨_, Submonoid.subset_closure ⟨_, b.imp fun _ => a.witt_subspace_exists_lem_2 e, rfl⟩, a.cexp e b⟩)
    (fun _ _ ⟨y, core_arithmetic_le_lem_1694, y2⟩ ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ => ⟨y * z, mul_mem core_arithmetic_le_lem_1694 matrix_linear_mem_lem_1776, by rw [← mul_assoc, y2, mul_assoc, matrix_linear_ne_zero_lem_38, mul_assoc]⟩) k
def tau_2 (t : K) (c : Fin n → ℤ) : CoreArithmeticNs1920 n K := diagonal fun a => t ^ c a
theorem abs_exists_lem_250 {t : K} (t0 : t ≠ 0) (c c' : Fin n → ℤ) : tau_2 t c * tau_2 t c' = tau_2 t (c + c') := by simp [tau_2, zpow_add₀ t0]
theorem matrix_linear_eq_lem_5600 (t : K) : tau_2 t (0 : Fin n → ℤ) = 1 := by simp [tau_2]
variable (A h d ε) in
structure IsMultiplicativeSpectrumPoint : Prop extends MatrixLinearNs2444 A where
  matrixLinearDef_1292 : A h = mvpoly_poly_tot_deg_le_lem_236 K d
  cen : ε ∈ MatrixLinearNs730 A
  idem : ε * ε = ε
  fix : ε *ᵥ h = h
  polynomialRingsDef_528 : ∀ ω ∈ MatrixLinearNs730 A, ∀ y, ε *ᵥ y = y → y ≠ 0 → ω *ᵥ y = 0 → ω * ε = 0
  prod_mem_of_submodule_lem_12 : ∀ b, ε *ᵥ b = b → A h *ᵥ b = 0 → b ∈ Submodule.span K {v | ∃ ω ∈ MatrixLinearNs730 A, ∃ s, PolynomialRingsNs1066 A h s ∧ v = ω *ᵥ s}
  matrix_eq_lem_1490 : ∀ s, PolynomialRingsNs1066 A h s → ∃ c, A s = mvpoly_poly_tot_deg_le_lem_236 K c
variable (σ : IsMultiplicativeSpectrumPoint A ε h d)
include σ
theorem IsMultiplicativeSpectrumPoint.mvpoly_poly_det_exists_lem_2 : d ∈ PolynomialRingsNs64 A d := ⟨σ.toMatrixLinearNs2444.IsConvexMeasureLePred102 σ.matrixLinearDef_1292, fun _ => id⟩
theorem IsMultiplicativeSpectrumPoint.mvpoly_poly_eq_lem_20 : A h *ᵥ y = 0 ↔ y ∈ LinearRecurrenceNs128 K d {0} := by rw [matrix_linear_iff_lem_868, σ.matrixLinearDef_1292, Int.cast_zero, zero_smul]
theorem IsMultiplicativeSpectrumPoint.matrix_linear_le_lem_12 (k : PolynomialRingsNs1066 A h s) : ∃ c ∈ PolynomialRingsNs64 A d, A s = mvpoly_poly_tot_deg_le_lem_236 K c := by
  obtain ⟨c, e⟩ := σ.matrix_eq_lem_1490 s k
  refine ⟨c, ⟨σ.toMatrixLinearNs2444.IsConvexMeasureLePred102 e, fun a z => ?_⟩, e⟩
  simpa [e, mvpoly_poly_tot_deg_le_lem_236] using congrFun (k.2 (Pi.single a 1) (σ.mvpoly_poly_eq_lem_20.2 (matrix_linear_mem_lem_1318 z))) a
theorem IsMultiplicativeSpectrumPoint.subsetLogPrice (k : c ∈ PolynomialRingsNs64 A d) : ∃ s, PolynomialRingsNs1066 A h s ∧ A s = mvpoly_poly_tot_deg_le_lem_236 K c := by
  obtain ⟨s, e⟩ := σ.toMatrixLinearNs2444.matrix_linear_le_lem_12 k.1
  refine ⟨s, ⟨submodule_eq_lem_30 (one_mul 1) (by rw [e, one_mul, mul_one]), fun b z => ?_⟩, e⟩
  rw [e, matrix_linear_iff_lem_868.1 (show b ∈ LinearRecurrenceNs128 K c {0} from fun a f => σ.mvpoly_poly_eq_lem_20.1 z a fun y => f (k.2 a y)), Int.cast_zero, zero_smul]
theorem IsMultiplicativeSpectrumPoint.expDef_4 (a : y ∈ ConvexMeasureNs1494 A d χ) (e : χ d ≠ 0) : ε *ᵥ y = y := smul_right_injective _ (Int.cast_ne_zero (α := K).2 e) (by
  have := matrix_linear_iff_lem_868.1 (coeff_iff_lem_68.1 a d σ.mvpoly_poly_det_exists_lem_2)
  show (χ d : K) • ε *ᵥ y = (χ d : K) • y
  rw [← mulVec_smul, ← this, mulVec_mulVec, ← σ.matrixLinearDef_1292, ← σ.toMatrixLinearNs2444.submodule_matrix_mem_lem_6 σ.cen, σ.fix])
theorem IsMultiplicativeSpectrumPoint.arithmeticAction (χ) (a : ε *ᵥ x = x) (b : x ∈ ConvexMeasureNs1494 A d 0) : (∀ y, A h *ᵥ y = 0 → A x *ᵥ y = 0) ∧
    ∃ φ ∈ MatrixLinearNs730 A, (∀ y ∈ ConvexMeasureNs1494 A d χ, A x *ᵥ y = φ *ᵥ y) ∧ ∀ y ∈ ConvexMeasureNs1494 A d (-χ), A x *ᵥ y = -(φ *ᵥ y) := by
  refine Submodule.span_induction (p := fun x _ => (∀ y, A h *ᵥ y = 0 → A x *ᵥ y = 0) ∧
    ∃ φ ∈ MatrixLinearNs730 A, (∀ y ∈ ConvexMeasureNs1494 A d χ, A x *ᵥ y = φ *ᵥ y) ∧ ∀ y ∈ ConvexMeasureNs1494 A d (-χ), A x *ᵥ y = -(φ *ᵥ y)) ?_ ⟨by simp, 0, zero_mem _, by simp⟩
    (fun x x' _ _ ⟨p, φ, p1, p2, core_arithmetic_ne_zero_lem_70⟩ ⟨q, ψ, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ => ⟨fun y z => by rw [map_add, add_mulVec, p y z, q y z, add_zero], _, add_mem p1 witt_subspace_eq_lem_336,
      fun y z => by rw [map_add, add_mulVec, add_mulVec, p2 y z, core_arithmetic_exists_lem_182 y z], fun y z => by
        rw [map_add, add_mulVec, add_mulVec, core_arithmetic_ne_zero_lem_70 y z, matrix_linear_ne_zero_lem_334 y z, neg_add]⟩)
    (fun t x _ ⟨p, φ, p1, p2, core_arithmetic_ne_zero_lem_70⟩ => ⟨fun y z => by rw [map_smul, smul_mulVec, p y z, smul_zero], _, Subalgebra.smul_mem _ p1 t,
      fun y z => by rw [map_smul, smul_mulVec, smul_mulVec, p2 y z], fun y z => by rw [map_smul, smul_mulVec, smul_mulVec, core_arithmetic_ne_zero_lem_70 y z, smul_neg]⟩)
    (σ.prod_mem_of_submodule_lem_12 x a (σ.mvpoly_poly_eq_lem_20.2 (coeff_iff_lem_68.1 b d σ.mvpoly_poly_det_exists_lem_2)))
  rintro _ ⟨ω, w, s, k, rfl⟩
  obtain ⟨c, p, e⟩ := σ.matrix_linear_le_lem_12 k
  simp only [σ.toMatrixLinearNs2444.submodule_matrix_mem_lem_6 w, ← mulVec_mulVec]
  exact ⟨fun y z => by rw [k.2 y z, mulVec_zero], _, Subalgebra.smul_mem _ w (χ c), fun y z => by
    rw [e, matrix_linear_iff_lem_868.1 (coeff_iff_lem_68.1 z c p), mulVec_smul, smul_mulVec], fun y z => by
    rw [e, matrix_linear_iff_lem_868.1 (coeff_iff_lem_68.1 z c p), mulVec_smul, smul_mulVec, Pi.neg_apply, Int.cast_neg, neg_smul]⟩
theorem IsMultiplicativeSpectrumPoint.matrix_linear_exists_of_poly_lem (ex : CoreArithmeticNs3740.ConvexMeasureStruct90) {t : K} (t0 : t ≠ 0) {a} (f : d a ≠ 0) : (∀ x ∈ ConvexMeasureNs1494 A d (· a), ∃ φ ∈ MatrixLinearNs730 A, x = φ *ᵥ Pi.single a 1) ∧
    ∃ η ∈ PolynomialRingsNs64 A d, η a = 2 ∧ tau_2 t η ∈ PolynomialRingsNs654 A ∧ ∀ c ∈ PolynomialRingsNs64 A d, 2 * ∑ b, η b * c b = c a * ∑ b, η b * η b := by
  classical
  have l := σ.toMatrixLinearNs2444
  have x1 := matrix_linear_mem_lem_1236 (A := A) (d := d) a
  have x0 : (Pi.single a 1 : IsPolynomialRingsEqPred490 n K) ≠ 0 := by simp
  have IsCombinatoricsGraphLePred60 := matrix_linear_eq_lem_2300 σ.mvpoly_poly_det_exists_lem_2.1 f
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ : ∃ y ∈ ConvexMeasureNs1494 A d (-(· a)), A (Pi.single a 1) *ᵥ A (Pi.single a 1) *ᵥ y = -((2 : K) • (Pi.single a 1 : IsPolynomialRingsEqPred490 n K)) := by
    obtain ⟨z, hz⟩ := l.cont_measurable_norm_eq_lem IsCombinatoricsGraphLePred60
    refine ⟨-((2 : K) • (propIndicator K fun b => ∀ c ∈ PolynomialRingsNs64 A d, c b = -c a) *ᵥ z), neg_mem (Submodule.smul_mem _ _ (coeff_iff_lem_68.2 fun c p b q => ?_)), ?_⟩
    · rw [propIndicator, mulVec_diagonal, if_neg fun r => q (r c p), zero_mul]
    have : A (Pi.single a 1) * A (Pi.single a 1) * (propIndicator K fun b => ∀ c ∈ PolynomialRingsNs64 A d, c b = -c a) = (propIndicator K fun b => ∀ c ∈ PolynomialRingsNs64 A d, c b = c a) * (A (Pi.single a 1) * A (Pi.single a 1)) :=
      Matrix.ext fun s r => by
        rw [propIndicator, propIndicator, mul_diagonal, diagonal_mul, mul_comm]
        by_cases z : (A (Pi.single a 1) * A (Pi.single a 1)) s r = 0
        · rw [z, mul_zero, mul_zero]
        refine congrArg (· * _) (if_congr (forall₂_congr fun c p => ?_) rfl rfl)
        have : c s - c r = c a + c a := by_contra fun q => z (coeff_exists_lem_14 (S'' := {c a + c a}) (submodule_mem_lem_392 p.1 (matrix_linear_mem_lem_1318 (S := {c a}) rfl))
          (submodule_mem_lem_392 p.1 (matrix_linear_mem_lem_1318 (S := {c a}) rfl)) (by rintro _ rfl _ rfl; rfl) s r q)
        omega
    rw [mulVec_neg, mulVec_neg, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, this, ← mulVec_mulVec, ← mulVec_mulVec, hz, propIndicator, matrix_linear_eq_lem_9580,
      if_pos fun _ _ => rfl, one_smul]
  generalize (Pi.single a 1 : IsPolynomialRingsEqPred490 n K) = x at *
  have ny := matrix_linear_eq_lem_10416 σ.mvpoly_poly_det_exists_lem_2.1 (coeff_iff_lem_68.1 core_arithmetic_le_lem_1694 d σ.mvpoly_poly_det_exists_lem_2) (neg_ne_zero.2 f)
  have mvpolyPolyMvpolyDef_202 := σ.expDef_4 core_arithmetic_le_lem_1694 (neg_ne_zero.2 f)
  have abelianHeightsDef_526 := l.matrix_linear_le_of_matrix_lem_2 x y
  have r1 := l.alt y x
  obtain ⟨p0, φ, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := σ.arithmeticAction (· a) (x := A x *ᵥ y) (by rw [← matrix_eq_lem_1010 σ.cen, mvpolyPolyMvpolyDef_202]) (matrix_linear_ne_zero_lem_444 x1 core_arithmetic_le_lem_1694 fun _ _ => add_neg_cancel _)
  have tr := l.core_arithmetic_eq_lem_90 x y
  generalize A x *ᵥ y = H at *
  have hx : A H *ᵥ x = (2 : K) • x := by rw [l.alt, y2, neg_neg]
  have matrix_linear_le_lem_512 : ∀ v, ε *ᵥ v = v → φ *ᵥ v = (2 : K) • v := fun v e => by
    have := congrArg (· *ᵥ v) (σ.polynomialRingsDef_528 (φ - (2 : K) • 1) (sub_mem p1 (Subalgebra.smul_mem _ (one_mem _) _)) x (σ.expDef_4 x1 f) x0 (by
      rw [sub_mulVec, ← p2 x x1, hx, smul_mulVec, one_mulVec, sub_self]))
    simpa only [← mulVec_mulVec, e, sub_mulVec, smul_mulVec, one_mulVec, zero_mulVec, sub_eq_zero] using this
  have hy : A H *ᵥ y = -((2 : K) • y) := by rw [core_arithmetic_ne_zero_lem_70 y core_arithmetic_le_lem_1694, matrix_linear_le_lem_512 y mvpolyPolyMvpolyDef_202]
  have r2 : A H * A y - A y * A H = -((2 : K) • A y) := by rw [← l.matrix_linear_le_of_matrix_lem_2, hy, map_neg, map_smul]
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (ex K n _ _ _ IsCombinatoricsGraphLePred60 ny abelianHeightsDef_526.symm).2 (by rw [← l.matrix_linear_le_of_matrix_lem_2, hx, map_smul]) r2
  obtain ⟨η, e1, e2⟩ := σ.matrix_linear_le_lem_12 ⟨witt_subspace_eq_lem_336, p0⟩
  have derivDef_58 : ∀ c ∈ PolynomialRingsNs64 A d, mvpoly_poly_tot_deg_le_lem_236 K c *ᵥ x = (c a : K) • x := fun c p => matrix_linear_iff_lem_868.1 (coeff_iff_lem_68.1 x1 c p)
  have matrix_linear_eq_lem_9940 : η a = 2 := Int.cast_injective (α := K) (smul_left_injective K x0 (((derivDef_58 η e1).symm.trans (e2 ▸ hx)).trans (by simp)))
  refine ⟨fun x' abelianHeightsDef_260 => ?_, η, e1, matrix_linear_eq_lem_9940, ?_, ?_⟩
  · obtain ⟨-, ψ, s1, -, witt_subspace_eq_lem_2272⟩ := σ.arithmeticAction (· a) (x := A y *ᵥ x') (by rw [← matrix_eq_lem_1010 σ.cen, σ.expDef_4 abelianHeightsDef_260 f]) (matrix_linear_ne_zero_lem_444 core_arithmetic_le_lem_1694 abelianHeightsDef_260 fun _ _ => neg_add_cancel _)
    have complexAnalyticDef_38 := add_mem abelianHeightsDef_260 (Submodule.smul_mem _ (2 : K)⁻¹ (matrix_linear_mem_lem_2230 (fun c p => l.matrix_linear_mem_lem_470 s1 p.1) x1))
    have lw := @low n K _ _ (A y) (A x) (-A H) ny (by rw [abelianHeightsDef_526]; abel) (by rw [mul_neg, neg_mul]; linear_combination (norm := abel1) r2)
    have z := lw (w := x' + (2 : K)⁻¹ • ψ *ᵥ x) 0 1 one_pos (by
      rw [l.alt, mulVec_add, mulVec_smul, matrix_eq_lem_1010 s1, r1, map_add, map_smul, l.submodule_matrix_mem_lem_6 s1, map_neg, add_mulVec, witt_subspace_eq_lem_2272 y core_arithmetic_le_lem_1694, smul_mulVec,
        ← mulVec_mulVec, neg_mulVec, hy, neg_neg, mulVec_smul, inv_smul_smul₀ two_ne_zero, neg_add_cancel, neg_zero]) (by
      rw [neg_mulVec, p0 _ (σ.mvpoly_poly_eq_lem_20.2 (coeff_iff_lem_68.1 (matrix_linear_ne_zero_lem_444 (h_step_hyp_20420 := 0) core_arithmetic_le_lem_1694 complexAnalyticDef_38 fun _ _ => neg_add_cancel _) d σ.mvpoly_poly_det_exists_lem_2)), Nat.cast_zero, zero_smul])
      (congrArg (· *ᵥ _) (pow_one _))
    have := lw 2 0 two_pos z (by rw [neg_mulVec, p2 _ complexAnalyticDef_38, matrix_linear_le_lem_512 _ (σ.expDef_4 complexAnalyticDef_38 f), Nat.cast_ofNat]) (by rw [pow_zero, one_mulVec])
    exact ⟨_, neg_mem (Subalgebra.smul_mem _ s1 (2 : K)⁻¹), by rw [neg_mulVec, smul_mulVec]; exact eq_neg_of_add_eq_zero_left this⟩
  · have m := matrix_linear_mem_lem_2034 IsCombinatoricsGraphLePred60 (-1)
    have m' := matrix_linear_mem_lem_2034 ny 1
    rw [neg_one_smul] at m
    rw [one_smul] at m'
    convert mul_mem (mul_mem (mul_mem (matrix_linear_mem_lem_2034 IsCombinatoricsGraphLePred60 t) (matrix_linear_mem_lem_2034 ny (-t⁻¹))) (matrix_linear_mem_lem_2034 IsCombinatoricsGraphLePred60 t)) (mul_mem (mul_mem m m') m) using 1
    exact Matrix.ext_of_mulVec_single fun b => (matrix_linear_eq_lem_9580 _ _).trans (core_arithmetic_exists_lem_182 t (η b) _ t0 (by rw [e2, mvpoly_poly_tot_deg_le_lem_236, matrix_linear_eq_lem_9580])).symm
  have k : ∀ c ∈ PolynomialRingsNs64 A d, ((∑ b, η b * c b : ℤ) : K) = c a * (A y * A x).trace := fun c p => by
    obtain ⟨s, -, e⟩ := σ.subsetLogPrice p
    have := tr s
    rw [l.alt x, e, e2, derivDef_58 c p, map_neg, map_smul, mul_neg, trace_neg, neg_neg, mul_smul_comm, trace_smul, mvpoly_poly_tot_deg_le_lem_236, mvpoly_poly_tot_deg_le_lem_236, diagonal_mul_diagonal,
      trace_diagonal] at this
    push_cast; exact this
  exact fun c p => Int.cast_injective (α := K) (by rw [Int.cast_mul, Int.cast_mul, k c p, k η e1, matrix_linear_eq_lem_9940]; ring)
omit σ in
theorem convex_measure_prop_lem (D : AddSubgroup (Fin n → ℤ)) (η : Fin n → Fin n → ℤ) (m : ∀ a, η a ∈ D)
    (f : ∀ c ∈ D, ∀ a, 2 * ∑ b, η a b * c b = c a * ∑ b, η a b * η a b ∧ (∑ b, η a b * η a b = 0 → c a = 0)) (N : ℕ) :
    ∃ C : ℤ, ∀ c ∈ D, ∃ k : Fin n → ℤ, N ≠ 0 → ∀ b, -C ≤ c b - N * (2 * (∑ a, k a • η a) b) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun b => ∑ a, 2 * N * |η a b|
  refine ⟨C, fun c p => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin n → ℚ, ∀ a, r a * (∑ b, η a b * η a b : ℤ) = c a := ⟨fun a => c a / (∑ b, η a b * η a b : ℤ), fun a =>
    div_mul_cancel_of_imp fun z => Int.cast_eq_zero.2 ((f c p a).2 (Int.cast_eq_zero.1 z))⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin n → ℚ, ∀ b, δ b = c b - ∑ a, 2 * r a * η a b := ⟨_, fun _ => rfl⟩
  have o : ∀ e : Fin n → ℚ, ∑ b, δ b * e b = ∑ b, c b * e b - ∑ a, r a * (2 * ∑ b, η a b * e b) := fun e => by
    simp only [hδ, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc, mul_left_comm]
  have matrix_linear_le_lem_2040 : ∀ e ∈ D, ∑ b, (e b : ℚ) * δ b = 0 := fun e q => by
    rw [Finset.sum_congr rfl fun b _ => mul_comm _ (δ b), o, sub_eq_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := congrArg (Int.cast : ℤ → ℚ) (f e q a).1
    have t := hr a
    push_cast at this t
    rw [this, ← t]; ring
  have polynomial_rings_le_lem_1078 := o δ
  simp only [matrix_linear_le_lem_2040 c p, matrix_linear_le_lem_2040 _ (m _), mul_zero, Finset.sum_const_zero, sub_zero] at polynomial_rings_le_lem_1078
  refine ⟨fun a => ⌊r a / N⌋, fun MatrixLinearNs996 b => (neg_le_neg (hC b)).trans ((Int.cast_le (R := ℚ)).1 ?_)⟩
  have WittSubspaceWeightNs10 : (0 : ℚ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero MatrixLinearNs996)
  have e := hδ b
  rw [(Finset.sum_mul_self_eq_zero_iff _ _).1 polynomial_rings_le_lem_1078 b (Finset.mem_univ b), eq_comm, sub_eq_zero] at e
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [e, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 := (le_div_iff₀ WittSubspaceWeightNs10).1 (Int.floor_le (r a / N))
  have h2 := (div_lt_iff₀ WittSubspaceWeightNs10).1 (Int.lt_floor_add_one (r a / N))
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_le_iff_add_nonneg.1 (neg_abs_le (η a b : ℚ))), mul_nonneg (sub_nonneg.2 h2.le) (abs_nonneg (η a b : ℚ))]

end PureShimura.PolynomialRingsNs606.CoreArithmeticNs2402
