module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs2982
public import Proofs.ArtinGalois.ArtinGaloisNs2170DerivCoeffExists

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction
open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial WittSubspaceCarryNs
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (WittSubspaceCarryNs p k) A] [CharP K p]

namespace CoreArithmeticNs3300
variable (M : CoreArithmeticNs3300 p k K A) (E : α → A) (P : CoreArithmeticNs226 k K)

def PolynomialRingsNs2156 (b : α) : Prop := M.red (E b) ≠ 0 ∧ ∀ a, P.1 (M.red (E a)) ≤ P.1 (M.red (E b))

def LinearRecurrenceNs (φ : M.Lift) : Prop :=
  ∀ b, M.PolynomialRingsNs2156 E P b → ∀ a, P.1 (φ.IsAbsPropPred (E a * Ring.inverse (E b))) ≤ 1

def artinGaloisDef_962 : Subalgebra (WittSubspaceCarryNs p k) A where
  carrier := {u | ∀ φ : M.Lift, M.LinearRecurrenceNs E P φ → φ.hom u ∈ coreArithmeticDef_74 p P.1.integer}
  mul_mem' {u v} hu core_arithmetic_eq_lem_15176 φ hφ := by
    rw [map_mul]
    exact Subring.mul_mem _ (hu φ hφ) (core_arithmetic_eq_lem_15176 φ hφ)
  add_mem' {u v} hu core_arithmetic_eq_lem_15176 φ hφ := by
    rw [map_add]
    exact Subring.add_mem _ (hu φ hφ) (core_arithmetic_eq_lem_15176 φ hφ)
  algebraMap_mem' l φ _ := by
    rw [φ.prop_fld_900]
    exact core_arithmetic_mem_lem_1100 (fun a => (Valuation.mem_integer_iff _ _).2 (abs_le_lem_1042 P a)) l

def IsMatrixLinearIffPred82 : Prop :=
  ∃ z ∈ M.artinGaloisDef_962 E P, P.1 (matrixLinearDef_196 k M.ArtinGaloisStruct12 (M.red z)) = WithZero.exp (submoduleSuppDef k M.ArtinGaloisStruct12 P)

variable {M E P}

omit [CharP K p] in
private theorem matrix_linear_iff_lem_432 {φ : M.Lift} {u : A} :
    φ.hom u ∈ coreArithmeticDef_74 p P.1.integer ↔ P.1 (M.red u) ≤ 1 ∧ P.1 (φ.IsAbsPropPred u) ≤ 1 := by
  rw [core_arithmetic_iff_lem_190, φ.prop_fld_722, Valuation.mem_integer_iff, Valuation.mem_integer_iff]
  rfl

private theorem matrix_linear_mem_lem_1198 {φ : M.Lift} {u v w : A} (core_arithmetic_eq_lem_15176 : φ.hom v ∈ coreArithmeticDef_74 p P.1.integer)
    (hv1 : P.1 (M.red v) = 1) (hw : φ.hom w ∈ coreArithmeticDef_74 p P.1.integer) (h : u * v = w) :
    φ.hom u ∈ coreArithmeticDef_74 p P.1.integer := by
  have hr : M.red v ≠ 0 := fun h0 => by simp [h0] at hv1
  have hunit := M.prop_fld_2280 v hr
  have hinv : φ.hom (Ring.inverse v) ∈ coreArithmeticDef_74 p P.1.integer := by
    refine core_arithmetic_mem_lem_1076 core_arithmetic_eq_lem_15176 (by rw [← map_mul, Ring.mul_inverse_cancel v hunit, map_one]) ?_
    rw [φ.prop_fld_722, Valuation.mem_integer_iff, M.core_arithmetic_eq_zero_lem_890, map_inv₀, hv1, inv_one]
  have hu : u = w * Ring.inverse v := by
    rw [← h, mul_assoc, Ring.mul_inverse_cancel v hunit, mul_one]
  rw [hu, map_mul]
  exact Subring.mul_mem _ hw hinv

omit [CharP K p] in
private theorem matrix_linear_le_lem_1030 {b : α} (hb : M.PolynomialRingsNs2156 E P b) (a : α) :
    P.1 (M.red (E a * Ring.inverse (E b))) ≤ 1 := by
  have h0 : 0 < P.1 (M.red (E b)) := by
    rw [zero_lt_iff, ne_eq, Valuation.zero_iff]
    exact hb.1
  rw [map_mul, M.core_arithmetic_eq_zero_lem_890, map_mul, map_inv₀, ← div_eq_mul_inv, div_le_one₀ h0]
  exact hb.2 a

omit [CharP K p] in
private theorem matrix_linear_mem_lem_444 {φ : M.Lift} {b : α} (hb : M.PolynomialRingsNs2156 E P b)
    (h : ∀ a, P.1 (φ.IsAbsPropPred (E a * Ring.inverse (E b))) ≤ 1) (a : α) :
    φ.hom (E a * Ring.inverse (E b)) ∈ coreArithmeticDef_74 p P.1.integer :=
  matrix_linear_iff_lem_432.2 ⟨matrix_linear_le_lem_1030 hb a, h a⟩

omit [CharP K p] in
theorem artin_galois_le_lem_1960 {u : A} : u ∈ M.artinGaloisDef_962 E P ↔
    ∀ φ : M.Lift, M.LinearRecurrenceNs E P φ → P.1 (M.red u) ≤ 1 ∧ P.1 (φ.IsAbsPropPred u) ≤ 1 :=
  forall_congr' fun _ => imp_congr_right fun _ => matrix_linear_iff_lem_432

theorem matrix_linear_prop_lem_544 {φ : M.Lift} {b : α} (hb : M.PolynomialRingsNs2156 E P b)
    (h : ∀ a, P.1 (φ.IsAbsPropPred (E a * Ring.inverse (E b))) ≤ 1) : M.LinearRecurrenceNs E P φ := by
  intro b' hb' a
  have hunit := M.prop_fld_2280 _ hb'.1
  have hv1 : P.1 (M.red (E b' * Ring.inverse (E b))) = 1 := by
    have h0 : P.1 (M.red (E b)) ≠ 0 := by rw [ne_eq, Valuation.zero_iff]; exact hb.1
    rw [map_mul, M.core_arithmetic_eq_zero_lem_890, map_mul, map_inv₀, le_antisymm (hb.2 b') (hb'.2 b), mul_inv_cancel₀ h0]
  have hm := matrix_linear_mem_lem_1198 (matrix_linear_mem_lem_444 hb h b') hv1 (matrix_linear_mem_lem_444 hb h a)
    (u := E a * Ring.inverse (E b')) (by rw [mul_assoc, ← mul_assoc (Ring.inverse _),
      Ring.inverse_mul_cancel _ hunit, one_mul])
  exact (matrix_linear_iff_lem_432.1 hm).2

omit [CharP K p] in
theorem matrix_linear_mem_lem_748 {b : α} (hb : M.PolynomialRingsNs2156 E P b) (a : α) :
    E a * Ring.inverse (E b) ∈ M.artinGaloisDef_962 E P :=
  fun _ hφ => matrix_linear_mem_lem_444 hb (hφ b hb) a

omit [CharP K p] in
theorem matrix_linear_mem_of_submodule_lem_26 {b : α} (hb : M.PolynomialRingsNs2156 E P b) {s : A}
    (hs : s ∈ Submodule.span (WittSubspaceCarryNs p k) (Set.range E)) : s * Ring.inverse (E b) ∈ M.artinGaloisDef_962 E P := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact matrix_linear_mem_lem_748 hb a
  | zero => rw [zero_mul]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Subalgebra.add_mem _ hx hy
  | smul l x _ hx => rw [smul_mul_assoc]; exact Subalgebra.smul_mem _ hx l

omit [CharP K p] in
theorem mvpoly_poly_mem_lem_232 {b : α} (hb : M.PolynomialRingsNs2156 E P b) {Φ : MvPolynomial α (WittSubspaceCarryNs p k)} {n : ℕ}
    (hΦ : Φ.IsHomogeneous n) : MvPolynomial.aeval E Φ * Ring.inverse (E b) ^ n ∈ M.artinGaloisDef_962 E P := by
  rw [Φ.as_sum, map_sum, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun d hd => ?_
  have hn : ∑ i ∈ d.support, d i = n := by
    have := hΦ (MvPolynomial.mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [MvPolynomial.aeval_monomial, mul_assoc, ← hn, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod,
    ← Finset.prod_mul_distrib]
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.prod_mem _ fun i _ => ?_)
  rw [← mul_pow]
  exact Subalgebra.pow_mem _ (matrix_linear_mem_lem_748 hb i) _

theorem matrix_linear_mem_lem_1126 {u v w : A} (core_arithmetic_eq_lem_15176 : v ∈ M.artinGaloisDef_962 E P) (hv1 : P.1 (M.red v) = 1)
    (hw : w ∈ M.artinGaloisDef_962 E P) (h : u * v = w) : u ∈ M.artinGaloisDef_962 E P :=
  fun φ hφ => matrix_linear_mem_lem_1198 (core_arithmetic_eq_lem_15176 φ hφ) hv1 (hw φ hφ) h

omit [CharP K p] in
private theorem abs_lt_lem_72 [IsAlgClosed k] [CoreArithmeticNs2252 k K] (f : K) : {P : CoreArithmeticNs226 k K | 1 < P.1 f}.Finite := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact (convex_measure_lt_lem_4 hf).subset fun P hP => ne_of_gt hP

omit [CharP K p] in
theorem abs_not_lem_2 [IsAlgClosed k] [CoreArithmeticNs2252 k K] [Finite α] (φ : M.Lift) :
    {P : CoreArithmeticNs226 k K | ¬M.LinearRecurrenceNs E P φ}.Finite := by
  refine (Set.finite_iUnion fun a : α => Set.finite_iUnion fun b : α =>
    abs_lt_lem_72 (φ.IsAbsPropPred (E a * Ring.inverse (E b)))).subset fun P hP => ?_
  simp only [LinearRecurrenceNs, not_forall, not_le] at hP
  obtain ⟨b, _, a, h⟩ := hP
  exact Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨b, h⟩⟩

end CoreArithmeticNs3300
end Arithmetic2.CurveReduction
