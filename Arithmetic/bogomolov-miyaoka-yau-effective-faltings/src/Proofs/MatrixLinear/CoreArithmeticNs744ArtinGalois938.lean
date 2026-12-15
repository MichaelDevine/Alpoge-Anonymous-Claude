import Proofs.CoreArithmetic.CoreArithmeticNs50WittSubspaceMem

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs744
open TensorProduct

variable {K L : Type} [Field K] [Field L] [Algebra K L]

abbrev artinGaloisDef_938 (R : Subring K) : Algebra R L := ((algebraMap K L).comp R.subtype).toAlgebra

section
variable (R R' : Subring K) [Algebra R R'] (hR : ∀ a : R, (algebraMap R R' a : K) = a)
include hR

theorem matrix_linear_le_lem_2206 : R ≤ R' := fun a ha => by
  have := (algebraMap R R' ⟨a, ha⟩).2; rwa [hR] at this

def core_arithmetic_le_lem_90 (s : Set L) : R' ⊗[R] gen R s →+* L :=
  letI := artinGaloisDef_938 (L := L) R
  (Algebra.TensorProduct.productMap
    (⟨(algebraMap K L).comp R'.subtype, fun a => by
      show algebraMap K L (algebraMap R R' a : K) = algebraMap K L a; rw [hR]⟩ : R' →ₐ[R] L)
    (⟨(gen R s).subtype, fun _ => rfl⟩ : gen R s →ₐ[R] L)).toRingHom

theorem polynomial_rings_eq_lem_282 (s : Set L) (a : R') (y : gen R s) : core_arithmetic_le_lem_90 R R' hR s (a ⊗ₜ y) = algebraMap K L a * y := rfl

def AbelianHeightsNs216 (s : Set L) : Prop := Function.Injective (core_arithmetic_le_lem_90 R R' hR s)

theorem abs_exists_lem_206 (s : Set L) (x : R' ⊗[R] gen R s) : core_arithmetic_le_lem_90 R R' hR s x ∈ gen R' s := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a y =>
    rw [polynomial_rings_eq_lem_282]
    exact Subring.mul_mem _ (core_arithmetic_iff_lem_466 a.2) (matrix_linear_eq_lem_1564 (matrix_linear_le_lem_2206 R R' hR) le_rfl y.2)
  | add x y hx hy => rw [map_add]; exact Subring.add_mem _ hx hy

theorem artin_galois_eq_lem_84 (s : Set L) {y : L} (hy : y ∈ gen R' s) : ∃ x, core_arithmetic_le_lem_90 R R' hR s x = y := by
  have : gen R' s ≤ (core_arithmetic_le_lem_90 R R' hR s).range := ideal_eventually_lem.2 ⟨fun a ha => ⟨⟨a, ha⟩ ⊗ₜ 1, by simp [polynomial_rings_eq_lem_282]⟩,
    fun x hx => ⟨1 ⊗ₜ ⟨x, witt_subspace_mem_lem_370 hx⟩, by simp [polynomial_rings_eq_lem_282]⟩⟩
  exact this hy

theorem matrix_linear_eq_lem_702 (s : Set L) (h : AbelianHeightsNs216 R R' hR s) :
    ∃ e : R' ⊗[R] gen R s ≃+* gen R' s, ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y := by
  let f : R' ⊗[R] gen R s →+* gen R' s := (core_arithmetic_le_lem_90 R R' hR s).codRestrict _ (abs_exists_lem_206 R R' hR s)
  have bij : Function.Bijective f := ⟨fun x y e => h (congrArg Subtype.val e), fun y => by
    obtain ⟨x, hx⟩ := artin_galois_eq_lem_84 R R' hR s y.2; exact ⟨x, Subtype.ext hx⟩⟩
  exact ⟨RingEquiv.ofBijective f bij, fun a y => rfl⟩

theorem matrix_linear_prop_of_lin_indep_sum_lem_6 (s : Set L) {ι : Type} (v : ι → L) (core_arithmetic_eq_lem_15176 : ∀ i, v i ∈ gen R s)
    (span : ∀ y ∈ gen R s, ∃ (F : Finset ι) (c : ι → R), y = ∑ i ∈ F, algebraMap K L (c i) * v i)
    (li : LinearIndependent K v) : AbelianHeightsNs216 R R' hR s := by
  classical
  have rep : ∀ x : R' ⊗[R] gen R s, ∃ a : ι →₀ R', x = a.sum fun i r => r ⊗ₜ ⟨v i, core_arithmetic_eq_lem_15176 i⟩ := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a y =>
      obtain ⟨F, c, hc⟩ := span y y.2
      refine ⟨∑ i ∈ F, Finsupp.single i (algebraMap R R' (c i) * a), ?_⟩
      rw [← Finsupp.sum_finsetSum_index (by simp) (by simp [TensorProduct.add_tmul])]
      simp only [Finsupp.sum_single_index, TensorProduct.zero_tmul]
      have : y = ∑ i ∈ F, c i • (⟨v i, core_arithmetic_eq_lem_15176 i⟩ : gen R s) := by
        apply Subtype.ext; rw [hc, AddSubmonoidClass.coe_finsetSum]; rfl
      rw [this, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, by rw [Finsupp.sum_add_index' (by simp) (by simp [TensorProduct.add_tmul])]⟩
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨a, rfl⟩ := rep x
  have h0 : a.mapRange (fun r : R' => (r : K)) (by simp) = 0 := by
    apply linearIndependent_iff.1 li
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    rw [map_finsuppSum] at hx
    simpa [polynomial_rings_eq_lem_282, Algebra.smul_def] using hx
  have : a = 0 := by
    ext i; have := congrArg (fun f => f i) h0; simpa using this
  simp [this]

end
end Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs744
