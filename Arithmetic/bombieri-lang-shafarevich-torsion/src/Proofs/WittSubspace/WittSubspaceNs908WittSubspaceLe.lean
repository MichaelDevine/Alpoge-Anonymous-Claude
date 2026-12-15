import Proofs.WittSubspace.WittSubspaceNs908WittTeichmullerPrime

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 coreArithmeticDef_1746 ackermannBound absDef_130 absDef_346 wittDef ConvexMeasureNs2026 wittSubspaceDef_96 IsSubmoduleAbsLtPred absDef_12)

namespace WittSubspaceNs1038

variable {ι : Type} {s n k : ℕ} {p : ℕ} [Fact p.Prime]

theorem witt_subspace_le_lem_1254 (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι Unit s => n))
    (h : deg_ne_lem p (absDef_130 n k τ) a ≤ E) : Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124 p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : PolynomialRingsStruct44 ι Unit s, absDef_130 n k τ t = (absDef_346 n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [absDef_130, absDef_346]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124 p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * deg_ne_lem p (absDef_130 (m + 1) k τ) a := by
    simp only [Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124, deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, val_iff_lem_160]
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    ring
  have h' : (Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124 p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124 p (m + 1) k τ a ≤ p ^ m * E)

theorem witt_subspace_mem_of_supp_lem_4 (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct44 ι Unit s => n))
    (hF : ∀ a ∈ F.support, Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124 p n k τ a ≤ N) :
    ConvexMeasureNs2026 p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ N F ∈ IsSubmoduleAbsLtPred p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ N := by
  refine Submodule.sum_mem _ fun a ha => ?_
  refine (MvPolynomial.mem_restrictSupport_iff _).2 fun b hb => ?_
  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
  show Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124 p n k τ _ = N
  have h1 : Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124 p n k τ (Finsupp.single (absDef_12 (ι := ι) (φ := Unit) (s := s) n hn) (N - Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124 p n k τ a)) =
      N - Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124 p n k τ a := by
    show Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι Unit s => n) => absDef_346 n k τ v.1.1 * p ^ v.1.2)
      (Finsupp.single _ _) = _
    rw [Finsupp.weight_single, smul_eq_mul]
    show _ * (1 * p ^ 0) = _
    rw [pow_zero, mul_one, mul_one]
  have h2 := hF a ha
  rw [show Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124 p n k τ (a + _) = Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124 p n k τ a + Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124 p n k τ _ from map_add _ _ _, h1]
  omega

end WittSubspaceNs1038

open WittSubspaceNs1038 in
theorem witt_subspace_eq_lem_1396 : WittSubspaceNs1038 := by
  intro _ _ h_step_hyp_21286 h_step_hyp_38680 h_le_hyp_4844 ι s n k hn τ p _ E P hP m z' h_norm_le_hyp_160 witt_subspace_eq_zero_lem_174
  set c : MatrixLinearNs370.AlgClosureLoc6 p := (z' coreArithmeticDef_1746).coeff 0 with h_step_hyp_53444
  have matrix_eq_lem_588 : m.coeff 0 * c = 1 := by
    rw [h_step_hyp_53444, ← WittVector.mul_coeff_zero, h_norm_le_hyp_160, WittVector.one_coeff_zero]
  have hc : c ≠ 0 := by
    rintro h
    rw [h, mul_zero] at matrix_eq_lem_588
    exact zero_ne_one matrix_eq_lem_588
  have hcc : WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  set x : PolynomialRingsStruct44 ι Unit s → WittSubspaceNs46 p := fun l => WittVector.teichmuller p (c⁻¹ ^ absDef_346 n k τ l) * z' l with hx
  have hxt : (x coreArithmeticDef_1746).coeff 0 = 1 := by
    simp only [hx, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    rw [show absDef_346 n k τ (coreArithmeticDef_1746 : PolynomialRingsStruct44 ι Unit s) = 1 from rfl, pow_one, ← h_step_hyp_53444, inv_mul_cancel₀ hc]
  have hW := witt_subspace_mem_of_supp_lem_4 (k := k) hn τ (p ^ (n - 1) * E)
    (wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P)
    fun a ha => witt_subspace_le_lem_1254 hn τ E a (((Finsupp.mem_supported (MatrixLinearNs370.AlgClosureLoc6 p) _).mp hP) ha)
  have h1 := h_step_hyp_21286 ι s n k τ p _ _ hW z' c⁻¹
  have h0 : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ z' (ConvexMeasureNs2026 p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ (p ^ (n - 1) * E)
      (wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P)) = 0 := witt_subspace_eq_zero_lem_174
  rw [h0, mul_zero] at h1
  have h2 : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P) = 0 := by
    rw [← h_step_hyp_38680 ι s n k hn τ p E _ x hxt]
    exact h1
  have core_arithmetic_eq_lem_15176 : (WittVector.teichmuller p c * m) * x coreArithmeticDef_1746 = 1 := by
    simp only [hx]
    rw [show absDef_346 n k τ (coreArithmeticDef_1746 : PolynomialRingsStruct44 ι Unit s) = 1 from rfl, pow_one,
      show WittVector.teichmuller p c * m * (WittVector.teichmuller p c⁻¹ * z' coreArithmeticDef_1746) =
        (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) * (m * z' coreArithmeticDef_1746) by ring, hcc, h_norm_le_hyp_160, one_mul]
  rw [h_le_hyp_4844 ι s n k τ p P x _ hn hxt core_arithmetic_eq_lem_15176] at h2
  refine Eq.trans ?_ h2
  refine congrArg (fun y => ev (MatrixLinearNs370.AlgClosureLoc6 p) _ y P) (funext fun l => ?_)
  simp only [hx]
  rw [show absDef_346 n k τ (Sum.inl l : PolynomialRingsStruct44 ι Unit s) = ackermannBound n k τ l from rfl, map_pow,
    show (WittVector.teichmuller p c * m) ^ ackermannBound n k τ l *
        (WittVector.teichmuller p c⁻¹ ^ ackermannBound n k τ l * z' (Sum.inl l)) =
      (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) ^ ackermannBound n k τ l *
        (m ^ ackermannBound n k τ l * z' (Sum.inl l)) by ring, hcc, one_pow, one_mul]

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
