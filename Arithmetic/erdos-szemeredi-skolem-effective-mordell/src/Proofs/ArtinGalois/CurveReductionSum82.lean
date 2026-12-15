module
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisMem
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart3

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

variable (k) in
def sumDef_82 (x : F) (α : CoreArithmeticNs226 k F → F) : k := ∑ᶠ P : CoreArithmeticNs226 k F, combinatoricsGraphDef_30 k x P (α P)

theorem artin_galois_mem_lem_1056 {α β : CoreArithmeticNs226 k F → F} (hα : α ∈ submoduleDef_132 k F) (hβ : β ∈ submoduleDef_132 k F) : α * β ∈ submoduleDef_132 k F := by
  obtain ⟨D, hD⟩ := hα
  obtain ⟨E, hE⟩ := hβ
  exact ⟨D + E, fun P => by
    simpa [map_mul, WithZero.exp_add] using mul_le_mul' (hD P) (hE P)⟩

theorem abs_mem_lem_414 {α : CoreArithmeticNs226 k F → F} (hα : α ∈ submoduleDef_132 k F) (n : ℕ) : α ^ n ∈ submoduleDef_132 k F := by
  induction n with
  | zero => rw [pow_zero]; exact artin_galois_mem_lem_1016 1
  | succ n ih => simpa [pow_succ] using artin_galois_mem_lem_1056 ih hα

theorem artin_galois_mem_lem_166 {α : CoreArithmeticNs226 k F → F} (hα : α ∈ submoduleDef_132 k F) (c : k) : c • α ∈ submoduleDef_132 k F := by
  obtain ⟨D, hD⟩ := hα
  exact ⟨D, (MatrixLinearNs2008 D).smul_mem c hD⟩

theorem artin_galois_mem_of_abs_lem {α : CoreArithmeticNs226 k F → F} (h : {P : CoreArithmeticNs226 k F | ¬ P.1 (α P) ≤ 1}.Finite) :
    α ∈ submoduleDef_132 k F := by
  classical
  refine ⟨Finsupp.onFinset h.toFinset
    (fun P => if P ∈ h.toFinset then WithZero.log (P.1 (α P)) else 0)
    (fun P hP => by by_contra hc; exact hP (ite_eq_right hc)), fun P => ?_⟩
  rw [Finsupp.onFinset_apply]
  split_ifs with hP
  · have hS : ¬ P.1 (α P) ≤ 1 := by simpa using hP
    have h0 : P.1 (α P) ≠ 0 := fun e => hS (e ▸ zero_le)
    rw [WithZero.exp_log h0]
  · have hS : P.1 (α P) ≤ 1 := by simpa using hP
    simpa using hS

variable {x : F} (hx : IsDerivCoeffExistsPred2 k x)
include hx

private theorem artin_galois_mem_lem_860 : ∃ ω : (CoreArithmeticNs226 k F → F) →ₗ[k] k, ArtinGaloisNs196 ω (submoduleSuppDef k x) ∧
    ∀ α ∈ submoduleDef_132 k F, sumDef_82 k x α = ω α := by
  obtain ⟨ω, hW, hω⟩ := artin_galois_prop_of_sum_lem_64 hx
  exact ⟨ω, hW, fun α hα => (hω α hα).symm⟩

theorem artin_galois_eq_lem_414 {α β : CoreArithmeticNs226 k F → F} (hα : α ∈ submoduleDef_132 k F) (hβ : β ∈ submoduleDef_132 k F) :
    sumDef_82 k x (α + β) = sumDef_82 k x α + sumDef_82 k x β := by
  obtain ⟨ω, -, hω⟩ := artin_galois_mem_lem_860 hx
  rw [hω _ (add_mem hα hβ), hω _ hα, hω _ hβ, map_add]

theorem artin_galois_eq_lem_1308 {α : CoreArithmeticNs226 k F → F} (hα : α ∈ submoduleDef_132 k F) (c : k) :
    sumDef_82 k x (c • α) = c * sumDef_82 k x α := by
  obtain ⟨ω, -, hω⟩ := artin_galois_mem_lem_860 hx
  rw [hω _ (artin_galois_mem_lem_166 hα c), hω _ hα, map_smul, smul_eq_mul]

theorem artin_galois_eq_lem_338 {α β : CoreArithmeticNs226 k F → F} (hα : α ∈ submoduleDef_132 k F) (hβ : β ∈ submoduleDef_132 k F) :
    sumDef_82 k x (α - β) = sumDef_82 k x α - sumDef_82 k x β := by
  obtain ⟨ω, -, hω⟩ := artin_galois_mem_lem_860 hx
  rw [hω _ (sub_mem hα hβ), hω _ hα, hω _ hβ, map_sub]

theorem sum_mem_lem_606 {ι : Type} (s : Finset ι) {α : ι → CoreArithmeticNs226 k F → F} (hα : ∀ i ∈ s, α i ∈ submoduleDef_132 k F) :
    sumDef_82 k x (∑ i ∈ s, α i) = ∑ i ∈ s, sumDef_82 k x (α i) := by
  obtain ⟨ω, -, hω⟩ := artin_galois_mem_lem_860 hx
  rw [hω _ (Submodule.sum_mem _ hα), map_sum]
  exact Finset.sum_congr rfl fun i hi => (hω _ (hα i hi)).symm

theorem artin_galois_eq_zero_lem_184 (f : F) : sumDef_82 k x (fun _ => f) = 0 := by
  obtain ⟨ω, hW, hω⟩ := artin_galois_mem_lem_860 hx
  rw [hω _ (artin_galois_mem_lem_1016 f), hW.const]

theorem artin_galois_eq_zero_lem_312 {α : CoreArithmeticNs226 k F → F} (hα : α ∈ MatrixLinearNs2008 (submoduleSuppDef k x)) :
    sumDef_82 k x α = 0 := by
  obtain ⟨ω, hW, hω⟩ := artin_galois_mem_lem_860 hx
  rw [hω _ ⟨_, hα⟩]
  exact (hW.kill _).2 le_rfl α hα

theorem artin_galois_eq_lem_9178 {t : F} (ht : IsDerivCoeffExistsPred2 k t) (α : CoreArithmeticNs226 k F → F) :
    sumDef_82 k t α = sumDef_82 k x (matrixLinearDef_196 k x t • α) := by
  unfold sumDef_82
  refine finsum_congr fun P => ?_
  rw [artin_galois_eq_lem_4010 hx ht P, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem artin_galois_eq_lem_756 {α : CoreArithmeticNs226 k F → F} (hα : α ∈ submoduleDef_132 k F) :
    ∃ φ : F →ₗ[k] k, ∀ h : F, φ h = sumDef_82 k x (h • α) := by
  obtain ⟨ω, -, hω⟩ := artin_galois_mem_lem_860 hx
  refine ⟨ω ∘ₗ LinearMap.smulRight (LinearMap.id : F →ₗ[k] F) α, fun h => ?_⟩
  rw [hω _ ((submoduleDef_132 k F).smul_mem h hα)]
  rfl

theorem artin_galois_mem_lem_1160 (B : CoreArithmeticNs1746 k F) {α : CoreArithmeticNs226 k F → F} (hα : α ∈ submoduleDef_132 k F)
    (h0 : ∀ h ∈ matrixDef_200 (submoduleSuppDef k x - B), sumDef_82 k x (h • α) = 0) :
    ∃ f : F, (α - fun _ => f) ∈ MatrixLinearNs2008 B := by
  refine artin_galois_mem_of_sum_lem_10 hx B hα fun h hh => ?_
  simpa [sumDef_82, mul_comm] using h0 h hh

end Arithmetic2.CurveReduction
