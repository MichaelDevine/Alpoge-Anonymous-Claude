module
public import Proofs.IntermediateField.IntermediateFieldSubmoduleLinearMapMem
public import Proofs.IntermediateField.IntermediateFieldDerivationAlgHomEq2

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

variable (k) in
def sumDef_32 (x : F) (α : aux_sym_360 k F → F) : k := ∑ᶠ P : aux_sym_360 k F, aux_sym_269 k x P (α P)

theorem aux_mem_lem_2100 {α β : aux_sym_360 k F → F} (hα : α ∈ aux_sym_4330 k F) (hβ : β ∈ aux_sym_4330 k F) : α * β ∈ aux_sym_4330 k F := by
  obtain ⟨D, hD⟩ := hα
  obtain ⟨E, hE⟩ := hβ
  exact ⟨D + E, fun P => by
    simpa [map_mul, WithZero.exp_add] using mul_le_mul' (hD P) (hE P)⟩

theorem aux_mem_lem_2732 {α : aux_sym_360 k F → F} (hα : α ∈ aux_sym_4330 k F) (n : ℕ) : α ^ n ∈ aux_sym_4330 k F := by
  induction n with
  | zero => rw [pow_zero]; exact aux_mem_lem_2040 1
  | succ n ih => simpa [pow_succ] using aux_mem_lem_2100 ih hα

theorem aux_mem_lem_316 {α : aux_sym_360 k F → F} (hα : α ∈ aux_sym_4330 k F) (c : k) : c • α ∈ aux_sym_4330 k F := by
  obtain ⟨D, hD⟩ := hα
  exact ⟨D, (aux_sym_7833 D).smul_mem c hD⟩

theorem aux_mem_lem_2604 {α : aux_sym_360 k F → F} (h : {P : aux_sym_360 k F | ¬ P.1 (α P) ≤ 1}.Finite) :
    α ∈ aux_sym_4330 k F := by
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

variable {x : F} (hx : auxDef_12956 k x)
include hx

private theorem linear_map_lem_14 : ∃ ω : (aux_sym_360 k F → F) →ₗ[k] k, AuxNs688 ω (aux_sym_10661 k x) ∧
    ∀ α ∈ aux_sym_4330 k F, sumDef_32 k x α = ω α := by
  obtain ⟨ω, hW, hω⟩ := linear_map_sum_eq_lem_6 hx
  exact ⟨ω, hW, fun α hα => (hω α hα).symm⟩

theorem aux_eq_lem_758 {α β : aux_sym_360 k F → F} (hα : α ∈ aux_sym_4330 k F) (hβ : β ∈ aux_sym_4330 k F) :
    sumDef_32 k x (α + β) = sumDef_32 k x α + sumDef_32 k x β := by
  obtain ⟨ω, -, hω⟩ := linear_map_lem_14 hx
  rw [hω _ (add_mem hα hβ), hω _ hα, hω _ hβ, map_add]

theorem aux_eq_lem_2295 {α : aux_sym_360 k F → F} (hα : α ∈ aux_sym_4330 k F) (c : k) :
    sumDef_32 k x (c • α) = c * sumDef_32 k x α := by
  obtain ⟨ω, -, hω⟩ := linear_map_lem_14 hx
  rw [hω _ (aux_mem_lem_316 hα c), hω _ hα, map_smul, smul_eq_mul]

theorem aux_eq_lem_643 {α β : aux_sym_360 k F → F} (hα : α ∈ aux_sym_4330 k F) (hβ : β ∈ aux_sym_4330 k F) :
    sumDef_32 k x (α - β) = sumDef_32 k x α - sumDef_32 k x β := by
  obtain ⟨ω, -, hω⟩ := linear_map_lem_14 hx
  rw [hω _ (sub_mem hα hβ), hω _ hα, hω _ hβ, map_sub]

theorem sum_eq_of_finset_lem_46 {ι : Type} (s : Finset ι) {α : ι → aux_sym_360 k F → F} (hα : ∀ i ∈ s, α i ∈ aux_sym_4330 k F) :
    sumDef_32 k x (∑ i ∈ s, α i) = ∑ i ∈ s, sumDef_32 k x (α i) := by
  obtain ⟨ω, -, hω⟩ := linear_map_lem_14 hx
  rw [hω _ (Submodule.sum_mem _ hα), map_sum]
  exact Finset.sum_congr rfl fun i hi => (hω _ (hα i hi)).symm

theorem aux_eq_zero_lem_462 (f : F) : sumDef_32 k x (fun _ => f) = 0 := by
  obtain ⟨ω, hW, hω⟩ := linear_map_lem_14 hx
  rw [hω _ (aux_mem_lem_2040 f), hW.const]

theorem aux_eq_zero_lem_764 {α : aux_sym_360 k F → F} (hα : α ∈ aux_sym_7833 (aux_sym_10661 k x)) :
    sumDef_32 k x α = 0 := by
  obtain ⟨ω, hW, hω⟩ := linear_map_lem_14 hx
  rw [hω _ ⟨_, hα⟩]
  exact (hW.kill _).2 le_rfl α hα

theorem aux_eq_lem_14482 {t : F} (ht : auxDef_12956 k t) (α : aux_sym_360 k F → F) :
    sumDef_32 k t α = sumDef_32 k x (aux_sym_1376 k x t • α) := by
  unfold sumDef_32
  refine finsum_congr fun P => ?_
  rw [aux_eq_lem_6433 hx ht P, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem linear_map_eq_lem_6 {α : aux_sym_360 k F → F} (hα : α ∈ aux_sym_4330 k F) :
    ∃ φ : F →ₗ[k] k, ∀ h : F, φ h = sumDef_32 k x (h • α) := by
  obtain ⟨ω, -, hω⟩ := linear_map_lem_14 hx
  refine ⟨ω ∘ₗ LinearMap.smulRight (LinearMap.id : F →ₗ[k] F) α, fun h => ?_⟩
  rw [hω _ ((aux_sym_4330 k F).smul_mem h hα)]
  rfl

theorem aux_mem_lem_2300 (B : aux_sym_4569 k F) {α : aux_sym_360 k F → F} (hα : α ∈ aux_sym_4330 k F)
    (h0 : ∀ h ∈ aux_sym_2217 (aux_sym_10661 k x - B), sumDef_32 k x (h • α) = 0) :
    ∃ f : F, (α - fun _ => f) ∈ aux_sym_7833 B := by
  refine mem_of_sum_lem_10 hx B hα fun h hh => ?_
  simpa [sumDef_32, mul_comm] using h0 h hh

end aux_sym_5167.aux_sym_3096
