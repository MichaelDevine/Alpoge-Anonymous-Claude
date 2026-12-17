module
public import Proofs.WittVector.WittMvpolySubmodule12
public import Proofs.MvPolynomial.MvpolyFinrankSubmoduleLe
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapEqZero4

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

open AuxNs944 in
theorem aux_exists_lem_562 {c : ℕ → ℕ} (hc : WittStruct2 p c) (K : Type) [Field K] [CharP K p] [Infinite K] :
    ∃ π, AuxNs172 p dep K π (prodDef_70 p dep c K) := by
  classical
  choose π₀ aux_sym_5060 aux_sym_6778 using fun (N : ℝ) (hN : N ≤ p) => aux_lem_8729 (dep := dep) (K := K) hc hN
  have aux_sym_1561 : ∀ N hN τ γ, (submoduleDef_126 p dep K τ γ).map (π₀ N hN) = aux_decl_558 p dep K N (submoduleDef_41 p dep K τ γ) := fun N hN τ γ => by
    simpa only [submoduleDef_126, submoduleDef_41, aux_eq_lem_13825, aux_eq_lem_4878, not_le] using aux_sym_5060 N hN fun w => γ ≤ auxDef_11020 p dep τ w
  have hle : ∀ N hN τ γ, (submoduleDef_87 p dep K τ γ).map (π₀ N hN) = aux_decl_558 p dep K N (submoduleDef_80 p dep K τ γ) := fun N hN τ γ => by
    simpa only [submoduleDef_87, submoduleDef_80, aux_eq_lem_13825, aux_eq_lem_4878, not_le] using aux_sym_5060 N hN fun w => auxDef_11020 p dep τ w ≤ γ
  have hlt : ∀ N hN, (submoduleDef_105 p dep K 1 N).map (π₀ N hN) = ⊤ := fun N hN => by
    rw [← aux_eq_lem_13314]
    simpa only [submoduleDef_105, submoduleDef_52, aux_eq_lem_13825, aux_eq_lem_4878, not_lt] using aux_sym_5060 N hN fun w => auxDef_11020 p dep 1 w < N
  refine ⟨fun N => if hN : N ≤ p then π₀ N hN else 0, fun N hN => ?_, fun N hN => ?_, aux_eq_lem_7473 hc.zero,
    fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩ <;> simp only [dite_eq_left hN]
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← hlt N hN]
    exact LinearMap.map_le_range
  · exact linear_map_eq_lem_4 _ (hlt N hN) ((aux_sym_1561 N hN 1 N).trans aux_eq_lem_6953)
  · exact aux_sym_6778 N hN z _ _ (hle N hN _ θ)
  · exact aux_sym_1561 N hN τ γ

end aux_sym_4249.AuxNs4096.aux_sym_9450
