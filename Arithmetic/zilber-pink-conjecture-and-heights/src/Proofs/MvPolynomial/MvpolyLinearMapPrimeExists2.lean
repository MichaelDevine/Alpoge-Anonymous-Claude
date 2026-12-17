module
public import Proofs.WittVector.WittMvpolySubmodule123
public import Proofs.MvPolynomial.MvpolyFinrankSubmoduleLt2
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapEqZero6

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

open AuxNs944 in
theorem aux_exists_lem_562 {c : ℕ → ℕ} (hc : WittStruct2 p c) (K : Type) [Field K] [CharP K p] [Infinite K] :
    ∃ π, AuxNs172 p dep K π (prodDef_70 p dep c K) := by
  choose π hS aux_sym_6778 using fun (N : ℝ) (hN : N ≤ p) => aux_lem_8729 (dep := dep) (K := K) hc hN
  have hb : ∀ N hN τ (P : ℝ → Prop),
      (restrictSupport K {a : aux_sym_87 dep | P (aux_sym_10383 p τ a)}).map (π N hN) =
        aux_decl_558 p dep K N (restrictSupport K {a : aux_sym_87 dep | ¬ P (aux_sym_377 p τ a)}) := fun N hN τ P => by
    simpa only [aux_eq_lem_13825, aux_eq_lem_4878] using hS N hN fun w => P (auxDef_11020 p dep τ w)
  have aux_sym_1561 : ∀ N hN τ γ, (submoduleDef_126 p dep K τ γ).map (π N hN) = aux_decl_558 p dep K N (submoduleDef_41 p dep K τ γ) :=
    fun N hN τ γ => by simpa only [submoduleDef_126, submoduleDef_41, not_le] using hb N hN τ (γ ≤ ·)
  have htop : ∀ N hN, (submoduleDef_105 p dep K 1 N).map (π N hN) = ⊤ := fun N hN => by
    rw [← aux_eq_lem_13314]; simpa only [submoduleDef_105, submoduleDef_52, not_lt] using hb N hN 1 (· < N)
  refine ⟨fun N => if hN : N ≤ p then π N hN else 0, fun N hN => ?_, fun N hN => ?_,
    aux_eq_lem_7473 hc.zero, fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩ <;>
    simp only [dif_pos hN]
  · exact LinearMap.range_eq_top.1 (top_unique ((htop N hN).symm.trans_le LinearMap.map_le_range))
  · exact linear_map_eq_lem_4 _ (htop N hN) ((aux_sym_1561 N hN 1 N).trans aux_eq_lem_6953)
  · exact aux_sym_6778 N hN z _ _ (by simpa only [submoduleDef_87, submoduleDef_80, not_le] using hb N hN _ (· ≤ θ))
  · exact aux_sym_1561 N hN τ γ

end aux_sym_4249.AuxNs4096.aux_sym_9450
