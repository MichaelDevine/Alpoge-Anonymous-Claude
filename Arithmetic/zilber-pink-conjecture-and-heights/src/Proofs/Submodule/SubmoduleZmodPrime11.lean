module

public import Proofs.Submodule.SubmoduleZmodPrime7
public import Proofs.Submodule.SubmoduleFilterFinsetEq
import Proofs.Submodule.SubmoduleLinearMapZmod18

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs837
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ} [Fact p.Prime]

abbrev auxDef_929 (p m : ℕ) : aux_sym_10453 p m := aux_decl_292 (aux_sym_253 0) m ⊔ aux_decl_292 (aux_sym_253 1) 1

theorem aux_lem_33233 : (auxDef_929 p m).FG := (aux_lem_21026 _ _).sup (aux_lem_21026 _ _)

omit [Fact p.Prime] in
theorem aux_le_lem_5399 (a : aux_sym_7019 p m) (i : ℕ) : aux_decl_292 a i ≤ .span _ {a} :=
  Submodule.span_singleton_smul_le _ _ _

omit [Fact p.Prime] in
theorem aux_le_lem_2909 {a b : ℕ} (h : a ≠ b) (i : ℕ) : aux_decl_292 (aux_sym_253 a : aux_sym_7019 p m) i ≤ hyp 1 b :=
  (aux_le_lem_5399 _ i).trans <| Submodule.span_le.2 <| Set.singleton_subset_iff.2 <|
    SubmoduleFilterNs.aux_iff_lem_1179.2 (Finsupp.single_eq_of_ne' h)

theorem aux_lem_6106 (i i' : ℕ) : Disjoint (aux_decl_292 (aux_sym_253 0 : aux_sym_7019 p m) i) (aux_decl_292 (aux_sym_253 1) i') :=
  (aux_lem_18701 1 0).disjoint.mono (aux_le_lem_5399 _ i) (aux_le_lem_2909 one_ne_zero i')

theorem zmod_lem_84 :
    aux_decl_292 (aux_sym_253 0 : aux_sym_7019 p m) (m + 1) ⊔ aux_decl_292 (aux_sym_253 0 + (p ^ m : ZMod (p ^ (m + 1))) • aux_sym_253 1) (m + 1) =
    auxDef_929 p m ⊔ aux_decl_292 (aux_sym_253 0) (m + 1) := by
  rw [auxDef_929, sup_right_comm, sup_eq_right.2 (aux_lem_19853 _ m.le_succ), aux_eq_lem_2083, aux_eq_lem_2083, aux_decl_292,
    Nat.add_sub_cancel]
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 ?_
  · exact add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · exact Submodule.mem_sup.2 ⟨_, neg_mem (Submodule.mem_span_singleton_self _), _,
      Submodule.mem_span_singleton_self _, neg_add_cancel_left _ _⟩

theorem zmod_lem_48 :
    aux_decl_292 (aux_sym_253 0 : aux_sym_7019 p m) (m + 1) ⊓ aux_decl_292 (aux_sym_253 0 + (p ^ m : ZMod (p ^ (m + 1))) • aux_sym_253 1) (m + 1) =
    auxDef_929 p m ⊓ aux_decl_292 (aux_sym_253 0) (m + 1) := by
  have e : (p : ZMod (p ^ (m + 1))) • (aux_sym_253 0 + (p : ZMod (p ^ (m + 1))) ^ m • aux_sym_253 1 : aux_sym_7019 p m) =
      (p : ZMod (p ^ (m + 1))) • aux_sym_253 0 := by
    rw [smul_add, smul_smul, ← pow_succ', SubmoduleLinearMapNs8.aux_eq_zero_lem_14 le_rfl, zero_smul, add_zero]
  rw [auxDef_929, sup_inf_assoc_of_le _ (aux_lem_19853 _ m.le_succ), (aux_lem_6106 _ _).symm.eq_bot, sup_bot_eq,
    aux_eq_lem_2083, aux_eq_lem_2083, aux_decl_292, Nat.add_sub_cancel_left, pow_one]
  refine le_antisymm (fun v ⟨h0, h1⟩ => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
    ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), by
      rw [← e]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h0
  have h1 := congrArg (· 1) hb
  simp at h1
  obtain ⟨c, rfl⟩ := (SubmoduleLinearMapNs8.zmod_iff_lem le_rfl m a).1
    (SubmoduleLinearMapNs8.zmod_iff_lem_14.2 (by simpa [mul_comm] using h1.symm))
  rw [Nat.add_sub_cancel_left, pow_one, mul_comm, mul_smul, e]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

variable {M : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {ζ : aux_sym_10453 p m → M.F} (h : AuxStruct90 m κ ζ)
include h

theorem aux_eq_lem_13586 : ζ (aux_decl_292 (aux_sym_253 0) m) ⊞₂ ζ (aux_decl_292 (aux_sym_253 1) 1) = ζ (auxDef_929 p m) :=
  h.aux_eq_lem_3050 (.inl (aux_lem_21026 _ _)) (.inl (aux_lem_21026 _ _)) (aux_lem_6106 _ _)

theorem zmod_lem_103 :
    ζ (aux_decl_292 (aux_sym_253 0) (m + 1)) ⊞₂ ζ (aux_decl_292 (aux_sym_253 0 + (p ^ m : ZMod (p ^ (m + 1))) • aux_sym_253 1) (m + 1)) =
    ζ (auxDef_929 p m) ⊞₂ ζ (aux_decl_292 (aux_sym_253 0) (m + 1)) := by
  rw [h.mod _ _ (.inl (aux_lem_21026 _ _)) (.inl (aux_lem_21026 _ _)), zmod_lem_84, zmod_lem_48,
    ← h.mod _ _ (.inl aux_lem_33233) (.inl (aux_lem_21026 _ _))]

theorem aux_lem_8960 {l : ℕ} (hl : l = 0 ∨ l = 1) :
    aux_sym_6440.AuxNs5301 (ζ (aux_decl_292 (aux_sym_253 l) (m + 1))) (ζ (hyp 1 l)) (ζ (auxDef_929 p m)) := by
  refine h.aux_sym_10934 (aux_lem_21026 _ _) (aux_lem_33376 1 l) (by rw [aux_eq_lem_2083]; exact aux_lem_18701 1 l) (.inl aux_lem_33233)
    (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  rcases hl with rfl | rfl
  · exact sup_le_sup (le_inf le_sup_left (aux_lem_19853 _ m.le_succ))
      (le_inf le_sup_right (aux_le_lem_2909 one_ne_zero 1))
  · rw [sup_comm (auxDef_929 p m ⊓ _)]
    exact sup_le_sup (le_inf le_sup_left (aux_le_lem_2909 zero_ne_one m))
      (le_inf le_sup_right (aux_lem_19853 _ (by omega)))

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs837
