module

public import Proofs.Submodule.SubmodulePrimeFilter
public import Proofs.Submodule.SubmoduleZmodFilterEq
import Proofs.Submodule.SubmoduleLinearMapZmodEqZero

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
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a))

omit [Fact p.Prime] in
theorem aux_le_lem_2909 {a b : ℕ} (h : a ≠ b) (i : ℕ) : aux_decl_292 (aux_sym_253 a : aux_sym_7019 p m) i ≤ hyp 1 b :=
  (aux_le_lem_5399 _ i).trans ((Submodule.span_singleton_le_iff_mem _ _).2 (SubmoduleFilterNs.aux_iff_lem_1179.2 (by simp [h])))

theorem aux_lem_6106 (i i' : ℕ) : Disjoint (aux_decl_292 (aux_sym_253 0 : aux_sym_7019 p m) i) (aux_decl_292 (aux_sym_253 1) i') :=
  (aux_lem_18701 (1 : aux_sym_2902 p m) 0).disjoint.mono (aux_le_lem_5399 _ i) (aux_le_lem_2909 one_ne_zero i')

theorem zmod_lem_84 : aux_decl_292 (aux_sym_253 0 : aux_sym_7019 p m) (m + 1) ⊔ aux_decl_292 (aux_sym_253 0 + (p ^ m : ZMod (p ^ (m + 1))) • aux_sym_253 1) (m + 1) =
    auxDef_929 p m ⊔ aux_decl_292 (aux_sym_253 0) (m + 1) := by
  rw [auxDef_929, sup_right_comm, sup_eq_right.2 (aux_lem_19853 _ m.le_succ), aux_eq_lem_2083, aux_eq_lem_2083, aux_decl_292, Nat.add_sub_cancel]
  have self := fun v : aux_sym_7019 p m => Submodule.mem_span_singleton_self (R := ZMod (p ^ (m + 1))) v
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;> rw [Submodule.span_singleton_le_iff_mem]
  · exact add_mem (Submodule.mem_sup_left (self _)) (Submodule.mem_sup_right (self _))
  · exact (add_mem_cancel_left (Submodule.mem_sup_left (self _))).1 (Submodule.mem_sup_right (self _))

theorem zmod_lem_48 : aux_decl_292 (aux_sym_253 0 : aux_sym_7019 p m) (m + 1) ⊓ aux_decl_292 (aux_sym_253 0 + (p ^ m : ZMod (p ^ (m + 1))) • aux_sym_253 1) (m + 1) =
    auxDef_929 p m ⊓ aux_decl_292 (aux_sym_253 0) (m + 1) := by
  rw [auxDef_929, sup_inf_assoc_of_le _ (aux_lem_19853 _ m.le_succ), (aux_lem_6106 (m + 1) 1).symm.eq_bot, sup_bot_eq]
  refine le_antisymm ?_ (le_inf (aux_lem_19853 _ m.le_succ) ?_)
  · rw [aux_eq_lem_2083, aux_eq_lem_2083]
    rintro _ ⟨hw, hw'⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw'
    have one : (p : ZMod (p ^ (m + 1))) ^ m * c = 0 := by
      have off := SubmoduleFilterNs.aux_iff_lem_1179.1 (aux_le_lem_2909 zero_ne_one (m + 1) (aux_eq_lem_2083 (aux_sym_253 0 : aux_sym_7019 p m) ▸ hw))
      rw [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.smul_apply] at off
      simpa [mul_comm] using off
    obtain ⟨e, rfl⟩ := (SubmoduleLinearMapNs8.zmod_iff_lem le_rfl m c).1 (SubmoduleLinearMapNs8.zmod_iff_lem_14.2 one)
    rw [smul_add, smul_smul, mul_comm _ (_ ^ m), one, _root_.zero_smul, add_zero, mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [aux_eq_lem_2083, aux_decl_292, Nat.add_sub_cancel_left, pow_one, Submodule.span_singleton_le_iff_mem,
      Submodule.mem_span_singleton]
    refine ⟨p, ?_⟩
    rw [smul_add, smul_smul, ← pow_succ', SubmoduleLinearMapNs8.aux_eq_zero_lem_14 le_rfl, _root_.zero_smul, add_zero]

variable {M : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {ζ : aux_sym_10453 p m → M.F} (h : AuxStruct90 m κ ζ)
include h

theorem aux_eq_lem_13586 : ζ (aux_decl_292 (aux_sym_253 0) m) ⊞₂ ζ (aux_decl_292 (aux_sym_253 1) 1) = ζ (auxDef_929 p m) :=
  h.aux_eq_lem_3050 (.inl (aux_lem_21026 _ _)) (.inl (aux_lem_21026 _ _)) (aux_lem_6106 _ _)

theorem zmod_lem_103 : ζ (aux_decl_292 (aux_sym_253 0) (m + 1)) ⊞₂ ζ (aux_decl_292 (aux_sym_253 0 + (p ^ m : ZMod (p ^ (m + 1))) • aux_sym_253 1) (m + 1)) =
    ζ (auxDef_929 p m) ⊞₂ ζ (aux_decl_292 (aux_sym_253 0) (m + 1)) := by
  rw [h.mod _ _ (.inl (aux_lem_21026 _ _)) (.inl (aux_lem_21026 _ _)), h.mod _ _ (.inl aux_lem_33233) (.inl (aux_lem_21026 _ _)), zmod_lem_84,
    zmod_lem_48]

theorem aux_lem_8960 {l : ℕ} (hl : l = 0 ∨ l = 1) :
    aux_sym_6440.AuxNs5301 (ζ (aux_decl_292 (aux_sym_253 l) (m + 1))) (ζ (hyp 1 l)) (ζ (auxDef_929 p m)) := by
  rw [aux_eq_lem_2083]
  refine h.aux_sym_10934 (Submodule.fg_span_singleton _) (aux_lem_33376 1 l) (aux_lem_18701 1 l) (.inl aux_lem_33233)
    (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  rcases hl with rfl | rfl
  · exact sup_le_sup (le_inf le_sup_left (aux_le_lem_5399 _ _)) (le_inf le_sup_right (aux_le_lem_2909 one_ne_zero _))
  · rw [sup_comm (auxDef_929 p m ⊓ _)]
    exact sup_le_sup (le_inf le_sup_left (aux_le_lem_2909 zero_ne_one _)) (le_inf le_sup_right (aux_le_lem_5399 _ _))

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs837
