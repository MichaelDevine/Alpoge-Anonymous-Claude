module

public import Proofs.LinearMap.LinearMapFinsetCardNonempty

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open AuxNs429

theorem aux_sym_100 (h₁ : auxDef_7339) (h₂ : submoduleDef_26) : False := by
  obtain ⟨a, e, K, n₀, a1, e1, K1, L⟩ := aux_sym_217 h₁ h₂
  obtain ⟨cp, hp⟩ := log_card_le_lem_11
  obtain ⟨e', aux_sym_8291, par⟩ := aux_le_lem_3124 ⟨a, e, K, n₀, cp⟩ a1 e1 K1
  obtain ⟨x, c, c₂, C, c2, aux_sym_822, aux_sym_10146, aux_sym_10046, xC, W⟩ := aux_sym_50 e'
  have aux_sym_4986 : c ^ 8 ≤ x := (Nat.pow_le_pow_right (by omega) aux_sym_8291).trans aux_sym_822
  obtain ⟨C₁, aux_sym_5344⟩ := aux_sym_8070 c2 aux_sym_4986 aux_sym_10046 xC aux_sym_10146 W
  obtain ⟨C₂, X⟩ := aux_exists_lem_247 (c2.trans ((Nat.le_self_pow (by omega) c).trans aux_sym_4986)) aux_sym_5344
  obtain ⟨C₃, Y⟩ := aux_decl_403 (by omega) c2 aux_sym_822 aux_sym_10046 xC aux_sym_10146 W aux_sym_5344
  obtain ⟨n₁, β, K', K0, q⟩ := aux_lem_9507 h₁ (x + 1)
  obtain ⟨P, h⟩ := par ⟨e', x, C, C₂, C₃, n₁, β, K'⟩ rfl K0
  obtain ⟨φ, hφ⟩ := q _ _ _ h.x1 h.aux_sym_9368 h.aux_sym_9616
  obtain ⟨ε⟩ := aux_lem_23239 P.T' (P.l + 1)
  obtain ⟨ψ, p1, p2⟩ := hp P.T (P.H + 1) P.π P.q P.b P.aux_sym_4644 h.l1 P.H.succ_pos h.aux_sym_6523 h.aux_sym_2344 h.aux_sym_1247
    (le_trans (by omega) h.aux_sym_2187) h.aux_sym_3490 h.aux_sym_10256
  obtain ⟨cn⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (P.H + 1) × Fin P.π ⊕ Fin P.aux_sym_9152 × Bool ⊕ Fin P.aux_sym_4055)
    (β := zmodDef P.T) (by simpa [add_assoc] using h.aux_sym_2187)
  have c0 : card Val.aux_sym_209.aux_sym_2849 = 0 := Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))
  have cf : card (@aux_sym_1505 Val.aux_sym_209) = 6561 := by rw [card_eq_lem_166, c0]; rfl
  obtain ⟨V₁, E, v1, v2, v3, -, aux_sym_3314, v6, h_step_35123⟩ := L Val.aux_sym_209 P.D₁ 1 (P.l + 1) P.I₁ P.Co P.aux_sym_8608 P.no (a * P.I₁ + 1) P.γ₁ P.fld_1238
    Val.aux_lem_3301 h.aux_sym_9003 h.aux_sym_6212 h.aux_sym_2337 h.aux_sym_4882 h.aux_sym_2799 h.aux_sym_10425 h.aux_sym_6012 h.aux_sym_7354 h.aux_sym_8881 h.aux_sym_4072 le_rfl (cf ▸ h.aux_sym_10748)
  have aux_sym_6792 : card (P.aux_sym_2235 ⟨a, e, K, n₀, cp⟩ ε ψ cn).aux_sym_360 = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.aux_sym_4055) := by simp
  refine aux_sym_4734 (h.fin ε ψ cn φ fun v => (hφ.1 v).trans (by exact_mod_cast h.aux_sym_6903)) (E := E) p1
    (fun Kv _ => by simpa using p2 Kv) (fun z => ⟨(aux_le_lem_6744 h.aux_sym_1531 h.D1 _).trans (aux_sym_3314 z).1, (aux_sym_3314 z).2⟩) (fun f hf => ?_)
    fun j => aux_decl_89 h L X Y K0 hφ v1 v2 (by rwa [c0, Nat.zero_add] at v3) (v6 P.q₁ h.aux_sym_9421 (cf ▸ h.aux_sym_10586) h.aux_sym_5087 h.aux_sym_1593) ε ψ cn j
  exact aux_lem_322 (𝓛 := P.aux_sym_2235 ⟨a, e, K, n₀, cp⟩ ε ψ cn) (P := ⟨P.aux_sym_2504 _, P.fld_2249, 1, 1, P.c₁, P.σ₁⟩)
    (h_step_35123 P.T' P.T P.y P.n₁ P.σ₁ ε _ _ (cond · (16 * a * 2 ^ (a * P.I₁) * P.n₁) (2 ^ P.T * ((P.H + 1) * card P.aux_sym_5425))) h.aux_sym_2778
      (aux_sym_6792 ▸ h.aux_sym_10900) rfl h.aux_sym_10851 h.aux_sym_8749 h.D1 rfl (aux_lem_7502 h) h.aux_sym_1550 h.aux_sym_9321 (aux_sym_6792 ▸ h.aux_sym_8369)
      (Nat.le_mul_of_pos_right _ (by positivity)) f hf) le_rfl (by simp) h.aux_sym_8407 h.aux_sym_6691 (by positivity) h.aux_sym_5404 h.aux_sym_6523 h.aux_sym_8380 h.aux_sym_2344
    h.aux_sym_9087 h.aux_sym_7089

end
end aux_sym_4249.AuxNs385
