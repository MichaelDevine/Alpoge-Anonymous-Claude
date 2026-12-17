module
public import Proofs.LinearMap.LinearMapZmodFinsetNonempty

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
  obtain ⟨a, e, K, n₀, ha, he, hK, L⟩ := aux_sym_217 h₁ h₂
  obtain ⟨cp, h_step_38512⟩ := log_card_le_lem_11
  obtain ⟨e', aux_sym_7719, hP⟩ := aux_le_lem_3124 ⟨a, e, K, n₀, cp⟩ ha he hK
  obtain ⟨x, c, c₂, C, hc, hcx, hc₂, h_step_34251, hxC, hW⟩ := aux_sym_50 e'
  have h_step_21241 : c ^ 8 ≤ x := (Nat.pow_le_pow_right (by omega) aux_sym_7719).trans hcx
  obtain ⟨C', hT⟩ := aux_sym_8070 hc h_step_21241 h_step_34251 hxC hc₂ hW
  obtain ⟨C₂, hX⟩ := aux_exists_lem_247 (hc.trans ((Nat.le_self_pow (by norm_num) c).trans h_step_21241)) hT
  obtain ⟨C₃, hY⟩ := aux_decl_403 (by omega) hc hcx h_step_34251 hxC hc₂ hW hT
  obtain ⟨aux_sym_8639, β, aux_sym_5105, h_step_47465, hq⟩ := aux_lem_9507 h₁ (x + 1)
  obtain ⟨P, h⟩ := hP ⟨e', x, C, C₂, C₃, aux_sym_8639, β, aux_sym_5105⟩ rfl h_step_47465
  set k : aux_sym_584 := ⟨a, e, K, n₀, cp⟩
  obtain ⟨φ, hφ⟩ := hq P.C₀ P.C₀' P.n h.x1 h.aux_sym_9368 h.aux_sym_9616
  obtain ⟨ε⟩ := aux_lem_23239 P.T' (P.l + 1)
  obtain ⟨ψ, hψ, hΘ⟩ := h_step_38512 P.T (P.H + 1) P.π P.q P.b P.aux_sym_4644 h.l1 (Nat.succ_pos _) h.aux_sym_6523 h.aux_sym_2344 h.aux_sym_1247
    (le_trans (by omega) h.aux_sym_2187) h.aux_sym_3490 h.aux_sym_10256
  obtain ⟨cn⟩ : Nonempty (Fin (P.H + 1) × Fin P.π ⊕ Fin P.aux_sym_9152 × Bool ⊕ Fin P.aux_sym_4055 ↪ zmodDef P.T) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.mul_comm, Nat.add_assoc] using h.aux_sym_2187)
  have h0 : card (@Val.aux_sym_2849 Val.aux_sym_209) = 0 := Fintype.card_eq_zero_iff.2 ⟨nofun⟩
  have hfac : card (@aux_sym_1505 Val.aux_sym_209) = 6561 := by rw [@card_eq_lem_166 Val.aux_sym_209, h0]; simp
  obtain ⟨V₁, E, v1, v2, v3, -, hE, h_step_29835, hS⟩ := L Val.aux_sym_209 P.D₁ 1 (P.l + 1) P.I₁ P.Co P.aux_sym_8608 P.no
    (k.a * P.I₁ + 1) P.γ₁ P.fld_1238 nofun h.aux_sym_9003 h.aux_sym_6212 h.aux_sym_2337 h.aux_sym_4882 h.aux_sym_2799 h.aux_sym_10425 h.aux_sym_6012 h.aux_sym_7354 h.aux_sym_8881 h.aux_sym_4072 le_rfl
    (by rw [hfac]; exact h.aux_sym_10748)
  have hPl : card (P.aux_sym_2235 k ε ψ cn).aux_sym_360 = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.aux_sym_4055) := by simp
  refine aux_sym_4734 (h.fin ε ψ cn φ fun v => (hφ.1 v).trans (by exact_mod_cast h.aux_sym_6903)) (E := E) hψ
    (fun Kv _ => ?_) (fun z => ⟨(aux_le_lem_6744 h.aux_sym_1531 h.D1 _).trans (hE z).1, (hE z).2⟩) (fun f hf => ?_)
    fun j => aux_decl_89 h L hX hY h_step_47465 hφ v1 v2 (by simpa [h0] using v3)
      (h_step_29835 P.q₁ h.aux_sym_9421 (by rw [hfac]; exact h.aux_sym_10586) h.aux_sym_5087 h.aux_sym_1593) ε ψ cn j
  · obtain ⟨Θ, hR, hx⟩ := hΘ Kv
    exact ⟨Θ, by simpa [Nat.mul_assoc] using hR, hx⟩
  · have aux_sym_2720 := hS P.T' P.T P.y P.n₁ P.σ₁ ε (P.aux_sym_2235 k ε ψ cn).aux_sym_360 ⟨P.aux_sym_2504 k, P.fld_2249, 1, 1, P.c₁, P.σ₁⟩
      (fun b => cond b (16 * k.a * 2 ^ (k.a * P.I₁) * P.n₁) (2 ^ P.T * ((P.H + 1) * card P.aux_sym_5425))) h.aux_sym_2778
      (hPl ▸ h.aux_sym_10900) rfl h.aux_sym_10851 h.aux_sym_8749 h.D1 rfl (aux_lem_7502 h) h.aux_sym_1550 h.aux_sym_9321 (by rw [hPl]; exact h.aux_sym_8369)
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) f hf
    exact aux_lem_322 aux_sym_2720 le_rfl (by simp) h.aux_sym_8407 h.aux_sym_6691 (Nat.two_pow_pos _) h.aux_sym_5404 h.aux_sym_6523 h.aux_sym_8380 h.aux_sym_2344 h.aux_sym_9087 h.aux_sym_7089

end
end aux_sym_4249.AuxNs385
