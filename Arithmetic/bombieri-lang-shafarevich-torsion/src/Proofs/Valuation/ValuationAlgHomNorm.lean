module
public import Proofs.General.AuxDefs20

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual
open scoped NNReal ENNReal

public theorem aux_lem_9625 : auxDef_9957 := by
  intro K hP hR _ h_step_41516 hE hC hT hM hW hS hG F _ _ G s g φ x ν m η t inv fin m₀ hν fix hη
  have aux_sym_7565 : ∀ {v : Valuation F ℝ≥0} {t}, valuationNnrealDef_17 s v (aux_sym_198 aux_sym_7787 φ x) t → valuationNnrealDef_12 s g v := fun h =>
    ((K.aux_sym_2018 F s _ g).2 _ _ h).1.imp fun _ h => h.elim fun _ h => h.1
  have uniq : ∀ {v : Valuation F ℝ≥0} {t t'}, valuationNnrealDef_17 s v (aux_sym_198 aux_sym_7787 φ x) t → valuationNnrealDef_17 s v (aux_sym_198 aux_sym_7787 φ x) t' →
      t ≤ t' := fun h ⟨_, T, ψ, hT, e, e'⟩ => e' ▸ ((K.aux_sym_2018 F s _ g).2 _ _ h).2 T ψ hT.mem e
  refine iSup₂_le fun v' t' => iSup_le fun h' => ENNReal.coe_le_coe.2 ?_
  obtain ⟨𝒞, N, c₁, c₂, norm, ⟨z, aux_sym_7755, max⟩, closed⟩ := hM F G s g φ x η v' inv fin (aux_sym_7565 hη) (aux_sym_7565 h')
  have symm : ∀ {Φ : Type} [Field Φ] [Algebra aux_sym_7787 Φ] {a b : F →ₐ[aux_sym_7787] Φ}, ringHomAlgHomDef_68 a b → ringHomAlgHomDef_68 b a := fun h => by
    obtain ⟨d, e⟩ := ((hP F F).2 _ _ _).2.1.1 h
    exact ((hP F F).2 _ _ _).2.1.2 ⟨((hP F F).2 _ _ _).1 d, by rwa [Set.union_comm]⟩
  have conv : G.algHomDef_268 fun _ _ _ a b c => ∀ w, AuxNs3083 s w → aux_sym_311 s w a b → aux_sym_6637 w a ∈ 𝒞 → aux_sym_6637 w b ∈ 𝒞 →
      N (aux_sym_6637 w a) ≤ N (aux_sym_6637 w c) ∧ (aux_sym_311 s w c b ↔ N (aux_sym_6637 w c) = N (aux_sym_6637 w a)) := by
    intro Φ _ _ a b c p e w hw f ha hb
    obtain ⟨τ, -, p', e'⟩ := hT F G s g x F Φ a b (AlgHom.id _ _) inv.1 p
    rw [G.injective _ c (e'.trans e.symm)] at p'
    obtain ⟨t₃, n₃, h₃⟩ := hC F Φ a b c s w g φ x _ _ p p' inv.1 inv.2.1 (inv.2.2 Φ a b c p e) hw f (norm _ ha) (norm _ hb)
    have n := norm _ (closed Φ a b c p e w hw f ha hb)
    rwa [le_antisymm (uniq n₃ n) (uniq n n₃)] at h₃
  have swap : G.algHomDef_268 fun _ _ _ a b c => ∀ w, AuxNs3083 s w → aux_sym_311 s w a b → aux_sym_6637 w a ∈ 𝒞 → aux_sym_6637 w b = z →
      N z ≤ N (aux_sym_6637 w c) ∧ aux_sym_311 s w c a := by
    intro Φ _ _ a b c p e w hw f ha hb
    have := conv Φ b a c (symm p) (e.trans (add_comm _ _)) w hw (‹auxDef_4719› F F Φ a b s w ((hR Φ s w).1 hw) f).1
      (hb ▸ aux_sym_7755) ha
    rw [hb] at this
    exact ⟨this.1, this.2.2 (le_antisymm (max _ (closed Φ a b c p e w hw f ha (hb ▸ aux_sym_7755))) this.1)⟩
  obtain ⟨Φ, _, _, a, b, p⟩ := (hP F F).1 g x inv.1
  obtain ⟨c, e, -⟩ := G.add a b (((hP F F).2 _ _ _).2.1.1 p).1
  obtain ⟨w, weak, aux_sym_4203, aux_sym_9191, f⟩ := hE F F Φ a b s g η z p (aux_sym_7565 hη) ((hR F s z).1 (norm z aux_sym_7755).1)
  have hw : AuxNs3083 s w := (h_step_41516 F F Φ a b s w weak g p (aux_sym_4203 ▸ aux_sym_7565 hη) f).2 (aux_sym_9191 ▸ (norm z aux_sym_7755).1)
  have cc := closed Φ a b c p e w hw f (aux_sym_4203 ▸ c₁) (aux_sym_9191 ▸ aux_sym_7755)
  have free : aux_sym_311 s w c b := by
    by_contra no
    obtain ⟨Ω, _, _, w₀, l, l', h_step_21758, e₁, e₂, aux_sym_8738, aux_sym_3679, y, hy⟩ :=
      hW F Φ a b c s w g p weak f (aux_sym_4203 ▸ aux_sym_7565 hη) (aux_sym_7565 (norm _ cc)) no
    have al : ∀ (k : Φ →ₐ[aux_sym_7787] Ω) (d : F →ₐ[aux_sym_7787] Φ), aux_sym_6637 w₀ k = w → aux_sym_6637 w₀ (k.comp d) = aux_sym_6637 w d :=
      fun k d h => h ▸ rfl
    have small := hS F G s g Ω w₀ (l.comp c) (l'.comp c) z h_step_21758 ((al _ _ e₂).trans (al _ _ e₁).symm)
      (al _ c e₁ ▸ aux_sym_7565 (norm _ cc)) (aux_sym_7565 (norm z aux_sym_7755)) (fun y h => aux_sym_3679 y (e₁ ▸ h)) fun Ψ _ _ a' b' c' p' e' u hu f' ha hb =>
        have aux_sym_741 : aux_sym_6637 u a' ∈ 𝒞 := by rwa [ha, al _ c e₁]
        ⟨(swap Ψ a' b' c' p' e' u hu f' aux_sym_741 hb).2, aux_sym_7565 (norm _ (closed Ψ a' b' c' p' e' u hu f' aux_sym_741 (hb ▸ aux_sym_7755)))⟩
    rw [← G.map_pt, ← G.map_pt, e, map_add, map_add, G.map_pt, G.map_pt, G.map_pt, G.map_pt, aux_sym_8738,
      add_sub_add_right_eq_sub] at small
    exact hG F G s g Ω w₀ (l.comp a) (l'.comp a) ν m η m₀ hν fix (aux_sym_7565 hη) ((al _ _ e₁).trans aux_sym_4203)
      ((al _ _ e₂).trans aux_sym_4203) small y hy
  have eq := (conv Φ a b c p e w hw f (aux_sym_4203 ▸ c₁) (aux_sym_9191 ▸ aux_sym_7755)).2.1 free
  rw [aux_sym_4203] at eq
  exact (uniq h' (norm _ c₂)).trans ((max _ c₂).trans (((swap Φ a b c p e w hw f (aux_sym_4203 ▸ c₁) aux_sym_9191).1.trans eq.le).trans
    (uniq (norm _ c₁) hη)))

end aux_sym_5167.aux_sym_6953.AuxNs4104
