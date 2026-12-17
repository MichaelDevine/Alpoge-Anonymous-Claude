module

public import Proofs.Measure.MeasurableMeasureZmod55
public import Proofs.Measure.MeasureSubgroupFinsetEq
public import Proofs.Measure.MeasureZmodFinsetIff2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

namespace ZmodNnrealNs6

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def zmodDef_67 (h D : ι → ℕ) (V₀ : aux_sym_1797 → ∀ α, ZMod (h α ^ 2)) (Y₀ : aux_sym_1797 → ∀ α, ZMod (D α)) :
    aux_sym_1797 → ∀ α, ZMod (D α * h α ^ 2) :=
  fun ω α => (((V₀ ω α).val * D α + (Y₀ ω α).val : ℕ) : ZMod (D α * h α ^ 2))

def zmodDef_74 (h D : ι → ℕ) (H : aux_sym_1797 → ∀ α, ZMod (h α)) (L : aux_sym_1797 → ∀ α, ZMod (D α)) (Y₀ : aux_sym_1797 → ∀ α, ZMod (D α)) :
    aux_sym_1797 → ∀ α, ZMod (h α * D α) :=
  fun ω α => (((H ω α).val * D α + (L ω α).val : ℕ) : ZMod (h α * D α)) - (((Y₀ ω α).val : ℕ) : ZMod (h α * D α))

def auxDef_10241 (q aux_sym_2186 h D : ι → ℕ) (P : ℕ) (X : aux_sym_1797 → ∀ α, ZMod (q α)) (U : aux_sym_1797 → ∀ α, ZMod (aux_sym_2186 α))
    (aux_sym_3093 : aux_sym_1797 → ∀ α, ZMod (D α * h α ^ 2)) : aux_sym_1797 → ∀ α, ZMod (q α) :=
  fun ω α => X ω α + ((P * (aux_sym_3093 ω α).val : ℕ) : ZMod (q α)) - (((U ω α).val : ℕ) : ZMod (q α))

def auxDef_391 (q aux_sym_2186 h D : ι → ℕ) (P : ℕ) (Z : aux_sym_1797 → ∀ α, ZMod (q α)) (U : aux_sym_1797 → ∀ α, ZMod (aux_sym_2186 α))
    (V₀ : aux_sym_1797 → ∀ α, ZMod (h α ^ 2)) : aux_sym_1797 → ∀ α, ZMod (q α) :=
  fun ω α => Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * D α * (V₀ ω α).val : ℕ) : ZMod (q α))

def zmodDef_116 (h D : ι → ℕ) (aux_sym_3093 : aux_sym_1797 → ∀ α, ZMod (D α * h α ^ 2)) (W : aux_sym_1797 → ∀ α, ZMod (h α * D α)) :
    aux_sym_1797 → ∀ α, ZMod (D α * h α ^ 2) :=
  fun ω α => aux_sym_3093 ω α + (((W ω α).val : ℕ) : ZMod (D α * h α ^ 2))

theorem aux_lt_lem_1230 {m D a b : ℕ} (ha : a < m) (hb : b < D) : a * D + b < D * m := by
  calc a * D + b < a * D + D := by omega
    _ = (a + 1) * D := by ring
    _ ≤ m * D := Nat.mul_le_mul_right _ ha
    _ = D * m := mul_comm _ _

theorem aux_eq_lem_7165 {D a a' b b' : ℕ} (hb : b < D) (hb' : b' < D) (h : a * D + b = a' * D + b') :
    a = a' ∧ b = b' := by
  have hD : 0 < D := by omega
  have e : b + D * a = b' + D * a' := by linarith
  have aux_sym_1323 : (b + D * a) / D = a := by rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hb, zero_add]
  have aux_sym_1492 : (b' + D * a') / D = a' := by rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hb', zero_add]
  have r1 : (b + D * a) % D = b := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have r2 : (b' + D * a') % D = b' := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb']
  exact ⟨by rw [← aux_sym_1323, ← aux_sym_1492, e], by rw [← r1, ← r2, e]⟩

theorem zmod_eq_lem_145 {m D : ℕ} [NeZero m] [NeZero D] (a : ZMod m) (b : ZMod D) :
    (((a.val * D + b.val : ℕ)) : ZMod (D * m)).val = a.val * D + b.val := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (aux_lt_lem_1230 (ZMod.val_lt a) (ZMod.val_lt b))]

theorem zmod_eq_lem_59 {m D : ℕ} [NeZero m] [NeZero D] (a : ZMod m) (b : ZMod D) :
    (((a.val * D + b.val : ℕ)) : ZMod (m * D)).val = a.val * D + b.val := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_eq (aux_lt_lem_1230 (ZMod.val_lt a) (ZMod.val_lt b)) (mul_comm D m))]

theorem eq_of_zmod_lem_56 {m D : ℕ} [NeZero m] [NeZero D] {a a' : ZMod m} {b b' : ZMod D}
    (h : (((a.val * D + b.val : ℕ)) : ZMod (D * m)) = (((a'.val * D + b'.val : ℕ)) : ZMod (D * m))) :
    a = a' ∧ b = b' := by
  have h' := congrArg ZMod.val h
  rw [zmod_eq_lem_145, zmod_eq_lem_145] at h'
  obtain ⟨h1, h2⟩ := aux_eq_lem_7165 (ZMod.val_lt b) (ZMod.val_lt b') h'
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

theorem eq_of_zmod_lem_245 {m D : ℕ} [NeZero m] [NeZero D] {a a' : ZMod m} {b b' : ZMod D}
    (h : (((a.val * D + b.val : ℕ)) : ZMod (m * D)) = (((a'.val * D + b'.val : ℕ)) : ZMod (m * D))) :
    a = a' ∧ b = b' := by
  have h' := congrArg ZMod.val h
  rw [zmod_eq_lem_59, zmod_eq_lem_59] at h'
  obtain ⟨h1, h2⟩ := aux_eq_lem_7165 (ZMod.val_lt b) (ZMod.val_lt b') h'
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

omit [Fintype ι] [DecidableEq ι] in
theorem eq_of_zmod_lem_175 (h D : ι → ℕ) [∀ α, NeZero (h α)] [∀ α, NeZero (D α)] (V₀ : aux_sym_1797 → ∀ α, ZMod (h α ^ 2))
    (Y₀ : aux_sym_1797 → ∀ α, ZMod (D α)) (ω : aux_sym_1797) (α : ι) :
    (zmodDef_67 h D V₀ Y₀ ω α).val = (V₀ ω α).val * D α + (Y₀ ω α).val :=
  zmod_eq_lem_145 _ _

end ZmodNnrealNs6

open ZmodNnrealNs6 in
theorem zmod_eq_lem_166 {ι : Type} [Fintype ι] [DecidableEq ι] (q aux_sym_2186 h D v : ι → ℕ) [∀ α, NeZero (q α)]
    [∀ α, NeZero (aux_sym_2186 α)] [∀ α, NeZero (h α)] [∀ α, NeZero (D α)] [∀ α, NeZero (v α)] (P : ℕ)
    (X : aux_sym_1797 → ∀ α, ZMod (q α)) (Rx : aux_sym_1797 → ∀ α, Fin (v α)) (U : aux_sym_1797 → ∀ α, ZMod (aux_sym_2186 α))
    (V₀ : aux_sym_1797 → ∀ α, ZMod (h α ^ 2)) (H : aux_sym_1797 → ∀ α, ZMod (h α)) (L : aux_sym_1797 → ∀ α, ZMod (D α))
    (hU : AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))))) :
    ∃ Y₀ : aux_sym_1797 → ∀ α, ZMod (D α),
      AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) Y₀)) ∧
      AuxNs2909 (aux_sym_352 (auxDef_10241 q aux_sym_2186 h D P X U (zmodDef_67 h D V₀ Y₀)) (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) Y₀)) ∧
      AuxNs2909 (aux_sym_352 (auxDef_10241 q aux_sym_2186 h D P X U (zmodDef_67 h D V₀ Y₀))
        (aux_sym_352 U (aux_sym_352 (zmodDef_67 h D V₀ Y₀) (zmodDef_74 h D H L Y₀)))) ∧
      auxDef_10189 U (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) ∧
      auxDef_10189 (zmodDef_67 h D V₀ Y₀) (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) Y₀) ∧
      auxDef_10189 (zmodDef_74 h D H L Y₀) (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) Y₀) ∧
      (∀ ω α, X ω α = auxDef_10241 q aux_sym_2186 h D P X U (zmodDef_67 h D V₀ Y₀) ω α + (((U ω α).val : ℕ) : ZMod (q α)) -
        ((P * (zmodDef_67 h D V₀ Y₀ ω α).val : ℕ) : ZMod (q α))) ∧
      (∀ ω α, X ω α = auxDef_391 q aux_sym_2186 h D P (auxDef_10241 q aux_sym_2186 h D P X U (zmodDef_67 h D V₀ Y₀)) U V₀ ω α -
        ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))) ∧
      AuxNs2909 (aux_sym_352 (fun ω α => ((auxDef_391 q aux_sym_2186 h D P (auxDef_10241 q aux_sym_2186 h D P X U (zmodDef_67 h D V₀ Y₀)) U V₀ ω α,
        Y₀ ω α), Rx ω α)) (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L)))) ∧
      ∃ σ : auxDef_4947, aux_decl_574 σ (auxDef_10241 q aux_sym_2186 h D P X U (zmodDef_67 h D V₀ Y₀)) = auxDef_10241 q aux_sym_2186 h D P X U (zmodDef_67 h D V₀ Y₀) ∧
        aux_decl_574 σ U = U ∧ aux_decl_574 σ (zmodDef_74 h D H L Y₀) = zmodDef_74 h D H L Y₀ ∧
        aux_decl_574 σ (zmodDef_67 h D V₀ Y₀) = zmodDef_116 h D (zmodDef_67 h D V₀ Y₀) (zmodDef_74 h D H L Y₀) := by
  open aux_sym_4249.aux_sym_1256.aux_sym_1069 in
  set G := aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L)) with hG
  obtain ⟨Y₀, h_step_16412, iY⟩ := aux_lem_9289 (∀ α, ZMod (D α)) hU.1
  have aux_sym_9707 : AuxNs2909 (aux_sym_352 (aux_sym_352 (aux_sym_352 X Rx) G) Y₀) := aux_sym_3104.mpr ⟨hU, h_step_16412, iY.symm⟩
  have u1 : AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) (aux_sym_352 G Y₀)) := aux_lem_17925 aux_sym_9707 (Equiv.prodAssoc _ _ _)
  obtain ⟨h_step_22988, h_step_49772, h_step_4418⟩ := aux_sym_3104.mp u1
  have h_step_15480 : AuxNs2909 X := aux_sym_9113 h_step_22988
  have iX : Indep X (aux_sym_352 G Y₀) := h_step_4418.mono (aux_sym_10186 X Rx) (aux_lem_22342 _)
  set aux_sym_3093 := zmodDef_67 h D V₀ Y₀ with h_step_4577
  set Z := auxDef_10241 q aux_sym_2186 h D P X U aux_sym_3093 with aux_sym_5944
  set W := zmodDef_74 h D H L Y₀ with hW
  let c : ((∀ α, ZMod (aux_sym_2186 α)) × ((∀ α, ZMod (h α ^ 2)) × ((∀ α, ZMod (h α)) × (∀ α, ZMod (D α))))) ×
      (∀ α, ZMod (D α)) → ∀ α, ZMod (q α) := fun gy α =>
    ((P * ((((gy.1.2.1 α).val * D α + (gy.2 α).val : ℕ) : ZMod (D α * h α ^ 2))).val : ℕ) : ZMod (q α)) -
      (((gy.1.1 α).val : ℕ) : ZMod (q α))
  obtain ⟨h_step_27552, h_step_36646⟩ := Indep.aux_sym_4519 h_step_15480 iX (fun gy => Equiv.addRight (c gy))
  have eZ : (fun ω => Equiv.addRight (c (aux_sym_352 G Y₀ ω)) (X ω)) = Z := by
    funext ω α
    simp only [Equiv.coe_addRight, Pi.add_apply, c, aux_sym_5944, auxDef_10241, h_step_4577, zmodDef_67, hG, aux_sym_352]
    abel
  rw [eZ] at h_step_27552 h_step_36646
  have aux_sym_8753 : AuxNs2909 (aux_sym_352 Z (aux_sym_352 G Y₀)) := aux_sym_3104.mpr ⟨h_step_27552, h_step_49772, h_step_36646⟩
  let aux_sym_2616 : (∀ α, ZMod (q α)) × (((∀ α, ZMod (aux_sym_2186 α)) × ((∀ α, ZMod (h α ^ 2)) × ((∀ α, ZMod (h α)) ×
      (∀ α, ZMod (D α))))) × (∀ α, ZMod (D α))) →
      (∀ α, ZMod (q α)) × ((∀ α, ZMod (aux_sym_2186 α)) × ((∀ α, ZMod (D α * h α ^ 2)) × (∀ α, ZMod (h α * D α)))) :=
    fun p => (p.1, (p.2.1.1, (fun α => (((p.2.1.2.1 α).val * D α + (p.2.2 α).val : ℕ) : ZMod (D α * h α ^ 2)),
      fun α => (((p.2.1.2.2.1 α).val * D α + (p.2.1.2.2.2 α).val : ℕ) : ZMod (h α * D α)) -
        (((p.2.2 α).val : ℕ) : ZMod (h α * D α)))))
  have aux_sym_6657 : Function.Injective aux_sym_2616 := by
    rintro ⟨z, ⟨u, v, hh, l⟩, y⟩ ⟨z', ⟨u', v', hh', l'⟩, y'⟩ e
    simp only [aux_sym_2616, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, e1, e2⟩ := e
    have hvy : ∀ α, v α = v' α ∧ y α = y' α := fun α => eq_of_zmod_lem_56 (congrFun e1 α)
    have hy : y = y' := funext fun α => (hvy α).2
    subst hy
    have h_step_53483 : ∀ α, hh α = hh' α ∧ l α = l' α := fun α => eq_of_zmod_lem_245 (sub_left_inj.mp (congrFun e2 α))
    have aux_sym_6589 : v = v' := funext fun α => (hvy α).1
    have h_step_269 : hh = hh' := funext fun α => (h_step_53483 α).1
    have hl : l = l' := funext fun α => (h_step_53483 α).2
    subst aux_sym_6589 h_step_269 hl
    rfl
  have h_step_7614 : Function.Bijective aux_sym_2616 := (Fintype.bijective_iff_injective_and_card aux_sym_2616).mpr ⟨aux_sym_6657, by
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_mul_distrib, Finset.prod_pow]; ring⟩
  have aux_sym_10939 : AuxNs2909 (aux_sym_352 Z (aux_sym_352 U (aux_sym_352 aux_sym_3093 W))) := aux_sym_8753.comp (aux_lem_18682 (Equiv.ofBijective aux_sym_2616 h_step_7614))
  have h_step_29974 : ∀ ω α, X ω α = Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * (aux_sym_3093 ω α).val : ℕ) : ZMod (q α)) := by
    intro ω α
    simp only [aux_sym_5944, auxDef_10241]
    abel
  have h_step_41034 : ∀ ω α, X ω α = auxDef_391 q aux_sym_2186 h D P Z U V₀ ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)) := by
    intro ω α
    have aux_sym_6589 : (aux_sym_3093 ω α).val = (V₀ ω α).val * D α + (Y₀ ω α).val := eq_of_zmod_lem_175 h D V₀ Y₀ ω α
    simp only [auxDef_391, aux_sym_5944, auxDef_10241]
    rw [aux_sym_6589]
    push_cast
    ring
  let aux_sym_8625 : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (aux_sym_2186 α)) × ((∀ α, ZMod (h α ^ 2)) ×
      ((∀ α, ZMod (h α)) × (∀ α, ZMod (D α))))) × (∀ α, ZMod (D α))) →
      (∀ α, (ZMod (q α) × ZMod (D α)) × Fin (v α)) ×
      ((∀ α, ZMod (aux_sym_2186 α)) × ((∀ α, ZMod (h α ^ 2)) × ((∀ α, ZMod (h α)) × (∀ α, ZMod (D α))))) :=
    fun p => (fun α => ((p.1.1 α + ((P * (p.2.2 α).val : ℕ) : ZMod (q α)), p.2.2 α), p.1.2 α), p.2.1)
  have h_step_26296 : Function.Injective aux_sym_8625 := by
    rintro ⟨⟨x, r⟩, g, y⟩ ⟨⟨x', r'⟩, g', y'⟩ e
    simp only [aux_sym_8625, Prod.mk.injEq] at e
    obtain ⟨e1, rfl⟩ := e
    have e2 := fun α => congrFun e1 α
    simp only [Prod.mk.injEq] at e2
    have hy : y = y' := funext fun α => (e2 α).1.2
    subst hy
    have hr : r = r' := funext fun α => (e2 α).2
    have hx : x = x' := funext fun α => add_right_cancel (e2 α).1.1
    subst hr hx
    rfl
  have h_step_1740 : Function.Bijective aux_sym_8625 := (Fintype.bijective_iff_injective_and_card aux_sym_8625).mpr ⟨h_step_26296, by
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib]; ring⟩
  have h_step_54870 := u1.comp (aux_lem_18682 (Equiv.ofBijective aux_sym_8625 h_step_1740))
  have aux_sym_1340 : (fun ω α => ((auxDef_391 q aux_sym_2186 h D P Z U V₀ ω α, Y₀ ω α), Rx ω α)) =
      fun ω α => ((X ω α + ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)), Y₀ ω α), Rx ω α) := by
    funext ω α
    rw [← eq_sub_iff_add_eq.mp (h_step_41034 ω α)]
  let aux_sym_10327 : (∀ α, ZMod (q α)) × ((∀ α, ZMod (aux_sym_2186 α)) × ((∀ α, ZMod (D α * h α ^ 2)) × (∀ α, ZMod (h α * D α)))) ≃
      (∀ α, ZMod (D α * h α ^ 2)) × ((∀ α, ZMod (q α)) × ((∀ α, ZMod (aux_sym_2186 α)) × (∀ α, ZMod (h α * D α)))) :=
    { toFun := fun p => (p.2.2.1, (p.1, (p.2.1, p.2.2.2)))
      invFun := fun p => (p.2.1, (p.2.2.1, (p.1, p.2.2.2)))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_step_23540 : AuxNs2909 (aux_sym_352 aux_sym_3093 (aux_sym_352 Z (aux_sym_352 U W))) := aux_lem_17925 aux_sym_10939 aux_sym_10327
  obtain ⟨h_step_13693, -, aux_sym_9909⟩ := aux_sym_3104.mp h_step_23540
  obtain ⟨σ, hσ1, hσ2⟩ := aux_lem_23983 h_step_13693 aux_sym_9909
    (fun h_step_27703 => Equiv.addRight (fun α => (((h_step_27703.2.2 α).val : ℕ) : ZMod (D α * h α ^ 2))))
  refine ⟨Y₀, u1, aux_sym_8753, aux_sym_10939, aux_sym_10186 U _, ?_, ?_, h_step_29974, h_step_41034, ?_, σ, ?_, ?_, ?_, ?_⟩
  · exact aux_lem_24822 (aux_sym_352 G Y₀)
      (fun gy α => (((gy.1.2.1 α).val * D α + (gy.2 α).val : ℕ) : ZMod (D α * h α ^ 2)))
  · exact aux_lem_24822 (aux_sym_352 G Y₀)
      (fun gy α => (((gy.1.2.2.1 α).val * D α + (gy.1.2.2.2 α).val : ℕ) : ZMod (h α * D α)) -
        (((gy.2 α).val : ℕ) : ZMod (h α * D α)))
  · rw [aux_sym_1340]
    exact h_step_54870
  · funext ω
    exact congrArg Prod.fst (congrFun hσ2 ω)
  · funext ω
    exact congrArg (fun t => t.2.1) (congrFun hσ2 ω)
  · funext ω
    exact congrArg (fun t => t.2.2) (congrFun hσ2 ω)
  · funext ω
    rw [hσ1]
    rfl

end aux_sym_9833
