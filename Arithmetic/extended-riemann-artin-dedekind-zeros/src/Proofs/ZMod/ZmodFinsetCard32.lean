module

public import Proofs.ZMod.ZmodFinset3
public import Proofs.Measure.MeasureSubgroupFinsetEq
public import Proofs.Measure.MeasureZmodFinsetIff2

@[expose] public section


noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256

namespace ZmodFinsetNs

variable {ι : Type} [Fintype ι] [DecidableEq ι] {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

def zmodDef_67 (h n : ι → ℕ) (V₀ : aux_sym_1797 → ∀ α, aux_sym_8728 D (h α ^ 2)) (Y₀ : aux_sym_1797 → ∀ α, aux_sym_8728 D (n α)) :
    aux_sym_1797 → ∀ α, aux_sym_8728 D (n α * h α ^ 2) :=
  fun ω α j => (((V₀ ω α j).val * n α + (Y₀ ω α j).val : ℕ) : ZMod (n α * h α ^ 2))

def zmodDef_74 (h n : ι → ℕ) (H : aux_sym_1797 → ∀ α, aux_sym_8728 D (h α)) (L : aux_sym_1797 → ∀ α, aux_sym_8728 D (n α))
    (Y₀ : aux_sym_1797 → ∀ α, aux_sym_8728 D (n α)) : aux_sym_1797 → ∀ α, aux_sym_8728 D (h α * n α) :=
  fun ω α j => (((H ω α j).val * n α + (L ω α j).val : ℕ) : ZMod (h α * n α)) -
    (((Y₀ ω α j).val : ℕ) : ZMod (h α * n α))

def auxDef_10241 (b : Module.Basis D ℤ O) (q aux_sym_2186 h n : ι → ℕ) (π : ι → O) (X : aux_sym_1797 → ∀ α, aux_sym_8728 D (q α))
    (U : aux_sym_1797 → ∀ α, aux_sym_8728 D (aux_sym_2186 α)) (aux_sym_3093 : aux_sym_1797 → ∀ α, aux_sym_8728 D (n α * h α ^ 2)) : aux_sym_1797 → ∀ α, aux_sym_8728 D (q α) :=
  fun ω α => X ω α + zmodDef_268 b (q α) (π α * aux_sym_1850 b (aux_sym_3093 ω α)) - zmodDef_268 b (q α) (aux_sym_1850 b (U ω α))

def auxDef_391 (b : Module.Basis D ℤ O) (q aux_sym_2186 h n : ι → ℕ) (π : ι → O) (Z : aux_sym_1797 → ∀ α, aux_sym_8728 D (q α))
    (U : aux_sym_1797 → ∀ α, aux_sym_8728 D (aux_sym_2186 α)) (V₀ : aux_sym_1797 → ∀ α, aux_sym_8728 D (h α ^ 2)) : aux_sym_1797 → ∀ α, aux_sym_8728 D (q α) :=
  fun ω α => Z ω α + zmodDef_268 b (q α) (aux_sym_1850 b (U ω α)) - zmodDef_268 b (q α) (π α * (n α • aux_sym_1850 b (V₀ ω α)))

def zmodDef_116 (h n : ι → ℕ) (aux_sym_3093 : aux_sym_1797 → ∀ α, aux_sym_8728 D (n α * h α ^ 2)) (W : aux_sym_1797 → ∀ α, aux_sym_8728 D (h α * n α)) :
    aux_sym_1797 → ∀ α, aux_sym_8728 D (n α * h α ^ 2) :=
  fun ω α j => aux_sym_3093 ω α j + (((W ω α j).val : ℕ) : ZMod (n α * h α ^ 2))

theorem aux_eq_lem_12732 (h n : ι → ℕ) [∀ α, NeZero (h α)] [∀ α, NeZero (n α)]
    (V₀ : aux_sym_1797 → ∀ α, aux_sym_8728 D (h α ^ 2)) (Y₀ : aux_sym_1797 → ∀ α, aux_sym_8728 D (n α)) (ω : aux_sym_1797) (α : ι) (j : D) :
    (zmodDef_67 h n V₀ Y₀ ω α j).val = (V₀ ω α j).val * n α + (Y₀ ω α j).val := by
  unfold zmodDef_67
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have h1 := ZMod.val_lt (V₀ ω α j)
  have h2 := ZMod.val_lt (Y₀ ω α j)
  have h3 : (V₀ ω α j).val + 1 ≤ h α ^ 2 := h1
  calc (V₀ ω α j).val * n α + (Y₀ ω α j).val < (V₀ ω α j).val * n α + n α := by omega
    _ = ((V₀ ω α j).val + 1) * n α := by ring
    _ ≤ h α ^ 2 * n α := Nat.mul_le_mul_right _ h3
    _ = n α * h α ^ 2 := by ring

theorem aux_eq_lem_15079 (b : Module.Basis D ℤ O) (h n : ι → ℕ) [∀ α, NeZero (h α)] [∀ α, NeZero (n α)]
    (V₀ : aux_sym_1797 → ∀ α, aux_sym_8728 D (h α ^ 2)) (Y₀ : aux_sym_1797 → ∀ α, aux_sym_8728 D (n α)) (ω : aux_sym_1797) (α : ι) :
    aux_sym_1850 b (zmodDef_67 h n V₀ Y₀ ω α) = n α • aux_sym_1850 b (V₀ ω α) + aux_sym_1850 b (Y₀ ω α) := by
  unfold aux_sym_1850
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [aux_eq_lem_12732]
  push_cast
  rw [add_smul, mul_comm, mul_smul, natCast_zsmul]

theorem aux_eq_lem_9790 (b : Module.Basis D ℤ O) (q : ℕ) (s t : O) : zmodDef_268 b q (s + t) = zmodDef_268 b q s + zmodDef_268 b q t := by
  funext j
  simp [zmodDef_268, map_add]

def zmodDef_251 (h n : ι → ℕ) {aux_sym_2186 : ι → ℕ}
    (p : ((∀ α, aux_sym_8728 D (aux_sym_2186 α)) × (∀ α, aux_sym_8728 D (h α ^ 2)) × (∀ α, aux_sym_8728 D (h α)) × (∀ α, aux_sym_8728 D (n α))) ×
      (∀ α, aux_sym_8728 D (n α))) :
    (∀ α, aux_sym_8728 D (aux_sym_2186 α)) × (∀ α, aux_sym_8728 D (n α * h α ^ 2)) × (∀ α, aux_sym_8728 D (h α * n α)) :=
  (p.1.1, fun α j => (((p.1.2.1 α j).val * n α + (p.2 α j).val : ℕ) : ZMod (n α * h α ^ 2)),
    fun α j => (((p.1.2.2.1 α j).val * n α + (p.1.2.2.2 α j).val : ℕ) : ZMod (h α * n α)) -
      (((p.2 α j).val : ℕ) : ZMod (h α * n α)))

theorem aux_bijective_lem_34 (h n : ι → ℕ) (aux_sym_2186 : ι → ℕ) [∀ α, NeZero (aux_sym_2186 α)] [∀ α, NeZero (h α)]
    [∀ α, NeZero (n α)] : Function.Bijective (zmodDef_251 (D := D) h n (aux_sym_2186 := aux_sym_2186)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨⟨u, v, hh, l⟩, y⟩ ⟨⟨u', v', hh', l'⟩, y'⟩ heq
    simp only [zmodDef_251, Prod.mk.injEq] at heq
    obtain ⟨hu, hyv, hw⟩ := heq
    have key : ∀ α j, v α j = v' α j ∧ y α j = y' α j := by
      intro α j
      have e := congrArg ZMod.val (congrFun (congrFun hyv α) j)
      have aux_sym_6691 := ZMod.val_lt (y α j)
      have h_step_27774 := ZMod.val_lt (y' α j)
      have lt : ∀ (a : ZMod (h α ^ 2)) (c : ZMod (n α)), a.val * n α + c.val < n α * h α ^ 2 := by
        intro a c
        have := ZMod.val_lt a
        have := ZMod.val_lt c
        have h3 : a.val + 1 ≤ h α ^ 2 := by omega
        calc a.val * n α + c.val < a.val * n α + n α := by omega
          _ = (a.val + 1) * n α := by ring
          _ ≤ h α ^ 2 * n α := Nat.mul_le_mul_right _ h3
          _ = n α * h α ^ 2 := by ring
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt _ _), Nat.mod_eq_of_lt (lt _ _)] at e
      have hD : 0 < n α := Nat.pos_of_ne_zero (NeZero.ne _)
      have aux_sym_5223 : (y α j).val = (y' α j).val := by
        have := congrArg (· % n α) e
        simpa only [Nat.mul_add_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt aux_sym_6691,
          Nat.mod_eq_of_lt h_step_27774] using this
      have ev : (v α j).val = (v' α j).val := by
        rw [aux_sym_5223] at e
        exact Nat.eq_of_mul_eq_mul_right hD (Nat.add_right_cancel e)
      exact ⟨ZMod.val_injective _ ev, ZMod.val_injective _ aux_sym_5223⟩
    have aux_sym_6589 : v = v' := funext fun α => funext fun j => (key α j).1
    have hy : y = y' := funext fun α => funext fun j => (key α j).2
    subst aux_sym_6589 hy
    have aux_sym_4295 : ∀ α j, hh α j = hh' α j ∧ l α j = l' α j := by
      intro α j
      have e0 := congrFun (congrFun hw α) j
      have e := congrArg ZMod.val (sub_left_injective e0)
      have lt : ∀ (a : ZMod (h α)) (c : ZMod (n α)), a.val * n α + c.val < h α * n α := by
        intro a c
        have := ZMod.val_lt a
        have := ZMod.val_lt c
        have h3 : a.val + 1 ≤ h α := by omega
        calc a.val * n α + c.val < a.val * n α + n α := by omega
          _ = (a.val + 1) * n α := by ring
          _ ≤ h α * n α := Nat.mul_le_mul_right _ h3
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt _ _), Nat.mod_eq_of_lt (lt _ _)] at e
      have hD : 0 < n α := Nat.pos_of_ne_zero (NeZero.ne _)
      have aux_sym_6691 := ZMod.val_lt (l α j)
      have h_step_27774 := ZMod.val_lt (l' α j)
      have el : (l α j).val = (l' α j).val := by
        have := congrArg (· % n α) e
        simpa only [Nat.mul_add_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt aux_sym_6691,
          Nat.mod_eq_of_lt h_step_27774] using this
      have aux_sym_8600 : (hh α j).val = (hh' α j).val := by
        rw [el] at e
        exact Nat.eq_of_mul_eq_mul_right hD (Nat.add_right_cancel e)
      exact ⟨ZMod.val_injective _ aux_sym_8600, ZMod.val_injective _ el⟩
    have h_step_269 : hh = hh' := funext fun α => funext fun j => (aux_sym_4295 α j).1
    have aux_sym_7560 : l = l' := funext fun α => funext fun j => (aux_sym_4295 α j).2
    subst hu h_step_269 aux_sym_7560
    rfl
  · simp only [aux_sym_8728, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
      mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
    ring

end ZmodFinsetNs

open ZmodFinsetNs in
theorem aux_eq_lem_3790 {ι : Type} [Fintype ι] [DecidableEq ι] {O : Type} [CommRing O] {D : Type} [Fintype D]
    [DecidableEq D] (b : Module.Basis D ℤ O) (q aux_sym_2186 h n : ι → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (aux_sym_2186 α)]
    [∀ α, NeZero (h α)] [∀ α, NeZero (n α)] {Γ : ι → Type} [∀ α, Fintype (Γ α)] [∀ α, Nonempty (Γ α)]
    (π : ι → O) (X : aux_sym_1797 → ∀ α, aux_sym_8728 D (q α)) (Rx : aux_sym_1797 → ∀ α, Γ α) (U : aux_sym_1797 → ∀ α, aux_sym_8728 D (aux_sym_2186 α))
    (V₀ : aux_sym_1797 → ∀ α, aux_sym_8728 D (h α ^ 2)) (H : aux_sym_1797 → ∀ α, aux_sym_8728 D (h α)) (L : aux_sym_1797 → ∀ α, aux_sym_8728 D (n α))
    (hU : AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))))) :
    ∃ Y₀ : aux_sym_1797 → ∀ α, aux_sym_8728 D (n α),
      AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) Y₀)) ∧
      AuxNs2909 (aux_sym_352 (auxDef_10241 b q aux_sym_2186 h n π X U (zmodDef_67 h n V₀ Y₀)) (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) Y₀)) ∧
      AuxNs2909 (aux_sym_352 (auxDef_10241 b q aux_sym_2186 h n π X U (zmodDef_67 h n V₀ Y₀))
        (aux_sym_352 U (aux_sym_352 (zmodDef_67 h n V₀ Y₀) (zmodDef_74 h n H L Y₀)))) ∧
      auxDef_10189 U (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) ∧
      auxDef_10189 (zmodDef_67 h n V₀ Y₀) (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) Y₀) ∧
      auxDef_10189 (zmodDef_74 h n H L Y₀) (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) Y₀) ∧
      (∀ ω α, X ω α = auxDef_10241 b q aux_sym_2186 h n π X U (zmodDef_67 h n V₀ Y₀) ω α + zmodDef_268 b (q α) (aux_sym_1850 b (U ω α)) -
        zmodDef_268 b (q α) (π α * aux_sym_1850 b (zmodDef_67 h n V₀ Y₀ ω α))) ∧
      (∀ ω α, X ω α = auxDef_391 b q aux_sym_2186 h n π (auxDef_10241 b q aux_sym_2186 h n π X U (zmodDef_67 h n V₀ Y₀)) U V₀ ω α -
        zmodDef_268 b (q α) (π α * aux_sym_1850 b (Y₀ ω α))) ∧
      AuxNs2909 (aux_sym_352 (fun ω α => ((auxDef_391 b q aux_sym_2186 h n π (auxDef_10241 b q aux_sym_2186 h n π X U (zmodDef_67 h n V₀ Y₀)) U V₀ ω α,
        Y₀ ω α), Rx ω α)) (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L)))) ∧
      ∃ σ : auxDef_4947, aux_decl_574 σ (auxDef_10241 b q aux_sym_2186 h n π X U (zmodDef_67 h n V₀ Y₀)) =
          auxDef_10241 b q aux_sym_2186 h n π X U (zmodDef_67 h n V₀ Y₀) ∧
        aux_decl_574 σ U = U ∧ aux_decl_574 σ (zmodDef_74 h n H L Y₀) = zmodDef_74 h n H L Y₀ ∧
        aux_decl_574 σ (zmodDef_67 h n V₀ Y₀) = zmodDef_116 h n (zmodDef_67 h n V₀ Y₀) (zmodDef_74 h n H L Y₀) := by
  classical
  obtain ⟨Y₀, h_step_50514, h_step_27556⟩ := aux_lem_9289 (∀ α, aux_sym_8728 D (n α)) hU.1
  have aux_sym_6767 : AuxNs2909 (aux_sym_352 (aux_sym_352 (aux_sym_352 X Rx) (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L)))) Y₀) :=
    aux_sym_3104.2 ⟨hU, h_step_50514, h_step_27556.symm⟩
  have c1 : AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) Y₀)) :=
    aux_sym_1069.aux_lem_17925 aux_sym_6767 (Equiv.prodAssoc _ _ _)
  have h_step_17152 : AuxNs2909 (aux_sym_352 X (aux_sym_352 Rx (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) Y₀))) :=
    aux_sym_1069.aux_lem_17925 c1 (Equiv.prodAssoc _ _ _)
  obtain ⟨hX, h_step_34332, h_step_21785⟩ := aux_sym_3104.1 h_step_17152
  obtain ⟨h_step_33415, h_step_52789, -⟩ := aux_sym_3104.1 h_step_34332
  let e : ((∀ α, Γ α) × (((∀ α, aux_sym_8728 D (aux_sym_2186 α)) × (∀ α, aux_sym_8728 D (h α ^ 2)) × (∀ α, aux_sym_8728 D (h α)) ×
      (∀ α, aux_sym_8728 D (n α))) × (∀ α, aux_sym_8728 D (n α)))) → ((∀ α, aux_sym_8728 D (q α)) ≃ (∀ α, aux_sym_8728 D (q α))) := fun p =>
    Equiv.addRight (fun α => zmodDef_268 b (q α) (π α * aux_sym_1850 b (fun j =>
      ((((p.2.1.2.1 α j).val * n α + (p.2.2 α j).val : ℕ) : ZMod (n α * h α ^ 2))))) -
      zmodDef_268 b (q α) (aux_sym_1850 b (p.2.1.1 α)))
  obtain ⟨h_step_18853, h_step_12450⟩ := Indep.aux_sym_4519 hX h_step_21785 e
  have h_step_1431 : (fun ω => e (aux_sym_352 Rx (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) Y₀) ω) (X ω)) =
      auxDef_10241 b q aux_sym_2186 h n π X U (zmodDef_67 h n V₀ Y₀) := by
    funext ω α
    simp only [e, Equiv.coe_addRight, Pi.add_apply, auxDef_10241, zmodDef_67]
    exact (add_sub_assoc _ _ _).symm
  rw [h_step_1431] at h_step_18853 h_step_12450
  set aux_sym_2361 := auxDef_10241 b q aux_sym_2186 h n π X U (zmodDef_67 h n V₀ Y₀) with h_step_15310
  have c2 : AuxNs2909 (aux_sym_352 aux_sym_2361 (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) Y₀)) :=
    aux_sym_3104.2 ⟨h_step_18853, h_step_52789, h_step_12450.mono (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_sym_2975 _ _)⟩
  have h_step_7918 : AuxNs2909 (aux_sym_352 U (aux_sym_352 (zmodDef_67 h n V₀ Y₀) (zmodDef_74 h n H L Y₀))) :=
    aux_sym_1069.aux_lem_17925 h_step_52789 (Equiv.ofBijective _ (aux_bijective_lem_34 (D := D) h n aux_sym_2186))
  have h_step_51687 : auxDef_10189 (aux_sym_352 U (aux_sym_352 (zmodDef_67 h n V₀ Y₀) (zmodDef_74 h n H L Y₀)))
      (aux_sym_352 Rx (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) Y₀)) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    obtain ⟨-, ⟨hu, aux_sym_6589, hh, hl⟩, hy⟩ := hω
    show (U ω, zmodDef_67 h n V₀ Y₀ ω, zmodDef_74 h n H L Y₀ ω) = (U ω', zmodDef_67 h n V₀ Y₀ ω', zmodDef_74 h n H L Y₀ ω')
    unfold zmodDef_67 zmodDef_74
    rw [hu, aux_sym_6589, hh, hl, hy]
  have aux_sym_10146 : AuxNs2909 (aux_sym_352 aux_sym_2361 (aux_sym_352 U (aux_sym_352 (zmodDef_67 h n V₀ Y₀) (zmodDef_74 h n H L Y₀)))) :=
    aux_sym_3104.2 ⟨h_step_18853, h_step_7918, h_step_12450.mono (aux_sym_1069.aux_lem_22342 _) h_step_51687⟩
  have f1 : auxDef_10189 U (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    exact hω.1
  have f2 : auxDef_10189 (zmodDef_67 h n V₀ Y₀) (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) Y₀) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    obtain ⟨⟨-, aux_sym_6589, -, -⟩, hy⟩ := hω
    show zmodDef_67 h n V₀ Y₀ ω = zmodDef_67 h n V₀ Y₀ ω'
    unfold zmodDef_67
    rw [aux_sym_6589, hy]
  have aux_sym_2616 : auxDef_10189 (zmodDef_74 h n H L Y₀) (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) Y₀) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    obtain ⟨⟨-, -, hh, hl⟩, hy⟩ := hω
    show zmodDef_74 h n H L Y₀ ω = zmodDef_74 h n H L Y₀ ω'
    unfold zmodDef_74
    rw [hh, hl, hy]
  have aux_sym_7635 : ∀ ω α, X ω α = aux_sym_2361 ω α + zmodDef_268 b (q α) (aux_sym_1850 b (U ω α)) -
      zmodDef_268 b (q α) (π α * aux_sym_1850 b (zmodDef_67 h n V₀ Y₀ ω α)) := by
    intro ω α
    simp only [h_step_15310, auxDef_10241]
    abel
  have aux_sym_4725 : ∀ ω α, X ω α = auxDef_391 b q aux_sym_2186 h n π aux_sym_2361 U V₀ ω α - zmodDef_268 b (q α) (π α * aux_sym_1850 b (Y₀ ω α)) := by
    intro ω α
    simp only [h_step_15310, auxDef_391, auxDef_10241]
    rw [aux_eq_lem_15079, mul_add, aux_eq_lem_9790]
    abel
  let e2 : ((∀ α, Γ α) × (((∀ α, aux_sym_8728 D (aux_sym_2186 α)) × (∀ α, aux_sym_8728 D (h α ^ 2)) × (∀ α, aux_sym_8728 D (h α)) ×
      (∀ α, aux_sym_8728 D (n α))) × (∀ α, aux_sym_8728 D (n α)))) → ((∀ α, aux_sym_8728 D (q α)) ≃ (∀ α, aux_sym_8728 D (q α))) := fun p =>
    Equiv.addRight (fun α => zmodDef_268 b (q α) (π α * aux_sym_1850 b (p.2.2 α)))
  obtain ⟨h_step_43715, h_step_47254⟩ := Indep.aux_sym_4519 hX h_step_21785 e2
  have h_step_43109 : (fun ω => e2 (aux_sym_352 Rx (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) Y₀) ω) (X ω)) =
      auxDef_391 b q aux_sym_2186 h n π aux_sym_2361 U V₀ := by
    funext ω α
    simp only [e2, Equiv.coe_addRight, Pi.add_apply]
    rw [aux_sym_4725 ω α]
    exact sub_add_cancel _ _
  rw [h_step_43109] at h_step_43715 h_step_47254
  have h_step_743 : AuxNs2909 (aux_sym_352 (auxDef_391 b q aux_sym_2186 h n π aux_sym_2361 U V₀) (aux_sym_352 Rx (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) Y₀))) :=
    aux_sym_3104.2 ⟨h_step_43715, h_step_34332, h_step_47254⟩
  let aux_sym_7858 : ((∀ α, aux_sym_8728 D (q α)) × (∀ α, Γ α) × (((∀ α, aux_sym_8728 D (aux_sym_2186 α)) × (∀ α, aux_sym_8728 D (h α ^ 2)) ×
      (∀ α, aux_sym_8728 D (h α)) × (∀ α, aux_sym_8728 D (n α))) × (∀ α, aux_sym_8728 D (n α)))) ≃
      ((∀ α, (aux_sym_8728 D (q α) × aux_sym_8728 D (n α)) × Γ α) × ((∀ α, aux_sym_8728 D (aux_sym_2186 α)) × (∀ α, aux_sym_8728 D (h α ^ 2)) ×
      (∀ α, aux_sym_8728 D (h α)) × (∀ α, aux_sym_8728 D (n α)))) :=
    { toFun := fun p => (fun α => ((p.1 α, p.2.2.2 α), p.2.1 α), p.2.2.1)
      invFun := fun p => (fun α => (p.1 α).1.1, fun α => (p.1 α).2, p.2, fun α => (p.1 α).1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have aux_sym_9575 := aux_sym_1069.aux_lem_17925 h_step_743 aux_sym_7858
  have hF : AuxNs2909 (aux_sym_352 aux_sym_2361 (aux_sym_352 U (aux_sym_352 (zmodDef_74 h n H L Y₀) (zmodDef_67 h n V₀ Y₀)))) :=
    aux_sym_1069.aux_lem_17925 aux_sym_10146 (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodComm _ _)))
  let φ : ((∀ α, aux_sym_8728 D (q α)) × (∀ α, aux_sym_8728 D (aux_sym_2186 α)) × (∀ α, aux_sym_8728 D (h α * n α)) ×
      (∀ α, aux_sym_8728 D (n α * h α ^ 2))) ≃
      ((∀ α, aux_sym_8728 D (q α)) × (∀ α, aux_sym_8728 D (aux_sym_2186 α)) × (∀ α, aux_sym_8728 D (h α * n α)) ×
      (∀ α, aux_sym_8728 D (n α * h α ^ 2))) :=
    { toFun := fun p => (p.1, p.2.1, p.2.2.1,
        fun α j => p.2.2.2 α j + (((p.2.2.1 α j).val : ℕ) : ZMod (n α * h α ^ 2)))
      invFun := fun p => (p.1, p.2.1, p.2.2.1,
        fun α j => p.2.2.2 α j - (((p.2.2.1 α j).val : ℕ) : ZMod (n α * h α ^ 2)))
      left_inv := fun p => by obtain ⟨a, b, c, d⟩ := p; simp
      right_inv := fun p => by obtain ⟨a, b, c, d⟩ := p; simp }
  have hF' : AuxNs2909 (aux_sym_352 aux_sym_2361 (aux_sym_352 U (aux_sym_352 (zmodDef_74 h n H L Y₀)
      (zmodDef_116 h n (zmodDef_67 h n V₀ Y₀) (zmodDef_74 h n H L Y₀))))) :=
    aux_sym_1069.aux_lem_17925 hF φ
  obtain ⟨g, hg⟩ := conj' hF.1 hF'.1 (aux_sym_1069.aux_lem_22646 hF hF')
  refine ⟨Y₀, c1, c2, aux_sym_10146, f1, f2, aux_sym_2616, aux_sym_7635, aux_sym_4725, aux_sym_9575, g, ?_, ?_, ?_, ?_⟩
  · funext ω
    exact congrArg Prod.fst (congrFun hg ω)
  · funext ω
    exact congrArg (fun p => p.2.1) (congrFun hg ω)
  · funext ω
    exact congrArg (fun p => p.2.2.1) (congrFun hg ω)
  · funext ω
    exact congrArg (fun p => p.2.2.2) (congrFun hg ω)

end aux_sym_9833.Field
