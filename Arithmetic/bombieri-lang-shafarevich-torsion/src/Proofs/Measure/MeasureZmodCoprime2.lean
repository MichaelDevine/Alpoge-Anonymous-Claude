import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3
import Proofs.General.AuxLemmas511
import Proofs.ZMod.ZmodNnrealFinset

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

namespace AuxNs4398

theorem zmod_lem_62 {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have aux_sym_8036 : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 aux_sym_8036)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

end AuxNs4398

theorem aux_lem_18229 : auxDef_5072 := by
  intro h_step_49001 h_step_45265 h_step_14868 h_step_25942 A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨h_step_5588, -, -, -, h_step_27642, -, -, -, -, -, -, -, -, -, -, -, -, h_step_19752, h_step_36607,
    -, -, -, -, h_step_30048, -, h_step_46275, -⟩ := aux_lem_24737
  have h_step_47896 : AuxNs96.zmodFinsetDef_26 := AuxNs96.aux_sym_8188.aux_sym_7357.aux_lem_4828 aux_lem_24737
  have aux_sym_1168 := h_step_45265 K dep τ hN hS
  have sl := h_step_14868 K dep τ hN hS
  have hπ : 0 < K.π := hN.aux_sym_10912.1
  let e₀ : AuxStruct196 dep × K.C ↪ aux_sym_6119 K dep × K.C :=
    Function.Embedding.inr.prodMap (Function.Embedding.refl _)
  have h_step_36678 : AuxNs6477 (R.Z ∘ e₀) (K.aux_decl_311 (aux_decl_53 K dep ∘ Sum.inr)) 0 :=
    h_step_5588 R.Z (K.aux_decl_311 (aux_decl_53 K dep)) 0 R.aux_sym_662 e₀
  have aux_sym_9871 := ((h_step_25942 K hN).2 (R.Z ∘ e₀) (aux_decl_53 K dep ∘ Sum.inr) h_step_36678 aux_sym_1168.card.2.2).1
    (fun α => (aux_sym_1168.size (.inr α)).2) 1 le_rfl
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : AuxStruct196 dep × K.C → auxDef_263 := fun β ω => aux_sym_387 (aux_sym_805 (aux_sym_3809 K dep τ u)) R.Z (aux_sym_363 K dep τ β.1, β.2) ω
  have h_step_6815 : aux_sym_10349 L (auxDef_1178 g R.F) (K.π / 4) :=
    h_step_30048 _ _ _ (h_step_27642 _ _ _ hoff fun (β : AuxStruct196 dep × K.C) v => v (aux_sym_363 K dep τ β.1, β.2))
  change K.S.AuxNs6603 1 _
  refine (h_step_49001 K.S).mono ((h_step_49001 K.S).ne q) le_rfl fun P hP h_step_8840 => ?_
  obtain ⟨E₀, h_step_35869⟩ := aux_sym_9871 P hP
  obtain ⟨E, hE, hind⟩ :=
    h_step_47896 _ (R.Z ∘ e₀) R.I R.I' E₀ _ (fun α => R.fld_2982 α.1 α.2) R.aux_sym_9193 h_step_35869
  have hq : IsUnit (((q : ℕ) : ZMod ((P.1 : ℕ) ^ n))) :=
    AuxNs4398.zmod_lem_62 h_step_8840 n
  let U : (ZMod ((P.1 : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : aux_sym_788 dep → (aux_sym_404 K dep → ℤ) → ℤ := fun β => (sl.fld_1544 u β).choose
  let Y : aux_sym_1256.aux_sym_1069.finsetDef_426 R.I → K.C → aux_sym_404 K dep → ℤ :=
    fun c I x => R.Z (.inl x, I) (aux_sym_383 R.I c)
  let w : AuxStruct196 dep × K.C → (ZMod ((P.1 : ℕ) ^ n))ˣ := fun α =>
    if α.1.2 then 1 else U ^ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 α.1.1)
  let s : aux_sym_1256.aux_sym_1069.finsetDef_426 R.I → AuxStruct196 dep × K.C → ZMod ((P.1 : ℕ) ^ n) := fun c α =>
    if α.1.2 then 0 else ((fs α.1.1 (Y c α.2) : ℤ) : ZMod ((P.1 : ℕ) ^ n))
  let e : aux_sym_1256.aux_sym_1069.finsetDef_426 R.I →
      (AuxStruct196 dep × K.C → ZMod ((P.1 : ℕ) ^ n)) ≃ (AuxStruct196 dep × K.C → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P.1 : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := aux_sym_1256.Indep.aux_sym_4519 hE.1 hind e
  let E₁ : AuxStruct196 dep × K.C → aux_sym_1797 → ZMod ((P.1 : ℕ) ^ n) := fun α ω =>
    e (aux_sym_1256.aux_sym_9859 R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (e₀ α) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨⟨β, b⟩, I⟩ := β
    cases b
    · have hl := (sl.fld_1544 u β).choose_spec (fun α => R.Z (α, I) ω)
      have hY : Y (aux_sym_1256.aux_sym_9859 R.I ω) I = (fun α => R.Z (α, I) ω) ∘ Sum.inl :=
        funext fun x => aux_sym_1256.aux_sym_1069.eq_of_finset_lem_437 (R.fld_878 x I) ω
      have hw : ((w ((β, false), I) : (ZMod ((P.1 : ℕ) ^ n))ˣ) : ZMod ((P.1 : ℕ) ^ n)) =
          ((u ^ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [w, U, u, Bool.false_eq_true, ite_false, Units.val_pow_eq_pow_val,
          IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (aux_sym_1256.aux_sym_9859 R.I ω) ((β, false), I) =
          ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, ite_false, hY]
      calc E₁ ((β, false), I) ω = s (aux_sym_1256.aux_sym_9859 R.I ω) ((β, false), I) +
            (w ((β, false), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, false), I) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) +
            ((u ^ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          rw [hs, hw, h ((β, false), I)]
          rfl
        _ = ((L ((β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          change _ = ((aux_sym_3809 K dep τ u (fun α => R.Z (α, I) ω) (aux_sym_363 K dep τ (β, false)) : ℤ) :
            ZMod ((P.1 : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ ((β, true), I) ω = s (aux_sym_1256.aux_sym_9859 R.I ω) ((β, true), I) +
            (w ((β, true), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, true), I) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          simp only [s, w, ite_true, Units.val_one, one_mul, zero_add, h ((β, true), I)]
          rfl
        _ = _ := rfl
  have h_step_20940 : zmodDef_125 ((P.1 : ℕ) ^ n) L E₁ ((1 : ℕ) * K.π) := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have h_step_26162 : zmodDef_125 ((P.1 : ℕ) ^ n) (auxDef_1178 g R.F) E₁ ((1 : ℕ) * K.π + K.π / 4) :=
    h_step_19752 _ _ _ E₁ _ (K.π / 4) h_step_20940 h_step_6815
  have hloc : ∀ β, Loc (auxDef_1178 g R.F β) := fun β => (R.aux_sym_662.1 (aux_sym_363 K dep τ β.1, β.2)).aux_decl_574 g
  have h_step_29921 := h_step_36607 _ (auxDef_1178 g R.F) E₁ _ h_step_26162 hloc g⁻¹
  have h_step_14939 : auxDef_1178 g⁻¹ (auxDef_1178 g R.F) = R.F := by
    funext β
    change aux_decl_574 (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [h_step_14939] at h_step_29921
  refine ⟨fun α => aux_decl_574 g⁻¹ (E₁ α), h_step_46275 _ _ _ _ _ h_step_29921 (by push_cast; linarith), ?_⟩
  have hfix : (fun ω α => aux_decl_574 g ((fun α => aux_decl_574 g⁻¹ (E₁ α)) α) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change aux_decl_574 (g * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [mul_inv_cancel]
    rfl
  rw [hfix]
  exact hI

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
