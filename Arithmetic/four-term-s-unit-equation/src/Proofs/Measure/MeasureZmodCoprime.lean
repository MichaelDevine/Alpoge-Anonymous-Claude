import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

theorem zmod_lem_62 {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have aux_sym_8036 : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 aux_sym_8036)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

theorem aux_lem_18229 : auxDef_5072 := by
  intro aux_sym_8572 h_step_45265 h_step_14868 aux_sym_10797 A d n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨h_step_5588, -, -, -, h_step_27642, -, -, -, -, -, -, -, -, -, -, -, -, h_step_19752, h_step_36607, -, -, -, -,
    h_step_30048, -, h_step_46275, -⟩ := aux_sym_8572.var
  obtain ⟨-, -, -, -, -, -, h_step_47896, -⟩ := aux_sym_8572.aux_sym_10485
  have aux_sym_1168 := h_step_45265 K dep τ hN hS
  have sl := h_step_14868 K dep τ hN hS
  have hπ : 0 < K.π := hN.aux_sym_10912.1
  have h_step_36678 : AuxNs6477 (R.Z ∘ Sum.inr) (aux_decl_53 K dep ∘ Sum.inr) 0 :=
    h_step_5588 R.Z (aux_decl_53 K dep) 0 R.aux_sym_662 Function.Embedding.inr
  obtain ⟨B, hB, aux_sym_3246⟩ := (aux_sym_10797 K hN (R.Z ∘ Sum.inr) (R.Z ∘ Sum.inr) (aux_decl_53 K dep ∘ Sum.inr) 1 h_step_36678
    (fun α => (aux_sym_1168.size (.inr α)).2) aux_sym_1168.card.2.2).1
  have h_step_6815 : aux_sym_10349 (fun β ω => aux_sym_387 (aux_sym_3809 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (aux_sym_363 K dep τ β) ω) (auxDef_1178 g R.F)
      (K.π / 4) :=
    h_step_30048 _ _ _ (h_step_27642 _ _ _ hoff fun β v => v (aux_sym_363 K dep τ β))
  refine ⟨insert q B, ?_, fun P hP h_step_55255 => ?_⟩
  · have h1 : ((insert q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le q B
    linarith
  have h_step_8840 : P ≠ q := fun e => h_step_55255 (e ▸ Finset.mem_insert_self q B)
  have h_step_28961 : P ∉ B := fun h => h_step_55255 (Finset.mem_insert_of_mem h)
  obtain ⟨E₀, h_step_35869⟩ := aux_sym_3246 P hP h_step_28961
  obtain ⟨E, hE, hind⟩ := h_step_47896 _ (R.Z ∘ Sum.inr) R.I R.I' E₀ K.π (fun α => R.fld_2982 α) R.aux_sym_9193 h_step_35869
  have hq : IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ n))) := zmod_lem_62 h_step_8840 n
  let U : (ZMod ((P : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : aux_sym_788 dep → (aux_sym_404 K dep → ℤ) → ℤ := fun β => (sl.fld_1544 (((q : ℕ) : ℤ) ^ m) β).choose
  let Y : aux_sym_1256.aux_sym_1069.finsetDef_426 R.I → aux_sym_404 K dep → ℤ := fun c x => R.Z (.inl x) (aux_sym_383 R.I c)
  let w : AuxStruct196 dep → (ZMod ((P : ℕ) ^ n))ˣ := fun α => if α.2 then 1 else U ^ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 α.1)
  let s : aux_sym_1256.aux_sym_1069.finsetDef_426 R.I → AuxStruct196 dep → ZMod ((P : ℕ) ^ n) := fun c α =>
    if α.2 then 0 else ((fs α.1 (Y c) : ℤ) : ZMod ((P : ℕ) ^ n))
  let e : aux_sym_1256.aux_sym_1069.finsetDef_426 R.I → (AuxStruct196 dep → ZMod ((P : ℕ) ^ n)) ≃ (AuxStruct196 dep → ZMod ((P : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := aux_sym_1256.Indep.aux_sym_4519 hE.1 hind e
  let E₁ : AuxStruct196 dep → aux_sym_1797 → ZMod ((P : ℕ) ^ n) := fun α ω => e (aux_sym_1256.aux_sym_9859 R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (Sum.inr α) ω : ℤ) : ZMod ((P : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((aux_sym_387 (aux_sym_3809 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (aux_sym_363 K dep τ β) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨β, b⟩ := β
    cases b
    · have hl := (sl.fld_1544 (((q : ℕ) : ℤ) ^ m) β).choose_spec (fun α => R.Z α ω)
      have hY : Y (aux_sym_1256.aux_sym_9859 R.I ω) = (fun α => R.Z α ω) ∘ Sum.inl :=
        funext fun x => aux_sym_1256.aux_sym_1069.eq_of_finset_lem_437 (R.fld_878 x) ω
      have hw : ((w (β, false) : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) =
          (((((q : ℕ) : ℤ) ^ m) ^ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
        simp only [w, U, Bool.false_eq_true, if_false, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (aux_sym_1256.aux_sym_9859 R.I ω) (β, false) =
          ((fs β ((fun α => R.Z α ω) ∘ Sum.inl) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, if_false, hY]
      calc E₁ (β, false) ω = s (aux_sym_1256.aux_sym_9859 R.I ω) (β, false) +
            (w (β, false) : ZMod ((P : ℕ) ^ n)) * E (β, false) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z α ω) ∘ Sum.inl) : ℤ) : ZMod ((P : ℕ) ^ n)) +
            (((((q : ℕ) : ℤ) ^ m) ^ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) : ℤ) : ZMod ((P : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
          rw [hs, hw, h (β, false)]
        _ = ((aux_sym_387 (aux_sym_3809 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (aux_sym_363 K dep τ (β, false)) ω : ℤ) :
              ZMod ((P : ℕ) ^ n)) := by
          show _ = ((aux_sym_3809 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α => R.Z α ω) (aux_sym_363 K dep τ (β, false)) : ℤ) :
            ZMod ((P : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ (β, true) ω = s (aux_sym_1256.aux_sym_9859 R.I ω) (β, true) +
            (w (β, true) : ZMod ((P : ℕ) ^ n)) * E (β, true) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
          simp only [s, w, if_true, Units.val_one, one_mul, zero_add, h (β, true)]
        _ = _ := rfl
  have h_step_20940 : zmodDef_125 ((P : ℕ) ^ n) (fun β ω => aux_sym_387 (aux_sym_3809 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (aux_sym_363 K dep τ β) ω)
      E₁ K.π := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_setOf_eq] at hω ⊢
    by_contra hc
    push_neg at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have h_step_26162 : zmodDef_125 ((P : ℕ) ^ n) (auxDef_1178 g R.F) E₁ (K.π + K.π / 4) := h_step_19752 _ _ _ E₁ K.π (K.π / 4) h_step_20940 h_step_6815
  have hloc : ∀ β, Loc (auxDef_1178 g R.F β) := fun β => (R.aux_sym_662.1 (aux_sym_363 K dep τ β)).aux_decl_574 g
  have h_step_29921 := h_step_36607 _ (auxDef_1178 g R.F) E₁ _ h_step_26162 hloc g⁻¹
  have h_step_14939 : auxDef_1178 g⁻¹ (auxDef_1178 g R.F) = R.F := by
    funext β
    show aux_decl_574 (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [h_step_14939] at h_step_29921
  refine ⟨fun α => aux_decl_574 g⁻¹ (E₁ α), h_step_46275 _ _ _ _ _ h_step_29921 (by linarith), ?_⟩
  have hfix : (fun ω α => aux_decl_574 g⁻¹⁻¹ (aux_decl_574 g⁻¹ (E₁ α)) ω) = fun ω α => E₁ α ω := by
    funext ω α
    show aux_decl_574 (g⁻¹⁻¹ * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [inv_mul_cancel]
    rfl
  rw [hfix]
  exact hI

end aux_sym_5167.E.AuxStruct286
