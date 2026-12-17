module

public import Proofs.ZMod.ZmodPrimeNnreal47
public import Proofs.Measure.MeasurableMeasureNnrealLe4
public import Proofs.ZMod.ZmodFinsetSum
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureFinsetCard2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
  [DecidableEq σ₁] (j : σ₁)

theorem zmod_card_le_lem_9 {τ : ℝ} {M : ℕ} [NeZero M] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [Fintype h_step_39495] (X : aux_sym_1797 → ZMod M)
    (T₀ : aux_sym_1797 → h_step_41925) (T₁ : aux_sym_1797 → h_step_39495) (h_step_1663 : AuxNs2909 fun ω => (X ω, T₀ ω, T₁ ω))
    (V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ℤ) (hV : V none = aux_sym_1850 X)
    (h_step_47763 : ∀ a, Loc (V (some (.inl a))) ∧ auxDef_10189 (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ auxDef_10189 (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod (p ^ n)) (hE : AuxNs1163 τ E V) (v' : ℤ)
    (h_step_3873 : aux_sym_297 (fun ω => aux_sym_1850 (aux_sym_76 X (fun ω => v' * V (some (.inr j)) ω)) ω ≠
      aux_sym_1850 X ω + v' * V (some (.inr j)) ω) ≤ τ) :
    ∃ (R₀ : aux_sym_1797 → σ₀ → ZMod (p ^ n)) (R₁ : aux_sym_1797 → σ₁ → ZMod (p ^ n)) (R₂ : aux_sym_1797 → ZMod (p ^ n))
      (E'' : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod (p ^ n)) (Z₀ : aux_sym_1797 → h_step_41925) (Z₁ : aux_sym_1797 → h_step_39495) (Z₂ : aux_sym_1797 → ZMod M),
      AuxNs2909 (fun ω => (R₂ ω, R₀ ω, R₁ ω)) ∧
      Indep (fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω)) (fun ω => (R₂ ω, R₀ ω, R₁ ω)) ∧
      AuxNs2909 (fun ω α => E'' α ω) ∧
      AuxNs2909 (fun ω => ((E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω, Z₂ ω),
        ((fun a => E'' (some (.inl a)) ω), Z₀ ω), ((fun b' => E'' (some (.inr b')) ω), Z₁ ω))) ∧
      (∀ (s : ZMod (p ^ n)) α, aux_sym_297 (fun ω => zmodDef_11 E none (some (.inr j)) s α ω ≠
        zmodDef_11 E'' none (some (.inr j)) s α ω) ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) ∧
      auxDef_10189 (fun ω => ((fun b' => E'' (some (.inr b')) ω), Z₁ ω)) (aux_sym_352 T₁ R₁) ∧
      auxDef_10189 (aux_sym_352 T₁ R₁) (fun ω => ((fun b' => E'' (some (.inr b')) ω), Z₁ ω)) ∧
      auxDef_10189 (fun ω => (E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω, Z₂ ω,
          (fun a => E'' (some (.inl a)) ω), Z₀ ω))
        (fun ω => (aux_sym_76 X (fun ω => v' * V (some (.inr j)) ω) ω, R₂ ω, T₀ ω, R₀ ω)) ∧
      auxDef_10189 (fun ω => (aux_sym_76 X (fun ω => v' * V (some (.inr j)) ω) ω, R₂ ω, T₀ ω, R₀ ω))
        (fun ω => (E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω, Z₂ ω,
          (fun a => E'' (some (.inl a)) ω), Z₀ ω)) := by
  classical
  have h_step_55675 : ∀ {Γ : Type} {Z : aux_sym_1797 → Γ} {V' : aux_sym_1797 → ℤ}, auxDef_10189 V' Z → ∃ g : Γ → ℤ, ∀ ω, V' ω = g (Z ω) := by
    intro Γ Z V' h
    refine ⟨fun c => if hc : ∃ ω, Z ω = c then V' hc.choose else 0, fun ω => ?_⟩
    have hc : ∃ ω', Z ω' = Z ω := ⟨ω, rfl⟩
    dsimp only
    rw [dite_cond_eq_true (eq_true hc)]
    exact h _ _ hc.choose_spec.symm
  choose g₀ hg₀ using fun a => h_step_55675 (h_step_47763 a).2
  choose g₁ hg₁ using fun b' => h_step_55675 (hV₁ b').2
  have h_step_31128 : 0 ≤ τ := le_trans (aux_sym_4249.aux_sym_1256.AuxNs325.aux_sym_9130 _) (hE.2 none)
  have aux_sym_6598 : ∀ B C : aux_sym_1797 → Prop, aux_sym_297 (fun ω => B ω ∨ C ω) ≤ aux_sym_297 B + aux_sym_297 C :=
    fun B C => aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_2945 fun ω hB hC h => h.elim hB hC
  have h_step_18278 : ∀ {A B C D : Type} {Z₁ : aux_sym_1797 → A} {Z₂ : aux_sym_1797 → B} {Y₁ : aux_sym_1797 → C} {Y₂ : aux_sym_1797 → D},
      auxDef_10189 Z₁ Y₁ → auxDef_10189 Z₂ Y₂ → auxDef_10189 (aux_sym_352 Z₁ Z₂) (aux_sym_352 Y₁ Y₂) :=
    fun h₁ h₂ ω ω' h => Prod.ext (h₁ ω ω' (congrArg Prod.fst h)) (h₂ ω ω' (congrArg Prod.snd h))
  have h_step_390 : ∀ {A B C : Type} {Z₁ : aux_sym_1797 → A} {Z₂ : aux_sym_1797 → B} {Z₃ : aux_sym_1797 → C},
      auxDef_10189 Z₁ Z₂ → auxDef_10189 Z₂ Z₃ → auxDef_10189 Z₁ Z₃ := fun h h' ω ω' e => h ω ω' (h' ω ω' e)
  set aux_sym_2741 := aux_sym_76 X (fun ω => v' * V (some (.inr j)) ω) with hXs
  have h_step_55342 : ∀ ω, aux_sym_2741 ω = X ω + ((v' * g₁ j (T₁ ω) : ℤ) : ZMod M) := by
    intro ω
    simp only [hXs, aux_sym_76, hg₁ j ω]
  have h_step_21911 : AuxNs2909 fun ω => (aux_sym_2741 ω, T₀ ω, T₁ ω) := by
    let aux_sym_7699 : ZMod M × h_step_41925 × h_step_39495 ≃ ZMod M × h_step_41925 × h_step_39495 :=
      { toFun := fun y => (y.1 + ((v' * g₁ j y.2.2 : ℤ) : ZMod M), y.2.1, y.2.2)
        invFun := fun y => (y.1 - ((v' * g₁ j y.2.2 : ℤ) : ZMod M), y.2.1, y.2.2)
        left_inv := fun y => by simp
        right_inv := fun y => by simp }
    have e : (fun ω => (aux_sym_2741 ω, T₀ ω, T₁ ω)) = fun ω => aux_sym_7699 (X ω, T₀ ω, T₁ ω) :=
      funext fun ω => by simp [aux_sym_7699, h_step_55342 ω]
    rw [e]
    exact aux_lem_17925 h_step_1663 aux_sym_7699
  have h_step_46249 : Loc (fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω)) := Loc.aux_sym_352 hE.1.1 h_step_1663.1
  obtain ⟨R, h_step_16104, h_step_21673⟩ :=
    aux_sym_4249.aux_sym_1256.aux_lem_9289 (ZMod (p ^ n) × (σ₀ → ZMod (p ^ n)) × (σ₁ → ZMod (p ^ n))) h_step_46249
  have h_step_4428 : auxDef_10189 (fun ω => (aux_sym_2741 ω, T₀ ω, T₁ ω)) (fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω)) := by
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, hX, h0, h1⟩ := h
    simp only [h_step_55342, hX, h0, h1]
  have h_step_16686 : Indep (fun ω => (aux_sym_2741 ω, T₀ ω, T₁ ω)) R := Indep.mono h_step_21673.symm h_step_4428 (aux_lem_22342 R)
  have hU : AuxNs2909 (aux_sym_352 (fun ω => (aux_sym_2741 ω, T₀ ω, T₁ ω)) R) := aux_sym_3104.2 ⟨h_step_21911, h_step_16104, h_step_16686⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : aux_sym_1797 → ZMod (p ^ n), R₂ = fun ω => (R ω).1 := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : aux_sym_1797 → σ₀ → ZMod (p ^ n), R₀ = fun ω => (R ω).2.1 := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : aux_sym_1797 → σ₁ → ZMod (p ^ n), R₁ = fun ω => (R ω).2.2 := ⟨_, rfl⟩
  have hP : AuxNs2909 (aux_sym_352 (aux_sym_352 aux_sym_2741 R₂) (aux_sym_352 (aux_sym_352 T₀ R₀) (aux_sym_352 T₁ R₁))) := by
    let aux_sym_2418 : (ZMod M × h_step_41925 × h_step_39495) × (ZMod (p ^ n) × (σ₀ → ZMod (p ^ n)) × (σ₁ → ZMod (p ^ n))) ≃
        (ZMod M × ZMod (p ^ n)) × (h_step_41925 × (σ₀ → ZMod (p ^ n))) × (h_step_39495 × (σ₁ → ZMod (p ^ n))) :=
      { toFun := fun u => ((u.1.1, u.2.1), (u.1.2.1, u.2.2.1), (u.1.2.2, u.2.2.2))
        invFun := fun w => ((w.1.1, w.2.1.1, w.2.2.1), (w.1.2, w.2.1.2, w.2.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [hR₂, hR₀, hR₁]
    exact aux_lem_17925 hU aux_sym_2418
  obtain ⟨hP₂, h_step_47314, hi₂⟩ := aux_sym_3104.1 hP
  obtain ⟨hP₀, hP₁, hi₀₁⟩ := aux_sym_3104.1 h_step_47314
  obtain ⟨h_step_9699, h_step_4639, h_step_22442⟩ := aux_sym_3104.1 hP₂
  obtain ⟨h_step_50478, h_step_51611, hi₀'⟩ := aux_sym_3104.1 hP₀
  obtain ⟨h_step_16399, h_step_8238, h_step_13658⟩ := aux_sym_3104.1 hP₁
  obtain ⟨E₀, h_step_35869⟩ : ∃ E₀ : aux_sym_1797 → σ₀ → ZMod (p ^ n), E₀ = fun ω a => E (some (.inl a)) ω := ⟨_, rfl⟩
  obtain ⟨E₁, h_step_20940⟩ : ∃ E₁ : aux_sym_1797 → σ₁ → ZMod (p ^ n), E₁ = fun ω b => E (some (.inr b)) ω := ⟨_, rfl⟩
  obtain ⟨aux_sym_8539, h_step_54773⟩ : ∃ aux_sym_8539 : aux_sym_1797 → ZMod (p ^ n),
      aux_sym_8539 = fun ω => E none ω + (v' : ZMod (p ^ n)) * E (some (.inr j)) ω := ⟨_, rfl⟩
  obtain ⟨aux_sym_6518, h_step_30784⟩ : ∃ aux_sym_6518 : h_step_41925 → σ₀ → ZMod (p ^ n), aux_sym_6518 = fun t a => ((g₀ a t : ℤ) : ZMod (p ^ n)) :=
    ⟨_, rfl⟩
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : h_step_39495 → σ₁ → ZMod (p ^ n), κ₁ = fun t b => ((g₁ b t : ℤ) : ZMod (p ^ n)) :=
    ⟨_, rfl⟩
  obtain ⟨h_step_41208, h_step_40017⟩ : ∃ h_step_41208 : ZMod M → ZMod (p ^ n), h_step_41208 = fun x => (((x.val : ℕ) : ℤ) : ZMod (p ^ n)) :=
    ⟨_, rfl⟩
  have h_step_5659 : AuxNs2909 E₀ := by
    let f : (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) →+ (σ₀ → ZMod (p ^ n)) :=
      { toFun := fun e a => e (some (.inl a)), map_zero' := rfl, map_add' := fun _ _ => rfl }
    rw [h_step_35869]
    exact hE.1.comp (aux_lem_30302 f fun c => ⟨fun α => Option.elim α 0 (Sum.elim c 0), rfl⟩)
  have h_step_27798 : AuxNs2909 E₁ := by
    let f : (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) →+ (σ₁ → ZMod (p ^ n)) :=
      { toFun := fun e b => e (some (.inr b)), map_zero' := rfl, map_add' := fun _ _ => rfl }
    rw [h_step_20940]
    exact hE.1.comp (aux_lem_30302 f fun c => ⟨fun α => Option.elim α 0 (Sum.elim 0 c), rfl⟩)
  have h_step_29036 : AuxNs2909 aux_sym_8539 := by
    let f : (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) →+ ZMod (p ^ n) :=
      AddMonoidHom.mk' (fun e => e none + (v' : ZMod (p ^ n)) * e (some (.inr j)))
        (fun a b => by simp only [Pi.add_apply]; ring)
    rw [h_step_54773]
    exact hE.1.comp (aux_lem_30302 f fun c => ⟨fun α => Option.elim α c 0, by simp [f]⟩)

  have h_step_13602 : aux_sym_297 (fun ω => E₀ ω ≠ aux_sym_6518 (T₀ ω)) ≤ Fintype.card σ₀ * τ := by
    refine le_trans (aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 fun ω h => ?_) (le_trans (sum_le_lem_174 Finset.univ
      (fun a ω => E (some (.inl a)) ω ≠ aux_sym_4713 (p ^ n) (V (some (.inl a))) ω)) ?_)
    · by_contra hc
      push Not at hc
      exact h (funext fun a => by rw [h_step_35869, h_step_30784]; simp only [hc a (Finset.mem_univ a), aux_sym_4713, hg₀ a ω])
    · calc ∑ a ∈ Finset.univ, aux_sym_297 (fun ω => E (some (.inl a)) ω ≠ aux_sym_4713 (p ^ n) (V (some (.inl a))) ω)
          ≤ ∑ _a ∈ (Finset.univ : Finset σ₀), τ := Finset.sum_le_sum fun a _ => hE.2 _
        _ = Fintype.card σ₀ * τ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hτ₁ : aux_sym_297 (fun ω => E₁ ω ≠ κ₁ (T₁ ω)) ≤ Fintype.card σ₁ * τ := by
    refine le_trans (aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 fun ω h => ?_) (le_trans (sum_le_lem_174 Finset.univ
      (fun b ω => E (some (.inr b)) ω ≠ aux_sym_4713 (p ^ n) (V (some (.inr b))) ω)) ?_)
    · by_contra hc
      push Not at hc
      exact h (funext fun b => by rw [h_step_20940, hκ₁]; simp only [hc b (Finset.mem_univ b), aux_sym_4713, hg₁ b ω])
    · calc ∑ b ∈ Finset.univ, aux_sym_297 (fun ω => E (some (.inr b)) ω ≠ aux_sym_4713 (p ^ n) (V (some (.inr b))) ω)
          ≤ ∑ _b ∈ (Finset.univ : Finset σ₁), τ := Finset.sum_le_sum fun b _ => hE.2 _
        _ = Fintype.card σ₁ * τ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_44041 : aux_sym_297 (fun ω => aux_sym_8539 ω ≠ h_step_41208 (aux_sym_2741 ω)) ≤ 3 * τ := by
    refine le_trans (aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 (B := fun ω => E none ω ≠ aux_sym_4713 (p ^ n) (V none) ω ∨
      (E (some (.inr j)) ω ≠ aux_sym_4713 (p ^ n) (V (some (.inr j))) ω ∨
        aux_sym_1850 aux_sym_2741 ω ≠ aux_sym_1850 X ω + v' * V (some (.inr j)) ω)) fun ω h => ?_) ?_
    · by_contra hc
      simp only [not_or, not_not] at hc
      obtain ⟨h1, h2, h3⟩ := hc
      apply h
      have aux_sym_7858 : (((aux_sym_2741 ω).val : ℤ) : ZMod (p ^ n)) =
          ((aux_sym_1850 X ω + v' * V (some (.inr j)) ω : ℤ) : ZMod (p ^ n)) := by
        rw [← h3]; rfl
      rw [h_step_54773, h_step_40017]
      simp only
      rw [h1, h2, aux_sym_7858, hV]
      simp only [aux_sym_4713, aux_sym_1850]
      push_cast
      ring
    · refine le_trans (aux_sym_6598 _ _) (le_trans (add_le_add le_rfl (aux_sym_6598 _ _)) ?_)
      have := hE.2 none
      have := hE.2 (some (.inr j))
      linarith
  obtain ⟨h_step_38218, Z₁, hu₁, hf₁, hb₁, hp₁⟩ := aux_le_lem_5739 h_step_16399 h_step_8238 h_step_13658 κ₁ h_step_27798 hτ₁
  obtain ⟨h_step_11010, Z₀, h_step_22970, hf₀, hb₀, hp₀⟩ := aux_le_lem_5739 h_step_50478 h_step_51611 hi₀' aux_sym_6518 h_step_5659 h_step_13602
  obtain ⟨h_step_8304, Z₂, h_step_35218, h_step_29554, hbL, hpL⟩ := aux_le_lem_5739 h_step_9699 h_step_4639 h_step_22442 h_step_41208 h_step_29036 h_step_44041
  obtain ⟨E'', h_step_311⟩ : ∃ E'' : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod (p ^ n), E'' = fun α => Option.elim α
      (fun ω => h_step_8304 ω - (v' : ZMod (p ^ n)) * h_step_38218 ω j)
      (Sum.elim (fun a ω => h_step_11010 ω a) (fun b ω => h_step_38218 ω b)) := ⟨_, rfl⟩
  have h_step_2949 : ∀ ω, E'' none ω = h_step_8304 ω - (v' : ZMod (p ^ n)) * h_step_38218 ω j := fun ω => by rw [h_step_311]; rfl
  have h_step_4308 : ∀ a ω, E'' (some (.inl a)) ω = h_step_11010 ω a := fun a ω => by rw [h_step_311]; rfl
  have aux_sym_4735 : ∀ b ω, E'' (some (.inr b)) ω = h_step_38218 ω b := fun b ω => by rw [h_step_311]; rfl
  have h_step_2030 : ∀ ω, E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω = h_step_8304 ω := fun ω => by
    rw [h_step_2949, aux_sym_4735]; ring
  have h_step_27713 : Indep (aux_sym_352 h_step_11010 Z₀) (aux_sym_352 h_step_38218 Z₁) := Indep.mono hi₀₁ hf₀ hf₁
  have h_step_46442 : Indep (aux_sym_352 h_step_8304 Z₂) (aux_sym_352 (aux_sym_352 h_step_11010 Z₀) (aux_sym_352 h_step_38218 Z₁)) := Indep.mono hi₂ h_step_29554 (h_step_18278 hf₀ hf₁)
  refine ⟨R₀, R₁, R₂, E'', Z₀, Z₁, Z₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR₂, hR₀, hR₁]; exact h_step_16104
  · rw [hR₂, hR₀, hR₁]; exact h_step_21673.symm
  · let g : ZMod (p ^ n) × (σ₀ → ZMod (p ^ n)) × (σ₁ → ZMod (p ^ n)) →+ (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) :=
      AddMonoidHom.mk' (fun w α => Option.elim α (w.1 - (v' : ZMod (p ^ n)) * w.2.2 j) (Sum.elim w.2.1 w.2.2))
        (fun a b => by
          funext α
          rcases α with _ | s
          · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Option.elim]; ring
          · rcases s with a' | b' <;> rfl)
    have hg : Function.Surjective g := fun e => ⟨(e none + (v' : ZMod (p ^ n)) * e (some (.inr j)),
      fun a => e (some (.inl a)), fun b => e (some (.inr b))), by
        funext α
        rcases α with _ | s
        · simp [g]
        · rcases s with a' | b' <;> rfl⟩
    have hW : AuxNs2909 (aux_sym_352 h_step_8304 (aux_sym_352 h_step_11010 h_step_38218)) :=
      aux_sym_3104.2 ⟨aux_sym_9113 h_step_35218, aux_sym_3104.2 ⟨aux_sym_9113 h_step_22970, aux_sym_9113 hu₁,
        Indep.mono h_step_27713 (aux_sym_10186 h_step_11010 Z₀) (aux_sym_10186 h_step_38218 Z₁)⟩,
        Indep.mono h_step_46442 (aux_sym_10186 h_step_8304 Z₂) (h_step_18278 (aux_sym_10186 h_step_11010 Z₀) (aux_sym_10186 h_step_38218 Z₁))⟩
    have e : (fun ω α => E'' α ω) = ⇑g ∘ aux_sym_352 h_step_8304 (aux_sym_352 h_step_11010 h_step_38218) := by
      funext ω α
      rcases α with _ | s
      · simp [g, h_step_2949]
      · rcases s with a' | b'
        · simp [g, h_step_4308]
        · simp [g, aux_sym_4735]
    rw [e]
    exact hW.comp (aux_lem_30302 g hg)
  · simp only [h_step_2030]
    simp only [h_step_4308, aux_sym_4735]
    exact aux_sym_3104.2 ⟨h_step_35218, aux_sym_3104.2 ⟨h_step_22970, hu₁, h_step_27713⟩, h_step_46442⟩

  · intro s α
    have h_step_43093 : ∀ ω, aux_sym_8539 ω = h_step_41208 (aux_sym_2741 ω) → h_step_8304 ω = h_step_41208 (aux_sym_2741 ω) → E₀ ω = aux_sym_6518 (T₀ ω) → h_step_11010 ω = aux_sym_6518 (T₀ ω) →
        E₁ ω = κ₁ (T₁ ω) → h_step_38218 ω = κ₁ (T₁ ω) → ∀ β, E'' β ω = E β ω := by
      intro ω h1 h2 h3 h4 h5 aux_sym_10106 β
      rcases β with _ | a | b
      · rw [h_step_2949, h2, ← h1, aux_sym_10106, ← h5, h_step_54773, h_step_20940]
        ring
      · rw [h_step_4308, h4, ← h3, h_step_35869]
      · rw [aux_sym_4735, aux_sym_10106, ← h5, h_step_20940]
    have h_step_45126 : ∀ ω, (∀ β, E'' β ω = E β ω) → zmodDef_11 E none (some (.inr j)) s α ω =
        zmodDef_11 E'' none (some (.inr j)) s α ω := by
      intro ω h
      simp only [zmodDef_11, Function.update_apply]
      split_ifs <;> simp only [h]
    calc aux_sym_297 (fun ω => zmodDef_11 E none (some (.inr j)) s α ω ≠ zmodDef_11 E'' none (some (.inr j)) s α ω)
        ≤ aux_sym_297 (fun ω => aux_sym_8539 ω ≠ h_step_41208 (aux_sym_2741 ω) ∨ h_step_8304 ω ≠ h_step_41208 (aux_sym_2741 ω) ∨ E₀ ω ≠ aux_sym_6518 (T₀ ω) ∨
            h_step_11010 ω ≠ aux_sym_6518 (T₀ ω) ∨ E₁ ω ≠ κ₁ (T₁ ω) ∨ h_step_38218 ω ≠ κ₁ (T₁ ω)) :=
          aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 fun ω h => by
            by_contra hc
            simp only [not_or, not_not] at hc
            exact h (h_step_45126 ω (h_step_43093 ω hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2))
      _ ≤ 3 * τ + (3 * τ + (Fintype.card σ₀ * τ + (Fintype.card σ₀ * τ +
            (Fintype.card σ₁ * τ + Fintype.card σ₁ * τ)))) := by
          refine le_trans (aux_sym_6598 _ _) (add_le_add h_step_44041 (le_trans (aux_sym_6598 _ _) (add_le_add hpL
            (le_trans (aux_sym_6598 _ _) (add_le_add h_step_13602 (le_trans (aux_sym_6598 _ _) (add_le_add hp₀
              (le_trans (aux_sym_6598 _ _) (add_le_add hτ₁ hp₁)))))))))
      _ ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ := by
          rw [Fintype.card_option, Fintype.card_sum]
          push_cast
          have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card σ₀)) h_step_31128
          have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card σ₁)) h_step_31128
          nlinarith
  · simp only [aux_sym_4735]
    exact hf₁
  · simp only [aux_sym_4735]
    exact hb₁
  · simp only [h_step_2030, h_step_4308]
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have a := h_step_29554 ω ω' (by simp only [aux_sym_352, h1, h2])
    have b := hf₀ ω ω' (by simp only [aux_sym_352, h3, h4])
    simp only [aux_sym_352, Prod.mk.injEq] at a b
    simp only [Prod.mk.injEq]
    exact ⟨a.1, a.2, b.1, b.2⟩
  · simp only [h_step_2030, h_step_4308]
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have a := hbL ω ω' (by simp only [aux_sym_352, h1, h2])
    have b := hb₀ ω ω' (by simp only [aux_sym_352, h3, h4])
    simp only [aux_sym_352, Prod.mk.injEq] at a b
    simp only [Prod.mk.injEq]
    exact ⟨a.1, a.2, b.1, b.2⟩

end aux_sym_9833
