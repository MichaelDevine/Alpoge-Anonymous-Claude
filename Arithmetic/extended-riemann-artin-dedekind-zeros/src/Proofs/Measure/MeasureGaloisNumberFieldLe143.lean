module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.General.AuxModule153
public import Proofs.Measure.MeasureGaloisNumberField5
public import Proofs.Galois.GaloisNumberFieldSubmoduleEq
public import Proofs.NumberField.NumberFieldNnrealLe3
public import Proofs.Measure.MeasureGaloisNumberField217
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureGaloisNumberFieldLe241
public import Proofs.Measure.MeasurableMeasureGalois6
public import Proofs.Measure.MeasureGaloisNumberFieldLe247
public import Proofs.Measure.MeasureGaloisNumberField157
public import Proofs.Measure.MeasureGaloisNumberFieldEq28
public import Proofs.Measure.MeasureGaloisNumberFieldLe141

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs1539
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem aux_sym_314 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → AuxNs2220 L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.AuxNs232 m r₁ F → E.AuxNs232 m r₂ F' → E.algHomDef_125 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.AuxNs421 m (r₁ + r₂) Q →
      E.AuxNs421 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.AuxNs421 m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, aux_sym_7570 E.w E.sc m (q z)) → E.auxDef_4480 X → j₁ < E.aux_sym_7328 → j₂ < E.aux_sym_7328 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q X)) (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q (Function.update X x (E.w.auxDef_6287 1 (X x) fun o => (1 : 𝓞 L) * E.w.algHomDef_175 1 (X y) o)))) ≤
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q X)) (E.S.aux_sym_27 (E.finsetDef_88 (auxDef_211 (fun z => E.aux_sym_205 (F' (t z).2)) x y) q X)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, hC⟩ := MeasureGaloisNs158.aux_sym_216 (L := L) κ k
  obtain ⟨c₂, h_step_51366⟩ := aux_le_lem_10346 (L := L) hH k'
  obtain ⟨c₄, hA⟩ := AuxNs6805.aux_lem_21933 (L := L)
  refine ⟨max (max c₁ c₂) c₄, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hι hm1 h_step_38147 hmn hr hch h_step_21128 _ hxy htx h_step_40749 hle hQ
    hS hS2 aux_sym_2784 h_step_14307 hqz hadm aux_sym_5952 _ _ _ h_step_28428 _
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono ((le_max_left _ _).trans (le_max_left _ _))
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono ((le_max_right _ _).trans (le_max_left _ _))
  have h_step_27359 : E.AuxNs149 c₄ := hE.mono (le_max_right _ _)
  obtain ⟨e, rfl⟩ := hQ
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have hyx : y ≠ x := hxy.symm
  have hP : 1 < E.P := by
    have := E.aux_sym_10850
    show 1 < (E.p.1.P : ℕ)
    omega
  have aux_sym_8919 : r₁ + r₂ ≤ e := by
    by_contra hc
    push_neg at hc
    have h1 : E.P ^ e < E.P ^ (r₁ + r₂) := Nat.pow_lt_pow_right hP hc
    have h2 : E.P ^ (r₁ + r₂) ≤ E.P ^ (r₁ + r₂) * E.Υ ^ 2 :=
      Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)
    exact lt_irrefl _ (lt_of_lt_of_le h1 (h2.trans hS.2.1))
  have h_step_13954 : ∀ l, l ≤ r₁ → E.AuxNs423 m l (F l) := fun l hl =>
    ⟨F, ⟨hch.1, fun i' hi' => hch.2.1 i' (by omega), fun i' hi' => hch.2.2 i' (by omega)⟩, rfl⟩
  have h_step_49544 : ∀ l, l ≤ r₂ → E.AuxNs423 m l (F' l) := fun l hl =>
    ⟨F', ⟨h_step_21128.1, fun i' hi' => h_step_21128.2.1 i' (by omega), fun i' hi' => h_step_21128.2.2 i' (by omega)⟩, rfl⟩
  have h_step_50022 : ∀ l, l ≤ r₁ → E.AuxNs2658 m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.aux_sym_205 (F l)) := fun l hl =>
    AuxNs2658.mono le_rfl (by omega) le_rfl (h_step_51366 E h_step_26162 m l (F l) hm1 h_step_38147 hmn
      ((Nat.cast_le.2 (by omega : l ≤ r₁ + r₂)).trans hr) (h_step_13954 l hl))
  have h_step_40468 : ∀ l, l ≤ r₂ → E.AuxNs2658 m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.aux_sym_205 (F' l)) := fun l hl =>
    AuxNs2658.mono le_rfl (by omega) le_rfl (h_step_51366 E h_step_26162 m l (F' l) hm1 h_step_38147 hmn
      ((Nat.cast_le.2 (by omega : l ≤ r₁ + r₂)).trans hr) (h_step_49544 l hl))
  have h_step_7831 : ∀ l, l ≤ r₁ → ∀ n, aux_sym_7570 E.w E.sc m n → E.AuxNs2627 m (E.aux_sym_205 (F l)) n := fun l hl n hn =>
    ⟨hm1, hmn, h_step_38147, AuxNs1137.aux_lem_30752 E (h_step_13954 l hl), hn⟩
  have h_step_1472 : ∀ l, l ≤ r₂ → ∀ n, aux_sym_7570 E.w E.sc m n → E.AuxNs2627 m (E.aux_sym_205 (F' l)) n := fun l hl n hn =>
    ⟨hm1, hmn, h_step_38147, AuxNs1137.aux_lem_30752 E (h_step_49544 l hl), hn⟩
  have hAx : aux_sym_7570 E.w E.sc m (E.P ^ e * E.Υ ^ 2) := by
    rw [← h_step_14307]
    exact hadm x
  have h_step_43492 : aux_sym_7570 E.w E.sc m (E.P ^ e) := by
    rw [← hqz y hyx]
    exact hadm y
  have h_step_15700 : ∀ z : auxDef_2800 x y, aux_sym_7570 E.w E.sc m (E.P ^ e) := fun z => by
    rw [← hqz z.1 z.2.1]
    exact hadm z.1
  have aux_sym_9466 : aux_sym_7570 E.w E.sc m (E.P ^ e * E.Υ ^ 4) := hA E h_step_27359 m (r₁ + r₂) _ hm1 h_step_38147 hmn hr aux_sym_2784
  have h_step_18898 : ∀ z, E.AuxNs2627 m (E.aux_sym_205 (F (t z).1)) (q z) := fun z => h_step_7831 _ (hle z).1 _ (hadm z)
  have h_step_8778 : ∀ z, E.AuxNs2627 m (E.aux_sym_205 (F' (t z).2)) (q z) := fun z => h_step_1472 _ (hle z).2 _ (hadm z)
  have h_step_29114 : ∀ z, E.AuxNs2627 m (auxDef_211 (fun z => E.aux_sym_205 (F' (t z).2)) x y z) (q z) := by
    intro z
    simp only [auxDef_211]
    split_ifs
    · exact h_step_1472 _ (hle y).2 _ (hadm z)
    · exact h_step_1472 _ (hle x).2 _ (hadm z)
    · exact h_step_1472 _ (hle z).2 _ (hadm z)
  have aux_sym_6793 := MeasureGaloisNs133.aux_eq_lem_3579 E hxy (fun z => E.aux_sym_205 (F (t z).1)) m q X h_step_14307 hqz aux_sym_5952 h_step_18898
  have aux_sym_4295 := AuxNs2857.aux_lem_10468 E hxy (fun z => E.aux_sym_205 (F' (t z).2)) m q X
    (Function.update X x (E.w.auxDef_6287 1 (X x) fun o => (1 : 𝓞 L) * E.w.algHomDef_175 1 (X y) o)) h_step_14307 hqz aux_sym_5952 h_step_8778
    (by
      rw [Function.update_self]
      exact AuxNs2857.aux_eq_lem_13283 E (X x) (X y))
    (fun z hz => Function.update_of_ne hz _ _)
  have h_step_3251 := MeasureGaloisNs133.aux_eq_lem_3579 E hxy (auxDef_211 (fun z => E.aux_sym_205 (F' (t z).2)) x y) m q X h_step_14307 hqz aux_sym_5952
    h_step_29114
  have hsx : auxDef_211 (fun z => E.aux_sym_205 (F' (t z).2)) x y x = E.aux_sym_205 (F' (t y).2) := by simp [auxDef_211]
  have hsy : auxDef_211 (fun z => E.aux_sym_205 (F' (t z).2)) x y y = E.aux_sym_205 (F' (t x).2) := by simp [auxDef_211, hyx]
  have aux_sym_2965 : (fun z : auxDef_2800 x y => auxDef_211 (fun z => E.aux_sym_205 (F' (t z).2)) x y z.1) =
      fun z => E.aux_sym_205 (F' (t z.1).2) := by
    funext z
    simp [auxDef_211, z.2.1, z.2.2]
  rw [hsx, hsy, aux_sym_2965] at h_step_3251
  rw [aux_sym_6793, aux_sym_4295, h_step_3251]
  beta_reduce
  have hax : (t x).2 = j + 1 := by rw [htx]
  have hay : (t y).2 = j := by rw [h_step_40749]
  have hs : ∀ τ₀ k₀ μ, E.aux_sym_205 (F' (t y).2) τ₀ k₀ μ ≤ E.aux_sym_205 (F' (t x).2) τ₀ k₀ μ := by
    rw [hax, hay]
    exact fun τ₀ k₀ μ => AuxNs2857.aux_lem_19382 E (fun τ₁ j₃ => by
      rw [h_step_28428]
      by_cases h1 : τ₁ = τ'
      · subst h1
        simp only [Function.update_self, Function.update_apply]
        split_ifs with h2 <;> (try subst h2) <;> omega
      · rw [Function.update_of_ne h1]) τ₀ k₀ μ
  have hfin := hC E h_step_20940 m (r₁ + r₂) e (E.aux_sym_205 (F (t x).1)) (E.aux_sym_205 (F (t y).1)) (E.aux_sym_205 (F' (t x).2))
    (E.aux_sym_205 (F' (t y).2)) (fun z => E.aux_sym_205 (F (t z.1).1)) (fun z => E.aux_sym_205 (F' (t z.1).2)) (AuxNs2857.auxDef_13164 h_step_14307 (X x))
    (AuxNs2857.auxDef_13164 (hqz y hxy.symm) (X y)) (fun z => AuxNs2857.auxDef_13164 (hqz z.1 z.2.1) (X z.1))
    (le_trans (Nat.cast_le.2 (Fintype.card_le_of_injective _ Subtype.val_injective)) hι) hr aux_sym_8919 hs
    (h_step_7831 _ (hle x).1 _ hAx) (h_step_7831 _ (hle y).1 _ h_step_43492) (h_step_7831 _ (hle y).1 _ aux_sym_9466)
    (h_step_1472 _ (hle y).2 _ h_step_43492) (h_step_1472 _ (hle y).2 _ hAx) (h_step_1472 _ (hle x).2 _ h_step_43492)
    (h_step_1472 _ (hle x).2 _ hAx) (h_step_1472 _ (hle x).2 _ aux_sym_9466)
    (fun z => h_step_7831 _ (hle z.1).1 _ (h_step_15700 z)) (fun z => h_step_1472 _ (hle z.1).2 _ (h_step_15700 z))
    (h_step_50022 _ (hle x).1) (h_step_50022 _ (hle y).1) (h_step_40468 _ (hle y).2) (h_step_40468 _ (hle x).2)
    (fun z => h_step_50022 _ (hle z.1).1) (fun z => h_step_40468 _ (hle z.1).2) hS hS2 aux_sym_2784
    (AuxNs2857.aux_lem_9246 E hxy q X h_step_14307 hqz aux_sym_5952)
  exact hfin

end aux_sym_10207.AuxNs3964.AuxNs1539

end
