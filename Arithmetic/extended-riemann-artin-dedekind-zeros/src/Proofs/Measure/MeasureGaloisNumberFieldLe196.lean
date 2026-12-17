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
public import Proofs.Measure.MeasureGaloisNumberFieldLe277
public import Proofs.Measure.MeasureGaloisNumberField157
public import Proofs.Measure.MeasureGaloisNumberField134

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs4411
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem ring_hom_alg_hom_le_lem_7 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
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
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q (Function.update X x (E.w.auxDef_6287 1 (X x) fun o => (1 : 𝓞 L) * E.w.algHomDef_175 1 (X y) o)))) (E.S.aux_sym_7528 (X x)) ≤ sumDef_210 m (E.aux_sym_205 (F' j)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, hC⟩ := AuxNs2857.card_le_lem_403 (L := L) κ k
  obtain ⟨c₂, h_step_51366⟩ := aux_le_lem_10346 (L := L) hH k'
  obtain ⟨c₃, hN⟩ := aux_sym_3599 (L := L) hH κ 0
  obtain ⟨c₄, hA⟩ := AuxNs6805.aux_lem_21933 (L := L)
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hι hm1 h_step_38147 hmn hr hch h_step_21128 aux_sym_7163 hxy htx h_step_40749 hle hQ
    hS hS2 aux_sym_2784 h_step_14307 hqz hadm aux_sym_5952 hj₁ hj₂ hFi h_step_28428 aux_sym_5181
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono ((le_max_left _ _).trans (le_max_left _ _))
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono ((le_max_right _ _).trans (le_max_left _ _))
  have h_step_29921 : E.AuxNs149 c₃ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have h_step_27359 : E.AuxNs149 c₄ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have h_step_21100 := (hN E h_step_29921 m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hι hm1 h_step_38147 hmn hr hch h_step_21128 aux_sym_7163 hxy htx h_step_40749 hle hQ
    hS hS2 aux_sym_2784 h_step_14307 hqz hadm aux_sym_5952 hj₁ hj₂ hFi h_step_28428 aux_sym_5181).2.2.2.2.1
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
  have hchain : ∀ l, l ≤ r₂ → E.AuxNs423 m l (F' l) := fun l hl =>
    ⟨F', ⟨h_step_21128.1, fun i' hi' => h_step_21128.2.1 i' (by omega), fun i' hi' => h_step_21128.2.2 i' (by omega)⟩, rfl⟩
  have h_step_31698 : ∀ l, l ≤ r₂ → E.AuxNs2658 m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.aux_sym_205 (F' l)) := fun l hl =>
    AuxNs2658.mono le_rfl (by omega) le_rfl (h_step_51366 E h_step_26162 m l (F' l) hm1 h_step_38147 hmn
      ((Nat.cast_le.2 (by omega : l ≤ r₁ + r₂)).trans hr) (hchain l hl))
  have h_step_34073 : ∀ l, l ≤ r₂ → ∀ n, aux_sym_7570 E.w E.sc m n → E.AuxNs2627 m (E.aux_sym_205 (F' l)) n := fun l hl n hn =>
    ⟨hm1, hmn, h_step_38147, AuxNs1137.aux_lem_30752 E (hchain l hl), hn⟩
  have hj1 : j + 1 ≤ r₂ := by
    have := (hle x).2
    rw [htx] at this
    exact this
  have hAx : aux_sym_7570 E.w E.sc m (E.P ^ e * E.Υ ^ 2) := by
    rw [← h_step_14307]
    exact hadm x
  have h_step_43492 : aux_sym_7570 E.w E.sc m (E.P ^ e) := by
    rw [← hqz y hyx]
    exact hadm y
  have aux_sym_9466 : aux_sym_7570 E.w E.sc m (E.P ^ e * E.Υ ^ 4) := hA E h_step_27359 m (r₁ + r₂) _ hm1 h_step_38147 hmn hr aux_sym_2784
  have h_step_12484 : ∀ z, E.AuxNs2627 m (E.aux_sym_205 (F' (t z).2)) (q z) := fun z => h_step_34073 _ (hle z).2 _ (hadm z)
  have key := AuxNs2857.aux_lem_10468 E hxy (fun z => E.aux_sym_205 (F' (t z).2)) m q X
    (Function.update X x (E.w.auxDef_6287 1 (X x) fun o => (1 : 𝓞 L) * E.w.algHomDef_175 1 (X y) o)) h_step_14307 hqz aux_sym_5952 h_step_12484
    (by
      rw [Function.update_self]
      exact AuxNs2857.aux_eq_lem_13283 E (X x) (X y))
    (fun z hz => Function.update_of_ne hz _ _)
  rw [key, AuxNs2857.aux_eq_lem_15650 E h_step_14307 (X x)]
  rw [AuxNs2857.aux_eq_lem_15650 E h_step_14307 (X x)] at h_step_21100
  have hax : (t x).2 = j + 1 := by rw [htx]
  have hay : (t y).2 = j := by rw [h_step_40749]
  simp only [hax, hay]
  have hs : ∀ τ₀ k₀ μ, E.aux_sym_205 (F' j) τ₀ k₀ μ ≤ E.aux_sym_205 (F' (j + 1)) τ₀ k₀ μ := fun τ₀ k₀ μ =>
    AuxNs2857.aux_lem_19382 E (fun τ₁ j₃ => by
      rw [h_step_28428]
      by_cases h1 : τ₁ = τ'
      · subst h1
        simp only [Function.update_self, Function.update_apply]
        split_ifs with h2 <;> (try subst h2) <;> omega
      · rw [Function.update_of_ne h1]) τ₀ k₀ μ
  have hfin := hC E h_step_20940 m (r₁ + r₂) e (E.aux_sym_205 (F' j)) (E.aux_sym_205 (F' (j + 1))) (fun z => E.aux_sym_205 (F' (t z.1).2))
    (AuxNs2857.auxDef_13164 h_step_14307 (X x)) (AuxNs2857.auxDef_13164 (hqz y hxy.symm) (X y))
    (fun z => AuxNs2857.auxDef_13164 (hqz z.1 z.2.1) (X z.1))
    (le_trans (Nat.cast_le.2 (Fintype.card_le_of_injective _ Subtype.val_injective)) hι) hr aux_sym_8919 hs
    (h_step_34073 j (by omega) _ h_step_43492) (h_step_34073 j (by omega) _ hAx) (h_step_34073 (j + 1) hj1 _ hAx) (h_step_34073 (j + 1) hj1 _ aux_sym_9466)
    (fun z => h_step_34073 _ (hle z.1).2 _ (by
      rw [← hqz z.1 z.2.1]
      exact hadm z.1))
    (h_step_31698 j (by omega)) (h_step_31698 (j + 1) hj1) (fun z => h_step_31698 _ (hle z.1).2) hS aux_sym_2784
    (AuxNs2857.aux_lem_9246 E hxy q X h_step_14307 hqz aux_sym_5952) h_step_21100
  convert hfin using 5

end aux_sym_10207.AuxNs3964.AuxNs4411

end
