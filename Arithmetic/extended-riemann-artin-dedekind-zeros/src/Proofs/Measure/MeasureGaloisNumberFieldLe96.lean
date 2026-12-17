module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.General.AuxModule153
public import Proofs.Measure.MeasureGaloisNumberField5
public import Proofs.Galois.GaloisNumberFieldSubmoduleEq
public import Proofs.NumberField.NumberFieldNnrealLe3
public import Proofs.Measure.MeasureGaloisNumberField217
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.NumberField.NumberFieldIdealRingHomLe
public import Proofs.Galois.GaloisNumberFieldAlgHomEq11

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs4411
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem aux_lem_11 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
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
    ∃ b b' : ℕ,
      (∀ a : 𝓞 L, ∃ s : aux_sym_7243 E.p.1.P,
        s ^ ((E.p.1.P : ℕ) ^ b) = E.p.1.ι (τ • a) ∧ s ^ ((E.p.1.P : ℕ) ^ b') = E.p.1.ι (τ' • a)) ∧
      max (((E.p.1.P : ℕ) : ℝ) ^ b * (E.expDef_32 j₁ * Real.exp E.auxDef_5233)) (((E.p.1.P : ℕ) : ℝ) ^ b' * (E.expDef_32 j₂ * Real.exp E.auxDef_5233)) ≤
        (Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) : ℝ) / 2 * min (((E.p.1.P : ℕ) : ℝ) ^ b * E.expDef_32 j₁) (((E.p.1.P : ℕ) : ℝ) ^ b' * E.expDef_32 j₂) ∧
      (((E.p.1.P : ℕ) : ℝ) ^ b * (E.expDef_32 j₁ * Real.exp E.auxDef_5233) ≤ Real.exp (-E.g.η) * (((E.p.1.P : ℕ) : ℝ) ^ b' * E.expDef_32 j₂) ∨
        ((E.p.1.P : ℕ) : ℝ) ^ b' * (E.expDef_32 j₂ * Real.exp E.auxDef_5233) ≤ Real.exp (-E.g.η) * (((E.p.1.P : ℕ) : ℝ) ^ b * E.expDef_32 j₁)) ∧
      ((E.p.1.P : ℕ) : ℝ) ^ b ≤ E.Z ^ 3 ∧ ((E.p.1.P : ℕ) : ℝ) ^ b' ≤ E.Z ^ 3 ∧
      E.expDef_32 j₁ * Real.exp E.auxDef_5233 ≤ E.g.β * E.Z ^ 2 ∧ E.expDef_32 j₂ * Real.exp E.auxDef_5233 ≤ E.g.β * E.Z ^ 2 ∧
      0 ≤ E.g.β ∧ 0 < E.g.η ∧ E.g.η⁻¹ ≤ E.Z ∧ E.g.η ≤ 1 := by
  intro κ
  refine ⟨0, ?_⟩
  intro E _ ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ _ _ _ _ _ hC hC' h_step_41830 _ htx _ ht _ _ _ _ _ _ _ _
    hj₁ hj₂ hF hF' aux_sym_5181
  obtain ⟨f, hf1, h_step_20491⟩ := ring_hom_card_le_lem E.p.1
  have hnorm : Ideal.absNorm E.p.1.aux_decl_50 = E.P ^ f := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact h_step_20491
  obtain ⟨h_step_34781, h_step_9062⟩ := AuxNs3964.card_le_of_ideal_lem_2 E f hnorm
  obtain ⟨c', hc'⟩ := AuxNs3964.eq_of_ring_hom_alg_hom_lem_12 E τ τ' aux_sym_5181
  have hi : i + 1 ≤ r₁ := by have := (ht x).1; rw [htx] at this; exact this
  have hj : j + 1 ≤ r₂ := by have := (ht x).2; rw [htx] at this; exact this
  have hpos₁ : F r₁ τ j₁ ≠ 0 := by
    have h1 : F (i + 1) τ j₁ = F i τ j₁ + 1 := by rw [hF, Function.update_self, Function.update_self]
    have := aux_le_lem_7169 E hC τ j₁ (i + 1) r₁ hi le_rfl
    omega
  have hpos₂ : F' r₂ τ' j₂ ≠ 0 := by
    have h1 : F' (j + 1) τ' j₂ = F' j τ' j₂ + 1 := by rw [hF', Function.update_self, Function.update_self]
    have := aux_le_lem_7169 E hC' τ' j₂ (j + 1) r₂ hj le_rfl
    omega
  have aux_sym_8036 : ¬ ((f * E.m₁ : ℕ) : ℤ) ∣ (j₁ : ℤ) - j₂ - c' * E.m₁ := by
    intro hd
    exact h_step_41830 (τ, j₁) (τ', j₂) hj₁ hj₂ hpos₁ hpos₂ (by rw [hc']; exact aux_eq_lem_11264 E h_step_34781 τ c' j₁ j₂ hj₁ hj₂ hd)
  have h_step_25930 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.aux_sym_10850
  have h_step_5230 : (0 : ℝ) < ((E.p.1.P : ℕ) : ℝ) := by linarith
  have hP1 : (1 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by linarith
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith [E.aux_sym_5516]
  have hη := E.g.fld_2681
  have hβ := E.g.fld_2271
  have hN₁ : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.fld_1473
  have hm₁ : (1 : ℝ) ≤ E.m₁ := by exact_mod_cast E.fld_423
  have h_step_660 : Real.log ((E.p.1.P : ℕ) : ℝ) = E.N₁ * E.m₁ * E.g.η := E.aux_sym_5647.symm
  have h_step_21302 : ∀ n : ℕ, ((E.p.1.P : ℕ) : ℝ) ^ n = Real.exp (n * (E.N₁ * E.m₁ * E.g.η)) := by
    intro n; rw [← h_step_660, Real.exp_nat_mul, Real.exp_log h_step_5230]
  have h_step_11496 : (E.g.K : ℝ) = E.N₁ * E.aux_sym_7328 := by exact_mod_cast E.aux_sym_8422
  have hK : Real.exp (E.N₁ * E.aux_sym_7328 * E.g.η) ≤ E.Z := by have := E.aux_sym_4968; rwa [h_step_11496] at this
  have hPf : ((E.p.1.P : ℕ) : ℝ) ^ f ≤ E.Z := le_trans (pow_le_pow_right₀ hP1 h_step_9062) E.pow_le
  have hPK : ((E.p.1.P : ℕ) : ℝ) ^ (E.aux_sym_7328 / E.m₁) ≤ E.Z := by
    rw [h_step_21302]
    refine le_trans (Real.exp_le_exp.2 ?_) hK
    have h0 : ((E.aux_sym_7328 / E.m₁ : ℕ) : ℝ) * E.m₁ ≤ E.aux_sym_7328 := by exact_mod_cast Nat.div_mul_le_self _ _
    have h := mul_le_mul_of_nonneg_right h0 (le_of_lt (mul_pos (by linarith : (0 : ℝ) < E.N₁) hη))
    calc ((E.aux_sym_7328 / E.m₁ : ℕ) : ℝ) * (E.N₁ * E.m₁ * E.g.η) = ((E.aux_sym_7328 / E.m₁ : ℕ) : ℝ) * E.m₁ * (E.N₁ * E.g.η) := by ring
      _ ≤ E.aux_sym_7328 * (E.N₁ * E.g.η) := h
      _ = E.N₁ * E.aux_sym_7328 * E.g.η := by ring
  obtain ⟨b, b', h_step_51704, hD0, aux_sym_8433, hb, hb'⟩ := NumberFieldNnrealNs.aux_le_lem_3884 (E.p.1.P : ℕ) E.m₁ f E.aux_sym_7328 c' j₁ j₂ E.Z
    (by have := E.aux_sym_10850; omega) hf1 E.fld_423 hj₁ hj₂ hPf hPK aux_sym_8036
  have h_step_16950 : Real.log 4 + 1 / 25 ≤ Real.log 5 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    rw [Real.log_div (by norm_num) (by norm_num)] at h
    norm_num at h
    linarith
  have h_step_25706 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have h_step_11388 := Real.log_two_gt_d9
  have h_step_15892 : Real.log 5 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_le_log (by norm_num) h_step_25930
  have hfR : (1 : ℝ) ≤ f := by exact_mod_cast hf1
  have h_step_28357 : Real.log 5 ≤ f * (E.N₁ * E.m₁ * E.g.η) := by
    rw [← h_step_660]
    have := mul_le_mul_of_nonneg_right hfR (le_trans (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)) h_step_15892)
    linarith
  have h_step_64 : E.auxDef_5233 + E.g.η = E.N₁ * E.g.η := by unfold AuxNs3964.auxDef_5233; ring
  have h_step_47239 : E.auxDef_5233 ≤ 1 / 50 := by linarith [E.fld_1624]
  have h_step_31557 : (Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) : ℝ) = Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) := by
    rw [h_step_20491]; push_cast; rw [h_step_21302]
  have aux_sym_8976 : ∀ n aux_sym_4775 : ℕ, ((E.p.1.P : ℕ) : ℝ) ^ n * E.expDef_32 aux_sym_4775 =
      E.g.β * Real.exp (E.N₁ * E.g.η * ((aux_sym_4775 + n * E.m₁ : ℕ) : ℝ)) := by
    intro n aux_sym_4775
    rw [h_step_21302, AuxNs3964.expDef_32, mul_left_comm, ← Real.exp_add]
    congr 2
    push_cast; ring
  have key : ∀ X Y : ℝ, X - Y ≤ f * (E.N₁ * E.m₁ * E.g.η) / 2 →
      E.g.β * Real.exp X * Real.exp E.auxDef_5233 ≤
        Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) / 2 * (E.g.β * Real.exp Y) := by
    intro X Y hXY
    have h2 : Real.exp X * Real.exp E.auxDef_5233 * 2 ≤ Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) * Real.exp Y := by
      rw [← Real.exp_add, ← Real.exp_add]
      calc Real.exp (X + E.auxDef_5233) * 2 = Real.exp (X + E.auxDef_5233 + Real.log 2) := by
            rw [Real.exp_add (X + E.auxDef_5233), Real.exp_log (by norm_num)]
        _ ≤ Real.exp (f * (E.N₁ * E.m₁ * E.g.η) + Y) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp X * Real.exp E.auxDef_5233 ≤ Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) / 2 * Real.exp Y := by
      linarith
    calc E.g.β * Real.exp X * Real.exp E.auxDef_5233 = E.g.β * (Real.exp X * Real.exp E.auxDef_5233) := by ring
      _ ≤ E.g.β * (Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) / 2 * Real.exp Y) :=
          mul_le_mul_of_nonneg_left h3 hβ.le
      _ = _ := by ring
  have aux_sym_4295 : ∀ X Y : ℝ, X + E.auxDef_5233 ≤ -E.g.η + Y →
      E.g.β * Real.exp X * Real.exp E.auxDef_5233 ≤ Real.exp (-E.g.η) * (E.g.β * Real.exp Y) := by
    intro X Y hXY
    have h3 : Real.exp X * Real.exp E.auxDef_5233 ≤ Real.exp (-E.g.η) * Real.exp Y := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 hXY
    calc E.g.β * Real.exp X * Real.exp E.auxDef_5233 = E.g.β * (Real.exp X * Real.exp E.auxDef_5233) := by ring
      _ ≤ E.g.β * (Real.exp (-E.g.η) * Real.exp Y) := mul_le_mul_of_nonneg_left h3 hβ.le
      _ = _ := by ring
  have h_step_3064 : 2 * |((j₁ + b * E.m₁ : ℕ) : ℝ) - ((j₂ + b' * E.m₁ : ℕ) : ℝ)| ≤ (f : ℝ) * E.m₁ := by
    have := aux_sym_8433; push_cast at this ⊢; exact_mod_cast this
  obtain ⟨hlo, hhi⟩ := abs_le.1 (show |((j₁ + b * E.m₁ : ℕ) : ℝ) - ((j₂ + b' * E.m₁ : ℕ) : ℝ)| ≤ f * E.m₁ / 2 by
    linarith)
  have ha : 0 ≤ (E.N₁ : ℝ) * E.g.η := by positivity
  have aux_sym_1538 : E.N₁ * E.g.η * ((j₁ + b * E.m₁ : ℕ) : ℝ) - E.N₁ * E.g.η * ((j₂ + b' * E.m₁ : ℕ) : ℝ) ≤
      f * (E.N₁ * E.m₁ * E.g.η) / 2 := by
    linarith [mul_le_mul_of_nonneg_left hhi ha]
  have aux_sym_5488 : E.N₁ * E.g.η * ((j₂ + b' * E.m₁ : ℕ) : ℝ) - E.N₁ * E.g.η * ((j₁ + b * E.m₁ : ℕ) : ℝ) ≤
      f * (E.N₁ * E.m₁ * E.g.η) / 2 := by
    linarith [mul_le_mul_of_nonneg_left hlo ha]
  have hF0 : 0 ≤ f * (E.N₁ * E.m₁ * E.g.η) / 2 := by positivity
  have h_step_39851 : ∀ aux_sym_4775 : ℕ, aux_sym_4775 < E.aux_sym_7328 → E.expDef_32 aux_sym_4775 * Real.exp E.auxDef_5233 ≤ E.g.β * E.Z ^ 2 := by
    intro aux_sym_4775 h_step_34372
    have hjj' : (aux_sym_4775 : ℝ) + 1 ≤ E.aux_sym_7328 := by exact_mod_cast h_step_34372
    unfold AuxNs3964.expDef_32
    rw [mul_assoc, ← Real.exp_add]
    have hle : Real.exp (aux_sym_4775 * E.N₁ * E.g.η + E.auxDef_5233) ≤ E.Z := by
      refine le_trans (Real.exp_le_exp.2 ?_) hK
      have := mul_le_mul_of_nonneg_right hjj' ha
      unfold AuxNs3964.auxDef_5233
      linarith
    have h_step_29256 : E.Z ≤ E.Z ^ 2 := le_self_pow₀ aux_sym_1266 (by norm_num)
    exact mul_le_mul_of_nonneg_left (le_trans hle h_step_29256) hβ.le
  refine ⟨b, b', ?_, ?_, ?_, hb, hb', h_step_39851 j₁ hj₁, h_step_39851 j₂ hj₂, hβ.le, hη, ?_, by linarith [E.g.fld_1681]⟩
  · intro a
    have hle : b ≤ f * (b + 1) := le_trans (Nat.le_succ b) (Nat.le_mul_of_pos_left (b + 1) hf1)
    refine ⟨E.p.1.ι (τ • a) ^ ((E.p.1.P : ℕ) ^ (f * (b + 1) - b)), ?_, ?_⟩
    · rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hle]
      rw [aux_eq_lem_6775 E h_step_34781 hf1 (τ • a) (e₁ := f * (b + 1)) (e₂ := 0) ⟨-((b : ℤ) + 1), by push_cast; ring⟩,
        pow_zero, pow_one]
    · rw [← pow_mul, ← pow_add, hc', mul_smul, aux_eq_lem_7121]
      refine aux_eq_lem_6775 E h_step_34781 hf1 (τ • a) ?_
      have h := (Int.ModEq.dvd h_step_51704).sub (dvd_mul_right (f : ℤ) ((b : ℤ) + 1))
      convert h using 1
      push_cast [Nat.cast_sub hle]
      ring
  · rw [← mul_assoc, ← mul_assoc, aux_sym_8976, aux_sym_8976, h_step_31557, mul_min_of_nonneg _ _ (by positivity)]
    refine max_le (le_min (key _ _ (by linarith)) (key _ _ aux_sym_1538)) (le_min (key _ _ aux_sym_5488) (key _ _ (by linarith)))
  · have e1 : ((E.p.1.P : ℕ) : ℝ) ^ b * (E.expDef_32 j₁ * Real.exp E.auxDef_5233) =
        E.g.β * Real.exp (E.N₁ * E.g.η * ((j₁ + b * E.m₁ : ℕ) : ℝ)) * Real.exp E.auxDef_5233 := by
      rw [← mul_assoc, aux_sym_8976]
    have e2 : ((E.p.1.P : ℕ) : ℝ) ^ b' * (E.expDef_32 j₂ * Real.exp E.auxDef_5233) =
        E.g.β * Real.exp (E.N₁ * E.g.η * ((j₂ + b' * E.m₁ : ℕ) : ℝ)) * Real.exp E.auxDef_5233 := by
      rw [← mul_assoc, aux_sym_8976]
    rw [e1, e2, aux_sym_8976 b j₁, aux_sym_8976 b' j₂]
    have hne' : ((j₁ + b * E.m₁ : ℕ) : ℝ) ≠ ((j₂ + b' * E.m₁ : ℕ) : ℝ) := by
      intro h
      have h' : ((j₁ + b * E.m₁ : ℕ) : ℤ) = ((j₂ + b' * E.m₁ : ℕ) : ℤ) := by exact_mod_cast h
      rw [h', sub_self, abs_zero] at hD0
      exact lt_irrefl _ hD0
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · left
      apply aux_sym_4295
      have h1 : ((j₁ + b * E.m₁ : ℕ) : ℝ) + 1 ≤ ((j₂ + b' * E.m₁ : ℕ) : ℝ) := by
        have : j₁ + b * E.m₁ < j₂ + b' * E.m₁ := by exact_mod_cast hlt
        exact_mod_cast this
      linarith [mul_le_mul_of_nonneg_left h1 ha]
    · right
      apply aux_sym_4295
      have h1 : ((j₂ + b' * E.m₁ : ℕ) : ℝ) + 1 ≤ ((j₁ + b * E.m₁ : ℕ) : ℝ) := by
        have : j₂ + b' * E.m₁ < j₁ + b * E.m₁ := by exact_mod_cast hlt
        exact_mod_cast this
      linarith [mul_le_mul_of_nonneg_left h1 ha]
  · have h_step_28299 : 1 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := by linarith
    have h_step_50450 : (E.m₁ : ℝ) ≤ E.aux_sym_7328 := by exact_mod_cast E.fld_2823
    have h1 : 1 ≤ E.N₁ * E.aux_sym_7328 * E.g.η := by
      rw [h_step_660] at h_step_28299
      linarith [mul_le_mul_of_nonneg_right h_step_50450 ha]
    calc E.g.η⁻¹ ≤ E.g.η⁻¹ * (E.N₁ * E.aux_sym_7328 * E.g.η) := le_mul_of_one_le_right (inv_nonneg.2 hη.le) h1
      _ = E.N₁ * E.aux_sym_7328 := by field_simp
      _ ≤ E.Z := by rw [← h_step_11496]; exact E.aux_sym_8480

end aux_sym_10207.AuxNs3964.AuxNs4411

end
