module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Galois.GaloisNumberFieldAlgHomLe21
public import Proofs.Galois.GaloisNumberFieldDistLe15
public import Proofs.Galois.GaloisNumberFieldNnrealNeZero
public import Proofs.Measure.MeasureGaloisNumberFieldLe172
public import Proofs.Measure.MeasureGaloisNumberFieldMem2
public import Proofs.Measure.MeasurableMeasureIntegrableEq32
public import Proofs.Measure.MeasureGaloisNumberFieldLe55
public import Proofs.Measure.MeasurableMeasureGalois2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs2216

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisNumberFieldNs125

theorem le_of_alg_hom_lem_52 (E : AuxNs3964 L) {v : AuxNs3964.AuxNs4072 L} {s : ℝ} (hs : 0 < s)
    (aux_sym_6589 : ∀ τ j d, (E.A : ℝ) * v τ j d ≤ s) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (E.A : ℝ) * (E.aux_sym_8338 v τ k μ : ℝ) ≤ s := by
  set v' : AuxNs3964.AuxNs4072 L := fun τ j d => E.A * v τ j d / s.toNNReal with hv'
  have hs' : (0 : ℝ≥0) < s.toNNReal := Real.toNNReal_pos.mpr hs
  have h1 : ∀ τ j d, v' τ j d ≤ 1 := by
    intro τ j d
    rw [hv', div_le_one hs', ← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hs.le]
    exact aux_sym_6589 τ j d
  have h2 : (E.aux_sym_8338 v' τ k μ : ℝ) ≤ 1 := by
    exact_mod_cast AuxNs3964.AuxNs5495.MeasurableMeasureNs74.le_of_alg_hom_lem_28 E h1 τ k μ
  have h3 : (E.aux_sym_8338 v' τ k μ : ℝ) = (E.A : ℝ) / s * (E.aux_sym_8338 v τ k μ : ℝ) := by
    simp only [AuxNs3964.aux_sym_8338, hv']
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.coe_toNNReal _ hs.le]
    ring
  rw [h3] at h2
  calc (E.A : ℝ) * (E.aux_sym_8338 v τ k μ : ℝ) = s * ((E.A : ℝ) / s * (E.aux_sym_8338 v τ k μ : ℝ)) := by
        field_simp
    _ ≤ s * 1 := mul_le_mul_of_nonneg_left h2 hs.le
    _ = s := mul_one s

theorem aux_lem_8200 (E : AuxNs3964 L) {a₀ : ℝ} {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} {M : ℕ} (h0 : ∀ τ u, 0 ≤ f τ u)
    (hM : ∀ τ u, f τ u ≤ M) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : E.flat a₀ f τ j ≤ M := by
  unfold AuxNs3964.flat
  apply Nat.floor_le_of_le
  by_cases aux_sym_8036 : ((fun μ => f τ (Real.log (a₀ / μ))) '' E.aux_sym_3794 j).Nonempty
  · obtain ⟨y, hy⟩ := aux_sym_8036
    have hb : BddBelow ((fun μ => f τ (Real.log (a₀ / μ))) '' E.aux_sym_3794 j) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨μ, _, rfl⟩
      exact h0 _ _
    refine (csInf_le hb hy).trans ?_
    obtain ⟨μ, _, rfl⟩ := hy
    exact hM _ _
  · rw [Set.not_nonempty_iff_eq_empty.mp aux_sym_8036, Real.sInf_empty]
    positivity

theorem eq_zero_of_alg_hom_lem_13 (E : AuxNs3964 L) {a₀ : ℝ} {f g : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (hg0 : ∀ τ u, 0 ≤ g τ u)
    (hd : ∀ τ u, f τ u = 0 ∨ g τ u = 0) (τ : L ≃ₐ[ℚ] L) (j : ℕ) (hf : E.flat a₀ f τ j ≠ 0) :
    E.flat a₀ g τ j = 0 := by
  unfold AuxNs3964.flat at hf ⊢
  have h1 : 1 ≤ sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.aux_sym_3794 j) :=
    Nat.floor_pos.mp (Nat.pos_of_ne_zero hf)
  have aux_sym_8036 : ((fun μ => f τ (Real.log (a₀ / μ))) '' E.aux_sym_3794 j).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty] at h1
    norm_num at h1
  obtain ⟨_, μ₀, hμ₀, rfl⟩ := aux_sym_8036
  have aux_sym_706 : f τ (Real.log (a₀ / μ₀)) ≠ 0 := by
    intro h0
    have hle : sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.aux_sym_3794 j) ≤ f τ (Real.log (a₀ / μ₀)) := by
      by_cases hb : BddBelow ((fun μ => f τ (Real.log (a₀ / μ))) '' E.aux_sym_3794 j)
      · exact csInf_le hb ⟨μ₀, hμ₀, rfl⟩
      · rw [Real.sInf_of_not_bddBelow hb, h0]
    rw [h0] at hle
    linarith
  have hg : g τ (Real.log (a₀ / μ₀)) = 0 := (hd τ _).resolve_left aux_sym_706
  have hb : BddBelow ((fun μ => g τ (Real.log (a₀ / μ))) '' E.aux_sym_3794 j) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨μ, _, rfl⟩
    exact hg0 _ _
  have hle : sInf ((fun μ => g τ (Real.log (a₀ / μ))) '' E.aux_sym_3794 j) ≤ 0 := by
    rw [← hg]
    exact csInf_le hb ⟨μ₀, hμ₀, rfl⟩
  exact Nat.floor_of_nonpos hle

theorem aux_lem_26139 (E : AuxNs3964 L) {m q : ℕ} (h : E.auxDef_6628 m m q) : E.AuxNs421 m (m / 2) q := by
  apply AuxNs3964.aux_lem_6145 (E := E)
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, le_trans ?_ h2, h3⟩
  have hP : 1 ≤ E.P := le_trans (by norm_num) E.aux_sym_10850
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hP (Nat.mul_div_le m 2))


theorem aux_sym_9480 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B} {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ}
    (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105) (hx : 3 ≤ AuxStruct101.x) (p : R.supp) (hp : p ∈ R.aux_sym_4293) :
    1 ≤ AuxStruct101.aux_sym_3042 ∧ (AuxStruct101.aux_sym_3042 : ℝ) ≤ R.Z ∧ (AuxStruct101.I : ℝ) ≤ R.Z ∧ ((p.1.1.P : ℕ) : ℝ) ≤ R.Z ∧ 0 < AuxStruct101.aux_sym_2818 p.1 ∧
      AuxStruct101.aux_sym_2818 p.1 ≤ ((R.L' p).A : ℝ) ∧ (R.L' p).g.β ≤ AuxStruct101.aux_sym_2818 p.1 ∧
      (R.L' p).g.β * ((R.L' p).Z ^ 1)⁻¹ ≤ AuxStruct101.aux_sym_2818 p.1 * AuxStruct101.x ^ (-8 : ℝ) := by
  have hx0 : (0 : ℝ) < AuxStruct101.x := by linarith
  have hx1 : (1 : ℝ) ≤ AuxStruct101.x := by linarith
  have aux_sym_5944 : (100 : ℝ) ≤ R.Z := R.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < R.Z := by linarith
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hq : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_3.two_le
  have aux_sym_2439 : (0 : ℝ) < R.q₀ := by linarith
  have ha : 0 ≤ a := R.fld_404
  have h_step_51894 : (R.q₀ : ℝ) ^ 3 * AuxStruct101.x ^ (8 : ℕ) ≤ R.Z := by
    refine le_trans ?_ R.alg_hom_card_fld
    refine mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega)) ?_ (by positivity) (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have h_step_23563 : AuxStruct101.x ^ (8 : ℕ) ≤ R.Z :=
    le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))) h_step_51894
  have aux_sym_5417 : 0 < Real.log AuxStruct101.x := Real.log_pos (by linarith)
  have h_step_39531 : Real.log AuxStruct101.x ≤ AuxStruct101.x := Real.log_le_self hx0.le
  have hm1 : 1 ≤ AuxStruct101.aux_sym_3042 := Nat.ceil_pos.mpr (by positivity)
  have h_step_53301 : (1 : ℝ) ≤ AuxStruct101.aux_sym_3042 := by exact_mod_cast hm1
  have h_step_38544 : (AuxStruct101.aux_sym_3042 : ℝ) ≤ AuxStruct101.x ^ (8 : ℕ) := by
    have h1 : (AuxStruct101.aux_sym_3042 : ℝ) < AuxStruct101.x * Real.log AuxStruct101.x ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : Real.log AuxStruct101.x ^ 2 ≤ AuxStruct101.x ^ 2 := pow_le_pow_left₀ aux_sym_5417.le h_step_39531 2
    have h3 : AuxStruct101.x * Real.log AuxStruct101.x ^ 2 ≤ AuxStruct101.x * AuxStruct101.x ^ 2 := mul_le_mul_of_nonneg_left h2 hx0.le
    have h5 : (1 : ℝ) ≤ AuxStruct101.x ^ 3 := one_le_pow₀ hx1
    have aux_sym_10106 : (2 : ℝ) ≤ AuxStruct101.x ^ 5 := le_trans (by linarith) (le_self_pow₀ hx1 (by norm_num))
    have h_step_21241 : AuxStruct101.x ^ 3 * 2 ≤ AuxStruct101.x ^ 3 * AuxStruct101.x ^ 5 := mul_le_mul_of_nonneg_left aux_sym_10106 (by positivity)
    have h7 : AuxStruct101.x ^ 8 = AuxStruct101.x ^ 3 * AuxStruct101.x ^ 5 := by ring
    have h_step_256 : AuxStruct101.x * AuxStruct101.x ^ 2 = AuxStruct101.x ^ 3 := by ring
    rw [h7]
    linarith
  have hPc : K₀ < (p.1.1.P : ℕ) := (Finset.mem_filter.mp hp).2
  have h_step_8840 : (p.1.1.P : ℕ) ≤ R.q₀ ^ 2 := by
    rcases (R.mem_supp p.1).mp p.2 with h | h
    · exact h.2
    · exfalso
      have := R.fld_1327
      omega
  have h_step_25930 : (5 : ℝ) ≤ ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (R.pl p.1 p.2).aux_sym_10850
  have hP0 : (0 : ℝ) < ((p.1.1.P : ℕ) : ℝ) := by linarith
  have h_step_9506 : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by
    have : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by exact_mod_cast h_step_8840
    exact this.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hq3 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have hh : 0 < AuxStruct101.h := lt_of_lt_of_le (by positivity) R.fld_2191
  have ha0 : 0 < AuxStruct101.a₀ := mul_pos hh hx0
  have hβ : (R.L' p).g.β = AuxStruct101.a₀ / (R.q₀ : ℝ) ^ 3 := (R.fld_551 p.1 p.2).trans R.β_eq
  have h_step_27993 : AuxStruct101.aux_sym_2818 p.1 = AuxStruct101.aux_sym_3042 * AuxStruct101.a₀ / ((p.1.1.P : ℕ) : ℝ) := rfl
  have h_step_10488 : 0 < AuxStruct101.aux_sym_2818 p.1 := by rw [h_step_27993]; exact div_pos (mul_pos (by linarith) ha0) hP0
  have hqm : (R.q₀ : ℝ) ^ 3 * AuxStruct101.aux_sym_3042 ≤ R.Z :=
    le_trans (mul_le_mul_of_nonneg_left h_step_38544 (by positivity)) h_step_51894
  refine ⟨hm1, ?_, ?_, ?_, h_step_10488, ?_, ?_, ?_⟩
  · linarith [le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ AuxStruct101.x ^ (8 : ℕ)) hq3]
  · refine le_trans AuxStruct101.aux_sym_4974 (le_trans ?_ R.alg_hom_card_fld)
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : a ≤ 4 * (a + 30))) ?_
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
  · linarith [le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ 3) (one_le_pow₀ hx1 : (1 : ℝ) ≤ AuxStruct101.x ^ (8 : ℕ))]
  · have hA : ((R.L' p).A : ℝ) = (R.L' p).g.β * R.Z :=
      Real.coe_toNNReal _ (by rw [hβ]; exact mul_nonneg (div_nonneg ha0.le (by positivity)) h_step_1054.le)
    rw [hA, hβ, h_step_27993, div_mul_eq_mul_div, div_le_div_iff₀ hP0 (by positivity)]
    have h1 : AuxStruct101.aux_sym_3042 * AuxStruct101.a₀ * (R.q₀ : ℝ) ^ 3 ≤ AuxStruct101.a₀ * R.Z := by nlinarith
    have h2 : AuxStruct101.a₀ * R.Z ≤ AuxStruct101.a₀ * R.Z * ((p.1.1.P : ℕ) : ℝ) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  · rw [hβ, h_step_27993, div_le_div_iff₀ (by positivity) hP0]
    have h1 : AuxStruct101.a₀ * ((p.1.1.P : ℕ) : ℝ) ≤ AuxStruct101.a₀ * (R.q₀ : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h_step_9506 ha0.le
    have h3 : 0 ≤ AuxStruct101.a₀ * (R.q₀ : ℝ) ^ 3 := by positivity
    linarith [mul_le_mul_of_nonneg_right h_step_53301 h3]
  · have hr : AuxStruct101.x ^ (-8 : ℝ) = (AuxStruct101.x ^ (8 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hx0.le]
      congr 1
      exact_mod_cast Real.rpow_natCast AuxStruct101.x 8
    rw [hr, hβ, h_step_27993, pow_one]
    show AuxStruct101.a₀ / (R.q₀ : ℝ) ^ 3 * R.Z⁻¹ ≤ AuxStruct101.aux_sym_3042 * AuxStruct101.a₀ / ((p.1.1.P : ℕ) : ℝ) * (AuxStruct101.x ^ (8 : ℕ))⁻¹
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ((p.1.1.P : ℕ) : ℝ) * AuxStruct101.x ^ (8 : ℕ) ≤ (R.q₀ : ℝ) ^ 3 * R.Z :=
      mul_le_mul h_step_9506 h_step_23563 (by positivity) (by positivity)
    have h2 : AuxStruct101.a₀ * (((p.1.1.P : ℕ) : ℝ) * AuxStruct101.x ^ (8 : ℕ)) ≤ AuxStruct101.a₀ * ((R.q₀ : ℝ) ^ 3 * R.Z) :=
      mul_le_mul_of_nonneg_left h1 ha0.le
    have h3 : 0 ≤ AuxStruct101.a₀ * ((R.q₀ : ℝ) ^ 3 * R.Z) := by positivity
    nlinarith

end GaloisNumberFieldNs125

theorem sum_le_lem_87 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ v : R.supp → Fin AuxStruct101.I → AuxNs3964.AuxNs4072 L, (∀ p b, (R.L' p).auxDef_13387 AuxStruct101.aux_sym_3042 (AuxStruct101.aux_sym_2818 p.1) (v p b)) →
    ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 →
      ∀ p ∈ R.aux_sym_4293,
        (R.fld_382 p.1).b (R.auxDef_9476 X ⊞₂ R.aux_sym_4146 X aux_sym_7894) ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894)) ≤
            ∑ b, ((R.L' p).A : ℝ) * sumDef_210 AuxStruct101.aux_sym_3042 ((R.L' p).aux_sym_8338 (v p b)) + AuxStruct101.aux_sym_2818 p.1 * R.logCardDef_2 +
              (AuxStruct101.I + 1) * AuxStruct101.aux_sym_2818 p.1 * AuxStruct101.x ^ (-8 : ℝ) ∧
          AuxStruct101.aux_sym_2818 p.1 * R.logCardDef_2 - (AuxStruct101.I + 1) * AuxStruct101.aux_sym_2818 p.1 * AuxStruct101.x ^ (-8 : ℝ) ≤
            (R.fld_382 p.1).b (R.aux_sym_4146 X aux_sym_7894) ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := AuxNs3715.aux_lem_53 (L := L) β₀ A a K₀ Q cH
  obtain ⟨aux_sym_9065, hL⟩ := GaloisNumberFieldNs114.aux_decl_191 hH β₀ A a K₀ Q cH
  obtain ⟨k', aux_sym_6769, hC⟩ := AuxNs3964.finset_sum_ne_zero_lem_3 hH 9 1
  obtain ⟨h_step_24890, hU⟩ := AuxNs3964.aux_le_lem_2430 hH k'
  refine ⟨max (max cF aux_sym_9065) (max aux_sym_6769 h_step_24890), fun h_step_22687 hc aux_sym_10075 aux_sym_1105 c B => ?_⟩
  have hcF : cF ≤ h_step_22687 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have aux_sym_10160 : aux_sym_9065 ≤ h_step_22687 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have h_step_43568 : aux_sym_6769 ≤ h_step_22687 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hcU : h_step_24890 ≤ h_step_22687 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  obtain ⟨x₁, hx₁⟩ := hF h_step_22687 hcF aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₂, hx₂⟩ := hL h_step_22687 aux_sym_10160 aux_sym_10075 aux_sym_1105 c B
  refine ⟨max (max x₁ x₂) 3, fun AuxStruct101 R hx v aux_sym_6589 X aux_sym_7894 h_step_4137 p hp => ?_⟩
  have hx1 : x₁ ≤ AuxStruct101.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ AuxStruct101.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : (3 : ℝ) ≤ AuxStruct101.x := le_trans (le_max_right _ _) hx
  obtain ⟨aux_sym_10493, h_step_9405, -, -, hadm, h_step_29033, h_step_13625, -, -, h_step_49406, hcard, h_step_27513⟩ := hx₁ AuxStruct101 R hx1
  have hflatten := hx₂ AuxStruct101 R hx2 v aux_sym_6589 X aux_sym_7894 h_step_4137 p hp
  obtain ⟨hm1, h_step_38147, h_step_5212, h_step_8033, h_step_27993, hsA, h_step_42946, h_step_1806⟩ := GaloisNumberFieldNs125.aux_sym_9480 R hx3 p hp
  haveI := AuxStruct101.fld_337
  have aux_sym_5944 : (100 : ℝ) ≤ R.Z := R.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ R.Z := by linarith
  have h_step_25930 : 5 ≤ (R.L' p).P := (R.pl p.1 p.2).aux_sym_10850
  have h_step_2954 : 0 < (R.L' p).Υ := pow_pos (by omega) _
  have hmn : AuxStruct101.aux_sym_3042 ≤ (R.L' p).sc.n := by
    show AuxStruct101.aux_sym_3042 ≤ R.sc'.n
    rw [R.n'_eq]
    exact Nat.cast_le.mp (h_step_38147.trans (Nat.le_ceil _))
  have hr : ((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) ≤ (R.L' p).Z ^ 3 :=
    (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (h_step_38147.trans (le_self_pow₀ aux_sym_1266 (by norm_num)))
  have h_step_29836 : R.q' ≤ (R.L' p).top := le_trans (Nat.le_mul_of_pos_right _ h_step_2954) (h_step_13625 p).2.2.1
  have h_step_30448 : Real.log R.q' ≤ 2 * R.Z ^ 6 := by
    have h_step_53183 : (0 : ℝ) < R.q' := by exact_mod_cast NeZero.pos R.q'
    have h1 : Real.log R.q' ≤ Real.log ((R.L' p).top : ℝ) :=
      Real.log_le_log h_step_53183 (by exact_mod_cast h_step_29836)
    have h2 : Real.log ((R.L' p).top : ℝ) = (⌈R.Z ^ 5⌉₊ : ℝ) * Real.log ((R.L' p).P : ℝ) := by
      show Real.log (((R.L' p).P ^ ⌈R.Z ^ 5⌉₊ : ℕ) : ℝ) = _
      push_cast
      rw [Real.log_pow]
    have h3 : (⌈R.Z ^ 5⌉₊ : ℝ) ≤ 2 * R.Z ^ 5 := by
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ R.Z ^ 5)
      have : (1 : ℝ) ≤ R.Z ^ 5 := one_le_pow₀ aux_sym_1266
      linarith
    have hP1 : (1 : ℝ) ≤ ((R.L' p).P : ℝ) := by exact_mod_cast (le_trans (by norm_num) h_step_25930)
    have h4 : Real.log ((R.L' p).P : ℝ) ≤ R.Z := (Real.log_le_self (by positivity)).trans h_step_8033
    have h5 := mul_le_mul h3 h4 (Real.log_nonneg hP1) (by positivity)
    have aux_sym_10106 : 2 * R.Z ^ 5 * R.Z = 2 * R.Z ^ 6 := by ring
    linarith
  have h_step_4337 : AuxStruct101.q * (R.L' p).Υ ≤ (R.L' p).top := by
    have h1 := (h_step_13625 p).2.2.2
    have h2 : Real.exp (R.Z ^ 2) ≤ ((R.L' p).top : ℝ) := by
      show Real.exp (R.Z ^ 2) ≤ (((R.L' p).P ^ ⌈R.Z ^ 5⌉₊ : ℕ) : ℝ)
      push_cast
      have e1 : R.Z ^ 2 ≤ (⌈R.Z ^ 5⌉₊ : ℝ) :=
        (pow_le_pow_right₀ aux_sym_1266 (by norm_num)).trans (Nat.le_ceil _)
      have e2 : Real.exp 1 ≤ ((R.L' p).P : ℝ) := by
        have := Real.exp_one_lt_d9
        have : (5 : ℝ) ≤ ((R.L' p).P : ℝ) := by exact_mod_cast h_step_25930
        linarith
      calc Real.exp (R.Z ^ 2) ≤ Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) := Real.exp_le_exp.mpr e1
        _ = Real.exp 1 ^ ⌈R.Z ^ 5⌉₊ := (Real.exp_one_pow _).symm
        _ ≤ ((R.L' p).P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := pow_le_pow_left₀ (Real.exp_pos 1).le e2 _
    exact_mod_cast h1.trans h2
  have h_step_48179 : (R.L' p).logCardDef_10 (Fin AuxStruct101.I) R.q' ≤ (R.L' p).Z ^ 9 := by
    unfold AuxNs3964.logCardDef_10
    rw [Fintype.card_fin]
    have hd : (Fintype.card (R.L' p).w.D : ℝ) ≤ R.Z := AuxNs3964.AuxNs2764.AuxNs1879.card_le_lem_24 (R.L' p)
    have hlq : 0 ≤ Real.log R.q' := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    have h1 : (AuxStruct101.I : ℝ) * Fintype.card (R.L' p).w.D ≤ R.Z * R.Z :=
      mul_le_mul h_step_5212 hd (by positivity) (by positivity)
    have h2 := mul_le_mul h1 h_step_30448 hlq (by positivity)
    have h3 : R.Z * R.Z * (2 * R.Z ^ 6) = 2 * R.Z ^ 8 := by ring
    have h4 : R.Z ^ 9 = R.Z * R.Z ^ 8 := by ring
    have h5 : 2 * R.Z ^ 8 ≤ R.Z * R.Z ^ 8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    show (AuxStruct101.I : ℝ) * Fintype.card (R.L' p).w.D * Real.log R.q' ≤ R.Z ^ 9
    linarith
  have hframe : (R.L' p).cardDef_121 9 R.auxDef_8728 AuxStruct101.aux_sym_3042 AuxStruct101.q R.q' X aux_sym_7894 := by
    refine ⟨hm1, h_step_38147, h_step_4137, ?_, ?_, ?_, h_step_48179, hadm, h_step_29033, h_step_49406, h_step_4337, (h_step_13625 p).2.2.1⟩
    · rw [Fintype.card_fin]
      exact h_step_5212.trans (le_self_pow₀ aux_sym_1266 (by norm_num))
    · exact hcard.trans (le_self_pow₀ aux_sym_1266 (by norm_num))
    · exact h_step_27513.trans (le_self_pow₀ aux_sym_1266 (by norm_num))
  have h_step_23016 : ∀ b, aux_sym_4209.aux_sym_7508 (R.L' p).g AuxStruct101.aux_sym_3042 ((R.L' p).aux_sym_8338 (v p b)) := fun b => (aux_sym_6589 p b).2.2.2.1
  have h_step_51779 : ∀ b, (R.L' p).AuxNs2658 AuxStruct101.aux_sym_3042 (AuxStruct101.aux_sym_3042 / 2) ((R.L' p).Z ^ k')⁻¹ ((R.L' p).aux_sym_8338 (v p b)) := by
    intro b
    obtain ⟨f, hf1, hf2, h_step_39363⟩ := (aux_sym_6589 p b).2.2.2.2
    exact hU (R.L' p) (AuxNs3964.AuxNs149.mono hcU (R.fld_1504 p.1 p.2)) AuxStruct101.aux_sym_3042 (AuxStruct101.aux_sym_3042 / 2) (v p b) f hm1 h_step_38147 hmn hr
      hf1 (aux_sym_6589 p b).2.2.2.1 hf2 h_step_39363
  have h_step_7818 : ∀ b τ j μ, ((R.L' p).A : ℝ) * ((R.L' p).aux_sym_8338 (v p b) τ j μ : ℝ) ≤ AuxStruct101.aux_sym_2818 p.1 :=
    fun b τ j μ => GaloisNumberFieldNs125.le_of_alg_hom_lem_52 _ h_step_27993 (aux_sym_6589 p b).2.2.1 τ j μ
  have h_step_25555 : ∀ k τ u, 0 ≤ R.S k τ u := fun k τ u => (aux_sym_10493 p (R.auxDef_8728 k)).nonneg ⟨k, rfl⟩ τ u
  have h_step_49971 : ∀ k τ u, R.S k τ u ≤ (AuxStruct101.aux_sym_3042 : ℝ) / 2 := by
    intro k τ u
    have hsum := h_step_9405 p (R.auxDef_8728 k) τ u
    have aux_sym_7472 : k ∈ Finset.univ.filter (fun k' => R.auxDef_8728 k' = R.auxDef_8728 k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hnn : ∀ i : ℕ, ∀ k' ∈ Finset.univ.filter (fun k' => R.auxDef_8728 k' = R.auxDef_8728 k),
        0 ≤ R.S k' ((R.L' p).aux_sym_2504 ^ i * τ) (u + (i : ℝ) * Real.log ((R.L' p).P : ℝ)) :=
      fun i k' hk' => (aux_sym_10493 p (R.auxDef_8728 k)).nonneg ⟨k', (Finset.mem_filter.mp hk').2⟩ _ _
    have h1 := Finset.single_le_sum
      (f := fun k' => R.S k' ((R.L' p).aux_sym_2504 ^ (0 : ℕ) * τ) (u + ((0 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ)))
      (hnn 0) aux_sym_7472
    have h2 := Finset.single_le_sum
      (f := fun i : ℕ => ∑ k' ∈ Finset.univ.filter (fun k' => R.auxDef_8728 k' = R.auxDef_8728 k),
        R.S k' ((R.L' p).aux_sym_2504 ^ i * τ) (u + (i : ℝ) * Real.log ((R.L' p).P : ℝ)))
      (fun i _ => Finset.sum_nonneg (hnn i))
      (Finset.mem_range.mpr (Nat.succ_pos _) : 0 ∈ Finset.range ((R.L' p).aux_sym_7328 + 1))
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero] at h1 h2
    linarith
  have h_step_48416 : ∀ k τ j, (R.L' p).flat AuxStruct101.a₀ (R.S k) τ j ≤ AuxStruct101.aux_sym_3042 := fun k τ j =>
    GaloisNumberFieldNs125.aux_lem_8200 _ (h_step_25555 k)
      (fun τ u => (h_step_49971 k τ u).trans (by linarith [(Nat.cast_nonneg AuxStruct101.aux_sym_3042 : (0 : ℝ) ≤ AuxStruct101.aux_sym_3042)])) τ j
  have hfdisj : ∀ k k', k ≠ k' → R.auxDef_8728 k = R.auxDef_8728 k' → ∀ τ j,
      (R.L' p).flat AuxStruct101.a₀ (R.S k) τ j ≠ 0 → (R.L' p).flat AuxStruct101.a₀ (R.S k') τ j = 0 :=
    fun k k' aux_sym_8036 hb τ j hf => GaloisNumberFieldNs125.eq_zero_of_alg_hom_lem_13 _ (h_step_25555 k')
      (fun τ u => (aux_sym_10493 p (R.auxDef_8728 k)).aux_sym_9193 ⟨k, rfl⟩ ⟨k', hb.symm⟩ τ u
        (fun h => aux_sym_8036 (congrArg Subtype.val h))) τ j hf
  have h_step_2030 := hC (R.L' p) (AuxNs3964.AuxNs149.mono h_step_43568 (R.fld_1504 p.1 p.2)) R.auxDef_8728 AuxStruct101.aux_sym_3042 AuxStruct101.q R.q' X aux_sym_7894 hframe
    (AuxStruct101.aux_sym_3042 / 2) (fun b => (R.L' p).aux_sym_8338 (v p b)) (AuxStruct101.aux_sym_2818 p.1) h_step_23016 h_step_51779
    (GaloisNumberFieldNs125.aux_lem_26139 _ (h_step_13625 p).1) (h_step_13625 p).2.1 hr h_step_7818 hsA h_step_42946
    (fun k => (R.L' p).flat AuxStruct101.a₀ (R.S k)) h_step_48416 hfdisj
  have hI0 : 0 ≤ (AuxStruct101.I : ℝ) * AuxStruct101.aux_sym_2818 p.1 * AuxStruct101.x ^ (-8 : ℝ) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h_step_27993.le) (Real.rpow_nonneg (by linarith) _)
  refine ⟨?_, ?_⟩
  · have aux_sym_6793 : (R.fld_382 p.1).b
        ((haveI := AuxStruct101.fld_337
          aux_sym_4518 Finset.univ fun k => R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q (X k)) ⊞₂
          R.aux_sym_4146 X aux_sym_7894)
        ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894)) ≤
        ∑ b, ((R.L' p).A : ℝ) * sumDef_210 AuxStruct101.aux_sym_3042 ((R.L' p).aux_sym_8338 (v p b)) + AuxStruct101.aux_sym_2818 p.1 * R.logCardDef_2 +
          (R.L' p).g.β * ((R.L' p).Z ^ 1)⁻¹ := h_step_2030.1
    linarith
  · have aux_sym_4295 : AuxStruct101.aux_sym_2818 p.1 * R.logCardDef_2 - (R.L' p).g.β * ((R.L' p).Z ^ 1)⁻¹ ≤
        (R.fld_382 p.1).b (R.aux_sym_4146 X aux_sym_7894) ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894)) := h_step_2030.2
    linarith

end aux_sym_10207.AuxNs2216

end
