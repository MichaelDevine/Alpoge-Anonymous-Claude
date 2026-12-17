module

public import Proofs.Measure.MeasureGaloisNumberField64
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero39
public import Proofs.Measure.MeasureFilterDistEqZero4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs5495
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem iff_of_alg_hom_lem_38 (E : AuxNs3964 L) (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : j < E.aux_sym_7328) :
    E.auxDef_12773 (τ, j) = (τ, j) ↔ E.aux_sym_7328 - E.m₁ ≤ j := by
  have hm := E.fld_423
  have h_step_50450 := E.fld_2823
  constructor
  · intro h
    have h2 : j + (E.aux_sym_7328 - 1 - j) / E.m₁ * E.m₁ = j := congrArg Prod.snd h
    by_contra hc
    push_neg at hc
    have hpos : 0 < (E.aux_sym_7328 - 1 - j) / E.m₁ := Nat.div_pos (by omega) (by omega)
    have h3 : 0 < (E.aux_sym_7328 - 1 - j) / E.m₁ * E.m₁ := Nat.mul_pos hpos (by omega)
    omega
  · intro h
    have hk : (E.aux_sym_7328 - 1 - j) / E.m₁ = 0 := Nat.div_eq_of_lt (by omega)
    show (E.aux_sym_2504⁻¹ ^ ((E.aux_sym_7328 - 1 - j) / E.m₁) * τ, j + (E.aux_sym_7328 - 1 - j) / E.m₁ * E.m₁) = (τ, j)
    rw [hk, pow_zero, one_mul, zero_mul, add_zero]

theorem alg_hom_card_eq_lem_6 (E : AuxNs3964 L) : (E.auxDef_252.card : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) * E.m₁ := by
  classical
  have hm := E.fld_423
  have h_step_50450 := E.fld_2823
  have ht : E.auxDef_252 = Finset.univ ×ˢ Finset.Ico (E.aux_sym_7328 - E.m₁) E.aux_sym_7328 := by
    ext ⟨τ, j⟩
    simp only [AuxNs3964.auxDef_252, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨τ', j'⟩, hj', he⟩
      have h2 : j' + (E.aux_sym_7328 - 1 - j') / E.m₁ * E.m₁ = j := congrArg Prod.snd he
      have h1 := Nat.mod_add_div (E.aux_sym_7328 - 1 - j') E.m₁
      have h3 := Nat.mod_lt (E.aux_sym_7328 - 1 - j') (by omega : 0 < E.m₁)
      rw [mul_comm] at h1
      simp only at hj'
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨(τ, j), by simpa using h2, (iff_of_alg_hom_lem_38 E τ h2).2 h1⟩
  rw [ht, Finset.card_product, Finset.card_univ, Nat.card_Ico, Nat.cast_mul,
    show E.aux_sym_7328 - (E.aux_sym_7328 - E.m₁) = E.m₁ by omega]

theorem alg_hom_card_eq_lem_5 (E : AuxNs3964 L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
  have h := IsGalois.card_aut_eq_finrank ℚ L
  rw [← Module.finrank_eq_card_basis E.w.b, ← h]
  try simp [Nat.card_eq_fintype_card]

theorem log_card_lem_7 (E : AuxNs3964 L) :
    (E.N₁ : ℝ) * (E.auxDef_5233 * (E.auxDef_252.card : ℝ)) =
      ((E.N₁ : ℝ) - 1) * (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
  have hD : (Fintype.card E.w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
    exact_mod_cast (alg_hom_card_eq_lem_5 E).symm
  have h_step_6298 : (E.N₁ : ℝ) * E.m₁ * E.g.η = Real.log (E.P : ℝ) := E.aux_sym_5647
  rw [alg_hom_card_eq_lem_6, hD, ← h_step_6298, AuxNs3964.auxDef_5233]
  ring

theorem aux_le_lem_2761 (E : AuxNs3964 L) (k : ℕ) :
    4 * (E.Z ^ (2 * k + 2))⁻¹ ≤ ((E.Z ^ k)⁻¹) ^ 2 := by
  have aux_sym_5944 := E.aux_sym_5516
  have h_step_13827 : 0 < E.Z := by linarith
  rw [inv_pow, ← pow_mul, pow_add, mul_inv, mul_comm k 2]
  have h1 : 0 ≤ (E.Z ^ (2 * k))⁻¹ := by positivity
  have h2 : 4 * (E.Z ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith
  nlinarith

end aux_sym_10207.AuxNs3964.AuxNs5495

namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_sym_296 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : aux_sym_1797 → aux_sym_8728 E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)) → (∀ j, σ j - σ (j + 1) ≤ E.expDef_32 (E.aux_sym_7328 - E.m₁)) →
      aux_sym_7570 E.w E.sc m q → E.auxDef_6628 m (2 * r) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → AuxNs2909 X →
      dist (E.S.aux_sym_344 (E.A • E.ℛ.aux_sym_3555 (E.aux_sym_8338 (E.algHomDef_114 (fun _ => σ) r)) q X)) (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) ≤
        (Real.sqrt E.N₁)⁻¹ * aux_sym_2804 (E.finsetDef_11 σ r X) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨c₁, h₁⟩ := AuxNs5495.aux_decl_171 hH (2 * k + 2)
  obtain ⟨c₂, h₂⟩ := AuxNs5495.finset_card_eq_zero_lem_7 (L := L) (2 * k + 2)
  obtain ⟨c₃, h₃⟩ := AuxNs5495.log_finset_eq_zero_lem (L := L) (2 * k + 2)
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE m r q _ σ X hm hrm h_step_38147 hmn hσ h_step_27709 hr aux_sym_5024 aux_sym_8976 hq hs h_step_12378 hX
  have h_step_20940 := hE.mono (le_max_left _ _)
  have h_step_26162 := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_step_29921 := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have hlo := h₁ E h_step_20940 m r q σ X hm hrm h_step_38147 hmn hσ h_step_27709 hr aux_sym_5024 aux_sym_8976 hq hs h_step_12378 hX
  have hrd := h₂ E h_step_26162 m r q σ X hm hrm h_step_38147 hmn hσ h_step_27709 hr hq hX
  have hpi := h₃ E h_step_29921 m r q σ X hσ h_step_27709 hr hq hs hX
  have h_step_3798 := AuxNs5495.log_card_lem_7 E
  have h_step_45611 := AuxNs5495.aux_le_lem_2761 E k
  set aux_sym_5085 := E.A • E.ℛ.aux_sym_3555 (E.aux_sym_8338 (E.algHomDef_114 (fun _ => σ) r)) q X with h_step_28710
  set aux_sym_8100 := E.finsetDef_11 σ r X with hPc
  set e := E.g.β ^ 2 * (E.Z ^ (2 * k + 2))⁻¹ with he
  set S := ∑ j ∈ Finset.range r, σ j ^ 2 with hS
  set aux_sym_8582 := (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) with hDL
  set Q := E.auxDef_5233 * (E.auxDef_252.card : ℝ) with hQ
  have hvol : E.S.aux_sym_10069 (E.S.aux_sym_344 aux_sym_8100) = 0 := (E.S.aux_sym_195.dist_nnreal_eq_zero_lem aux_sym_8100 aux_sym_8100).2.1
  have h_step_12727 : dist (E.S.aux_sym_344 aux_sym_8100) AuxNs423.o = aux_sym_2804 aux_sym_8100.aux_sym_2728 := E.S.aux_sym_195.dist_eq_lem_21 aux_sym_8100
  have h_step_19984 : dist (E.S.aux_sym_344 aux_sym_8100) (E.S.aux_sym_344 aux_sym_5085) ^ 2 ≤ aux_sym_2804 aux_sym_8100.aux_sym_2728 ^ 2 + aux_sym_2804 aux_sym_5085.aux_sym_2728 ^ 2 - 2 * E.S.b aux_sym_5085 (E.S.aux_sym_344 aux_sym_8100) := by
    have h := (E.S.aux_sym_195.dist_eq_zero_lem_4 aux_sym_5085 aux_sym_8100).2 (E.S.aux_sym_195.aux_sym_344 aux_sym_8100) hvol
    first
      | (rw [E.S.aux_sym_195.dist_eq_lem_21 aux_sym_8100] at h; exact h)
      | (erw [E.S.place.dist_eq_lem_21 aux_sym_8100] at h; exact h)
      | (erw [h_step_12727] at h; exact h)
  have h_step_49409 : aux_sym_2804 aux_sym_8100.aux_sym_2728 ^ 2 ≤ aux_sym_2804 aux_sym_8100 ^ 2 :=
    pow_le_pow_left₀ (aux_sym_6881 _) (aux_sym_6440.aux_le_lem_2853 E.S.aux_sym_195.aux_sym_1852 aux_sym_8100) 2
  have h_step_36905 : aux_sym_2804 aux_sym_5085.aux_sym_2728 ^ 2 ≤ aux_sym_2804 aux_sym_5085 ^ 2 :=
    pow_le_pow_left₀ (aux_sym_6881 _) (aux_sym_6440.aux_le_lem_2853 E.S.aux_sym_195.aux_sym_1852 aux_sym_5085) 2
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.fld_1473
  have h_step_7190 : (0 : ℝ) < E.N₁ := by linarith
  have h_step_13827 : 0 < E.Z := by linarith [E.aux_sym_5516]
  have he0 : 0 ≤ e := by
    rw [he]; exact mul_nonneg (sq_nonneg _) (inv_nonneg.2 (pow_nonneg h_step_13827.le _))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg (σ j)
  have aux_sym_5488 : dist (E.S.aux_sym_344 aux_sym_8100) (E.S.aux_sym_344 aux_sym_5085) ^ 2 ≤ aux_sym_2804 aux_sym_8100 ^ 2 - Q * S + 3 * e := by linarith
  have h1 : ((E.N₁ : ℝ) - 1) * (aux_sym_2804 aux_sym_8100 ^ 2 - e) ≤ ((E.N₁ : ℝ) - 1) * (aux_sym_8582 * S) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_step_3918 := mul_le_mul_of_nonneg_left aux_sym_5488 h_step_7190.le
  have h_step_33673 : (E.N₁ : ℝ) * (Q * S) = ((E.N₁ : ℝ) - 1) * (aux_sym_8582 * S) := by
    rw [← mul_assoc, h_step_3798]; ring
  have key : (E.N₁ : ℝ) * dist (E.S.aux_sym_344 aux_sym_8100) (E.S.aux_sym_344 aux_sym_5085) ^ 2 ≤ aux_sym_2804 aux_sym_8100 ^ 2 + 4 * E.N₁ * e := by
    linarith
  have aux_sym_4295 : dist (E.S.aux_sym_344 aux_sym_8100) (E.S.aux_sym_344 aux_sym_5085) ^ 2 ≤ aux_sym_2804 aux_sym_8100 ^ 2 / E.N₁ + 4 * e := by
    rw [← sub_nonneg]
    have hx : aux_sym_2804 aux_sym_8100 ^ 2 / E.N₁ + 4 * e - dist (E.S.aux_sym_344 aux_sym_8100) (E.S.aux_sym_344 aux_sym_5085) ^ 2 =
        (aux_sym_2804 aux_sym_8100 ^ 2 + 4 * E.N₁ * e - E.N₁ * dist (E.S.aux_sym_344 aux_sym_8100) (E.S.aux_sym_344 aux_sym_5085) ^ 2) / E.N₁ := by
      field_simp
    rw [hx]
    exact div_nonneg (by linarith) h_step_7190.le
  rw [dist_comm]
  have aux_sym_989 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    mul_nonneg E.g.fld_2271.le (inv_nonneg.2 (pow_nonneg h_step_13827.le _))
  have ha0 : 0 ≤ (Real.sqrt E.N₁)⁻¹ * aux_sym_2804 aux_sym_8100 := mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (aux_sym_6881 _)
  refine (pow_le_pow_iff_left₀ dist_nonneg (add_nonneg ha0 aux_sym_989) two_ne_zero).1 ?_
  have aux_sym_2090 : ((Real.sqrt E.N₁)⁻¹ * aux_sym_2804 aux_sym_8100) ^ 2 = aux_sym_2804 aux_sym_8100 ^ 2 / E.N₁ := by
    rw [mul_pow, inv_pow, Real.sq_sqrt h_step_7190.le]
    ring
  have hb2 : 4 * e ≤ (E.g.β * (E.Z ^ k)⁻¹) ^ 2 := by
    rw [he, mul_pow]
    linarith [mul_le_mul_of_nonneg_left h_step_45611 (sq_nonneg E.g.β)]
  have hab := mul_nonneg ha0 aux_sym_989
  rw [add_sq]
  linarith

end aux_sym_10207.AuxNs3964

end
