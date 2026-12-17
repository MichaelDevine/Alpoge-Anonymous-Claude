module
public import Proofs.General.ExpLogNnrealEq4
public import Proofs.General.Nnreal36

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs5531

open aux_sym_9833 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs200 aux_sym_10207.AuxNs200.AuxNs386

theorem finset_card_iff_lem_2 {C : ℕ → Prop} [DecidablePred C] (hC : ∀ {m n : ℕ}, m ≤ n → C n → C m) {r : ℕ}
    (hr : ∀ n, C n → n < r) (ν : ℕ) : C ν ↔ ν < ((Finset.range r).filter C).card := by
  constructor
  · intro hν
    have hs : Finset.range (ν + 1) ⊆ (Finset.range r).filter C := by
      intro m hm
      simp only [Finset.mem_range] at hm
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_le_of_lt (by omega) (hr ν hν), hC (by omega) hν⟩
    have := Finset.card_le_card hs
    simp only [Finset.card_range] at this
    omega
  · intro hlt
    by_contra hν
    have hs : (Finset.range r).filter C ⊆ Finset.range ν := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      by_contra h_step_10012
      exact hν (hC (by omega) hm.2)
    have := Finset.card_le_card hs
    simp only [Finset.card_range] at this
    omega

theorem nnreal_iff_lem {η β : ℝ} (hβ : β ≤ 4) {r h₀ : ℕ} (x : Fin (aux_sym_637 β r + 1) × Fin (2 ^ h₀))
    (k : ℤ) (ν : ℕ) :
    (((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * aux_sym_8100 1 η β r (x.1 : ℕ) ν k) ↔ ν < nnrealFinsetCardDef_2 η β r h₀ x k := by
  unfold nnrealFinsetCardDef_2
  classical
  convert finset_card_iff_lem_2 (C := fun ν => ((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * aux_sym_8100 1 η β r (x.1 : ℕ) ν k)
    ?_ ?_ ν
  · intro m n hmn hn
    exact hn.trans (mul_le_mul_of_nonneg_left (aux_lem_12385 one_pos η β r (Nat.lt_succ_iff.mp x.1.isLt) k hmn) (by positivity))
  · intro n hn
    by_contra hnr
    rw [aux_eq_zero_lem_1000 one_pos η hβ r _ (not_lt.mp hnr), mul_zero] at hn
    exact absurd hn (not_le.mpr (by positivity))

theorem aux_lem_11502 {h η β : ℝ} {r h₀ : ℕ} {Φ : Type} (hh : 0 < h) (hβ : β ≤ 4) (φ : Φ)
    (i : Fin (r + 1)) (x : auxDef_12306 β r h₀) :
    nnrealDef_14 h₀ (auxDef_13411 (Φ := Φ) (β := β) (r := r) h η) (((φ, i), x.1.1), x.1.2) =
      auxDef_4878 r (auxDef_9186 η β r h₀) (auxDef_7467 φ i x) := by
  funext j k
  simp only [nnrealDef_14, auxDef_13411, auxDef_4878, aux_sym_2427.aux_decl_583, auxDef_13315, auxDef_9186, auxDef_7467, aux_eq_lem_4959 hh]
  have hi := i.isLt
  have key := nnreal_iff_lem (η := η) hβ x.1 k ((i : ℕ) + j)
  by_cases hc : ((x.1.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * aux_sym_8100 1 η β r (x.1.1 : ℕ) ((i : ℕ) + j) k
  · have hj : j < nnrealFinsetCardDef_2 η β r h₀ x.1 k + (r - i) - r := by have := key.1 hc; omega
    simp only [hc, hj, ↓reduceIte]
  · have hj : ¬j < nnrealFinsetCardDef_2 η β r h₀ x.1 k + (r - i) - r := by intro hj; exact hc (key.2 (by omega))
    simp only [hc, hj, ↓reduceIte]

theorem aux_lem_19871 {η β : ℝ} {r h₀ : ℕ} {x : Fin (aux_sym_637 β r + 1) × Fin (2 ^ h₀)} {k : ℤ}
    (aux_sym_8036 : nnrealFinsetCardDef_2 η β r h₀ x k ≠ 0) : expDef_20 1 η β k := by
  unfold nnrealFinsetCardDef_2 at aux_sym_8036
  obtain ⟨ν, hν⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero aux_sym_8036)
  rw [Finset.mem_filter] at hν
  refine aux_lem_24925 (r := r) (l := (x.1 : ℕ)) (ν := ν) fun h0 => ?_
  rw [h0, mul_zero] at hν
  exact absurd hν.2 (not_le.mpr (by positivity))

theorem aux_eq_lem_8249 (r : ℕ) : aux_sym_637 (1 / 20) r = 1200 * r := by
  unfold aux_sym_637
  rw [show 60 * (r : ℝ) / (1 / 20) = ((1200 * r : ℕ) : ℝ) by push_cast; ring]
  exact Nat.ceil_natCast _

theorem le_of_exp_lem_8 {η : ℝ} (hη : 0 < η) {r l : ℕ} (hr : 1 ≤ r) (hl : (l : ℝ) ≤ 3 * r) {ν : ℕ}
    (hν : (ν : ℝ) < r / 500) {k : ℤ} (aux_sym_6640 : 1.4 * (1 - 1 / 400) ≤ Real.exp (k * η))
    (aux_sym_969 : Real.exp ((k + 1) * η) ≤ 1.4 * (1 + 1 / 400)) :
    (1 : ℝ) / 1400 ≤ (aux_sym_8100 1 η (1 / 20) r l ν k : ℝ) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h_step_3248 : Real.exp (k * η) ≤ Real.exp ((k + 1) * η) := Real.exp_le_exp.mpr (by nlinarith)
  have h_step_42568 : expDef_20 1 η (1 / 20) k := by
    unfold expDef_20 aux_sym_9400 aux_sym_8062
    constructor <;> norm_num at aux_sym_6640 aux_sym_969 ⊢ <;> linarith
  have h_step_52667 : (ν : ℝ) / r < 1 / 500 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have h_step_12390 : (0 : ℝ) ≤ (ν : ℝ) / r := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hb : max 0 (1 - (ν : ℝ) / r) = 1 - (ν : ℝ) / r := max_eq_right (by linarith)
  set b := 1 - (ν : ℝ) / r with h_step_42297
  have hb1 : 998 / 1000 ≤ b := by linarith
  have hb2 : b ≤ 1 := by linarith
  have hR : ((aux_sym_637 (1 / 20) r : ℕ) : ℝ) = 1200 * r := by rw [aux_eq_lem_8249]; push_cast; ring
  have hρ : ((aux_sym_3513 (1 / 20) r : ℕ) : ℝ) = 1202 * r := by
    simp only [aux_sym_3513, aux_eq_lem_8249]; push_cast; ring
  have hθ : auxDef_7852 (1 / 20) r = (2 - 1 / 20 / 2) * (1200 * r) / (3 * (1202 * r)) := by
    unfold auxDef_7852; rw [hR, hρ]
  set μ := aux_sym_8062 1 η k with h_step_19596
  have hμ1 : 13965 / 10000 ≤ μ := by simp only [h_step_19596, aux_sym_8062]; norm_num at aux_sym_6640 ⊢; linarith
  have h_step_55639 : μ ≤ 14035 / 10000 := by simp only [h_step_19596, aux_sym_8062]; norm_num at aux_sym_969 ⊢; linarith
  have hG : 138 / 100 ≤ 6 * min (7 / 5 * 1 * b) μ - 3 * (7 / 5 * 1) * b - 2 * μ := by
    rcases min_cases (7 / 5 * 1 * b) μ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  have hG' : 138 / 100 ≤ max 0 (6 * min (7 / 5 * 1 * b) μ - 3 * (7 / 5 * 1) * b - 2 * μ) :=
    hG.trans (le_max_right _ _)
  have h_step_54435 : (0 : ℝ) < r := by linarith
  have aux_sym_1515 : (1 : ℝ) / 1400 ≤ auxDef_8924 1 (1 / 20) r b (r * b) l μ - auxDef_7852 (1 / 20) r := by
    rw [hθ]
    unfold auxDef_8924 aux_sym_9400
    rw [hR, hρ]
    have h_step_43943 := mul_le_mul_of_nonneg_right hG' (by linarith : (0 : ℝ) ≤ 1200 * r / 2 - l)
    have aux_sym_9763 : 998 / 1000 * (r : ℝ) ≤ r * b := by nlinarith
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    have e1 : (2 - 1 / 20 / 2) * (1200 * (r : ℝ)) / (3 * (1202 * r)) = 79 * 400 / (40 * 1202) := by
      field_simp; ring
    rw [e1]
    nlinarith
  unfold aux_sym_8100
  simp only [h_step_42568, ↓reduceIte]
  rw [hb, Real.coe_toNNReal _ (by linarith)]
  exact aux_sym_1515

end aux_sym_10207.AuxNs200.AuxNs5531
