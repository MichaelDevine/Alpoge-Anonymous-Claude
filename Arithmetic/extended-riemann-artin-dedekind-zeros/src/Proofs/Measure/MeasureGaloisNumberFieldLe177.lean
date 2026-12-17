module

public import Proofs.Measure.MeasureGaloisIntermediateField2
public import Proofs.Galois.GaloisNumberFieldFinrankLt
public import Proofs.Finset.NnrealFinsetCardEq6
public import Proofs.Integration.IntegralGaloisNumberFieldLe4
public import Proofs.Galois.GaloisNumberFieldAlgHomLe22
public import Proofs.Galois.GaloisNumberFieldAlgHomLe25
public import Proofs.General.SqrtLe11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214.MeasureGaloisNs190

open aux_sym_10207 aux_sym_10207.AuxNs214

theorem aux_sym_6187 {A x η : ℝ} (hA : 0 ≤ A) (hx : (2 : ℝ) ^ 11 ≤ x) (hη : η ≤ x ^ (-(2 * A + 8))) :
    η ≤ 1 / (2 : ℝ) ^ aux_sym_3966 A x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hg := AuxNs2327.aux_le_lem_9386 hA hx1
  have h1 : (2 : ℝ) ^ aux_sym_3966 A x ≤ x ^ (2 * A + 8) := by
    have e : x ^ (2 * A + 8) = x * x ^ (2 * A + 7) := by
      rw [show (2 * A + 8 : ℝ) = 1 + (2 * A + 7) by ring, Real.rpow_add hx0, Real.rpow_one]
    rw [e]
    exact le_trans hg (mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hx0.le _))
  rw [Real.rpow_neg hx0.le] at hη
  rw [one_div]
  exact le_trans hη (inv_anti₀ (by positivity) h1)

theorem aux_le_lem_100 {x A aQ c₀ P m G : ℝ} (hx : 2 ≤ x) (hc₀ : 0 ≤ c₀)
    (hP : P ≤ x ^ aQ) (hm0 : 0 ≤ m) (hm : m ≤ 51 * x) (h_step_41509 : 0 ≤ G) (hG : G ≤ 2 ^ 11 * x ^ (2 * A + 7)) :
    P * m * G ≤ x ^ (3 * c₀ + |aQ| + 2 * A + 25) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h1 : x ^ aQ ≤ x ^ |aQ| := Real.rpow_le_rpow_of_exponent_le hx1 (le_abs_self _)
  have h2 : (2 : ℝ) ^ 17 ≤ x ^ (17 : ℝ) := by
    rw [show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) hx 17
  have h3 : 1 ≤ x ^ (3 * c₀) := Real.one_le_rpow hx1 (by linarith)
  have e : x ^ (3 * c₀ + |aQ| + 2 * A + 25) =
      x ^ (3 * c₀) * x ^ (17 : ℝ) * (x ^ |aQ| * x ^ (1 : ℝ) * x ^ (2 * A + 7)) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1; ring
  rw [e, Real.rpow_one]
  have hu : 0 ≤ x ^ |aQ| * x * x ^ (2 * A + 7) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) hx0.le) (Real.rpow_nonneg hx0.le _)
  have aux_sym_1270 : (51 * 2 ^ 11 : ℝ) ≤ x ^ (3 * c₀) * x ^ (17 : ℝ) := by
    have := mul_le_mul h3 h2 (by norm_num) (Real.rpow_nonneg hx0.le _)
    linarith
  calc P * m * G ≤ x ^ |aQ| * (51 * x) * (2 ^ 11 * x ^ (2 * A + 7)) :=
        mul_le_mul (mul_le_mul (le_trans hP h1) hm hm0 (Real.rpow_nonneg hx0.le _)) hG h_step_41509
          (mul_nonneg (Real.rpow_nonneg hx0.le _) (by linarith))
    _ = (51 * 2 ^ 11) * (x ^ |aQ| * x * x ^ (2 * A + 7)) := by ring
    _ ≤ (x ^ (3 * c₀) * x ^ (17 : ℝ)) * (x ^ |aQ| * x * x ^ (2 * A + 7)) :=
        mul_le_mul_of_nonneg_right aux_sym_1270 hu

theorem aux_le_lem_6288 {x c₀ aQ A : ℝ} (hx : 1 ≤ x) (hA : 0 ≤ A) {N n M : ℕ} (hN : 1 ≤ N)
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hP : ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ) :
    (x ^ c₀) ^ 3 / (aux_sym_2818 N n M : ℝ) ≤ x ^ (3 * c₀ + |aQ| + 2 * A + 25) := by
  have hx0 : 0 < x := by linarith
  have hP1 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos (Nat.mul_pos hN hn) hM)
  have hP0 : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by linarith
  have ha : (aux_sym_2818 N n M : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    unfold aux_sym_2818; exact Real.coe_toNNReal _ (Real.rpow_nonneg hP0.le _)
  have ha' : ((N * n * M : ℕ) : ℝ)⁻¹ ≤ (aux_sym_2818 N n M : ℝ) := by
    rw [ha, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  have h_step_39571 : 0 < (aux_sym_2818 N n M : ℝ) := lt_of_lt_of_le (inv_pos.2 hP0) ha'
  have hPa : 1 ≤ ((N * n * M : ℕ) : ℝ) * (aux_sym_2818 N n M : ℝ) := by
    calc (1 : ℝ) = ((N * n * M : ℕ) : ℝ) * ((N * n * M : ℕ) : ℝ)⁻¹ := (mul_inv_cancel₀ hP0.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ha' hP0.le
  have hS : 0 ≤ (x ^ c₀) ^ 3 := pow_nonneg (Real.rpow_nonneg hx0.le _) 3
  have hE : 0 ≤ x ^ |aQ| := Real.rpow_nonneg hx0.le _
  have h1 : x ^ aQ ≤ x ^ |aQ| := Real.rpow_le_rpow_of_exponent_le hx (le_abs_self _)
  have h2 : 1 ≤ x ^ (2 * A + 25) := Real.one_le_rpow hx (by linarith)
  have e : x ^ (3 * c₀ + |aQ| + 2 * A + 25) =
      x ^ c₀ * x ^ c₀ * x ^ c₀ * x ^ |aQ| * x ^ (2 * A + 25) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1; ring
  have hQ : ((N * n * M : ℕ) : ℝ) * (aux_sym_2818 N n M : ℝ) ≤ x ^ |aQ| * x ^ (2 * A + 25) * (aux_sym_2818 N n M : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ h_step_39571.le
    calc ((N * n * M : ℕ) : ℝ) ≤ x ^ |aQ| := le_trans hP h1
      _ = x ^ |aQ| * 1 := (mul_one _).symm
      _ ≤ x ^ |aQ| * x ^ (2 * A + 25) := mul_le_mul_of_nonneg_left h2 hE
  rw [e, div_le_iff₀ h_step_39571]
  calc (x ^ c₀) ^ 3 = (x ^ c₀) ^ 3 * 1 := (mul_one _).symm
    _ ≤ (x ^ c₀) ^ 3 * (((N * n * M : ℕ) : ℝ) * (aux_sym_2818 N n M : ℝ)) := mul_le_mul_of_nonneg_left hPa hS
    _ ≤ (x ^ c₀) ^ 3 * (x ^ |aQ| * x ^ (2 * A + 25) * (aux_sym_2818 N n M : ℝ)) := mul_le_mul_of_nonneg_left hQ hS
    _ = _ := by ring

end aux_sym_10207.AuxNs214.MeasureGaloisNs190

namespace aux_sym_10207.AuxNs214

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs1108.mono {w : AuxNs1686 L} {σ : Type} [Fintype σ] [DecidableEq σ] {sc : AuxStruct286} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.AuxNs3532 sc (q α) (a α)}
    {R R' D D' ε ε' : ℝ} (h : AuxNs1108 w J R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    AuxNs1108 w J R' D' ε' := fun X hX =>
  aux_sym_9833.Field.AuxNs305.AuxNs1686.aux_sym_49.mono w (h X hX) hR hD (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _))

def aux_sym_10281 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η β₀ : ℝ) (q₃ : ℕ) (C h_step_27949 x : ℝ) : ℝ :=
  h * (∑ α : Fin N × Fin n × Fin M, aux_sym_2427.wt (aux_sym_2427.aux_decl_583 fun k => f α.1 k - α.2.1) η n 0 (auxDef_7627 β₀ η)) *
      Real.log q₃ + (N * n * M : ℕ) * h * n ^ 2 * (C * Real.log n + h_step_27949 * Real.log x)

def algHomSumDef_5 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) (η x β₀ : ℝ) (τ : L ≃ₐ[ℚ] L) : ℝ :=
  ∑ ν : Fin (cardDef_143 N n M g) ⊕ Fin (cardDef_31 N n M g), ∑ τ' : L ≃ₐ[ℚ] L,
    aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (aux_sym_10207.algHomDef_45 L (auxDef_8807 f g) (auxDef_10756 f g η x) τ ν τ')) η n 0 (auxDef_7627 β₀ η)

def algHomCardDef (w₀ : AuxNs1686 L) (ϖ : 𝓞 L) {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η β₀ : ℝ) (q₃ : ℕ) (C h_step_27949 x S ν h_step_37924 : ℝ) : ℝ :=
  logDef_116 (Fintype.card (L ≃ₐ[ℚ] L)) n (aux_sym_2818 N n M) (aux_sym_10281 (n := n) (M := M) f h η β₀ q₃ C h_step_27949 x) S h ν (intermediateFieldAlgHomDef_23 w₀ ϖ)
    (auxDef_3092 (Fintype.card (L ≃ₐ[ℚ] L)) n h_step_37924 S)

theorem sqrt_le_lem_79 (w₀ : AuxNs1686 L) (ϖ : 𝓞 L) {β₀ c₁ : ℝ} (hβ₀ : 0 < β₀) (h_step_10314 : β₀ ≤ 1 / 100) (hc₁ : 0 < c₁)
    (C : ℝ) :
    ∃ c₁' C' : ℝ, 0 < c₁' ∧ ∀ ϑ : ℝ, 0 < ϑ → ∀ δ : ℝ, 0 < δ → ∃ h_step_27949 : ℝ, 0 < h_step_27949 ∧ ∀ A a aQ : ℝ, 0 ≤ A → ∃ h_step_24672 : ℝ, ∀ c₀ : ℝ,
    h_step_24672 ≤ c₀ → ∃ a' x₂ : ℝ, ∀ x : ℝ, x₂ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-(2 * A + 8)) → ∀ n : ℕ, 1 ≤ n → x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ (N M : ℕ) (f : Fin N → ℤ → ℕ), 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    (∀ t, auxDef_10122 β₀ η n (f t)) → c₁ * n ≤ finsetSumDef_65 β₀ η f →
    (1 ≤ cardDef_143 N n M (aux_sym_3966 A x) ∧ (cardDef_31 N n M (aux_sym_3966 A x) : ℝ) ≤ C' * cardDef_143 N n M (aux_sym_3966 A x) ∧
      ((cardDef_143 N n M (aux_sym_3966 A x) + cardDef_31 N n M (aux_sym_3966 A x) : ℕ) : ℝ) ≤ x ^ a' ∧
      (∀ t, auxDef_10122 β₀ η n (auxDef_8807 (n := n) (M := M) f (aux_sym_3966 A x) t)) ∧ (∀ t b, auxDef_10122 β₀ η n (auxDef_10756 (n := n) (M := M) f (aux_sym_3966 A x) η x t b)) ∧
      c₁' * n ≤ finsetSumDef_65 β₀ η (auxDef_8807 (n := n) (M := M) f (aux_sym_3966 A x))) ∧
    ∀ h : ℝ, 1 ≤ h → (x ^ c₀) ^ 50 ≤ h → ∀ q q₃ : ℕ, x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 → x ^ 2 ≤ Real.log q₃ →
    Real.log q₃ ≤ Real.log q + aux_decl_411 w₀ ϖ * n + Real.log x ^ 3 → ∀ ν : ℝ, 0 ≤ ν →
    ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 → ∀ τ : L ≃ₐ[ℚ] L,
      (x ^ (-(3 * A + 12)) ≤ 1 ∧ 0 ≤ aux_sym_10281 (n := n) (M := M) f h η β₀ q₃ C h_step_27949 x ∧
        aux_sym_10281 (n := n) (M := M) f h η β₀ q₃ C h_step_27949 x ≤ h ^ 2 * x ^ (100 * c₀) ∧
        (2 : ℝ) ^ aux_sym_3966 A x * (auxDef_3092 (Fintype.card (L ≃ₐ[ℚ] L)) n (x ^ (-(3 * A + 12))) (x ^ c₀) +
          3 * aux_sym_3966 A x / x ^ c₀) ≤ 1 ∧
        algHomCardDef w₀ ϖ (n := n) (M := M) f h η β₀ q₃ C h_step_27949 x (x ^ c₀) ν (x ^ (-(3 * A + 12))) + aux_sym_3966 A x * (x ^ c₀) ^ 46 ≤
          h ^ 2 * x ^ (100 * c₀) ∧
        (2 : ℝ) ^ aux_sym_3966 A x / (64 * n) * (algHomCardDef w₀ ϖ (n := n) (M := M) f h η β₀ q₃ C h_step_27949 x (x ^ c₀) ν (x ^ (-(3 * A + 12))) +
          aux_sym_3966 A x * (x ^ c₀) ^ 46) ≤ h ^ 2 * x ^ (100 * c₀)) ∧
      (x ^ c₀) ^ 3 / aux_sym_2818 N n M ≤ x ^ a' ∧
      aux_sym_1499 (aux_sym_3966 A x) (64 * n) (aux_sym_2818 N n M) (algHomCardDef w₀ ϖ (n := n) (M := M) f h η β₀ q₃ C h_step_27949 x (x ^ c₀) ν (x ^ (-(3 * A + 12))))
          (x ^ c₀) ≤
        h * algHomSumDef_5 (n := n) (M := M) f (aux_sym_3966 A x) η x β₀ τ * Real.log q + cardDef_143 N n M (aux_sym_3966 A x) * h * n ^ 2 *
          (C' * Real.log n + δ * Real.log x) ∧
      auxDef_10341 (aux_sym_3966 A x) (64 * n) (aux_sym_2818 N n M) (auxDef_3092 (Fintype.card (L ≃ₐ[ℚ] L)) n (x ^ (-(3 * A + 12))) (x ^ c₀))
          (x ^ c₀) (Real.sqrt (N * n * M * (aux_sym_74 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) * 4 * n)) /
        Real.sqrt (cardDef_143 N n M (aux_sym_3966 A x) + cardDef_31 N n M (aux_sym_3966 A x)) ≤ x ^ (-A) := by
  have hd : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hdR : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast hd
  have aux_sym_7610 : 0 ≤ aux_decl_411 w₀ ϖ := by
    unfold aux_decl_411
    have := Real.log_nonneg (show (1 : ℝ) ≤ max (intermediateFieldAlgHomDef_12 w₀ ϖ) 4 from le_trans (by norm_num) (le_max_right _ _))
    linarith
  have hs : 1 ≤ |C| + aux_decl_411 w₀ ϖ + |intermediateFieldAlgHomDef_23 w₀ ϖ| + 1 := by
    have := abs_nonneg C; have := abs_nonneg (intermediateFieldAlgHomDef_23 w₀ ϖ); linarith
  have hC' : (60 : ℝ) ≤ 1000 * Fintype.card (L ≃ₐ[ℚ] L) * (|C| + aux_decl_411 w₀ ϖ + |intermediateFieldAlgHomDef_23 w₀ ϖ| + 1) := by
    have := mul_le_mul hdR hs zero_le_one (by linarith)
    nlinarith
  refine ⟨c₁ ^ 2 / (4 * β₀), 1000 * Fintype.card (L ≃ₐ[ℚ] L) * (|C| + aux_decl_411 w₀ ϖ + |intermediateFieldAlgHomDef_23 w₀ ϖ| + 1),
    div_pos (pow_pos hc₁ 2) (by linarith), ?_⟩
  intro ϑ aux_sym_4395 δ hδ
  refine ⟨δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)), div_pos hδ (by linarith), ?_⟩
  intro A a aQ hA
  refine ⟨2 * A + |aQ| + 20, ?_⟩
  intro c₀ hc₀
  have h_step_36896 : 0 ≤ c₀ := by have := abs_nonneg aQ; linarith
  obtain ⟨x₁, hx₁⟩ := AuxNs2327.aux_sym_5624 w₀ ϖ hβ₀ h_step_10314 C aux_sym_4395 hδ hA hc₀
  obtain ⟨x₃, hx₃⟩ := AuxNs2327.aux_sym_6661 w₀ ϖ hβ₀ h_step_10314 hc₁ C hδ hA hc₀
  obtain ⟨x₄, h_step_11152⟩ := AuxNs2327.aux_sym_5805 hA hc₀ (Fintype.card (L ≃ₐ[ℚ] L)) hd
  refine ⟨3 * c₀ + |aQ| + 2 * A + 25, max (max x₁ x₃) (max x₄ ((2 : ℝ) ^ 11)), ?_⟩
  intro x hx η h_step_20214 h_step_19991 n hn h_step_36961 hnx N M f hN hM h_step_33210 h_step_3053 h_step_42243
  have hm1 := le_max_left x₁ x₃
  have aux_sym_3668 := le_max_right x₁ x₃
  have aux_sym_1236 := le_max_left x₄ ((2 : ℝ) ^ 11)
  have h_step_12318 := le_max_right x₄ ((2 : ℝ) ^ 11)
  have h_step_21979 := le_max_left (max x₁ x₃) (max x₄ ((2 : ℝ) ^ 11))
  have h_step_46769 := le_max_right (max x₁ x₃) (max x₄ ((2 : ℝ) ^ 11))
  have h_step_38438 : x₁ ≤ x := by linarith
  have h_step_27486 : x₃ ≤ x := by linarith
  have h_step_921 : x₄ ≤ x := by linarith
  have hx2 : (2 : ℝ) ^ 11 ≤ x := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx2
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx2
  have hxt : (2 : ℝ) ≤ x := le_trans (by norm_num) hx2
  have hg : 10 ≤ aux_sym_3966 A x := AuxNs2327.aux_le_lem_6723 A x
  have h_step_25833 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) h_step_20214
  have h_step_15859 : η ≤ 1 / (2 : ℝ) ^ aux_sym_3966 A x := MeasureGaloisNs190.aux_sym_6187 hA hx2 h_step_19991
  have h_step_27694 : η ≤ 1 / 100 := by
    have h_step_42554 : (2 : ℝ) ^ 10 ≤ 2 ^ aux_sym_3966 A x := pow_le_pow_right₀ (by norm_num) hg
    have h_step_11541 := one_div_le_one_div_of_le (by norm_num) h_step_42554
    have h12 : (1 : ℝ) / 2 ^ 10 ≤ 1 / 100 := by norm_num
    linarith
  have h_step_40561 : (n : ℝ) ≤ x := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1 (show (0.9 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h
    linarith
  have h_step_41356 := AuxNs2327.aux_eq_lem_5752 N n M (aux_sym_3966 A x)
  have hB := AuxNs2327.aux_le_lem_4272 N n M hn hg
  have hK := AuxNs2327.aux_le_lem_6284 hN hn hM hg
  have h_step_49886 : (cardDef_31 N n M (aux_sym_3966 A x) : ℝ) ≤ 60 * cardDef_143 N n M (aux_sym_3966 A x) := by exact_mod_cast hB
  have h_step_11860 : ((N * n * M : ℕ) : ℝ) * (c₁ ^ 2 * n / (4 * β₀)) ≤
      ∑ α : Fin N × Fin n × Fin M, aux_sym_2427.wt (aux_sym_2427.aux_decl_583 fun k => f α.1 k - α.2.1) η n 0 (auxDef_7627 β₀ η) := by
    refine le_trans (AuxNs2327.finset_sum_le_lem_84 f h_step_3053 hβ₀ h_step_25833 hN hn hM hc₁.le h_step_42243) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ =>
      AuxNs2327.finset_sum_le_lem_10 h_step_25833 fun k => le_trans (Nat.sub_le _ _) ((h_step_3053 α.1).1 k)
  have h_step_46392 : (∑ α : Fin N × Fin n × Fin M, aux_sym_2427.wt (aux_sym_2427.aux_decl_583 fun k => f α.1 k - α.2.1) η n 0
      (auxDef_7627 β₀ η)) ≤ ((N * n * M : ℕ) : ℝ) * n := by
    calc _ ≤ ∑ _α : Fin N × Fin n × Fin M, (n : ℝ) :=
          Finset.sum_le_sum fun α _ => AuxNs2327.aux_le_lem_10444 _ hβ₀ h_step_10314 h_step_25833 h_step_27694 n
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  have h_step_30850 : 0 ≤ ∑ α : Fin N × Fin n × Fin M,
      aux_sym_2427.wt (aux_sym_2427.aux_decl_583 fun k => f α.1 k - α.2.1) η n 0 (auxDef_7627 β₀ η) :=
    le_trans (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (by linarith))) h_step_11860
  have h_step_40890 : ((cardDef_143 N n M (aux_sym_3966 A x) + cardDef_31 N n M (aux_sym_3966 A x) : ℕ) : ℝ) ≤
      x ^ (3 * c₀ + |aQ| + 2 * A + 25) := by
    rw [h_step_41356]
    have h_step_12771 : ((aux_sym_74 n : ℕ) : ℝ) = 50 * n := by unfold aux_sym_74; push_cast; ring
    have e : ((N * n * M * ((aux_sym_74 n + 1) * 2 ^ aux_sym_3966 A x) : ℕ) : ℝ) =
        ((N * n * M : ℕ) : ℝ) * ((aux_sym_74 n : ℝ) + 1) * (2 : ℝ) ^ aux_sym_3966 A x := by push_cast; ring
    rw [e]
    exact MeasureGaloisNs190.aux_le_lem_100 hxt h_step_36896 h_step_33210 (by positivity) (by rw [h_step_12771]; linarith)
      (by positivity) (AuxNs2327.aux_le_lem_9386 hA hx1)
  refine ⟨⟨hK, le_trans h_step_49886 (mul_le_mul_of_nonneg_right hC' (Nat.cast_nonneg _)), h_step_40890,
    fun t => AuxNs2327.aux_lem_10255 f _ h_step_3053 t,
    fun t b => AuxNs2327.aux_lem_29009 f _ h_step_3053 h_step_10314 h_step_25833 h_step_15859 hn h_step_40561 t b, ?_⟩, ?_⟩
  · have := AuxNs2327.aux_le_lem_3394 (M := M) f h_step_3053 hβ₀ h_step_25833 hN hn hM hg hc₁.le h_step_42243
    calc c₁ ^ 2 / (4 * β₀) * n = c₁ ^ 2 * n / (4 * β₀) := by ring
      _ ≤ _ := this
  intro h h_step_23650 h_step_4585 q q₃ aux_sym_1386 aux_sym_5010 h_step_43389 h_step_32309 ν h_step_12390 hν τ
  have h_step_54398 : Real.log q₃ ≤ 2 * x ^ 2 + aux_decl_411 w₀ ϖ * n + Real.log x ^ 3 := by linarith
  obtain ⟨h_step_1559, h_step_18189, h_step_14843⟩ := h_step_11152 x h_step_921 n hn hnx N M hN hM h_step_33210
  have hS : 0 < x ^ c₀ := Real.rpow_pos_of_pos hx0 _
  have h_step_26331 : auxDef_3092 (Fintype.card (L ≃ₐ[ℚ] L)) n (x ^ (-(3 * A + 12))) (x ^ c₀) ≤ 1 := by
    have h2g : (1 : ℝ) ≤ 2 ^ aux_sym_3966 A x := one_le_pow₀ (by norm_num)
    have h3 : 0 ≤ 3 * (aux_sym_3966 A x : ℝ) / x ^ c₀ := div_nonneg (by positivity) hS.le
    exact le_trans (le_add_of_nonneg_right h3)
      (le_trans (le_mul_of_one_le_left (add_nonneg h_step_1559 h3) h2g) h_step_18189)
  obtain ⟨h_step_992, h_step_2756, h_step_946, h_step_10299⟩ := hx₃ x h_step_27486 n hn hnx N M hN hM h_step_33210 _ h_step_11860 h_step_46392 h h_step_23650 h_step_4585
    (Real.log q₃) h_step_43389 h_step_54398 ν h_step_12390 hν _ h_step_1559 h_step_26331
  have h_step_45466 : ((N * n * M * ((aux_sym_74 n + 1) * 2 ^ aux_sym_3966 A x) : ℕ) : ℝ) ≤ 61 * (cardDef_143 N n M (aux_sym_3966 A x) : ℝ) := by
    rw [← h_step_41356]; push_cast; linarith
  have h_step_16388 := AuxNs2327.alg_hom_card_le_lem_8 (M := M) f (aux_sym_3966 A x) h_step_3053 hβ₀ h_step_10314 h_step_25833 h_step_15859 hn h_step_40561 τ
  have hex := hx₁ x h_step_38438 n hn h_step_36961 hnx N M hN hM h_step_33210 _ _ _ h_step_30850 h_step_46392 h_step_45466 h_step_16388 h h_step_23650 h_step_4585
    (Real.log q) (Real.log q₃) aux_sym_1386 aux_sym_5010 h_step_43389 h_step_32309 ν h_step_12390 hν _ h_step_1559 h_step_26331
  have aux_sym_1213 : x ^ (-(3 * A + 12)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  refine ⟨⟨aux_sym_1213, h_step_992, h_step_2756, h_step_18189, h_step_946, h_step_10299⟩, MeasureGaloisNs190.aux_le_lem_6288 hx1 hA hN hn hM h_step_33210, hex, ?_⟩
  rw [← Nat.cast_add, h_step_41356]
  exact h_step_14843

end aux_sym_10207.AuxNs214

