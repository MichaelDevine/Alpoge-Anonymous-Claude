module
public import Proofs.Matrix.MatrixDetLinIndep6

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Matrix aux_sym_5167.V.aux_sym_6479
open Fintype (card)

namespace AuxNs6576

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

theorem eq_of_matrix_lem_510 (x : ι → ℚ) (V : Matrix κ ι ℚ) (I : κ → ι) (c : κ → ℚ) (b : κ) :
    (c ᵥ* matrixDef_211 x V I) b = (c ᵥ* V) (I b) / x (I b) := by
  simp [matrixDef_211, vecMul, dotProduct, Finset.sum_div, mul_div_assoc]

theorem sum_eq_lem_391 (x : ι → ℚ) (V : Matrix κ ι ℚ) (I : κ → ι) (h : (matrixDef_211 x V I).det ≠ 0) (c : κ → ℚ)
    (l : ι) : (c ᵥ* V) l / x l = ∑ b, (c ᵥ* matrixDef_211 x V I) b * (((matrixDef_211 x V I)⁻¹ * V) b l / x l) := by
  have e : (c ᵥ* matrixDef_211 x V I) ᵥ* ((matrixDef_211 x V I)⁻¹ * V) = c ᵥ* V := by
    rw [vecMul_vecMul, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul]
  rw [← e]
  simp [vecMul, dotProduct, Finset.sum_div, mul_div_assoc]

theorem sum_eq_lem_163 (L : Matrix κ κ ℚ) (h : L.det ≠ 0) (c θ : κ → ℚ) :
    c ⬝ᵥ θ = ∑ b, (c ᵥ* L) b * (θ ᵥ* (Lᵀ)⁻¹) b := by
  have e : θ ᵥ* (Lᵀ)⁻¹ = L⁻¹ *ᵥ θ := by rw [← transpose_nonsing_inv, vecMul_transpose]
  rw [e]
  change c ⬝ᵥ θ = (c ᵥ* L) ⬝ᵥ (L⁻¹ *ᵥ θ)
  rw [← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mulVec]

theorem eq_of_matrix_lem_25 (L e : Matrix κ κ ℚ) (a b : κ) : (Lᵀ * e) a b = ((fun k => e k b) ᵥ* L) a := by
  simp [mul_apply, vecMul, dotProduct, mul_comm]

theorem eq_of_matrix_lem_943 (e : Matrix κ κ ℚ) (V : Matrix κ ι ℚ) (b : κ) : (eᵀ * V) b = (fun k => e k b) ᵥ* V := by
  ext l
  simp [mul_apply, vecMul, dotProduct]

theorem sum_le_lem_370 (q : Nat.Primes) (y z : κ → ℚ) (hy : ∀ b, padicNorm q (y b) ≤ 1)
    (hz : ∀ b, padicNorm q (z b) ≤ 1) : padicNorm q (∑ b, y b * z b) ≤ 1 := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  refine padicNorm.sum_le' (fun b _ => ?_) zero_le_one
  rw [padicNorm.mul]
  exact (mul_le_mul (hy b) (hz b) (padicNorm.nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem sum_le_lem_201 (y z : κ → ℚ) {R S : ℝ} (hR : 0 ≤ R) (hy : ∀ b, |(y b : ℝ)| ≤ R) (hz : ∀ b, |(z b : ℝ)| ≤ S) :
    |((∑ b, y b * z b : ℚ) : ℝ)| ≤ card κ * (R * S) := by
  push_cast
  calc |∑ b, (y b : ℝ) * z b| ≤ ∑ b, |(y b : ℝ) * z b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : κ, R * S := Finset.sum_le_sum fun b _ => by
        rw [abs_mul]; exact mul_le_mul (hy b) (hz b) (abs_nonneg _) hR
    _ = card κ * (R * S) := by simp [Finset.card_univ]

theorem aux_lem_1010 (q : Nat.Primes) (z : ℚ) : aux_sym_5179 (some q) z = (padicNorm q z : ℝ) := rfl

theorem aux_iff_lem_1891 (q : Nat.Primes) (z : ℚ) : aux_sym_5179 (some q) z ≤ 1 ↔ padicNorm q z ≤ 1 := by
  rw [aux_lem_1010, ← Rat.cast_one, Rat.cast_le]

theorem aux_eq_lem_604 (z : ℚ) : aux_sym_5179 none z = |(z : ℝ)| := rfl

theorem lin_indep_of_matrix_det_lem_2 {V : Matrix κ ι ℚ} [Fintype ι] [DecidableEq ι] (hV : LinearIndependent ℚ V.row)
    {M : Matrix ι ι ℚ} (hM : M.det ≠ 0) : LinearIndependent ℚ (V * M).row := by
  have hinj : Function.Injective fun v : ι → ℚ => v ᵥ* M :=
    vecMul_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM))
  have e : (V * M).row = vecMulLinear M ∘ V.row := by
    funext a l
    change (V * M) a l = (V a ᵥ* M) l
    simp [mul_apply, vecMul, dotProduct]
  rw [e]
  exact hV.map' (vecMulLinear M) (LinearMap.ker_eq_bot.mpr hinj)

theorem card_le_lem_245 : (card κ : ℝ) ≤ 2 ^ card κ := by exact_mod_cast Nat.lt_two_pow_self.le

end AuxNs6576

open AuxNs6576 in
theorem aux_sym_885 : AuxNs6576 := by
  intro aux_sym_7738 short h_step_36566 aux_sym_9131 ι κ _ _ _ x V ε hx hV hε
  classical
  obtain ⟨⟨M, h_step_9532, hM⟩, -⟩ := h_step_36566 ι x hx
  have aux_sym_7039 : ∀ w (z : ℚ), aux_sym_66.aux_sym_195 w z = aux_sym_5179 w z := aux_sym_7738.1
  choose I hI h_step_7938 using fun q : Nat.Primes => aux_sym_9131 ℚ ι κ (aux_sym_66.aux_sym_195 (some q)) (fun _ => (1 : ℚ))
    (V * M (some q)) (fun _ => one_ne_zero) (lin_indep_of_matrix_det_lem_2 hV (hM (some q)).1)
  obtain ⟨I₀, hI₀, h_step_13097⟩ := aux_sym_9131 ℚ ι κ (aux_sym_66.aux_sym_195 none) x V hx hV
  set L : Nat.Primes → Matrix κ κ ℚ := fun q => matrixDef_211 (fun _ => (1 : ℚ)) (V * M (some q)) (I q) with hL
  set L₀ := matrixDef_211 x V I₀ with h_step_39855
  have hball : ∀ (q : Nat.Primes) (c : κ → ℚ), AuxNs3116 (some q) 1 x (c ᵥ* V) ↔ ∀ b, padicNorm q ((c ᵥ* L q) b) ≤ 1 := by
    intro q c
    rw [(hM (some q)).2 (c ᵥ* V)]
    simp only [aux_iff_lem_1891, vecMul_vecMul]
    constructor
    · intro h b
      rw [hL, eq_of_matrix_lem_510, div_one]
      exact h _
    · intro h l
      rw [← div_one ((c ᵥ* (V * M (some q))) l), sum_eq_lem_391 _ _ _ (hI q)]
      refine sum_le_lem_370 q _ _ h fun b => ?_
      have := h_step_7938 q b l
      rwa [aux_sym_7039, aux_iff_lem_1891] at this
  have hfin : (Set.range fun q => (L q)ᵀ).Finite :=
    ((h_step_9532.prod (Set.finite_univ (α := κ → ι))).image
      fun p => (matrixDef_211 (fun _ => (1 : ℚ)) (V * p.1) p.2)ᵀ).subset (by
        rintro _ ⟨q, rfl⟩
        exact ⟨(M (some q), I q), ⟨⟨some q, rfl⟩, trivial⟩, rfl⟩)
  have hε' : 0 < ε / 2 ^ card κ := by positivity
  rcases short κ (fun q => (L q)ᵀ) L₀ᵀ (ε / 2 ^ card κ) hfin (fun q => by simpa using hI q) (by simpa using hI₀) hε'
    with ⟨θ, h_step_54337, h_step_50054, h_step_14683⟩ | ⟨e, he0, heq, aux_sym_3326⟩
  · left
    refine ⟨θ, h_step_54337, fun w c hc => ?_⟩
    rcases w with _ | q
    · rw [sum_eq_lem_163 L₀ hI₀, aux_eq_lem_604]
      have hc' : ∀ b, |((c ᵥ* L₀) b : ℝ)| ≤ 1 := fun b => by
        rw [h_step_39855, eq_of_matrix_lem_510]
        exact hc (I₀ b)
      refine (sum_le_lem_201 _ _ zero_le_one hc' h_step_14683).trans ?_
      calc (card κ : ℝ) * (1 * (ε / 2 ^ card κ)) ≤ 2 ^ card κ * (ε / 2 ^ card κ) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right card_le_lem_245 hε'.le
        _ = ε := by field_simp
    · show aux_sym_5179 (some q) (c ⬝ᵥ θ) ≤ 1
      rw [sum_eq_lem_163 (L q) (hI q), aux_iff_lem_1891]
      exact sum_le_lem_370 q _ _ ((hball q c).1 hc) (h_step_50054 q)
  · right
    refine ⟨eᵀ, by simpa using he0, fun w b => ?_⟩
    rw [eq_of_matrix_lem_943]
    rcases w with _ | q
    · intro l
      rw [aux_eq_lem_604, sum_eq_lem_391 x V I₀ hI₀]
      have hc' : ∀ k, |(((fun k' => e k' b) ᵥ* L₀) k : ℝ)| ≤ 3 ^ card κ / (ε / 2 ^ card κ) := fun k => by
        rw [← eq_of_matrix_lem_25]; exact aux_sym_3326 k b
      have hT : ∀ k, |(((L₀⁻¹ * V) k l / x l : ℚ) : ℝ)| ≤ 1 := fun k => by
        have := h_step_13097 k l
        rwa [aux_sym_7039, aux_eq_lem_604] at this
      refine (sum_le_lem_201 _ _ (by positivity) hc' hT).trans ?_
      have h12 : (12 : ℝ) ^ card κ = 2 ^ card κ * (3 ^ card κ * 2 ^ card κ) := by
        rw [← mul_pow, ← mul_pow]; norm_num
      calc (card κ : ℝ) * (3 ^ card κ / (ε / 2 ^ card κ) * 1)
          = card κ * (3 ^ card κ * 2 ^ card κ) / ε := by field_simp
        _ ≤ 2 ^ card κ * (3 ^ card κ * 2 ^ card κ) / ε := by
            gcongr; exact card_le_lem_245
        _ = 12 ^ card κ / ε := by rw [h12]
    · show AuxNs3116 (some q) 1 x _
      rw [hball]
      intro k
      rw [← eq_of_matrix_lem_25]
      exact heq q k b

end aux_sym_5167.V.AuxNs1303
