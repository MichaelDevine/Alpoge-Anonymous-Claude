import Proofs.Matrix.MatrixDetComplexEq12
import Proofs.Matrix.MatrixComplexCompact

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : matrixComplexDef_67 g}

private theorem aux_eq_lem_12991 (h : Ω.IsSymm) (v x : Fin g → ℝ) :
    matrixComplexDef_105 Ω (v + x) = matrixComplexDef_105 Ω v + 2 * ∑ j, x j * (Ω.map im *ᵥ v) j + matrixComplexDef_105 Ω x := by
  have hs : v ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  simp only [matrixComplexDef_105, mulVec_add, add_dotProduct, dotProduct_add, hs]
  rw [two_mul, dotProduct.eq_1 x (Ω.map im *ᵥ v)]
  ring

private theorem AuxNs143.aux_le_lem_3141 (h : AuxNs143 Ω) {v : Fin g → ℝ} {r : ℝ} (aux_sym_6589 : ∀ i, |v i| ≤ r) (j : Fin g) :
    |(Ω.map im *ᵥ v) j| ≤ g ^ 2 * r * (Ω j j).im := by
  rw [mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (g * (Ω j j).im * r) fun i _ => ?_).trans_eq ?_)
  · have h₁ : |(Ω i j).im| ≤ g * (Ω j j).im := h.hermite.size i j
    rw [abs_mul, map_apply, ← h.symm.apply j i]
    exact mul_le_mul h₁ (aux_sym_6589 i) (abs_nonneg _) ((abs_nonneg _).trans h₁)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

private theorem aux_le_lem_2463 {L : ℝ} (hL : 1 ≤ L) (u : Fin g → ℝ) :
    ∃ k ≤ g, ∀ i, L ^ k < u i → L ^ (k + 1) < u i := by
  by_contra! n
  choose f h₁ h₂ using fun k : Fin (g + 1) => n k (Nat.lt_succ_iff.1 k.2)
  have key (k k' : Fin (g + 1)) (e : f k = f k') : k ≤ k' := not_lt.1 fun l =>
    ((h₁ k).trans_le (e ▸ h₂ k')).not_ge (pow_le_pow_right₀ hL l)
  simpa using Fintype.card_le_of_injective f fun k k' e => le_antisymm (key k k' e) (key k' k e.symm)

theorem aux_lem_27612 (g : ℕ) : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, AuxNs143 Ω → ∀ u : Fin g → ℝ, ∃ n : Fin g → ℤ,
    (∀ i, |u i - n i| ≤ (4 * (g + 1).factorial * g ^ 2 + 1) ^ g) ∧
      (matrixComplexDef_105 Ω fun i => u i - n i) + (∑ i, (n i : ℝ) ^ 2) / (4 * (g + 1).factorial) ≤ matrixComplexDef_105 Ω u := by
  let K : ℝ := (g + 1).factorial
  have K₀ : 0 < K := Nat.cast_pos.2 (g + 1).factorial_pos
  have L₁ : 1 ≤ 4 * K * g ^ 2 + 1 := le_add_of_nonneg_left (by positivity)
  intro Ω h u
  obtain ⟨k, hk, hu⟩ := aux_le_lem_2463 L₁ fun i => |u i|
  have r₁ := one_le_pow₀ (n := k) L₁
  have r₂ := pow_le_pow_right₀ L₁ hk
  simp only [pow_succ _ k] at hu
  generalize (4 * K * g ^ 2 + 1) ^ k = r at hu r₁ r₂
  let n : Fin g → ℤ := fun i => if r < |u i| then ⌊u i⌋ else 0
  have hn (i) : |u i - n i| ≤ r ∧ 4 * K * g ^ 2 * r * |(n i : ℝ)| ≤ (n i : ℝ) ^ 2 := by
    simp only [n]
    split_ifs with c
    · have e : |u i - ⌊u i⌋| ≤ 1 := Int.abs_fract.trans_le (Int.fract_lt_one _).le
      have e' := (abs_sub_abs_le_abs_sub _ _).trans e
      refine ⟨e.trans r₁, ?_⟩
      rw [← sq_abs (⌊u i⌋ : ℝ), sq |_|]
      exact mul_le_mul_of_nonneg_right (by linarith [hu i c]) (abs_nonneg _)
    · simpa using c
  refine ⟨n, fun i => (hn i).1.trans r₂, ?_⟩
  have e := aux_eq_lem_12991 h.symm (fun i => u i - n i) fun i => n i
  rw [show ((fun i => u i - n i) + fun i => (n i : ℝ)) = u from funext fun i => sub_add_cancel _ _] at e
  have form : ∑ i, (Ω i i).im * (n i : ℝ) ^ 2 ≤ K * matrixComplexDef_105 Ω fun i => n i := h.hermite.form _
  have aux_sym_8482 : ∑ i, (n i : ℝ) ^ 2 ≤ 2 * ∑ i, (Ω i i).im * (n i : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [h.aux_sym_6074 i, sq_nonneg (n i : ℝ)]
  have cross : -∑ i, (Ω i i).im * (n i : ℝ) ^ 2 ≤ 4 * K * ∑ j, n j * (Ω.map im *ᵥ fun i => u i - n i) j := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have a := mul_le_mul_of_nonneg_left (h.aux_le_lem_3141 (fun i => (hn i).1) j) (abs_nonneg (n j : ℝ))
    have b := mul_le_mul_of_nonneg_left (hn j).2 (le_trans (by norm_num) (h.aux_sym_6074 j))
    rw [← abs_mul] at a
    have c := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans a) (show 0 ≤ 4 * K by positivity)
    linarith
  rw [e, add_assoc, add_le_add_iff_left, div_le_iff₀ (by positivity)]
  change _ ≤ _ * (4 * K)
  linarith

def auxDef_10090 (g : ℕ) : ℕ := 8 * (g + 1).factorial + 8 * g * ((4 * (g + 1).factorial * g ^ 2 + 1) ^ g) ^ 2

theorem aux_ne_zero_lem_501 (g : ℕ) : auxDef_10090 g ≠ 0 ∧
    ∀ M ≠ 0, ∀ P : matrixComplexDef_67 g, AuxNs5380 M P → AuxNs4463 M (auxDef_10090 g) P := by
  have hρ := aux_lem_27612 g
  have hR : 8 * ((g + 1).factorial : ℝ) + 8 * g * ((4 * (g + 1).factorial * g ^ 2 + 1) ^ g) ^ 2 ≤ auxDef_10090 g := by
    exact_mod_cast le_rfl
  generalize ((4 * (g + 1).factorial * g ^ 2 + 1) ^ g : ℝ) = ρ at hρ hR
  generalize auxDef_10090 g = R at hR ⊢
  let K : ℝ := (g + 1).factorial
  have K₁ : 1 ≤ K := Nat.one_le_cast.2 (g + 1).factorial_pos
  change 8 * K + _ ≤ _ at hR
  have ρ₀ : 0 ≤ 8 * g * ρ ^ 2 := by positivity
  have R₀ : (0 : ℝ) < R := by linarith
  refine ⟨(Nat.cast_pos.1 R₀).ne', fun M hM P h => ⟨fun x => ?_, fun l => ?_⟩⟩
  · have a := h.reduced.aux_sym_325 x
    have b : 0 ≤ matrixComplexDef_105 P.1 x := h.reduced.aux_sym_5808.2.posSemidef.dotProduct_mulVec_nonneg x
    push_cast at a
    rw [one_div, inv_mul_le_iff₀ R₀, dotProduct]
    simp only [← sq]
    exact a.trans (mul_le_mul_of_nonneg_right (by linarith) b)
  have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  obtain ⟨a, ha⟩ := mulVec_surjective_iff_isUnit.2 h.reduced.aux_sym_5808.2.isUnit fun i => (P.2 i).im
  have form (x) : sumDef_36 P x = matrixComplexDef_105 P.1 (a + x) - matrixComplexDef_105 P.1 a := by
    rw [aux_eq_lem_12991 h.reduced.symm, ha, sumDef_36]
    ring
  have aux_sym_10411 (l : Fin g → ℤ) : ∃ n : Fin g → ℤ, (∀ i, |a i + l i / M - n i| ≤ ρ) ∧
      (∑ i, (n i : ℝ) ^ 2) / (4 * K) ≤ sumDef_36 P fun i => l i / M := by
    obtain ⟨n, h₁, h₂⟩ := hρ P.1 h.reduced (a + fun i => (l i : ℝ) / M)
    have h₃ := h.nonneg fun i => l i - M * n i
    rw [form, show (a + fun i => ((l i - M * n i : ℤ) : ℝ) / M) = fun i => (a + fun i => (l i : ℝ) / M) i - n i by
      funext i
      simp only [Pi.add_apply]
      push_cast
      field_simp
      ring] at h₃
    exact ⟨n, h₁, by rw [form]; linarith⟩
  have small (i) : |a i| ≤ ρ := by
    obtain ⟨n, h₁, h₂⟩ := aux_sym_10411 0
    have z : (n i : ℝ) ^ 2 ≤ 0 := (Finset.single_le_sum (f := fun i => (n i : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (by
        simpa [sumDef_36, matrixComplexDef_105, dotProduct, div_le_iff₀ (show 0 < 4 * K by positivity)] using h₂)
    simpa [eq_zero_of_pow_eq_zero (le_antisymm z (sq_nonneg _))] using h₁ i
  obtain ⟨n, h₁, h₂⟩ := aux_sym_10411 l
  have sum : ∑ i, ((l i : ℝ) / M) ^ 2 ≤ 2 * ∑ i, (n i : ℝ) ^ 2 + 8 * g * ρ ^ 2 := by
    calc _ ≤ ∑ i, (2 * (n i : ℝ) ^ 2 + 8 * ρ ^ 2) := Finset.sum_le_sum fun i _ => by
          have u := abs_le.1 (h₁ i)
          have v := abs_le.1 (small i)
          have w : ((l i : ℝ) / M - n i) ^ 2 ≤ (2 * ρ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
          nlinarith [sq_nonneg ((l i : ℝ) / M - 2 * n i)]
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
  refine le_trans ?_ h₂
  have n₀ : 0 ≤ (∑ i, (n i : ℝ) ^ 2) / (4 * K) := by positivity
  have n₁ := div_mul_cancel₀ (∑ i, (n i : ℝ) ^ 2) (show 4 * K ≠ 0 by positivity)
  rw [sub_le_iff_le_add, div_le_iff₀ R₀]
  generalize (∑ i, (n i : ℝ) ^ 2) / (4 * K) = q at n₀ n₁
  nlinarith [mul_le_mul_of_nonneg_left (show 8 * K ≤ R by linarith) n₀]

theorem aux_ne_zero_lem_472 (g : ℕ) : ∃ R ≠ 0, ∀ M ≠ 0, ∀ P : matrixComplexDef_67 g, AuxNs5380 M P → AuxNs4463 M R P :=
  ⟨_, aux_ne_zero_lem_501 g⟩

theorem compact_le_lem_7 (hM : M ≠ 0) (r : ℝ) : ∃ K : Set (matrixComplexDef_67 g), IsCompact K ∧
    (∀ P ∈ K, aux_sym_4990 P.1) ∧ ∀ P, AuxNs5380 M P → matrixComplexSumDef_3 P.1 ≤ r → P ∈ K := by
  refine ⟨_, (compact_le_lem_4 g r).prod (isCompact_closedBall (0 : Fin g → ℂ) (1 + |r|)),
    fun P hP => hP.1.1.aux_sym_5808, fun P h hr => ⟨⟨h.reduced, hr⟩, ?_⟩⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have key (ε : ℤ) : 0 ≤ ε * (P.1 i i).im * ε + 2 * (ε * (P.2 i).im) := by
    have e := h.nonneg (Pi.single i (ε * M))
    rw [show (fun j => ((Pi.single i (ε * M) : Fin g → ℤ) j : ℝ) / M) = Pi.single i (ε : ℝ) by
      funext j
      by_cases c : j = i <;> simp [c, M₀]] at e
    simpa [sumDef_36, matrixComplexDef_105, Pi.single_apply] using e
  have h₁ := key 1
  have h₂ := key (-1)
  have h₃ : (P.1 i i).im ≤ r := (Finset.single_le_sum (f := fun i => (P.1 i i).im)
    (fun i _ => le_trans (by norm_num) (h.reduced.aux_sym_6074 i)) (Finset.mem_univ i)).trans hr
  have h₄ := h.reduced.aux_sym_6074 i
  have h₅ := le_abs_self r
  push_cast at h₁ h₂
  exact (norm_le_abs_re_add_abs_im _).trans (add_le_add (h.fld_385 i) (abs_le.2 ⟨by linarith, by linarith⟩))

end AuxNs4304
