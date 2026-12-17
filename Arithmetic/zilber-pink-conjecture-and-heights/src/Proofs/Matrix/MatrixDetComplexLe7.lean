import Mathlib
import Proofs.Matrix.MatrixDetLinIndep4
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_5475
open Matrix Complex

private lemma le_of_matrix_lem_42 {n : Type} [Fintype n] {A B : Matrix n n ℝ} {a b : ℝ}
    (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) (i j : n) :
    |(A * B) i j| ≤ Fintype.card n * (a * b) := by
  rw [mul_apply]
  calc |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : n, a * b := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) ((abs_nonneg _).trans (hA i k))
    _ = Fintype.card n * (a * b) := by simp

private lemma le_of_matrix_det_lem_11 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}
    (hY : IsUnit Y.det) {X : ℝ} (hX : 0 ≤ X)
    (h : ∀ m : Fin g → ℝ, m ⬝ᵥ m ≤ X * (m ⬝ᵥ Y *ᵥ m)) (i j : Fin g) : |Y⁻¹ i j| ≤ X := by
  set w : Fin g → ℝ := fun k => Y⁻¹ k j with h_step_1823
  have hw : Y *ᵥ w = Pi.single j 1 := by
    ext k
    have hk := congrFun (congrFun (mul_nonsing_inv Y hY) k) j
    simp only [mul_apply, one_apply] at hk
    simp only [mulVec, dotProduct, h_step_1823, hk, Pi.single_apply]
  have h1 := h w
  rw [hw, dotProduct_single, mul_one] at h1
  have hsq : ∀ k, w k ^ 2 ≤ w ⬝ᵥ w := fun k => by
    have := Finset.single_le_sum (f := fun l => w l * w l) (fun l _ => mul_self_nonneg (w l))
      (Finset.mem_univ k)
    simpa [dotProduct, sq] using this
  have hj : w j ≤ X := by nlinarith [hsq j]
  have hi : w i ^ 2 ≤ X ^ 2 := by nlinarith [hsq i, hsq j]
  exact abs_le_of_sq_le_sq' hi hX |> fun h => abs_le.mpr h

private lemma le_of_norm_lem_11 {g : ℕ} {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) {X : ℝ} (hX : 1 ≤ X)
    (h_step_1308 : ∀ i j, ‖τ i j‖ ≤ X) (aux_sym_4336 : ∀ m : Fin g → ℝ, m ⬝ᵥ m ≤ X * (m ⬝ᵥ τ.map im *ᵥ m))
    (a b : Fin g ⊕ Fin g) : |aux_sym_5531 τ a b| ≤ ((g : ℝ) + 1) ^ 2 * X ^ 3 := by
  have hY : (τ.map im).PosDef := hτ.2
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_step_54353 : 0 ≤ X := by linarith
  have h_step_20093 : ∀ i j, |τ.map im i j| ≤ X := fun i j => (abs_im_le_norm _).trans (h_step_1308 i j)
  have h_step_52087 : ∀ i j, |τ.map re i j| ≤ X := fun i j => (abs_re_le_norm _).trans (h_step_1308 i j)
  have h_step_23325 : ∀ i j, |(τ.map im)⁻¹ i j| ≤ X :=
    le_of_matrix_det_lem_11 ((isUnit_iff_isUnit_det _).mp hY.isUnit) h_step_54353 aux_sym_4336
  have h_step_7050 := le_of_matrix_lem_42 h_step_52087 h_step_23325
  have h_step_27511 := le_of_matrix_lem_42 h_step_23325 h_step_52087
  have h_step_50195 := le_of_matrix_lem_42 h_step_7050 h_step_52087
  simp only [Fintype.card_fin] at h_step_7050 h_step_27511 h_step_50195
  have h_step_21443 : X * X ≤ X ^ 3 := by nlinarith
  have h_step_670 : X ≤ X ^ 3 := by nlinarith
  have e1 : (g : ℝ) * (X * X) ≤ g * X ^ 3 := mul_le_mul_of_nonneg_left h_step_21443 hg
  have e2 : 0 ≤ (g : ℝ) * X ^ 3 := by positivity
  have aux_sym_7858 : 0 ≤ (g : ℝ) ^ 2 * X ^ 3 := by positivity
  have hK : ((g : ℝ) + 1) ^ 2 * X ^ 3 = g ^ 2 * X ^ 3 + 2 * (g * X ^ 3) + X ^ 3 := by ring
  have aux_sym_755 : (g : ℝ) * (g * (X * X) * X) = g ^ 2 * X ^ 3 := by ring
  rw [hK]
  rcases a with i | i <;> rcases b with j | j
  · simp only [aux_sym_5531, fromBlocks_apply₁₁]
    linarith [h_step_7050 i j]
  · simp only [aux_sym_5531, fromBlocks_apply₁₂, Matrix.neg_apply, abs_neg, Matrix.add_apply]
    linarith [abs_add_le (τ.map im i j) ((τ.map re * (τ.map im)⁻¹ * τ.map re) i j), h_step_20093 i j,
      h_step_50195 i j]
  · simp only [aux_sym_5531, fromBlocks_apply₂₁]
    linarith [h_step_23325 i j]
  · simp only [aux_sym_5531, fromBlocks_apply₂₂, Matrix.neg_apply, abs_neg]
    linarith [h_step_27511 i j]

private lemma sum_le_of_matrix_lem_16 {n : Type} [Fintype n] (A : Matrix n n ℝ) (i j : n) :
    |A i j| ≤ ∑ k, ∑ l, |A k l| :=
  (Finset.single_le_sum (f := fun l => |A i l|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun k => ∑ l, |A k l|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

private lemma aux_le_lem_1670 {g : ℕ} (γ : aux_sym_5458 g) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (K : AuxNs196 g ℝ) (B : ℝ), (∀ a b, |K a b| ≤ B) →
      ∀ a b, |auxDef_13176 ℝ γ K a b| ≤ G * B := by
  refine ⟨(Fintype.card (Fin g ⊕ Fin g) : ℝ) ^ 2 *
      ((∑ k, ∑ l, |aux_sym_2041 ℝ γ k l|) * ∑ k, ∑ l, |aux_sym_2041 ℝ γ⁻¹ k l|), by positivity,
    fun K B hK a b => ?_⟩
  have h1 := le_of_matrix_lem_42 (sum_le_of_matrix_lem_16 (aux_sym_2041 ℝ γ)) hK
  have h2 := le_of_matrix_lem_42 h1 (sum_le_of_matrix_lem_16 (aux_sym_2041 ℝ γ⁻¹)) a b
  simp only [auxDef_13176]
  exact h2.trans_eq (by ring)

private lemma le_of_matrix_lem_8 {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} {X : ℝ}
    (hA : ∀ i j, |A i j| ≤ X) (m : Fin g → ℝ) : m ⬝ᵥ A *ᵥ m ≤ g * X * (m ⬝ᵥ m) := by
  have key : ∀ i j, m i * (A i j * m j) ≤ X * (m i ^ 2 + m j ^ 2) / 2 := by
    intro i j
    have h_step_54353 : 0 ≤ X := (abs_nonneg _).trans (hA i j)
    have h1 : |m i * (A i j * m j)| ≤ X * (|m i| * |m j|) := by
      rw [abs_mul, abs_mul]
      nlinarith [abs_nonneg (m i), abs_nonneg (m j), hA i j,
        mul_nonneg (abs_nonneg (m i)) (abs_nonneg (m j))]
    have h2 : |m i| * |m j| ≤ (m i ^ 2 + m j ^ 2) / 2 := by
      nlinarith [sq_nonneg (|m i| - |m j|), sq_abs (m i), sq_abs (m j)]
    calc m i * (A i j * m j) ≤ |m i * (A i j * m j)| := le_abs_self _
      _ ≤ X * (|m i| * |m j|) := h1
      _ ≤ X * ((m i ^ 2 + m j ^ 2) / 2) := mul_le_mul_of_nonneg_left h2 h_step_54353
      _ = X * (m i ^ 2 + m j ^ 2) / 2 := by ring
  calc m ⬝ᵥ A *ᵥ m = ∑ i, ∑ j, m i * (A i j * m j) := by
        simp [dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, X * (m i ^ 2 + m j ^ 2) / 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j
    _ = g * X * (m ⬝ᵥ m) := by
        simp only [mul_add, add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
        simp only [dotProduct, sq]
        ring

private lemma norm_le_lem_123 {g : ℕ} {τ : aux_sym_3628 g}
    (hτ : τ ∈ aux_sym_5808 g) {X : ℝ} (hX : 1 ≤ X) (aux_sym_5952 : ∀ a b, |aux_sym_5531 τ a b| ≤ X) :
    (∀ i j, ‖τ i j‖ ≤ ((g : ℝ) + 1) * X ^ 2) ∧
      ∀ m : Fin g → ℝ, m ⬝ᵥ m ≤ ((g : ℝ) + 1) * X ^ 2 * (m ⬝ᵥ τ.map im *ᵥ m) := by
  obtain ⟨hsymm, hY⟩ := hτ
  set Y := τ.map im with h_step_47949
  set R := τ.map re with h_step_40938
  have h_step_54353 : 0 ≤ X := zero_le_one.trans hX
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have aux_sym_6395 : IsUnit Y.det := (isUnit_iff_isUnit_det Y).mp hY.isUnit
  have h_step_44914 : Y⁻¹ * Y = 1 := nonsing_inv_mul Y aux_sym_6395
  have hA : (Y⁻¹).PosDef := hY.inv
  have hRs : Rᴴ = R := by
    rw [conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp [h_step_40938, ← hsymm.apply i j]
  have h21 : ∀ i j, |Y⁻¹ i j| ≤ X := fun i j => by
    simpa [aux_sym_5531, h_step_47949, h_step_40938] using aux_sym_5952 (Sum.inr i) (Sum.inl j)
  have h12 : ∀ i j, |(Y + R * Y⁻¹ * R) i j| ≤ X := fun i j => by
    have h := aux_sym_5952 (Sum.inl i) (Sum.inr j)
    simp [aux_sym_5531] at h
    have e : (Y + R * Y⁻¹ * R) i j = -(-(R * Y⁻¹ * R) i j + -(τ i j).im) := by
      simp [Matrix.add_apply, h_step_47949]
    rw [e, abs_neg]
    exact h
  have h_step_11541 : ∀ i j, |(R * Y⁻¹) i j| ≤ X := fun i j => by
    simpa [aux_sym_5531, h_step_47949, h_step_40938] using aux_sym_5952 (Sum.inl i) (Sum.inl j)
  have hdiag : ∀ i, Y i i ≤ X := fun i => by
    have h0 : 0 ≤ (R * Y⁻¹ * R) i i := by
      have := (hA.posSemidef.conjTranspose_mul_mul_same R).diag_nonneg (i := i)
      rwa [hRs] at this
    have := h12 i i
    rw [Matrix.add_apply] at this
    linarith [le_abs_self (Y i i + (R * Y⁻¹ * R) i i)]
  have h_step_13002 : ∀ i j, |Y i j| ≤ X := fun i j => by
    have hcs := hY.star_dotProduct_mulVec_mul_le (Pi.single i 1) (Pi.single j 1)
    simp only [star_trivial, mulVec_single_one, single_dotProduct, one_mul, col_apply] at hcs
    have hi := hdiag i
    have hj := hdiag j
    have aux_sym_8999 : 0 < Y i i := hY.diag_pos
    have hj0 : 0 < Y j j := hY.diag_pos
    rw [abs_le]
    constructor <;> nlinarith
  have h_step_36243 : ∀ i j, |R i j| ≤ g * X ^ 2 := fun i j => by
    have hR : R = R * Y⁻¹ * Y := by rw [mul_assoc, h_step_44914, mul_one]
    rw [hR]
    have := le_of_matrix_lem_42 h_step_11541 h_step_13002 i j
    simpa [sq] using this
  refine ⟨fun i j => ?_, fun m => ?_⟩
  · calc ‖τ i j‖ ≤ |(τ i j).re| + |(τ i j).im| := norm_le_abs_re_add_abs_im _
      _ = |R i j| + |Y i j| := rfl
      _ ≤ g * X ^ 2 + X := add_le_add (h_step_36243 i j) (h_step_13002 i j)
      _ ≤ ((g : ℝ) + 1) * X ^ 2 := by nlinarith
  · have hm := hA.star_dotProduct_mulVec_mul_le m (Y *ᵥ m)
    have e1 : Y⁻¹ *ᵥ (Y *ᵥ m) = m := by rw [mulVec_mulVec, h_step_44914, one_mulVec]
    simp only [star_trivial, e1] at hm
    rw [dotProduct_comm (Y *ᵥ m) m] at hm
    have hq : 0 ≤ m ⬝ᵥ Y *ᵥ m := by
      simpa using hY.posSemidef.dotProduct_mulVec_nonneg m
    have hb := le_of_matrix_lem_8 h21 m
    have hs : 0 ≤ m ⬝ᵥ m := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (m i)
    have h_step_26865 : X ≤ X ^ 2 := by nlinarith
    have hX2 : (g : ℝ) * X ≤ ((g : ℝ) + 1) * X ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h_step_26865 hg, sq_nonneg X]
    rcases hs.eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · have h3 : m ⬝ᵥ m * (m ⬝ᵥ m) ≤ m ⬝ᵥ m * (g * X * (m ⬝ᵥ Y *ᵥ m)) := by
        calc m ⬝ᵥ m * (m ⬝ᵥ m) ≤ m ⬝ᵥ Y⁻¹ *ᵥ m * (m ⬝ᵥ Y *ᵥ m) := hm
          _ ≤ g * X * (m ⬝ᵥ m) * (m ⬝ᵥ Y *ᵥ m) := mul_le_mul_of_nonneg_right hb hq
          _ = m ⬝ᵥ m * (g * X * (m ⬝ᵥ Y *ᵥ m)) := by ring
      have h4 := le_of_mul_le_mul_left h3 hpos
      nlinarith

private lemma aux_lem_22252 (hJ2 : aux_sym_2033) {g : ℕ} {c : ℝ} (hc : 0 < c) {τ : aux_sym_3628 g}
    (hτ : AuxNs143 c τ) : aux_sym_1601 (aux_sym_1184 τ) ((1 / 2 + 1 / c + 1 / c ^ 2) * (1 + sumDef_219 τ)) := by
  obtain ⟨hs, hdiag, hoff, h_step_30468, aux_sym_8919⟩ := hτ
  have hT : ∀ k, (τ k k).im ≤ sumDef_219 τ := fun k =>
    Finset.single_le_sum (f := fun i => (τ i i).im) (fun i _ => hc.le.trans (hdiag i))
      (Finset.mem_univ k)
  have aux_sym_4786 : 0 ≤ sumDef_219 τ := Finset.sum_nonneg fun i _ => hc.le.trans (hdiag i)
  have ha : 0 ≤ 1 / c := by positivity
  have hb : 0 ≤ 1 / c ^ 2 := by positivity
  have hK : 1 / c ^ 2 ≤ (1 / 2 + 1 / c + 1 / c ^ 2) * (1 + sumDef_219 τ) := by nlinarith
  refine ⟨fun p => ?_, fun m => ?_⟩
  · show ‖τ p.1.1 p.1.2‖ ≤ _
    have h1 := norm_le_abs_re_add_abs_im (τ p.1.1 p.1.2)
    have h2 := aux_sym_8919 p.1.1 p.1.2
    have h3 : |(τ p.1.1 p.1.2).im| ≤ sumDef_219 τ * (1 / c) := by
      rw [← div_eq_mul_one_div, le_div_iff₀ hc, mul_comm]
      exact (hoff _ _).trans (hT _)
    nlinarith
  · rw [(hJ2 g).1 τ hs]
    set q := m ⬝ᵥ τ.map im *ᵥ m
    have hmm : 0 ≤ m ⬝ᵥ m := Finset.sum_nonneg fun i _ => mul_self_nonneg (m i)
    have aux_sym_4074 : c * (m ⬝ᵥ m) ≤ ∑ i, (τ i i).im * m i ^ 2 := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        nlinarith [mul_nonneg (sub_nonneg.2 (hdiag i)) (sq_nonneg (m i))]
    have hq : c ^ 2 * (m ⬝ᵥ m) ≤ q := by
      have := h_step_30468 m
      nlinarith
    have aux_sym_2439 : 0 ≤ q := le_trans (by positivity) hq
    calc m ⬝ᵥ m = 1 / c ^ 2 * (c ^ 2 * (m ⬝ᵥ m)) := by field_simp
      _ ≤ 1 / c ^ 2 * q := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hK aux_sym_2439

private lemma norm_le_lem_247 {g : ℕ} {v : complexDef_360 g} {X : ℝ} (h : ∀ p, ‖v p‖ ≤ X) (i j : Fin g) :
    ‖sym v i j‖ ≤ X := by
  simp only [sym, of_apply]
  split_ifs <;> exact h _

theorem aux_lem_12748 : auxDef_7402 := by
  intro hJ2 aux_sym_9446 g
  refine ⟨fun γ => ?_, fun c hc => ⟨_, fun τ hτ => aux_lem_22252 hJ2 hc hτ⟩⟩
  obtain ⟨G, hG, aux_sym_1012⟩ := aux_le_lem_1670 γ
  refine ⟨((g : ℝ) + 1) * ((G + 1) * ((g : ℝ) + 1) ^ 2) ^ 2, fun v aux_sym_6589 X hX h_step_40194 => ?_⟩
  have hτ : sym v ∈ aux_sym_5808 g := aux_sym_6589
  have h_step_19878 : ∀ a b, |aux_sym_10930 v a b| ≤ ((g : ℝ) + 1) ^ 2 * X ^ 3 :=
    le_of_norm_lem_11 hτ hX (norm_le_lem_247 h_step_40194.1) h_step_40194.2
  set X' := (G + 1) * ((g : ℝ) + 1) ^ 2 * X ^ 3 with hX'
  have hk : 1 ≤ ((g : ℝ) + 1) ^ 2 * X ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]))
      (one_le_pow₀ hX)
  have h_step_4335 : 1 ≤ X' := by rw [hX', mul_assoc]; nlinarith
  obtain ⟨-, hw, -, -⟩ := (hJ2 g).2.2.2 γ v aux_sym_6589
  have h_step_34225 : ∀ a b, |aux_sym_5531 (sym (auxDef_2809 γ v)) a b| ≤ X' := by
    intro a b
    have h := aux_sym_1012 (aux_sym_10930 v) _ h_step_19878 a b
    rw [← ((aux_sym_9446 g).2.2 γ).2 v aux_sym_6589] at h
    calc |aux_sym_5531 (sym (auxDef_2809 γ v)) a b| ≤ G * (((g : ℝ) + 1) ^ 2 * X ^ 3) := h
      _ ≤ X' := by rw [hX', mul_assoc]; nlinarith
  obtain ⟨h_step_1308, aux_sym_4336⟩ := norm_le_lem_123 hw h_step_4335 h_step_34225
  refine ⟨fun p => ?_, fun m => (aux_sym_4336 m).trans_eq (by rw [hX']; ring)⟩
  have hp : auxDef_2809 γ v p = sym (auxDef_2809 γ v) p.1.1 p.1.2 := by simp only [sym, of_apply, p.2, dite_true]
  rw [hp]
  exact (h_step_1308 _ _).trans_eq (by rw [hX']; ring)

end aux_sym_9078.aux_sym_5475
