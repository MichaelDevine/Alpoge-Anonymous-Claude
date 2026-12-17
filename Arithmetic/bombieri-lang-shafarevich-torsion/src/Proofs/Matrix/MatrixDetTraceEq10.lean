import Mathlib
import Proofs.Scheme.SchemeMvpolyPoly
import Proofs.MvPolynomial.MvpolyMatrixSubmodule31
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078
open Matrix
variable {g : ℕ}

private theorem aux_eq_lem_12045 (c : aux_sym_5458 g) : c.1 * (c⁻¹).1 = 1 := by
  exact congrArg Subtype.val (mul_inv_cancel c)

private theorem aux_eq_lem_7553 (c : aux_sym_5458 g) : (c⁻¹).1 * c.1 = 1 := by
  exact congrArg Subtype.val (inv_mul_cancel c)

private theorem aux_eq_lem_4133 (x y : AuxNs196 g ℚ) : toR (x * y) = toR x * toR y :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private theorem aux_sym_2869 (x y : AuxNs196 g ℤ) : aux_sym_345 (x * y) = aux_sym_345 x * aux_sym_345 y :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private theorem aux_eq_lem_11230 (x y : AuxNs196 g ℤ) : toR (aux_sym_345 (x * y)) = toR (aux_sym_345 x) * toR (aux_sym_345 y) := by
  rw [aux_sym_2869, aux_eq_lem_4133]

private theorem aux_lt_lem_75 (z : AuxNs196 g ℚ) : ∃ (D : ℕ) (w : AuxNs196 g ℤ), 0 < D ∧ aux_sym_345 w = (D : ℚ) • z := by
  set D := ∏ i, ∏ j, (z i j).den
  have hD : 0 < D := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (z i j).den_pos
  have h : ∀ i j, ∃ m : ℤ, (m : ℚ) = D * z i j := by
    intro i j
    obtain ⟨k, hk⟩ : (z i j).den ∣ D :=
      (Finset.dvd_prod_of_mem (fun j => (z i j).den) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ j, (z i j).den) (Finset.mem_univ i))
    refine ⟨k * (z i j).num, ?_⟩
    rw [hk]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose w hw using h
  exact ⟨D, Matrix.of w, hD, by ext i j; simp [aux_sym_345, hw]⟩

private theorem trace_le_lem_6 {P : AuxNs196 g ℝ} (hP : P.PosDef) (c : ℝ) :
    {w : AuxNs196 g ℤ | (toR (aux_sym_345 w) * (P⁻¹ * (toR (aux_sym_345 w))ᵀ * P)).trace ≤ c}.Finite := by
  have hH := hP.isHermitian
  set U : AuxNs196 g ℝ := ↑hH.eigenvectorUnitary with hU
  set s : aux_sym_6975 g → ℝ := fun i => Real.sqrt (hH.eigenvalues i) with hs
  have hd : ∀ i, 0 < hH.eigenvalues i := hP.eigenvalues_pos
  have hs0 : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (hd i)
  have hss : ∀ i, s i * s i = hH.eigenvalues i := fun i => Real.mul_self_sqrt (hd i).le
  have h_step_27764 : Uᵀ * U = 1 := by
    have := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hUU' : U * Uᵀ = 1 := by
    have := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hPs : P = U * diagonal hH.eigenvalues * Uᵀ := by
    have := hH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at this
    simpa using this
  set R : AuxNs196 g ℝ := diagonal s * Uᵀ with hR
  set h_step_50681 : AuxNs196 g ℝ := U * diagonal (fun i => (s i)⁻¹) with h_step_21673
  have h_step_12191 : R * h_step_50681 = 1 := by
    rw [hR, h_step_21673, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, h_step_27764, Matrix.one_mul, diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hs0 i).ne'
  have h_step_42527 : h_step_50681 * R = 1 := by
    rw [hR, h_step_21673, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    have : (fun i => (s i)⁻¹ * s i) = fun _ => (1 : ℝ) := by
      funext i; exact inv_mul_cancel₀ (hs0 i).ne'
    rw [this, diagonal_one, Matrix.one_mul, hUU']
  have h_step_40584 : Rᵀ * R = P := by
    rw [hR, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (diagonal s), diagonal_mul_diagonal, hPs, Matrix.mul_assoc]
    congr 3; funext i; exact hss i
  have h_step_24771 : P⁻¹ = h_step_50681 * h_step_50681ᵀ := by
    apply inv_eq_right_inv
    rw [← h_step_40584, Matrix.mul_assoc, ← Matrix.mul_assoc R, h_step_12191, Matrix.one_mul, ← transpose_mul,
      h_step_42527, transpose_one]
  clear_value R h_step_50681
  have hQ : ∀ W : AuxNs196 g ℝ, (W * (P⁻¹ * Wᵀ * P)).trace =
      ((R * W * h_step_50681) * (R * W * h_step_50681)ᵀ).trace := by
    intro W
    rw [h_step_24771, ← h_step_40584, transpose_mul, transpose_mul]
    have e1 : W * (h_step_50681 * h_step_50681ᵀ * Wᵀ * (Rᵀ * R)) = (W * (h_step_50681 * h_step_50681ᵀ * Wᵀ * Rᵀ)) * R := by
      simp only [Matrix.mul_assoc]
    have e2 : R * W * h_step_50681 * (h_step_50681ᵀ * (Wᵀ * Rᵀ)) = R * (W * (h_step_50681 * h_step_50681ᵀ * Wᵀ * Rᵀ)) := by
      simp only [Matrix.mul_assoc]
    rw [e1, e2, trace_mul_comm]
  have hsq : ∀ X : AuxNs196 g ℝ, ∀ a b, |X a b| ≤ 1 + (X * Xᵀ).trace := by
    intro X a b
    have aux_sym_6778 : (X * Xᵀ).trace = ∑ i, ∑ j, X i j * X i j := by
      simp [trace, mul_apply]
    have hle : X a b * X a b ≤ ∑ i, ∑ j, X i j * X i j := by
      have h1 : X a b * X a b ≤ ∑ j, X a j * X a j :=
        Finset.single_le_sum (f := fun j => X a j * X a j) (fun j _ => mul_self_nonneg _)
          (Finset.mem_univ b)
      have h2 : ∑ j, X a j * X a j ≤ ∑ i, ∑ j, X i j * X i j :=
        Finset.single_le_sum (f := fun i => ∑ j, X i j * X i j)
          (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _) (Finset.mem_univ a)
      linarith
    rw [aux_sym_6778]
    nlinarith [sq_abs (X a b), sq_nonneg (|X a b| - 1)]
  set aux_sym_2926 : aux_sym_6975 g → aux_sym_6975 g → ℝ := fun i j => (1 + c) * ∑ a, ∑ b, |h_step_50681 i a| * |R b j| with aux_sym_7917
  refine (Set.finite_Icc (fun i j => -⌈aux_sym_2926 i j⌉) (fun i j => ⌈aux_sym_2926 i j⌉) :
    (Set.Icc _ _ : Set (aux_sym_6975 g → aux_sym_6975 g → ℤ)).Finite).subset ?_
  intro w hw
  set W := toR (aux_sym_345 w) with hW
  set X := R * W * h_step_50681 with hX
  have h_step_50407 : W = h_step_50681 * X * R := by
    rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_step_42527, Matrix.one_mul, Matrix.mul_assoc,
      h_step_42527, Matrix.mul_one]
  have h_step_18364 : (X * Xᵀ).trace ≤ c := by rw [hX, ← hQ]; exact hw
  have h_step_1308 : ∀ i j, |(w i j : ℝ)| ≤ aux_sym_2926 i j := by
    intro i j
    have h_step_498 : (w i j : ℝ) = W i j := by rw [hW]; exact (Rat.cast_intCast _).symm
    rw [h_step_498, h_step_50407]
    simp only [mul_apply]
    calc |∑ b, (∑ a, h_step_50681 i a * X a b) * R b j|
        ≤ ∑ b, |(∑ a, h_step_50681 i a * X a b) * R b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, (∑ a, |h_step_50681 i a| * (1 + c)) * |R b j| := by
          gcongr with b _
          rw [abs_mul]
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [abs_mul]
          gcongr
          exact (hsq X a b).trans (by linarith)
      _ = aux_sym_2926 i j := by
          rw [aux_sym_7917]
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have h := (abs_le.1 (h_step_1308 i j)).1
    have : -(⌈aux_sym_2926 i j⌉ : ℝ) ≤ w i j := le_trans (neg_le_neg (Int.le_ceil _)) h
    exact_mod_cast this
  · have h := (abs_le.1 (h_step_1308 i j)).2
    exact Int.cast_le.1 (h.trans (Int.le_ceil _))

private theorem matrix_lem_64 (β : aux_sym_5458 g) (h : AuxNs1940 4 β.1 1 ∨ AuxNs1940 4 β.1 (-1)) (p q : aux_sym_6975 g × aux_sym_6975 g) :
    (4 : ℤ) ∣ ((Matrix.of fun p q : aux_sym_6975 g × aux_sym_6975 g => β.1 p.1 q.1 * (β⁻¹ : aux_sym_5458 g).1 q.2 p.2) - 1) p q := by
  have aux_sym_3024 : ∀ A B : AuxNs196 g ℤ, AuxNs1940 4 A B →
      A.map (Int.castRingHom (ZMod 4)) = B.map (Int.castRingHom (ZMod 4)) := by
    intro A B hAB
    ext i j
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((A - B) i j) 4).2 (by exact_mod_cast hAB i j)
    simpa [sub_eq_zero] using this
  obtain ⟨s, hs, hss⟩ : ∃ s : ZMod 4, β.1.map (Int.castRingHom (ZMod 4)) = s • 1 ∧ s * s = 1 := by
    rcases h with h | h
    · exact ⟨1, by simpa using aux_sym_3024 _ _ h, by decide⟩
    · refine ⟨-1, ?_, by decide⟩
      rw [aux_sym_3024 _ _ h]
      ext i j
      by_cases hij : i = j <;> simp [hij]
  have hinv : (β⁻¹ : aux_sym_5458 g).1.map (Int.castRingHom (ZMod 4)) = s • 1 := by
    have h1 := congrArg (Matrix.map · (Int.castRingHom (ZMod 4))) (aux_eq_lem_7553 β)
    simp only [Matrix.map_mul, hs, Matrix.mul_smul, Matrix.mul_one, Matrix.map_one,
      map_zero, map_one] at h1
    calc (β⁻¹ : aux_sym_5458 g).1.map (Int.castRingHom (ZMod 4))
        = (s * s) • (β⁻¹ : aux_sym_5458 g).1.map (Int.castRingHom (ZMod 4)) := by rw [hss, one_smul]
      _ = s • 1 := by rw [mul_smul, h1]
  have he : ∀ (A : AuxNs196 g ℤ), A.map (Int.castRingHom (ZMod 4)) = s • 1 → ∀ i j,
      (A i j : ZMod 4) = s * (1 : AuxNs196 g (ZMod 4)) i j := by
    intro A hA i j
    simpa using congrFun (congrFun hA i) j
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1
  obtain ⟨p1, p2⟩ := p
  obtain ⟨aux_sym_1323, aux_sym_1492⟩ := q
  simp only [Matrix.sub_apply, Matrix.of_apply, Int.cast_sub, Int.cast_mul, he _ hs, he _ hinv,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : p1 = aux_sym_1323 <;> by_cases h2 : p2 = aux_sym_1492
  · simp [h1, h2, hss]
  · simp [h1, h2, Ne.symm h2]
  · simp [h1, h2]
  · simp [h1, h2, Ne.symm h2]

private theorem aux_lem_9374 (β : aux_sym_5458 g) (m : AuxNs196 g ℤ) :
    (Matrix.of fun p q : aux_sym_6975 g × aux_sym_6975 g => β.1 p.1 q.1 * (β⁻¹ : aux_sym_5458 g).1 q.2 p.2) *ᵥ
      (fun p => m p.1 p.2) = fun p => (β.1 * m * (β⁻¹).1) p.1 p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private theorem matrix_eq_lem_31 (β : aux_sym_5458 g) (w : AuxNs196 g ℤ) (n : ℕ) :
    (Matrix.of fun p q : aux_sym_6975 g × aux_sym_6975 g => β.1 p.1 q.1 * (β⁻¹ : aux_sym_5458 g).1 q.2 p.2) ^ n *ᵥ
      (fun p => w p.1 p.2) = fun p => ((β ^ n).1 * w * ((β ^ n)⁻¹).1) p.1 p.2 := by
  induction n with
  | zero => funext p; simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, aux_lem_9374, pow_succ', _root_.mul_inv_rev]
    simp only [Submonoid.coe_mul, Matrix.mul_assoc]

private theorem aux_eq_lem_13167 (hL2 : AuxNs459) (β : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_9137 (aux_sym_47 β.1 τ) = (toR (aux_sym_345 (β⁻¹).1))ᵀ * aux_sym_9137 τ * toR (aux_sym_345 (β⁻¹).1) := by
  have hα := ((hL2 g).2.1 β).1
  have hcx := (((hL2 g).2.2.2 _ hα).2 τ hτ).2.1
  have h_step_955 : toR (aux_sym_345 β.1) * toR (aux_sym_345 (β⁻¹).1) = 1 := by
    rw [← aux_eq_lem_11230, aux_eq_lem_12045]; simp [toR, aux_sym_345]
  have hinv : (toR (aux_sym_345 β.1))⁻¹ = toR (aux_sym_345 (β⁻¹).1) := Matrix.inv_eq_right_inv h_step_955
  have aux_sym_2720 : (toR (aux_sym_345 β.1))ᵀ * J (Fin g) ℝ * toR (aux_sym_345 β.1) = J (Fin g) ℝ := by
    have h' := congrArg (fun m => toR (aux_sym_345 m)) (SymplecticGroup.mem_iff'.1 β.2)
    have aux_sym_5952 : toR (aux_sym_345 (J (Fin g) ℤ)) = J (Fin g) ℝ := by
      exact (congrArg (Matrix.map · (Rat.cast : ℚ → ℝ)) (Matrix.map_J (Fin g) (Int.castRingHom ℚ))).trans
        (Matrix.map_J (Fin g) (Rat.castHom ℝ))
    have hT : toR (aux_sym_345 β.1ᵀ) = (toR (aux_sym_345 β.1))ᵀ := by simp [toR, aux_sym_345, Matrix.transpose_map]
    simpa only [aux_eq_lem_11230, aux_sym_5952, hT] using h'
  have aux_sym_5952 : J (Fin g) ℝ * toR (aux_sym_345 β.1) = (toR (aux_sym_345 (β⁻¹).1))ᵀ * J (Fin g) ℝ := by
    calc J (Fin g) ℝ * toR (aux_sym_345 β.1)
        = (toR (aux_sym_345 β.1) * toR (aux_sym_345 (β⁻¹).1))ᵀ * J (Fin g) ℝ * toR (aux_sym_345 β.1) := by
          rw [h_step_955, Matrix.transpose_one, Matrix.one_mul]
      _ = (toR (aux_sym_345 (β⁻¹).1))ᵀ * ((toR (aux_sym_345 β.1))ᵀ * J (Fin g) ℝ * toR (aux_sym_345 β.1)) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (toR (aux_sym_345 (β⁻¹).1))ᵀ * J (Fin g) ℝ := by rw [aux_sym_2720]
  rw [aux_sym_9137, aux_sym_9137, (hL2 g).1, hcx, hinv]
  calc -(J (Fin g) ℝ * (toR (aux_sym_345 β.1) * aux_sym_822 τ * toR (aux_sym_345 (β⁻¹).1)))
      = -(J (Fin g) ℝ * toR (aux_sym_345 β.1) * aux_sym_822 τ * toR (aux_sym_345 (β⁻¹).1)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [aux_sym_5952]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

private theorem aux_eq_lem_9225 {𝔩 : Lie g} {β : aux_sym_5458 g} (h : aux_sym_8668 (aux_sym_345 β.1) 𝔩 𝔩) {W : AuxNs196 g ℝ}
    (hW : ∀ A ∈ 𝔩, W * toR A = toR A * W) (A : AuxNs196 g ℚ) (hA : A ∈ 𝔩) :
    toR (aux_sym_345 β.1) * W * toR (aux_sym_345 (β⁻¹).1) * toR A = toR A * (toR (aux_sym_345 β.1) * W * toR (aux_sym_345 (β⁻¹).1)) := by
  have h_step_8187 : aux_sym_345 β.1 * aux_sym_345 (β⁻¹).1 = 1 := by rw [← aux_sym_2869, aux_eq_lem_12045]; simp [aux_sym_345]
  have hA' : aux_sym_345 (β⁻¹).1 * A * aux_sym_345 β.1 ∈ 𝔩 := by
    apply (h _).2
    rw [Matrix.inv_eq_right_inv h_step_8187]
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, h_step_8187, Matrix.one_mul, Matrix.mul_assoc, h_step_8187, Matrix.mul_one]
  have hc := hW _ hA'
  simp only [aux_eq_lem_4133] at hc
  have hR1 : toR (aux_sym_345 β.1) * toR (aux_sym_345 (β⁻¹).1) = 1 := by rw [← aux_eq_lem_4133, h_step_8187]; simp [toR]
  calc toR (aux_sym_345 β.1) * W * toR (aux_sym_345 (β⁻¹).1) * toR A
      = toR (aux_sym_345 β.1) * (W * (toR (aux_sym_345 (β⁻¹).1) * toR A * toR (aux_sym_345 β.1))) * toR (aux_sym_345 (β⁻¹).1) := by
        simp only [Matrix.mul_assoc, hR1, Matrix.mul_one]
    _ = toR (aux_sym_345 β.1) * (toR (aux_sym_345 (β⁻¹).1) * toR A * toR (aux_sym_345 β.1) * W) * toR (aux_sym_345 (β⁻¹).1) := by
        rw [hc]
    _ = toR A * (toR (aux_sym_345 β.1) * W * toR (aux_sym_345 (β⁻¹).1)) := by
        simp only [← Matrix.mul_assoc, hR1, Matrix.one_mul]

private theorem trace_lem (aux_sym_9303 : AuxNs382) (hL2 : AuxNs459) (aux_sym_5782 : AuxNs6806) {𝔩 : Lie g} {τ : aux_sym_3628 g} {β : aux_sym_5458 g}
    (hN : aux_sym_5787 𝔩 τ) (h_step_37521 : aux_sym_47 β.1 τ ∈ aux_sym_179 𝔩 τ) {W : AuxNs196 g ℝ}
    (hW : ∀ A ∈ 𝔩, toR (aux_sym_345 β.1) * W * toR (aux_sym_345 (β⁻¹).1) * toR A =
      toR A * (toR (aux_sym_345 β.1) * W * toR (aux_sym_345 (β⁻¹).1))) :
    (toR (aux_sym_345 β.1) * W * toR (aux_sym_345 (β⁻¹).1) * ((aux_sym_9137 τ)⁻¹ *
      (toR (aux_sym_345 β.1) * W * toR (aux_sym_345 (β⁻¹).1))ᵀ * aux_sym_9137 τ)).trace = (W * ((aux_sym_9137 τ)⁻¹ * Wᵀ * aux_sym_9137 τ)).trace := by
  have h_step_21241 := (aux_sym_5782 g 𝔩 τ _ hN hW).2 _ h_step_37521
  rw [aux_eq_lem_13167 hL2 β hN.1] at h_step_21241
  set B := toR (aux_sym_345 β.1) with hB
  set aux_sym_10649 := toR (aux_sym_345 (β⁻¹).1) with hBi
  set P := aux_sym_9137 τ with hP
  have hR1 : B * aux_sym_10649 = 1 := by rw [hB, hBi, ← aux_eq_lem_11230, aux_eq_lem_12045]; simp [toR, aux_sym_345]
  have h_step_2433 : aux_sym_10649 * B = 1 := by rw [hB, hBi, ← aux_eq_lem_11230, aux_eq_lem_7553]; simp [toR, aux_sym_345]
  have aux_sym_10464 : Bᵀ * aux_sym_10649ᵀ = 1 := by rw [← Matrix.transpose_mul, h_step_2433, Matrix.transpose_one]
  have aux_sym_6395 : IsUnit P.det := by rw [((aux_sym_9303 g).1 τ hN.1).2.2.2.1]; exact isUnit_one
  have h_step_40482 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P aux_sym_6395
  have hinv : (aux_sym_10649ᵀ * P * aux_sym_10649)⁻¹ = B * P⁻¹ * Bᵀ := by
    apply Matrix.inv_eq_left_inv
    calc B * P⁻¹ * Bᵀ * (aux_sym_10649ᵀ * P * aux_sym_10649) = B * (P⁻¹ * (Bᵀ * aux_sym_10649ᵀ) * P) * aux_sym_10649 := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [aux_sym_10464, Matrix.mul_one, h_step_40482, Matrix.mul_one, hR1]
  rw [hinv] at h_step_21241
  rw [← h_step_21241]
  have h_step_37257 : ∀ M : AuxNs196 g ℝ, aux_sym_10649 * (B * M) = M := fun M => by
    rw [← Matrix.mul_assoc, h_step_2433, Matrix.one_mul]
  have h_step_49059 : ∀ M : AuxNs196 g ℝ, Bᵀ * (aux_sym_10649ᵀ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, aux_sym_10464, Matrix.one_mul]
  have key : B * W * aux_sym_10649 * (B * P⁻¹ * Bᵀ * (B * W * aux_sym_10649)ᵀ * (aux_sym_10649ᵀ * P * aux_sym_10649)) =
      B * (W * (P⁻¹ * Wᵀ * P)) * aux_sym_10649 := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc, h_step_37257, h_step_49059]
  rw [key, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h_step_2433, Matrix.one_mul]

theorem AuxNs2023.aux_lem_9553 : AuxNs382 → AuxNs459 → aux_sym_6390 → aux_sym_10759 → AuxNs5713 → aux_sym_11004 → AuxNs6806 → auxDef_11752 → aux_sym_2246 := by
  intro aux_sym_9303 hL2 _ _ aux_sym_6765 aux_sym_9280 aux_sym_5782 aux_sym_6985 g 𝔩 τ β hT hws
  have hα : aux_sym_345 β.1 ∈ symplecticGroup (Fin g) ℚ := ((hL2 g).2.1 β).1
  have hτ : τ ∈ aux_sym_5808 g := hT.1.1
  have hact : aux_sym_47 β.1 = complexDef_601 (aux_sym_345 β.1) := funext ((hL2 g).1 β.1)
  obtain ⟨h_step_24355, h_step_16956⟩ := (aux_sym_9280 g _ hα).1 𝔩
  obtain ⟨-, -, h_step_12352⟩ := (aux_sym_9280 g _ hα).2.2 𝔩 h_step_24355 h_step_16956
  obtain ⟨-, hT', -, h_step_5657, -⟩ := h_step_12352 τ hτ
  have hT'' := hT' hT
  have h_step_1305 : aux_sym_179 h_step_24355 (complexDef_601 (aux_sym_345 β.1) τ) = aux_sym_179 𝔩 τ := by rw [← h_step_5657, ← hact, hws]
  have h1 : 𝔩 ≤ h_step_24355 := ((aux_sym_6765 g 𝔩 τ).2 hT).2.2 h_step_24355 _ hT''.1 h_step_1305.ge
  have h2 : h_step_24355 ≤ 𝔩 := ((aux_sym_6765 g h_step_24355 _).2 hT'').2.2 𝔩 τ hT.1 h_step_1305.le
  have h_step_21376 : aux_sym_8668 (aux_sym_345 β.1) 𝔩 𝔩 := by rwa [le_antisymm h2 h1] at h_step_16956
  refine ⟨h_step_21376, fun hβ z hz => ?_⟩
  have h_step_35642 : τ ∈ aux_sym_179 𝔩 τ := ⟨hτ, by simp⟩
  have h_step_37521 : aux_sym_47 β.1 τ ∈ aux_sym_179 𝔩 τ := hws ▸ ⟨τ, h_step_35642, rfl⟩
  obtain ⟨D, w, hD, hw⟩ := aux_lt_lem_75 z
  have hwc : ∀ A ∈ 𝔩, toR (aux_sym_345 w) * toR A = toR A * toR (aux_sym_345 w) := by
    intro A hA
    rw [← aux_eq_lem_4133, ← aux_eq_lem_4133, hw, Matrix.smul_mul, Matrix.mul_smul, hz A hA]
  set Q : AuxNs196 g ℝ → ℝ := fun W => (W * ((aux_sym_9137 τ)⁻¹ * Wᵀ * aux_sym_9137 τ)).trace with hQ
  set f : ℕ → AuxNs196 g ℤ := fun n => (β ^ n).1 * w * ((β ^ n)⁻¹).1 with hf
  have h_step_9405 : ∀ n, (∀ A ∈ 𝔩, toR (aux_sym_345 (f n)) * toR A = toR A * toR (aux_sym_345 (f n))) ∧
      Q (toR (aux_sym_345 (f n))) = Q (toR (aux_sym_345 w)) := by
    intro n
    induction n with
    | zero => simpa [hf] using hwc
    | succ n ih =>
      have aux_sym_6822 : f (n + 1) = β.1 * f n * (β⁻¹).1 := by
        simp only [hf, pow_succ', _root_.mul_inv_rev, Submonoid.coe_mul, Matrix.mul_assoc]
      have hc := aux_eq_lem_9225 h_step_21376 ih.1
      rw [aux_sym_6822, aux_eq_lem_11230, aux_eq_lem_11230]
      exact ⟨hc, (trace_lem aux_sym_9303 hL2 aux_sym_5782 hT.1 h_step_37521 hc).trans ih.2⟩
  obtain ⟨a, b, hab, hfab⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := f)
    (t := {w' : AuxNs196 g ℤ | Q (toR (aux_sym_345 w')) ≤ Q (toR (aux_sym_345 w))}) (fun n => (h_step_9405 n).2.le)
    (trace_le_lem_6 ((aux_sym_9303 g).1 τ hτ).2.2.1 _)
  have h_step_36715 : ∀ (c : aux_sym_5458 g) (x y : AuxNs196 g ℤ), c.1 * x * (c⁻¹).1 = c.1 * y * (c⁻¹).1 → x = y := by
    intro c x y h
    have := congrArg (fun m => (c⁻¹).1 * m * c.1) h
    simpa only [Matrix.mul_assoc, aux_eq_lem_7553, Matrix.mul_one, ← Matrix.mul_assoc (c⁻¹).1,
      Matrix.one_mul] using this
  have hfix : (β ^ (b - a)).1 * w * ((β ^ (b - a))⁻¹).1 = w := by
    apply h_step_36715 (β ^ a)
    have hb : β ^ b = β ^ a * β ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab.le]
    have := hfab.symm
    simp only [hf, hb, _root_.mul_inv_rev, Submonoid.coe_mul] at this
    simpa only [Matrix.mul_assoc] using this
  have aux_sym_6589 := matrix_eq_lem_31 β w (b - a)
  rw [hfix] at aux_sym_6589
  have h_step_52700 := aux_sym_6985 (aux_sym_6975 g × aux_sym_6975 g) _ (fun p => w p.1 p.2) (b - a) (matrix_lem_64 β hβ)
    (Nat.sub_pos_of_lt hab) aux_sym_6589
  rw [← pow_one (Matrix.of _), matrix_eq_lem_31, pow_one] at h_step_52700
  have h_step_31464 : β.1 * w * (β⁻¹).1 = w := by
    ext i j
    exact congrFun h_step_52700 (i, j)
  have h_step_40812 : β.1 * w = w * β.1 := by
    calc β.1 * w = β.1 * w * ((β⁻¹).1 * β.1) := by rw [aux_eq_lem_7553, Matrix.mul_one]
      _ = w * β.1 := by rw [← Matrix.mul_assoc, h_step_31464]
  have hq := congrArg aux_sym_345 h_step_40812
  rw [aux_sym_2869, aux_sym_2869, hw, Matrix.smul_mul, Matrix.mul_smul] at hq
  exact smul_right_injective _ (by exact_mod_cast hD.ne') hq

end aux_sym_9078
