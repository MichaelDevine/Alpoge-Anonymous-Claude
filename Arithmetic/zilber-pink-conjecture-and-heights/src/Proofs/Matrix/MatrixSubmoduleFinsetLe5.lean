import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe13
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank15
import Proofs.Polynomial.PolyMatrixDetLe6
import Proofs.Polynomial.PolyMatrixSubmoduleEqZero3
import Proofs.IntermediateField.IntermediateFieldMatrixTraceDefs2
import Proofs.Matrix.MatrixFinsetCardIff2
import Proofs.Matrix.MatrixDetTraceEq43

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs4685
open aux_sym_6671 Matrix aux_sym_2281.B aux_sym_6671.L
open aux_sym_9078 (AuxNs196 aux_sym_6975 aux_sym_345 toR matrixDef_73)
attribute [local irreducible] aux_sym_4729.A
variable {ι : Type} [Fintype ι] {a b : ℕ}
theorem aux_lem_13917 {f : ι → ℤ} (h : ∀ i, |f i| ≤ a) : |∑ i, f i| ≤ (Fintype.card ι * a : ℕ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans_eq (by simp))
theorem aux_le_lem_2118 {x y : ℤ} (h : |x| ≤ a) (k : |y| ≤ b) : |x * y| ≤ (a * b : ℕ) :=
  (abs_mul _ _).trans_le ((mul_le_mul h k (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (Nat.cast_mul a b).symm)
theorem aux_le_lem_8213 {M N : Matrix ι ι ℤ} (h : ∀ i j, |M i j| ≤ a) (k : ∀ i j, |N i j| ≤ b) (i j) :
    |(M * N) i j| ≤ (Fintype.card ι * (a * b) : ℕ) := aux_lem_13917 fun l => aux_le_lem_2118 (h i l) (k l j)
theorem aux_le_lem_1912 {q : ℚ} (h : aux_sym_4554 a q) : ∃ m : ℤ, (m : ℚ) = a.factorial * q ∧ |m| ≤ (a.factorial * a : ℕ) := by
  obtain ⟨e, he⟩ := Nat.dvd_factorial q.den_pos h.2
  exact ⟨e * q.num, by rw [he]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm], aux_le_lem_2118 ((Nat.abs_cast e).trans_le
    (Nat.cast_le.2 (he ▸ Nat.le_mul_of_pos_left e q.den_pos))) ((Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 h.1))⟩

theorem val (aux_sym_1716 : auxDef_2683) : auxDef_663 := by
  rintro D g m c R ⟨aux_sym_8675, ⟨nR, -⟩, -⟩ ⟨aux_sym_533, -, h1, h2⟩ τ aux_sym_4565 y ⟨⟨hy, cm⟩, al⟩
  replace aux_sym_8675 : aux_sym_6058 R := aux_sym_8675
  choose K aux_sym_5336 aux_sym_5555 using fun i p q => aux_le_lem_1912 (h1 i p q)
  choose Z aux_sym_7014 aux_sym_619 using fun i p q => aux_le_lem_1912 (h2 i p q)
  have aux_sym_1305 : (R.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
  have : R ≤ R := le_rfl
  have : A 9 R ≤ A 9 R := le_rfl
  have : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le nR
  have : Fintype.card (aux_sym_6975 g) ≤ A 1 R := by rw [Fintype.card_sum, Fintype.card_fin]; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675
  let U : Set (AuxNs196 g ℤ) := {M | (∃ x ∈ D.aux_decl_364 y, ∃ w, aux_sym_345 M = aux_sym_3178 ℚ c x + aux_sym_10856 ℚ c w) ∧ ∀ p q, |M p q| ≤ A 12 R}
  have aux_sym_1126 : ∀ M ∈ U, ∀ M' ∈ U, M * M' = M' * M := by
    rintro M ⟨⟨x, u, w, e⟩, -⟩ M' ⟨⟨x', u', w', e'⟩, -⟩
    refine aux_sym_9078.aux_sym_7320.T.aux_sym_5009 ?_
    rw [aux_sym_9078.aux_sym_7320.T.aux_sym_2869, aux_sym_9078.aux_sym_7320.T.aux_sym_2869, e, e']
    exact (Commute.add_left (Commute.add_right (sub_eq_zero.1 ((aux_eq_lem_9621 c x x').symm.trans (by
      rw [aux_iff_lem_1823.1 (aux_sym_2902.aux_sym_6501.aux_iff_lem_443.1 cm u') x u, map_zero]))) (aux_lem_13279 c w' x).symm) ((aux_lem_13279 c w x').add_right (aux_lem_23420 c w w'))).eq
  have sp : aux_sym_9078.aux_sym_822 (τ y) ∈ Submodule.span ℝ ((fun M : AuxNs196 g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) := by
    generalize e : Submodule.span ℝ ((fun M : AuxNs196 g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) = W
    have k : ∀ M ∈ U, ∀ X : AuxNs196 g ℝ, (∀ p q, (M p q : ℝ) = R.factorial * X p q) → X ∈ W := fun M u X h =>
      (W.smul_mem_iff aux_sym_1305).1 (e ▸ Submodule.subset_span ⟨M, u, Matrix.ext h⟩)
    rw [(aux_sym_4565 y hy).2]
    refine add_mem (W.smul_mem _ ((aux_lem_31391 (W := W.comap (aux_sym_3178 ℝ c))).2 (fun x u => ?_) (aux_lem_32166 hy).2.2)) (sum_mem fun i _ => W.smul_mem _
      (k (of (Z i)) ⟨⟨0, zero_mem _, Pi.single i R.factorial, Matrix.ext fun p q => ?_⟩, fun p q => (aux_sym_619 i p q).trans
        (Int.ofNat_le.2 (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675))⟩ _ fun p q => (Rat.cast_intCast _).symm.trans ((congrArg _ (aux_sym_7014 i p q)).trans (by push_cast; rfl))))
    · have := aux_sym_2902.aux_sym_5562.aux_sym_294 (W := (W.restrictScalars ℚ).comap (Fintype.linearCombination ℚ fun i => toR (c.ρ i)))
        (aux_sym_1716 D R y aux_sym_8675 nR al cm) (fun a u l => k (of fun p q => ∑ i, a i * K i p q) ⟨⟨_, Submodule.smul_mem _ (R.factorial : ℚ) u, 0,
          Matrix.ext fun p q => by simp [aux_sym_345, aux_eq_lem_11820, Matrix.sum_apply, aux_sym_5336, aux_sym_7755, Finset.mul_sum, mul_left_comm]⟩, fun p q =>
          (aux_lem_13917 fun i => aux_le_lem_2118 (l i) (aux_sym_5555 i p q)).trans (Int.ofNat_le.2 (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675))⟩ _ fun p q => by
            have := fun i => congrArg (Rat.cast : ℚ → ℝ) (aux_sym_5336 i p q)
            push_cast at this
            simp [Fintype.linearCombination_apply, Matrix.sum_apply, this, aux_sym_7755, toR, Finset.mul_sum, mul_left_comm, Rat.smul_def]) u
      rw [Submodule.mem_comap, aux_eq_lem_11820]
      simp only [aux_sym_8218, Rat.cast_smul_eq_qsmul]
      exact this
    · rw [map_zero, zero_add, aux_sym_10856, Fintype.linearCombination_apply_single]
      exact aux_sym_7014 i p q
  have j : ∀ p q, |J (Fin g) ℤ p q| ≤ (1 : ℕ) := by
    rintro (p | p) (q | q) <;> simp [J, one_apply] <;> split_ifs <;> simp
  refine ⟨(aux_sym_4565 y hy).1.1, U, fun M u => ⟨aux_sym_1126 M u, (Commute.span_left (by
    rintro _ ⟨M', u', rfl⟩
    exact (aux_sym_9078.aux_sym_7320.T.aux_eq_lem_13430 _ _).symm.trans ((congrArg matrixDef_73 (aux_sym_1126 M' u' M u)).trans (aux_sym_9078.aux_sym_7320.T.aux_eq_lem_13430 _ _))) _ sp).eq, (neg_le_abs _).trans
      ((aux_lem_13917 fun p => aux_le_lem_8213 (aux_le_lem_8213 (aux_le_lem_8213 j (N := Mᵀ) fun p q => u.2 q p) j) u.2 p p).trans (Int.ofNat_le.2 ?_))⟩, sp⟩
  have : A 12 R ≤ A 12 R := le_rfl
  exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675
end aux_sym_4729.AuxNs4685
