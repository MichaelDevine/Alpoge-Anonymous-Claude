import Proofs.MvPolynomial.MvpolyMatrixSumIff
import Proofs.Scheme.SchemeRingHomSubgroupDefs
import Proofs.Computability.PrimeComputableFinset

namespace aux_sym_9917

open AuxNs1944 aux_sym_1701 AuxNs2092.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : AuxStruct297} [NumberField M] {E : ℚ → aux_sym_4014} {θ : aux_sym_9092 n → aux_sym_4014}
  {Φ : AuxNs181 M →* AddMonoid.End (aux_sym_9092 n ⧸ AuxStruct291 n)} {e : aux_sym_4014 →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (aux_sym_9092 n)} {R : Finset (aux_sym_9092 n)} {F : V n → ℂ}

theorem aux_iff_lem_838 (t : ℚ) : ex (2 * t : ℚ) = 1 ↔ ∃ z : ℤ, t = z := by
  rw [ex, Complex.exp_eq_one_iff]
  refine exists_congr fun z => ?_
  have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [← Rat.cast_inj (α := ℂ)]
  push_cast
  exact ⟨fun h => mul_right_cancel₀ this (by linear_combination h),
    fun h => by linear_combination (2 * Real.pi * Complex.I : ℂ) * h⟩

noncomputable def linearMapDef_61 (n : Type) [Fintype n] : aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ aux_sym_4960 (fun _ _ _ => by simp [aux_sym_4960]; ring) (fun _ _ _ => by simp [aux_sym_4960]; ring)
    (fun _ _ _ => by simp [aux_sym_4960]; ring) (fun _ _ _ => by simp [aux_sym_4960]; ring)

omit [DecidableEq n] in
theorem aux_eq_lem_8131 (a b : aux_sym_9092 n) : aux_sym_4960 a b = linearMapDef_61 n a b := rfl

theorem aux_mem_lem_743 {a : aux_sym_9092 n} (h : ∀ b ∈ AuxStruct291 n, ∃ z : ℤ, aux_sym_4960 a b = z) : a ∈ AuxStruct291 n := by
  have o : ∀ i j : n, ∃ z : ℤ, (Pi.single i 1 : n → ℚ) j = z := fun i j =>
    ⟨if j = i then 1 else 0, by simp [Pi.single_apply]⟩
  refine MvpolyMatrixNs52.aux_sym_208.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [aux_sym_4960] using h (0, Pi.single i 1) (MvpolyMatrixNs52.aux_sym_208.2 ⟨fun _ => ⟨0, by simp⟩, o i⟩)
  · obtain ⟨z, hz⟩ := h (Pi.single i 1, 0) (MvpolyMatrixNs52.aux_sym_208.2 ⟨o i, fun _ => ⟨0, by simp⟩⟩)
    exact ⟨-z, by simpa [aux_sym_4960, neg_eq_iff_eq_neg] using hz⟩

end aux_sym_9917
