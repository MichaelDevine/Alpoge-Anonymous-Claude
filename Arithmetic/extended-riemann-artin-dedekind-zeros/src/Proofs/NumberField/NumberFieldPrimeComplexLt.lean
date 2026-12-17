module

public import Proofs.Galois.GaloisNumberFieldAlgHom5
public import Proofs.NumberField.NumberFieldIdealAlgHom6
public import Proofs.Complex.ZmodComplexFinsetEqZero
public import Proofs.Calculus.PrimeComplexDeriv2

@[expose] public section

namespace aux_sym_9833.AuxNs1361

open NumberField

theorem complex_deriv_lt_lem_17 (hB : galoisNumberFieldDef) {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      G w = ∑' p : Nat.Primes, (χ (p : ℕ) * (Real.log p : ℂ)) * (p : ℂ) ^ (-w) := by
  obtain ⟨G, hG, h_step_25590⟩ := alg_hom_complex_lt_of_galois_lem_2 (CyclotomicField N ℚ)
    (hB (CyclotomicField N ℚ)) (complexDef_448 N χ)
  set f₁ : ℕ → ℂ := fun n =>
    (∑ c, complexDef_448 N χ c * (idealAlgHomPrimeDef (CyclotomicField N ℚ) c n : ℂ)) * (Real.log n : ℂ)
    with hf₁
  set f₂ : ℕ → ℂ := fun n => χ n * (Real.log n : ℂ) with hf₂
  set g : ℕ → ℂ := fun n => f₁ n - f₂ n with hg
  set D : ℤ := discr (CyclotomicField N ℚ) with hD
  have h_step_19598 : 0 < D.natAbs := Int.natAbs_pos.mpr (discr_ne_zero _)
  have h_step_7190 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set S : Finset ℕ := Finset.range (N + D.natAbs + 1) with hS
  have h_step_17180 : ∀ n ∉ S, n.Prime → g n = 0 := by
    intro n hn hp
    have hlt : N + D.natAbs + 1 ≤ n := by simpa [hS] using hn
    have h_step_13302 : ¬ n ∣ N := fun h => by have := Nat.le_of_dvd h_step_7190 h; omega
    have h_step_5827 : ¬ (n : ℤ) ∣ D := fun h => by
      have := Nat.le_of_dvd h_step_19598 (Int.natCast_dvd.mp h); omega
    simp only [hg, hf₁, hf₂]
    rw [complex_sum_eq_of_prime_lem N χ hp h_step_13302 h_step_5827, sub_self]
  have hdiff := complex_deriv_of_prime_lem_2 h_step_17180
  refine ⟨fun w => G w - LSeries (aux_sym_9833.primeComplexDef_8 g) w, hG.sub hdiff.differentiableOn, ?_⟩
  intro w hw
  have h_step_11829 : LSeriesSummable (aux_sym_9833.primeComplexDef_8 f₂) w := by
    have h := aux_sym_9833.of_prime_complex_lem_2 (g := fun n => χ n) (C := 1)
      (fun n _ => DirichletCharacter.norm_le_one χ n) hw
    convert h using 1
    funext n
    simp only [LSeries.logMul, aux_sym_9833.primeComplexDef_8, hf₂]
    split_ifs
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
      ring
    · simp
  have h_step_49625 : LSeriesSummable (aux_sym_9833.primeComplexDef_8 g) w := by
    refine summable_of_ne_finset_zero (s := S) fun n hn => ?_
    simp [LSeries.term, aux_sym_9833.eq_zero_of_prime_complex_lem h_step_17180 hn]
  have hsplit : aux_sym_9833.primeComplexDef_8 f₁ = aux_sym_9833.primeComplexDef_8 f₂ + aux_sym_9833.primeComplexDef_8 g := by
    funext n
    simp only [aux_sym_9833.primeComplexDef_8, Pi.add_apply, hg]
    split_ifs <;> ring
  have h₁ := aux_sym_9833.complex_sum_eq_lem_3 f₁ w
  have h₂ := aux_sym_9833.complex_sum_eq_lem_3 f₂ w
  simp only [hf₁] at h₁
  simp only [hf₂] at h₂
  show G w - LSeries (aux_sym_9833.primeComplexDef_8 g) w = _
  rw [h_step_25590 w hw, sum_eq_zero_of_complex_lem_3 hχ, zero_div, zero_div, sub_zero, h₁, h₂, hsplit,
    LSeries_add h_step_11829 h_step_49625]
  ring

end aux_sym_9833.AuxNs1361
