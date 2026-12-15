module

public import Proofs.AbelianHeights.CorollariesAbelianHeights48

@[expose] public section

namespace Corollaries

private def matrixLinearDef_1208 (L : PeriodPair) : PeriodPair where
  ω₁ := L.ω₂
  ω₂ := L.ω₁
  indep := LinearIndependent.pair_iff.mpr fun s u h ↦
    (LinearIndependent.pair_iff.mp L.indep u s (by rw [add_comm]; exact h)).symm

private lemma prime_iff_lem_4 (L : PeriodPair) : (matrixLinearDef_1208 L).lattice = L.lattice := by
  simp only [PeriodPair.lattice, matrixLinearDef_1208, Set.pair_comm]

private lemma matrix_linear_mem_of_prime_lem_20 (L : PeriodPair) {p : ℕ} (hp : p.Prime) {t : ℂ}
    {m n : ℤ} (hn : ¬ (p : ℤ) ∣ n) (h : m * L.ω₁ + n * L.ω₂ = p * t) :
    ∃ L' : PeriodPair, ∀ z, z ∈ L'.lattice ↔ ∃ k : ℤ, z - k * t ∈ L.lattice := by
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hn
  have hab' : (a : ℂ) * p + b * n = 1 := by exact_mod_cast hab
  have key₁ : (p : ℂ) * (b * t + a * L.ω₂) = b * m * L.ω₁ + L.ω₂ := by
    linear_combination (-(b : ℂ)) * h + L.ω₂ * hab'
  have key₂ : (n : ℂ) * (b * t + a * L.ω₂) + a * m * L.ω₁ = t := by
    linear_combination (a : ℂ) * h + t * hab'
  have hind : LinearIndependent ℝ ![L.ω₁, b * t + a * L.ω₂] := by
    refine LinearIndependent.pair_iff.mpr fun s u artin_galois_eq_lem_9628 ↦ ?_
    rw [Complex.real_smul, Complex.real_smul] at artin_galois_eq_lem_9628
    obtain ⟨hs, rfl⟩ := LinearIndependent.pair_iff.mp L.indep (p * s + u * b * m) u (by
      rw [Complex.real_smul, Complex.real_smul]
      push_cast
      linear_combination (p : ℂ) * artin_galois_eq_lem_9628 - (u : ℂ) * key₁)
    simpa [hp.ne_zero] using hs
  refine ⟨⟨L.ω₁, b * t + a * L.ω₂, hind⟩, fun z ↦ ?_⟩
  simp only [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨c, d, rfl⟩
    exact ⟨d * b, c, d * a, by push_cast; ring⟩
  · rintro ⟨k, c, d, hcd⟩
    refine ⟨c - d * m * b + k * m * a, d * p + k * n, ?_⟩
    push_cast
    linear_combination hcd + (d : ℂ) * key₁ + (k : ℂ) * key₂

theorem matrix_linear_eq_lem_10250 : IsPrimeIffPred16 := by
  intro L p t hp ht matrix_linear_exists_lem_288
  obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp matrix_linear_exists_lem_288
  by_cases hn : (p : ℤ) ∣ n
  · have hm : ¬ (p : ℤ) ∣ m := by
      rintro ⟨a, rfl⟩
      obtain ⟨b, rfl⟩ := hn
      refine ht (PeriodPair.mem_lattice.mpr ⟨a, b, mul_left_cancel₀
        (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℂ) ≠ 0) ?_⟩)
      push_cast at h
      linear_combination h
    obtain ⟨L', hL'⟩ := matrix_linear_mem_of_prime_lem_20 (matrixLinearDef_1208 L) hp (t := t) (m := n) hm
      (by simp only [matrixLinearDef_1208]; linear_combination h)
    exact ⟨L', by simpa only [prime_iff_lem_4] using hL'⟩
  · exact matrix_linear_mem_of_prime_lem_20 L hp hn h

end Corollaries
