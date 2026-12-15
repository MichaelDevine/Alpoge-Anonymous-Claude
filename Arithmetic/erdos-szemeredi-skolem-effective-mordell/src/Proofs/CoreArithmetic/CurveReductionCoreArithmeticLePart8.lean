module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisLePart2
public import Proofs.ArtinGalois.CurveReductionPrimeEqZero

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction
open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial
open scoped WithZero
variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [CoreArithmeticNs2252 k K] [CharP K p]

open Classical in
def IsCoreArithmeticLePred222 (x n g : K) : CoreArithmeticNs226 k K → K := fun P => if P.1 x ≤ 1 ∧ P.1 n = 1 then 0 else g

theorem core_arithmetic_eq_lem_6664 {x : K} (hx : IsDerivCoeffExistsPred2 k x) {a b n m : k[X]} (hab : a * n + b * m = 1) {g : K}
    {N : ℕ} (hN : N ≤ 3 * p) (hg : ∀ P : CoreArithmeticNs226 k K, P.1 x ≤ 1 → P.1 (g * aeval x n ^ N * aeval x m ^ p) ≤ 1) :
    sumDef_82 k x (IsCoreArithmeticLePred222 x (aeval x n) g) = sumDef_82 k x (IsArtinGaloisLePred110 x (aeval x (a * n) ^ (3 * p) * g)) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : K, ψ = aeval x (a * n) ^ (3 * p) := ⟨_, rfl⟩
  rw [← hψ]
  obtain ⟨α, hα⟩ : ∃ α : CoreArithmeticNs226 k K → K, ∀ P, α P = IsCoreArithmeticLePred222 x (aeval x n) g P - IsArtinGaloisLePred110 (k := k) x (ψ * g) P + ψ * g - g :=
    ⟨_, fun _ => rfl⟩
  have hab' : aeval x a * aeval x n + aeval x b * aeval x m = 1 := by simpa using congrArg (aeval x) hab
  have hfin : ∀ P : CoreArithmeticNs226 k K, P.1 x ≤ 1 → P.1 (α P) ≤ 1 := by
    intro P hP
    have h_step_hyp_13988 := hg P hP
    have hn1 := artin_galois_exists_lem_860 P hP n
    by_cases hn : P.1 (aeval x n) = 1
    · have h1 : aeval x (a * n) = 1 - aeval x b * aeval x m := by
        rw [map_mul]; exact eq_sub_of_add_eq hab'
      have h3 : ψ = (1 - (aeval x b * aeval x m) ^ p) ^ 3 := by
        rw [hψ, mul_comm 3 p, pow_mul, h1, sub_pow_char, one_pow]
      have e : α P = aeval x (-(b ^ p * (3 - 3 * (b * m) ^ p + (b * m) ^ p * (b * m) ^ p))) *
          (g * aeval x m ^ p) := by
        rw [hα]
        simp only [IsCoreArithmeticLePred222, IsArtinGaloisLePred110, hP, hn, and_self, ↓reduceIte, map_neg, map_mul, map_sub, map_add, map_pow,
          map_ofNat]
        linear_combination g * h3
      have h_le_hyp_15442 : P.1 (g * aeval x m ^ p) ≤ 1 := by
        simpa only [map_mul, map_pow, hn, one_pow, mul_one] using h_step_hyp_13988
      rw [e, map_mul]
      exact mul_le_one' (artin_galois_exists_lem_860 P hP _) h_le_hyp_15442
    · have hlt : P.1 (aeval x n) < 1 := lt_of_le_of_ne hn1 hn
      have hAN : P.1 (aeval x (a * n)) < 1 := by
        rw [map_mul, map_mul]
        calc P.1 (aeval x a) * P.1 (aeval x n) ≤ 1 * P.1 (aeval x n) :=
              mul_le_mul_left (artin_galois_exists_lem_860 P hP a) _
          _ < 1 := by rwa [one_mul]
      have h_card_le_hyp_130 : P.1 (aeval x b * aeval x m) = 1 := by
        have : aeval x b * aeval x m = 1 - aeval x (a * n) := by rw [map_mul]; linear_combination hab'
        rw [this]
        exact Valuation.map_one_sub_of_lt _ hAN
      have deriv_coeff_nat_deg_le_lem_6 : aeval x n ^ (3 * p) = aeval x n ^ (3 * p - N) * aeval x n ^ N := by
        rw [← pow_add, Nat.sub_add_cancel hN]
      have key : ψ * g * (aeval x b * aeval x m) ^ p =
          aeval x (a ^ (3 * p) * n ^ (3 * p - N) * b ^ p) * (g * aeval x n ^ N * aeval x m ^ p) := by
        simp only [hψ, map_mul, map_pow, mul_pow, deriv_coeff_nat_deg_le_lem_6]
        ring
      have e : α P = ψ * g := by
        rw [hα]
        simp only [IsCoreArithmeticLePred222, IsArtinGaloisLePred110, hP, hn, and_false, ↓reduceIte]
        ring
      have core_arithmetic_eq_lem_15176 : P.1 (ψ * g) = P.1 (ψ * g * (aeval x b * aeval x m) ^ p) := by
        rw [map_mul P.1 (ψ * g), map_pow, h_card_le_hyp_130, one_pow, mul_one]
      rw [e, core_arithmetic_eq_lem_15176, key, map_mul]
      exact mul_le_one' (artin_galois_exists_lem_860 P hP _) h_step_hyp_13988
  have h_norm_le_hyp_12 : α ∈ MatrixLinearNs2008 (submoduleSuppDef k x) := by
    intro P
    by_cases hP : P.1 x ≤ 1
    · refine (hfin P hP).trans ?_
      have h := artin_galois_le_lem_3422 hx P hP
      rwa [artin_galois_eq_lem_9070 hx, map_one] at h
    · have h0 : α P = 0 := by
        rw [hα]
        simp [IsCoreArithmeticLePred222, IsArtinGaloisLePred110, hP]
      simp [h0]
  have h_step_hyp_63444 : α ∈ submoduleDef_132 k K := ⟨_, h_norm_le_hyp_12⟩
  have hi := abs_mem_lem_268 (k := k) x (ψ * g)
  have hsplit : IsCoreArithmeticLePred222 x (aeval x n) g = (α + IsArtinGaloisLePred110 (k := k) x (ψ * g) + fun _ => g) - fun _ => ψ * g := by
    funext P
    simp only [Pi.add_apply, Pi.sub_apply, hα]
    ring
  rw [hsplit, artin_galois_eq_lem_338 hx (add_mem (add_mem h_step_hyp_63444 hi) (artin_galois_mem_lem_1016 _)) (artin_galois_mem_lem_1016 _),
    artin_galois_eq_lem_414 hx (add_mem h_step_hyp_63444 hi) (artin_galois_mem_lem_1016 _), artin_galois_eq_lem_414 hx h_step_hyp_63444 hi, artin_galois_eq_zero_lem_312 hx h_norm_le_hyp_12,
    artin_galois_eq_zero_lem_184 hx, artin_galois_eq_zero_lem_184 hx]
  ring

end Arithmetic2.CurveReduction
