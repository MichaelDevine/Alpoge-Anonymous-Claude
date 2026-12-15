module
public import Proofs.ArtinGalois.CurveReductionSum82
public import Proofs.ArtinGalois.CurveReductionPrimeEqZero
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNe
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart5

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

variable {p : ℕ} [Fact p.Prime] [CharP F p] {x : F} (hx : IsDerivCoeffExistsPred2 k x) {n M : ℕ}
  (hM : M + p = p * n + 1) {α β : CoreArithmeticNs226 k F → F}
include hx hM

theorem artin_galois_mem_lem_1226 (hα : α ∈ submoduleDef_132 k F) (hβ : β ∈ submoduleDef_132 k F)
    (h : ∀ f ∈ submoduleDef_316 k x n, sumDef_82 k x (f • α) = sumDef_82 k x (f • β)) :
    ∀ f ∈ submoduleDef_316 k x M, sumDef_82 k x (f • α ^ p) = sumDef_82 k x (f • β ^ p) := by
  intro f hf
  have hW : submoduleSuppDef k x - (1 - (n : ℤ)) • submoduleSuppDef k x = (n : ℤ) • submoduleSuppDef k x := by
    rw [sub_smul, one_smul, sub_sub_cancel]
  obtain ⟨linear_recurrence_eq_lem_96, hb⟩ := artin_galois_mem_lem_1160 hx ((1 - (n : ℤ)) • submoduleSuppDef k x)
    (sub_mem hα hβ) (fun g hg => by
      have hg' : g ∈ submoduleDef_316 k x n := by
        show g ∈ matrixDef_200 _
        rw [← hW]
        exact hg
      rw [smul_sub, artin_galois_eq_lem_338 hx ((submoduleDef_132 k F).smul_mem g hα) ((submoduleDef_132 k F).smul_mem g hβ), h g hg',
        sub_self])
  set b := α - β - fun _ => linear_recurrence_eq_lem_96 with h_step_hyp_54758
  have deriv_coeff_nat_deg_le_lem_6 : α ^ p = β ^ p + (fun _ => linear_recurrence_eq_lem_96 ^ p) + b ^ p := by
    funext P
    simp only [Pi.pow_apply, Pi.add_apply, h_step_hyp_54758, Pi.sub_apply]
    rw [← add_pow_char, ← add_pow_char]
    congr 1
    ring
  have hM' : (M : ℤ) + (p : ℤ) * (1 - n) = 1 := by
    have := congrArg (Nat.cast (R := ℤ)) hM
    push_cast at this
    linarith
  have abelian_heights_eq_lem_1782 : f • b ^ p ∈ MatrixLinearNs2008 (submoduleSuppDef k x) := by
    have hb' : b ^ p ∈ MatrixLinearNs2008 (((p : ℤ) * (1 - n)) • submoduleSuppDef k x) := by
      intro P
      have h1 := hb P
      simp only [Finsupp.smul_apply, smul_eq_mul] at h1 ⊢
      simp only [Pi.pow_apply, map_pow]
      calc P.1 (b P) ^ p ≤ (WithZero.exp ((1 - (n : ℤ)) * submoduleSuppDef k x P)) ^ p := by gcongr
        _ = WithZero.exp ((p : ℤ) * (1 - n) * submoduleSuppDef k x P) := by
          rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_assoc]
    have := artin_galois_le_lem_990 hf hb'
    rwa [← add_smul, hM', one_smul] at this
  have e1 : f • α ^ p = f • β ^ p + ((fun _ => f * linear_recurrence_eq_lem_96 ^ p) + f • b ^ p) := by
    rw [deriv_coeff_nat_deg_le_lem_6]
    funext P
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [e1, artin_galois_eq_lem_414 hx ((submoduleDef_132 k F).smul_mem f (abs_mem_lem_414 hβ p))
      (add_mem (artin_galois_mem_lem_1016 _) ⟨_, abelian_heights_eq_lem_1782⟩), artin_galois_eq_lem_414 hx (artin_galois_mem_lem_1016 _) ⟨_, abelian_heights_eq_lem_1782⟩, artin_galois_eq_zero_lem_184 hx,
    artin_galois_eq_zero_lem_312 hx abelian_heights_eq_lem_1782, add_zero, add_zero]

theorem artin_galois_eq_zero_lem_358 (hg : 2 ≤ genus k F) (hn : 2 ≤ n) (hα : α ∈ submoduleDef_132 k F)
    (h : ∀ f ∈ submoduleDef_316 k x M, sumDef_82 k x (f • α ^ p) = 0) :
    ∀ f ∈ submoduleDef_316 k x n, sumDef_82 k x (f • α) = 0 := by
  intro f hf
  obtain ⟨IsPolyCoeffNatDegLePred6, -⟩ := deg_eq_lem_46 hx
  have hM' : (M : ℤ) + p = p * n + 1 := by exact_mod_cast hM
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hW : submoduleSuppDef k x - (1 - (M : ℤ)) • submoduleSuppDef k x = (M : ℤ) • submoduleSuppDef k x := by
    rw [sub_smul, one_smul, sub_sub_cancel]
  obtain ⟨hh, h_step_hyp_32114⟩ := artin_galois_mem_lem_1160 hx ((1 - (M : ℤ)) • submoduleSuppDef k x)
    (abs_mem_lem_414 hα p) (fun g hg => h g (by
      show g ∈ matrixDef_200 _
      rw [← hW]
      exact hg))
  have zmodDef_48 : ∀ P : CoreArithmeticNs226 k F, P.1 (α P ^ p - hh) ≤
      WithZero.exp ((p : ℤ) * ((1 - n) * submoduleSuppDef k x P)) := by
    intro P
    have h1 := h_step_hyp_32114 P
    simp only [Pi.sub_apply, Pi.pow_apply, Finsupp.smul_apply, smul_eq_mul] at h1
    convert h1 using 2
    linear_combination (submoduleSuppDef k x P) * hM'
  have hD : matrixLinearDef_196 k x hh ∈ matrixDef_200 (((p : ℤ) * (1 - n) + 1) • submoduleSuppDef k x) := by
    refine Submodule.mem_comap.2 fun P => ?_
    have h3 := artin_galois_le_of_prime_lem_74 hx P p (zmodDef_48 P)
    rw [map_sub, prime_eq_zero_lem_38 p, zero_sub, Valuation.map_neg] at h3
    simp only [LinearMap.pi_apply, LinearMap.id_apply, Finsupp.smul_apply, smul_eq_mul]
    convert h3 using 2
    ring
  have hneg : (((p : ℤ) * (1 - n) + 1) • submoduleSuppDef k x).degree < 0 := by
    rw [map_zsmul, IsPolyCoeffNatDegLePred6, smul_eq_mul]
    have hg' : (2 : ℤ) ≤ genus k F := by exact_mod_cast hg
    have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have hA : (p : ℤ) * (1 - n) + 1 < 0 := by nlinarith
    exact mul_neg_of_neg_of_pos hA (by omega)
  have hD0 : matrixLinearDef_196 k x hh = 0 := by
    rw [matrix_linear_eq_of_deg_lem_10 hneg] at hD
    exact (Submodule.mem_bot k).1 hD
  obtain ⟨c, hc⟩ := artin_galois_eq_lem_2008 p hx hD0
  have combinatoricsGraphDef_90 : (α - fun _ => c) ∈ MatrixLinearNs2008 ((1 - (n : ℤ)) • submoduleSuppDef k x) := by
    intro P
    have h1 := zmodDef_48 P
    rw [hc, ← sub_pow_char, map_pow] at h1
    simp only [Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    rcases eq_or_ne (α P - c) 0 with h0 | h0
    · simp [h0]
    rw [CoreArithmeticNs226.sum_eq_zero_lem_206 P h0] at h1 ⊢
    rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul] at h1
    rw [WithZero.exp_le_exp]
    have hp : (0 : ℤ) < p := by omega
    nlinarith
  have matrix_eq_lem_2288 : f • (α - fun _ => c) ∈ MatrixLinearNs2008 (submoduleSuppDef k x) := by
    have := artin_galois_le_lem_990 hf combinatoricsGraphDef_90
    rwa [← add_smul, add_sub_cancel, one_smul] at this
  have e : f • α = f • (α - fun _ => c) + fun _ => f * c := by
    funext P
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [e, artin_galois_eq_lem_414 hx ⟨_, matrix_eq_lem_2288⟩ (artin_galois_mem_lem_1016 _), artin_galois_eq_zero_lem_312 hx matrix_eq_lem_2288,
    artin_galois_eq_zero_lem_184 hx, add_zero]

end Arithmetic2.CurveReduction
