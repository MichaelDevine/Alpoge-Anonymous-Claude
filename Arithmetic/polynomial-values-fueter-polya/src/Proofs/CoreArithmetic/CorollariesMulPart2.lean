module
public import Proofs.CoreArithmetic.CorollariesNormEq120Part2
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart45

@[expose] public section
namespace Corollaries

open UpperHalfPlane

variable {N : ℕ} {I J K : AddSubgroup ℂ} {f g : ℍ → ℂ}

theorem CoreArithmeticNs1940.mul (hN : 0 < N) (hIJ : ∀ x ∈ I, ∀ y ∈ J, x * y ∈ K) (hf : CoreArithmeticNs1940 N I f)
    (hg : CoreArithmeticNs1940 N J g) : CoreArithmeticNs1940 N K fun τ => f τ * g τ := by
  obtain ⟨A, β, hβ, hfd, matrix_eq_lem_1888⟩ := hf
  obtain ⟨B, γ, hγ, hgd, hgs⟩ := hg
  refine ⟨A + B,
    fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, β kl.1 * γ kl.2,
    fun n => K.sum_mem fun kl _ => hIJ _ (hβ _) _ (hγ _), hfd.mul hgd, fun τ => ?_⟩
  have hsa := PolynomialRingsNs2194.norm_eq_lem_120 hN ⟨hfd, matrix_eq_lem_1888⟩ τ
  have finrank_le_lem_260 := PolynomialRingsNs2194.norm_eq_lem_120 hN ⟨hgd, hgs⟩ τ
  set q := Function.Periodic.qParam N τ
  have key :
      (fun n => (∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, β kl.1 * γ kl.2) * q ^ n) =
        fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
          β kl.1 * q ^ kl.1 * (γ kl.2 * q ^ kl.2) := by
    funext n
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl artin_galois_exists_lem_838 => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at artin_galois_exists_lem_838
    rw [← artin_galois_exists_lem_838, pow_add]
    ring
  rw [key]
  convert (summable_norm_sum_mul_antidiagonal_of_summable_norm hsa finrank_le_lem_260).of_norm.hasSum using 1
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsa finrank_le_lem_260, (matrix_eq_lem_1888 τ).tsum_eq,
    (hgs τ).tsum_eq, pow_add]
  ring


theorem CoreArithmeticNs1940.pow (hN : 0 < N) {S : Subring ℂ} (hf : CoreArithmeticNs1940 N S.toAddSubgroup f) (n : ℕ) :
    CoreArithmeticNs1940 N S.toAddSubgroup fun τ => f τ ^ n := by
  induction n with
  | zero => simpa using CoreArithmeticNs1940.const (N := N) (I := S.toAddSubgroup) (c := 1) S.one_mem
  | succ n ih =>
    simp only [pow_succ]
    exact CoreArithmeticNs1940.mul hN (fun x hx y hy => S.mul_mem hx hy) ih hf

end Corollaries
