module
public import Proofs.Topology.ComplexEventuallyFilter4
public import Proofs.Complex.SubringComplexFinsetLe2

@[expose] public section
namespace AuxNs3019

open UpperHalfPlane

variable {N : ℕ} {I J K : AddSubgroup ℂ} {f g : ℍ → ℂ}

theorem AuxNs3300.mul (hN : 0 < N) (hIJ : ∀ x ∈ I, ∀ y ∈ J, x * y ∈ K) (hf : AuxNs3300 N I f)
    (hg : AuxNs3300 N J g) : AuxNs3300 N K fun τ => f τ * g τ := by
  obtain ⟨A, β, hβ, hfd, aux_sym_6822⟩ := hf
  obtain ⟨B, γ, hγ, hgd, hgs⟩ := hg
  refine ⟨A + B,
    fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, β kl.1 * γ kl.2,
    fun n => K.sum_mem fun kl _ => hIJ _ (hβ _) _ (hγ _), hfd.mul hgd, fun τ => ?_⟩
  have hsa := AuxNs6518.norm_of_complex_lem_6 hN ⟨hfd, aux_sym_6822⟩ τ
  have aux_sym_8090 := AuxNs6518.norm_of_complex_lem_6 hN ⟨hgd, hgs⟩ τ
  set q := Function.Periodic.qParam N τ
  have key :
      (fun n => (∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, β kl.1 * γ kl.2) * q ^ n) =
        fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
          β kl.1 * q ^ kl.1 * (γ kl.2 * q ^ kl.2) := by
    funext n
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl aux_sym_8910 => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at aux_sym_8910
    rw [← aux_sym_8910, pow_add]
    ring
  rw [key]
  convert (summable_norm_sum_mul_antidiagonal_of_summable_norm hsa aux_sym_8090).of_norm.hasSum using 1
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsa aux_sym_8090, (aux_sym_6822 τ).tsum_eq,
    (hgs τ).tsum_eq, pow_add]
  ring


theorem AuxNs3300.pow (hN : 0 < N) {S : Subring ℂ} (hf : AuxNs3300 N S.toAddSubgroup f) (n : ℕ) :
    AuxNs3300 N S.toAddSubgroup fun τ => f τ ^ n := by
  induction n with
  | zero => simpa using AuxNs3300.const (N := N) (I := S.toAddSubgroup) (c := 1) S.one_mem
  | succ n ih =>
    simp only [pow_succ]
    exact AuxNs3300.mul hN (fun x hx y hy => S.mul_mem hx hy) ih hf

end AuxNs3019
