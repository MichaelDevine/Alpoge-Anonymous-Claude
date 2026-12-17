module
public import Proofs.IntermediateField.IntermediateFieldPolySubmodule4
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyEqZero2
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyNeZero
public import Proofs.IntermediateField.IntermediateFieldFinrank

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

variable {p : ℕ} [Fact p.Prime] [CharP F p] {x : F} (hx : auxDef_12956 k x) {n M : ℕ}
  (hM : M + p = p * n + 1) {α β : aux_sym_360 k F → F}
include hx hM

theorem aux_eq_lem_14444 (hα : α ∈ aux_sym_4330 k F) (hβ : β ∈ aux_sym_4330 k F)
    (h : ∀ f ∈ submoduleDef_147 k x n, sumDef_32 k x (f • α) = sumDef_32 k x (f • β)) :
    ∀ f ∈ submoduleDef_147 k x M, sumDef_32 k x (f • α ^ p) = sumDef_32 k x (f • β ^ p) := by
  intro f hf
  have hW : aux_sym_10661 k x - (1 - (n : ℤ)) • aux_sym_10661 k x = (n : ℤ) • aux_sym_10661 k x := by
    rw [sub_smul, one_smul, sub_sub_cancel]
  obtain ⟨aux_sym_1305, hb⟩ := aux_mem_lem_2300 hx ((1 - (n : ℤ)) • aux_sym_10661 k x)
    (sub_mem hα hβ) (fun g hg => by
      have hg' : g ∈ submoduleDef_147 k x n := by
        show g ∈ aux_sym_2217 _
        rw [← hW]
        exact hg
      rw [smul_sub, aux_eq_lem_643 hx ((aux_sym_4330 k F).smul_mem g hα) ((aux_sym_4330 k F).smul_mem g hβ), h g hg',
        sub_self])
  set b := α - β - fun _ => aux_sym_1305 with h_step_48490
  have aux_sym_5406 : α ^ p = β ^ p + (fun _ => aux_sym_1305 ^ p) + b ^ p := by
    funext P
    simp only [Pi.pow_apply, Pi.add_apply, h_step_48490, Pi.sub_apply]
    rw [← add_pow_char, ← add_pow_char]
    congr 1
    ring
  have hM' : (M : ℤ) + (p : ℤ) * (1 - n) = 1 := by
    have := congrArg (Nat.cast (R := ℤ)) hM
    push_cast at this
    linarith
  have aux_sym_6233 : f • b ^ p ∈ aux_sym_7833 (aux_sym_10661 k x) := by
    have hb' : b ^ p ∈ aux_sym_7833 (((p : ℤ) * (1 - n)) • aux_sym_10661 k x) := by
      intro P
      have h1 := hb P
      simp only [Finsupp.smul_apply, smul_eq_mul] at h1 ⊢
      simp only [Pi.pow_apply, map_pow]
      calc P.1 (b P) ^ p ≤ (WithZero.exp ((1 - (n : ℤ)) * aux_sym_10661 k x P)) ^ p := by gcongr
        _ = WithZero.exp ((p : ℤ) * (1 - n) * aux_sym_10661 k x P) := by
          rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_assoc]
    have := aux_lem_9395 hf hb'
    rwa [← add_smul, hM', one_smul] at this
  have e1 : f • α ^ p = f • β ^ p + ((fun _ => f * aux_sym_1305 ^ p) + f • b ^ p) := by
    rw [aux_sym_5406]
    funext P
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [e1, aux_eq_lem_758 hx ((aux_sym_4330 k F).smul_mem f (aux_mem_lem_2732 hβ p))
      (add_mem (aux_mem_lem_2040 _) ⟨_, aux_sym_6233⟩), aux_eq_lem_758 hx (aux_mem_lem_2040 _) ⟨_, aux_sym_6233⟩, aux_eq_zero_lem_462 hx,
    aux_eq_zero_lem_764 hx aux_sym_6233, add_zero, add_zero]

theorem aux_eq_zero_lem_836 (hg : 2 ≤ aux_sym_2928 k F) (hn : 2 ≤ n) (hα : α ∈ aux_sym_4330 k F)
    (h : ∀ f ∈ submoduleDef_147 k x M, sumDef_32 k x (f • α ^ p) = 0) :
    ∀ f ∈ submoduleDef_147 k x n, sumDef_32 k x (f • α) = 0 := by
  intro f hf
  obtain ⟨aux_sym_8921, -⟩ := aux_eq_lem_6994 hx
  have hM' : (M : ℤ) + p = p * n + 1 := by exact_mod_cast hM
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hW : aux_sym_10661 k x - (1 - (M : ℤ)) • aux_sym_10661 k x = (M : ℤ) • aux_sym_10661 k x := by
    rw [sub_smul, one_smul, sub_sub_cancel]
  obtain ⟨hh, h_step_28323⟩ := aux_mem_lem_2300 hx ((1 - (M : ℤ)) • aux_sym_10661 k x)
    (aux_mem_lem_2732 hα p) (fun g hg => h g (by
      show g ∈ aux_sym_2217 _
      rw [← hW]
      exact hg))
  have aux_sym_1515 : ∀ P : aux_sym_360 k F, P.1 (α P ^ p - hh) ≤
      WithZero.exp ((p : ℤ) * ((1 - n) * aux_sym_10661 k x P)) := by
    intro P
    have h1 := h_step_28323 P
    simp only [Pi.sub_apply, Pi.pow_apply, Finsupp.smul_apply, smul_eq_mul] at h1
    convert h1 using 2
    linear_combination (aux_sym_10661 k x P) * hM'
  have hD : aux_sym_1376 k x hh ∈ aux_sym_2217 (((p : ℤ) * (1 - n) + 1) • aux_sym_10661 k x) := by
    refine Submodule.mem_comap.2 fun P => ?_
    have h3 := exp_le_of_prime_lem_4 hx P p (aux_sym_1515 P)
    rw [map_sub, aux_eq_zero_lem_1584 p, zero_sub, Valuation.map_neg] at h3
    simp only [LinearMap.pi_apply, LinearMap.id_apply, Finsupp.smul_apply, smul_eq_mul]
    convert h3 using 2
    ring
  have hneg : (((p : ℤ) * (1 - n) + 1) • aux_sym_10661 k x).degree < 0 := by
    rw [map_zsmul, aux_sym_8921, smul_eq_mul]
    have hg' : (2 : ℤ) ≤ aux_sym_2928 k F := by exact_mod_cast hg
    have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have hA : (p : ℤ) * (1 - n) + 1 < 0 := by nlinarith
    exact mul_neg_of_neg_of_pos hA (by omega)
  have hD0 : aux_sym_1376 k x hh = 0 := by
    rw [aux_eq_lem_15831 hneg] at hD
    exact (Submodule.mem_bot k).1 hD
  obtain ⟨c, hc⟩ := aux_eq_lem_3336 p hx hD0
  have aux_sym_1012 : (α - fun _ => c) ∈ aux_sym_7833 ((1 - (n : ℤ)) • aux_sym_10661 k x) := by
    intro P
    have h1 := aux_sym_1515 P
    rw [hc, ← sub_pow_char, map_pow] at h1
    simp only [Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    rcases eq_or_ne (α P - c) 0 with h0 | h0
    · simp [h0]
    rw [aux_sym_360.aux_eq_lem_12141 P h0] at h1 ⊢
    rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul] at h1
    rw [WithZero.exp_le_exp]
    have hp : (0 : ℤ) < p := by omega
    nlinarith
  have aux_sym_8343 : f • (α - fun _ => c) ∈ aux_sym_7833 (aux_sym_10661 k x) := by
    have := aux_lem_9395 hf aux_sym_1012
    rwa [← add_smul, add_sub_cancel, one_smul] at this
  have e : f • α = f • (α - fun _ => c) + fun _ => f * c := by
    funext P
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [e, aux_eq_lem_758 hx ⟨_, aux_sym_8343⟩ (aux_mem_lem_2040 _), aux_eq_zero_lem_764 hx aux_sym_8343,
    aux_eq_zero_lem_462 hx, add_zero]

end aux_sym_5167.aux_sym_3096
