module

public import Proofs.MatrixLinear.MatrixLinearNs24LinIndepStruct12

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

open Finset

section Iterate

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] (D : Derivation R K K)

private theorem matrix_linear_eq_lem_9888 (m : ℕ) (z : K) :
    D^[m] z = ((D : K →ₗ[R] K) ^ m) z := by
  rw [Module.End.pow_apply, Derivation.coeFn_coe]

private theorem matrix_linear_eq_lem_10432 {w : K} (hw : D w = 0) (m : ℕ) (z : K) :
    D^[m] (w * z) = w * D^[m] z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, hw, smul_zero, add_zero,
      smul_eq_mul, Function.iterate_succ_apply']

private theorem matrix_linear_mem_lem_494 {A : Subalgebra R K} (hD : ∀ z ∈ A, D z ∈ A) (m : ℕ)
    {z : K} (hz : z ∈ A) : D^[m] z ∈ A := by
  induction m with
  | zero => exact hz
  | succ m ih => rw [Function.iterate_succ_apply']; exact hD _ ih

private theorem matrix_linear_eq_lem_5366 (m : ℕ) (x y : K) :
    D^[m] (x + y) = D^[m] x + D^[m] y := by
  simp only [matrix_linear_eq_lem_9888, map_add]

private theorem prime_eq_zero_lem_38 (p : ℕ) [CharP K p] (x : K) : D (x ^ p) = 0 := by
  simp [Derivation.leibniz_pow]

private theorem matrix_linear_eq_of_prime_lem_78 {p : ℕ} [Fact p.Prime] (z : K) :
    D^[p - 1] (D z) = D^[p] z := by
  rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one,
    Nat.sub_add_cancel (Fact.out : p.Prime).one_le]

end Iterate

namespace SchemesCurvesNs262

variable {g n n' : ℕ} {ι B S R K : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]
  [Algebra B S] [Algebra R K] (𝒟 : SchemesCurvesNs262 g n n' ι B S R K)

private theorem matrix_linear_mem_lem_776 (ω : 𝒟.forms) (c : Fin g) :
    (ω : Fin g → K) c ∈ 𝒟.artin_galois_eq_lem_7100 𝒟.origin := by
  have := ω.2 c trivial 𝒟.origin
  rwa [𝒟.val_fld_4888, one_pow, one_mul] at this

private def matrixLinearDef_1032 (p : ℕ) (l : Fin g → K) (hl : ∀ c, l c ∈ 𝒟.artin_galois_eq_lem_7100 𝒟.origin) (b : Fin g) :
    𝒟.forms →ₗ[R] 𝒟.artin_galois_eq_lem_7100 𝒟.origin where
  toFun ω := ⟨∑ c, l c * (ω : Fin g → K) c -
      ((𝒟.field b : K →ₗ[R] K) ^ (p - 1)) ((ω : Fin g → K) b),
    sub_mem (sum_mem fun c _ => mul_mem (hl c) (𝒟.matrix_linear_mem_lem_776 ω c)) (by
      rw [← matrix_linear_eq_lem_9888]
      exact matrix_linear_mem_lem_494 _ (𝒟.prop_fld_2400 b _) _ (𝒟.matrix_linear_mem_lem_776 ω b))⟩
  map_add' ω ω' := by
    ext
    simp only [Submodule.coe_add, Pi.add_apply, map_add, mul_add, sum_add_distrib,
      Subalgebra.coe_add]
    ring
  map_smul' r ω := by
    ext
    simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, RingHom.id_apply,
      Subalgebra.coe_smul, smul_sub, smul_sum, mul_smul_comm]

private theorem sum_eq_lem_576 (p : ℕ) (l : Fin g → K) (hl : ∀ c, l c ∈ 𝒟.artin_galois_eq_lem_7100 𝒟.origin)
    (b : Fin g) (ω : 𝒟.forms) : (𝒟.matrixLinearDef_1032 p l hl b ω : K) =
      ∑ c, l c * (ω : Fin g → K) c - (𝒟.field b)^[p - 1] ((ω : Fin g → K) b) := by
  rw [matrix_linear_eq_lem_9888]; rfl

end SchemesCurvesNs262

theorem sum_exists_lem_130 : IsMatrixLinearEqPred58 := by
  intro h_step_hyp_52754 hPow h_step_hyp_60506 p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟
  have hl : ∀ b, ∃ l : Fin g → K, (∀ c, l c ∈ 𝒟.artin_galois_eq_lem_7100 𝒟.origin) ∧
      ∀ z, (𝒟.field b)^[p] z = ∑ c, l c * 𝒟.field c z := by
    intro b
    obtain ⟨E, hE⟩ := h_step_hyp_52754 p R K (𝒟.field b)
    obtain ⟨l, hlm, h_step_hyp_4140⟩ := h_step_hyp_60506 g n n' ι B S R K 𝒟 E 𝒟.origin fun z hz => by
      rw [hE]; exact matrix_linear_mem_lem_494 _ (𝒟.prop_fld_2400 b _) _ hz
    exact ⟨l, hlm, fun z => (hE z).symm.trans (h_step_hyp_4140 z)⟩
  choose l hlm h_step_hyp_4140 using hl
  refine ⟨fun b => 𝒟.matrixLinearDef_1032 p (l b) (hlm b) b, fun b z => ?_, fun ε δ ϖ h a b => ?_⟩
  · ext
    rw [𝒟.sum_eq_lem_576]
    change ∑ c, l b c * 𝒟.field c z - (𝒟.field b)^[p - 1] (𝒟.field b z) = 0
    rw [← h_step_hyp_4140, matrix_linear_eq_of_prime_lem_78, sub_self]
  · obtain ⟨δ', -, prop_fld_1140⟩ := h
    obtain ⟨m, u, v, -, huv⟩ := 𝒟.dual 𝒟.origin a
    have h_sum_hyp_218 : ∀ a', ∑ i, 𝒟.red (u i) * 𝒟.field a' (𝒟.red (v i)) =
        if a = a' then 1 else 0 := by
      intro a'
      simpa [← 𝒟.prop_fld_162, apply_ite] using congrArg 𝒟.red (huv a')
    have hϖ : ∀ c, (ϖ a : Fin g → K) c = ∑ i, 𝒟.red (u i) ^ p *
        (algebraMap R K ε * 𝒟.red (v i) ^ (p - 1) * 𝒟.field c (𝒟.red (v i)) +
          𝒟.field c (δ' (v i))) := by
      intro c
      simp_rw [prop_fld_1140, mul_sum, ← mul_assoc, ← mul_pow]
      rw [sum_comm]
      simp_rw [← sum_mul, ← sum_pow_char p, h_sum_hyp_218, ite_pow, one_pow,
        zero_pow (Fact.out : p.Prime).ne_zero, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
    have h1 : ∑ c, l b c * (ϖ a : Fin g → K) c = ∑ i, 𝒟.red (u i) ^ p *
        (algebraMap R K ε * 𝒟.red (v i) ^ (p - 1) * (𝒟.field b)^[p] (𝒟.red (v i)) +
          (𝒟.field b)^[p] (δ' (v i))) := by
      simp only [hϖ, h_step_hyp_4140, mul_sum, ← sum_add_distrib]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun c _ => by ring
    have h2 : (𝒟.field b)^[p - 1] ((ϖ a : Fin g → K) b) = ∑ i, 𝒟.red (u i) ^ p *
        (algebraMap R K ε * (𝒟.red (v i) ^ (p - 1) * (𝒟.field b)^[p] (𝒟.red (v i)) -
          𝒟.field b (𝒟.red (v i)) ^ p) + (𝒟.field b)^[p] (δ' (v i))) := by
      rw [hϖ, matrix_linear_eq_lem_9888, map_sum]
      refine sum_congr rfl fun i _ => ?_
      have hU : 𝒟.field b (𝒟.red (u i) ^ p) = 0 := prime_eq_zero_lem_38 _ p _
      have h_step_hyp_57046 : 𝒟.field b (𝒟.red (u i) ^ p * algebraMap R K ε) = 0 := by
        rw [Derivation.leibniz, hU, Derivation.map_algebraMap, smul_zero, smul_zero, add_zero]
      rw [← matrix_linear_eq_lem_9888, show ∀ x y : K, 𝒟.red (u i) ^ p *
          (algebraMap R K ε * 𝒟.red (v i) ^ (p - 1) * x + y) =
          𝒟.red (u i) ^ p * algebraMap R K ε * (𝒟.red (v i) ^ (p - 1) * x) +
            𝒟.red (u i) ^ p * y from fun x y => by ring,
        matrix_linear_eq_lem_5366, matrix_linear_eq_lem_10432 _ h_step_hyp_57046,
        matrix_linear_eq_lem_10432 _ hU, hPow p R K (𝒟.field b) (𝒟.red (v i)),
        matrix_linear_eq_of_prime_lem_78]
      ring
    ext
    rw [𝒟.sum_eq_lem_576, h1, h2, ← sum_sub_distrib, Subalgebra.coe_algebraMap]
    calc _ = algebraMap R K ε * ∑ i, (𝒟.red (u i) * 𝒟.field b (𝒟.red (v i))) ^ p := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ = _ := by
          rw [← sum_pow_char p, h_sum_hyp_218 b]
          split_ifs <;> simp [(Fact.out : p.Prime).ne_zero]

end Arithmetic2.AbelianHeights.MatrixLinearNs24
