import Proofs.WittSubspace.FixedDegreeDefsWittSumWitt

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private lemma witt_subspace_le_of_witt_lem_6 (hS : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (a b : ℝ) :
    wittSubmoduleWittDef_2 p K n x a * wittSubmoduleWittDef_2 p K n x b ≤ wittSubmoduleWittDef_2 p K n x (a + b) :=
  Submodule.mul_le.mpr fun _ hy _ hz => (hS p K n η S x).2.2.1 a b _ _ hy hz

private lemma witt_subspace_mem_of_submodule_lem_32 (hS : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {T : Submodule K S} {y z : S} {a b d : ℝ}
    (hy : y ∈ T * wittSubmoduleWittDef_2 p K n x a) (hz : z ∈ wittSubmoduleWittDef_2 p K n x b) (hd : a + b ≤ d) :
    y * z ∈ T * wittSubmoduleWittDef_2 p K n x d := by
  have h := Submodule.mul_mem_mul hy hz
  rw [mul_assoc] at h
  exact mul_le_mul_right ((witt_subspace_le_of_witt_lem_6 hS a b).trans ((hS p K n η S x).1 hd)) T h
end Lemmas

private lemma witt_subspace_le_lem_474 {X a b : ℕ} (hX : 2 ≤ X) (ha : a ≤ 9) (hb : b ≤ 9) :
    X ^ a + X ^ b ≤ X ^ 10 := by
  have h0 : 0 < X := by omega
  have h1 := Nat.pow_le_pow_right h0 ha
  have h2 := Nat.pow_le_pow_right h0 hb
  have h3 : 2 * X ^ 9 ≤ X ^ 10 := by
    rw [pow_succ X 9, mul_comm (X ^ 9) X]
    exact Nat.mul_le_mul_right _ hX
  omega

theorem witt_subspace_prop_lem_862 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → IsWittMatrixPrimeExistsPred10 → IsWittSubmoduleMatrixLtPred →
    IsWittSubmoduleMatrixLtPred2 → IsWittSubmoduleMatrixLePred2 := by
  intro hS h_le_hyp_5486 hBe h_coeff_sum_eq_hyp p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u y v w 𝔅 I hΓ hk hQ h_mem_hyp_3206 hδ
    ht hx core_arithmetic_eq_lem_15176 hu hxs core_arithmetic_eq_lem_9086 h_le_hyp_4390 hI
  obtain ⟨u₁, hu₁, -⟩ := hu.2
  have h_closed_hyp_32 : IsWittMatrixPropPred p m Γ θ D k c ε N δ Q e x u' t u y v w :=
    ⟨hΓ, hk, hQ, h_mem_hyp_3206, hδ, ht, hx, core_arithmetic_eq_lem_15176, hu, hxs, core_arithmetic_eq_lem_9086⟩
  obtain ⟨M, hsum, hidx, hw, h_eq_hyp_6070⟩ := h_le_hyp_5486 p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w h_closed_hyp_32 hu₁
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := hBe p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 h_closed_hyp_32 hu₁ h_le_hyp_4390
  have h_step_hyp_50694 := h_coeff_sum_eq_hyp p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 h_closed_hyp_32 hu₁ polynomial_rings_le_of_mvpoly_poly_lem_152
  have hδ1 : δ ≤ 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have h_le_hyp_9864 : N + δ ≤ k + 1 := by omega
  have h_le_hyp_860 : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
  have h_mvpoly_poly_hyp_44 : ((c + k + 2) ^ 5 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    witt_subspace_le_lem_474 (by omega) (by norm_num) (by norm_num)
  have h_le_hyp_10138 : ((c + k + 2) ^ 6 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    witt_subspace_le_lem_474 (by omega) (by norm_num) (by norm_num)
  have h_le_hyp_11880 : ((k + 2) ^ 5 : ℕ) + ((k + 2) ^ 5 : ℕ) ≤ ((k + 2) ^ 10 : ℕ) :=
    witt_subspace_le_lem_474 (by omega) (by norm_num) (by norm_num)
  rw [hsum I hI, Finset.mul_sum]
  refine Submodule.sum_mem _ fun J _ => ?_
  by_cases hM : M J I = 0
  · simp [hM]
  have hJI := hidx J I hM
  by_cases matrix_eq_zero_lem_168 : index p m Γ J < θ * p ^ m
  · apply Submodule.mem_sup_right
    have h1 := polynomial_rings_le_of_mvpoly_poly_lem_152 J matrix_eq_zero_lem_168
    have h2 := hw J I (N + δ) h_le_hyp_9864
    rw [mul_left_comm]
    exact witt_subspace_mem_of_submodule_lem_32 hS h1 h2 (by exact_mod_cast h_mvpoly_poly_hyp_44)
  · push_neg at matrix_eq_zero_lem_168
    have h1 := h_step_hyp_50694 J (lt_of_le_of_lt hJI hI)
    have h2 := h_eq_hyp_6070 J I (by omega)
    have h3 := hw J I δ (by omega)
    have hsplit : u.coeff 0 ^ ((N + δ) * p ^ m) *
        ((wittDef_54 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) =
        (u.coeff 0 ^ (N * p ^ m) * (wittDef_54 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J) *
          (u.coeff 0 ^ (δ * p ^ m) * M J I) := by
      rw [add_mul, pow_add]; ring
    rw [hsplit]
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    rw [← hab, add_mul]
    exact Submodule.add_mem_sup (witt_subspace_mem_of_submodule_lem_32 hS ha h2 (by exact_mod_cast h_le_hyp_11880))
      (witt_subspace_mem_of_submodule_lem_32 hS hb h3 (by exact_mod_cast h_le_hyp_10138))

end Arithmetic2.FixedDegree
