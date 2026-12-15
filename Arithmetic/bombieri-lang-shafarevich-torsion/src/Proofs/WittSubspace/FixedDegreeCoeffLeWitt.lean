import Proofs.WittSubspace.FixedDegreePrime76

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)
open Arithmetic2.WittSubspaceWeightNs10.Core (PolynomialRingsNs1582)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

lemma WittSubspaceNs536.coeff_le_of_witt_prime_lem (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {p : ℕ} [Fact p.Prime] {m c N θ δ : ℕ}
    {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S)
    (u u₁ : WittVector p S) (hu : ArtinGaloisNs544 p K (m + 1) w c u) (hu₁ : ArtinGaloisNs544 p K (m + 1) w c u₁)
    (hδ : δ = 0 ∨ δ = 1) :
    ∀ j ≤ θ, u.coeff 0 ^ (N * p ^ m) * ((δ : S) * u₁.coeff 0 ^ p ^ m) ^ j ∈
      wittSubmoduleWittDef_2 p K (m + 1) w (((N + θ) * c : ℕ) : ℝ) := by
  intro j hj
  obtain ⟨hmono, -, hmul, -⟩ := val_fld_5846 p K (m + 1) η S w
  have h_eq_hyp_6276 := WittSubspaceNs536.witt_subspace_mem_of_witt_prime_lem val_fld_5846 (m + 1) w (WittSubspaceNs536.coeff_mem_of_witt_prime_lem_6 val_fld_5846 m c w hu) N
  have h_step_hyp_46482 : (δ : S) ∈ wittSubmoduleWittDef_2 p K (m + 1) w 0 := by
    have := WittSubspaceNs536.witt_subspace_mem_of_witt_prime_lem_6 val_fld_5846 (K := K) m w δ
    simpa using this
  have hr := hmul _ _ _ _ h_step_hyp_46482 (WittSubspaceNs536.coeff_mem_of_witt_prime_lem_6 val_fld_5846 m c w hu₁)
  have hrj := WittSubspaceNs536.witt_subspace_mem_of_witt_prime_lem val_fld_5846 (m + 1) w hr j
  rw [← pow_mul, mul_comm (p ^ m) N] at h_eq_hyp_6276
  refine hmono ?_ (hmul _ _ _ _ h_eq_hyp_6276 hrj)
  have : (j : ℝ) ≤ θ := by exact_mod_cast hj
  push_cast
  nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]

theorem witt_subspace_eq_lem_656 : IsWittSubspaceEqPred984 := by
  intro val_fld_5846 hSub p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w 𝔅 h_closed_hyp_32 hu1 polynomial_rings_le_of_mvpoly_poly_lem_152
    J matrix_eq_zero_lem_168
  classical
  obtain ⟨hΓ, hk, -, hT, hδ, ht, hxu, -, h_eq_hyp_734, hUx, -⟩ := h_closed_hyp_32
  obtain ⟨R, h_mem_hyp_4110, hR⟩ := hT
  have h_step_hyp_39402 : δ = 0 ∨ δ = 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hεδ : ε = 0 ∨ δ = 0 := by
    rcases hδ with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hu0 : IsUnit (u.coeff 0) := by
    have := congrArg (fun z => WittVector.constantCoeff z) hu1
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hx : ∀ l, IsUnit ((x l).coeff 0) := fun l => by
    obtain ⟨-, a', ha', -⟩ := hUx l
    have := congrArg (fun z => WittVector.constantCoeff z) ha'
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hu₁ : ArtinGaloisNs544 p K (m + 1) w c u₁ := by
    obtain ⟨-, a', ha', h_step_hyp_18882⟩ := h_eq_hyp_734
    have : a' = u₁ := by
      calc a' = (u₁ * u) * a' := by rw [mul_comm u₁ u, hu1, one_mul]
        _ = u₁ := by rw [mul_assoc, ha', mul_one]
    rwa [← this]
  have hmono := (val_fld_5846 p K (m + 1) η S w).1
  set B := (θ + 1) * p ^ m with hB
  set CardStruct90 := wittDef_54 p m Q x u₁ e δ (B + 1) with hKC
  set F : Polynomial ℤ := (1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
    (∑ i ∈ Finset.range (B + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l, (e l).toNat) with h_step_hyp_33128
  have hF : F.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, h_step_hyp_33128]
    simp [Polynomial.eval_finset_sum, WittSubspaceNs536.sum_mem_lem_1334 (Nat.succ_pos B)]
  have key := WittSubspaceNs536.witt_subspace_prop_of_witt_prime_lem_22 (θ := θ) (N := N) (D := D) hSub hΓ Q e R hR x u' t u u₁
    hu1 hx hu0 ht hxu hεδ h_step_hyp_39402
  have h_step_hyp_40776 := WittSubspaceNs536.coeff_eq_zero_lem_174 (Ideal.Quotient.eq.mp key) matrix_eq_zero_lem_168
  rw [coeff_sub, sub_eq_zero, coeff_C_mul] at h_step_hyp_40776
  have hL := WittSubspaceNs536.witt_subspace_prop_of_witt_poly_lem_14 val_fld_5846 (by omega) w 𝔅 (((c + k + 2) ^ 5 : ℕ) : ℝ)
    (((N + θ) * c : ℕ) : ℝ) _ _ F hF CardStruct90 J matrix_eq_zero_lem_168 polynomial_rings_le_of_mvpoly_poly_lem_152
    (WittSubspaceNs536.coeff_le_of_witt_prime_lem val_fld_5846 w u u₁ h_eq_hyp_734.1 hu₁ h_step_hyp_39402)
  have hW := WittSubspaceNs536.witt_subspace_prop_of_witt_prime_lem_16 (b := B) (D := D) (θ := θ) h_step_hyp_39402 R h_mem_hyp_4110 u u' t y J
    (lt_of_le_of_lt (WittSubspaceNs536.witt_subspace_le_lem_492 hΓ J) matrix_eq_zero_lem_168)
  rw [h_step_hyp_40776] at hL
  have hsplit : u.coeff 0 ^ (N * p ^ m) * CardStruct90.coeff J =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) * (WittSubspaceNs536.wittPrimeDef_24 p m B δ D R u u' fun l => (t l).coeff 0).coeff J -
        ((∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
          (WittSubspaceNs536.wittPrimeDef_24 p m B δ D R u u' fun l => (t l).coeff 0).coeff J - u.coeff 0 ^ (N * p ^ m) * CardStruct90.coeff J) := by
    rw [Finset.prod_pow]; ring
  rw [hsplit]
  refine Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mul_mem_mul
    (Submodule.mem_span_singleton_self _) ((val_fld_5846 p K (m + 1) _ S _).1 ?_ hW))) (Submodule.mem_sup_right
      (mul_le_mul' le_rfl (hmono ?_) hL))
  · have h4 : 2 ^ 4 ≤ (k + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : 2 * (k + 2) ≤ (k + 2) ^ 5 := by rw [pow_succ]; nlinarith
    exact_mod_cast (show k + θ + 1 ≤ (k + 2) ^ 5 by omega)
  · have h1 : k ≤ (c + k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (c + k + 2))
    have h2 : (N + θ) * c ≤ (c + k + 2) ^ 5 * (c + k + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (c + k + 2) ^ 5 + (N + θ) * c ≤ (c + k + 2) ^ 6 := by
      rw [show (c + k + 2) ^ 6 = (c + k + 2) ^ 5 * (c + k + 1) + (c + k + 2) ^ 5 by ring]; omega
    exact_mod_cast h3

end Arithmetic2.FixedDegree
