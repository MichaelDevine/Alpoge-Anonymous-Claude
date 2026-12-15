import Proofs.ArtinGalois.ArtinGaloisNs1930MvpolyPolySuppPart2
import Proofs.ArtinGalois.ArtinGaloisNs1930Matrix494
import Proofs.ArtinGalois.ArtinGaloisNs1930ArtinGaloisNs2092
import Proofs.ArtinGalois.ArtinGaloisNs1930CombinatoricsGraphEq
import Proofs.ArtinGalois.ArtinGaloisNs1930ArtinGaloisEqPart6
import Proofs.WittSubspace.ArtinGaloisNs1930LogLe466
import Proofs.ArtinGalois.ArtinGaloisNs1930MvpolyPolySupp
import Proofs.WittSubspace.ArtinGaloisNs1930CoeffNatDeg

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

variable {K : Type} [Field K] [NumberField K]

private def coeffDef_90 {δ : ℕ} {Λ : ℝ} (M : ArtinGaloisNs80 K δ Λ) (A : (𝓞 K)[X][X]) (n j : ℕ) : K[X] :=
  ((matrixDef_494 M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K) /
    M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j))

private def IsCoeffNatDegSumLePred {δ : ℕ} {Λ : ℝ} (M : ArtinGaloisNs80 K δ Λ) (A : (𝓞 K)[X][X]) (m n : ℕ) : (ArtinGaloisNs1316 K)[X] :=
  ∑ j ∈ Finset.range (M.g.natDegree + 1),
    monomial j (mvpolyPolySuppDef_58 (2 * δ * m * (M.g.natDegree - j)) (coeffDef_90 M A n j))

section WittSubspaceWeightNs6
variable {δ m n : ℕ} {Λ L : ℝ} (M : ArtinGaloisNs80 K δ Λ) (A : (𝓞 K)[X][X])

private theorem coeff_nat_deg_le_lem_112 (i : ℕ) :
    (IsCoeffNatDegSumLePred M A m n).coeff i = if i ≤ M.g.natDegree then
      mvpolyPolySuppDef_58 (2 * δ * m * (M.g.natDegree - i)) (coeffDef_90 M A n i) else 0 := by
  simp [IsCoeffNatDegSumLePred, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']

private theorem nat_deg_eq_lem_176 : coeffDef_90 M A n M.g.natDegree = 1 := by
  have h := (matrix_nat_deg_eq_lem_2 M.g A M.monic).coeff_natDegree
  rw [nat_deg_eq_lem_84] at h
  simp [coeffDef_90, h]

private theorem nat_deg_le_lem_288 (hA : Sized2 A m L) (j : ℕ) :
    (coeffDef_90 M A n j).natDegree ≤ (m + δ * m) * (M.g.natDegree - j) :=
  (natDegree_le_natDegree (degree_div_le _ _)).trans (natDegree_map_le.trans
    (coeff_nat_deg_le_lem_40 M.g A M.monic δ m M.weight hA.1 (fun i => (hA.2 i).1) j))

private theorem nat_deg_le_lem_214 (j : ℕ) : (m + δ * m) * (M.g.natDegree - j) ≤ m * δ * (δ + 1) := by
  calc (m + δ * m) * (M.g.natDegree - j) ≤ (m + δ * m) * δ := by
        have := M.degree
        exact Nat.mul_le_mul_left _ (by omega)
    _ = m * δ * (δ + 1) := by ring

private theorem coeff_nat_deg_eq_lem_42 (hA : Sized2 A m L) :
    PolynomialRingsNs232 (2 * δ * m) M.g.natDegree (IsCoeffNatDegSumLePred M A m n) := by
  have h_le_hyp_2026 : (IsCoeffNatDegSumLePred M A m n).coeff M.g.natDegree = 1 := by
    have h1 : (1 : K[X]).support = {0} := by simpa using support_C (one_ne_zero : (1 : K) ≠ 0)
    simp [coeff_nat_deg_le_lem_112, nat_deg_eq_lem_176, mvpolyPolySuppDef_58, h1]
  have hle : (IsCoeffNatDegSumLePred M A m n).natDegree ≤ M.g.natDegree :=
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [coeff_nat_deg_le_lem_112, not_le.mpr hi]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one _ hle h_le_hyp_2026,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [h_le_hyp_2026]; exact one_ne_zero), fun i hi => ?_⟩
  simp only [coeff_nat_deg_le_lem_112, hi, ↓reduceIte]
  refine tot_deg_prop_of_mvpoly_poly_lem_6 ((nat_deg_le_lem_288 M A hA i).trans ?_)
  rcases Nat.eq_zero_or_pos (M.g.natDegree - i) with h | h
  · simp [h]
  · have h1 : 1 ≤ δ := by have := M.degree; omega
    calc (m + δ * m) * (M.g.natDegree - i) ≤ (δ * m + δ * m) * (M.g.natDegree - i) := by
          gcongr; nlinarith
      _ = 2 * δ * m * (M.g.natDegree - i) := by ring

private theorem mvpoly_poly_eq_zero_of_coeff_nat_deg_lem {F : Type} [Field F] (φ : K →+* F) (t y : F)
    (hy : value_2 φ t y M.g = 0)
    (hd : value_2 φ t y (.C M.Δ) ≠ 0)
    (hdvd : ∀ j, M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j)) ∣
      ((matrixDef_494 M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K)) :
    (IsCoeffNatDegSumLePred M A m n).eval₂ (MvPolynomial.eval₂Hom φ ![1, t])
      (value_2 φ t y A / value_2 φ t y (.C M.Δ) ^ n) = 0 := by
  have hΔ : M.Δ.map (algebraMap (𝓞 K) K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective (𝓞 K) K)).mpr M.ne_zero
  have h_step_hyp_24076 : value_2 φ t y (.C M.Δ) = (M.Δ.map (algebraMap (𝓞 K) K)).eval₂ φ t := by
    simp [value_2, eval₂_map]
  have hc : ∀ j, ((matrixDef_494 M.g A M.monic).coeff j).eval₂ (φ.comp (algebraMap (𝓞 K) K)) t =
      value_2 φ t y (.C M.Δ) ^ (n * (M.g.natDegree - j)) * (coeffDef_90 M A n j).eval₂ φ t := by
    intro j
    rw [← eval₂_map, ← EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hΔ) (hdvd j), eval₂_mul,
        eval₂_pow,
      ← h_step_hyp_24076]
    rfl
  have hch := artin_galois_eq_zero_lem_718 M.g A M.monic (φ.comp (algebraMap (𝓞 K) K)) t y hy
  rw [eval₂_eq_sum_range, nat_deg_eq_lem_84] at hch
  simp only [coe_eval₂RingHom, hc] at hch
  rw [IsCoeffNatDegSumLePred, eval₂_finsetSum]
  simp only [eval₂_monomial, mvpoly_poly_eq_lem_2236]
  rw [← mul_right_inj' (pow_ne_zero (n * M.g.natDegree) hd), mul_zero, Finset.mul_sum, ← hch]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h_le_hyp_8252 : j ≤ M.g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsplit : value_2 φ t y (.C M.Δ) ^ (n * M.g.natDegree) =
      value_2 φ t y (.C M.Δ) ^ (n * (M.g.natDegree - j)) * (value_2 φ t y (.C M.Δ) ^ n) ^ j := by
    rw [← pow_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel h_le_hyp_8252]
  rw [hsplit, div_pow]
  field_simp
  rfl

private theorem sum_le_lem_896 {m δ S : ℝ} (hm : 0 ≤ m) (hδ : 0 ≤ δ) (hS : 1 ≤ S) :
    (δ + 1) * ((m * δ * (δ + 1) + 1) * ((4 * (m * δ * (δ + 1)) + 4) *
      ((m * δ + 1) * ((m + δ + 2) ^ 5 * S + (2 * δ ^ 3 + 1)) + (m * δ * (δ + 1) + 1) + 1))) ≤
      (m + δ + 2) ^ 14 * S := by
  obtain ⟨X, hX⟩ : ∃ X, X = m + δ + 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = m * δ * (δ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = m * δ + 1 := ⟨_, rfl⟩
  have hX2 : 2 ≤ X := by rw [hX]; linarith
  have hP1 : 1 ≤ P := by
    rw [hP]; have := mul_nonneg (mul_nonneg hm hδ) (by linarith : (0 : ℝ) ≤ δ + 1); linarith
  have h_step_hyp_9322 : 1 ≤ Q := by rw [hQ]; have := mul_nonneg hm hδ; linarith
  have h1 : 2 * P ≤ X ^ 3 := by
    have e : X ^ 3 - 2 * P = m ^ 3 + 3 * m ^ 2 * δ + m * δ ^ 2 + δ ^ 3 + 6 * m ^ 2 + 10 * m * δ +
        6 * δ ^ 2 +
        12 * m + 12 * δ + 6 := by rw [hX, hP]; ring
    have : 0 ≤ m ^ 3 + 3 * m ^ 2 * δ + m * δ ^ 2 + δ ^ 3 + 6 * m ^ 2 + 10 * m * δ + 6 * δ ^ 2 +
        12 * m + 12 * δ + 6 := by positivity
    linarith
  have h2 : 2 * Q ≤ X ^ 2 := by
    have e : X ^ 2 - 2 * Q = m ^ 2 + δ ^ 2 + 4 * m + 4 * δ + 2 := by rw [hX, hQ]; ring
    have : 0 ≤ m ^ 2 + δ ^ 2 + 4 * m + 4 * δ + 2 := by positivity
    linarith
  have h3 : 2 * δ ^ 3 + 1 ≤ 2 * X ^ 3 := by
    have e : 2 * X ^ 3 - (2 * δ ^ 3 + 1) = 2 * m ^ 3 + 6 * m ^ 2 * δ + 6 * m * δ ^ 2 + 12 * m ^ 2 +
        24 * m * δ + 12 * δ ^ 2 + 24 * m + 24 * δ + 15 := by rw [hX]; ring
    have : 0 ≤ 2 * m ^ 3 + 6 * m ^ 2 * δ + 6 * m * δ ^ 2 + 12 * m ^ 2 + 24 * m * δ + 12 * δ ^ 2 +
        24 * m +
        24 * δ + 15 := by positivity
    linarith
  have h_le_hyp_14378 : δ + 1 ≤ X := by rw [hX]; linarith
  have h_le_hyp_8760 : 0 ≤ X ^ 3 := by positivity
  have h_eq_hyp_2772 : 4 ≤ X ^ 2 := by nlinarith
  have h_le_hyp_13834 : 4 * X ^ 3 ≤ X ^ 5 := by
    calc 4 * X ^ 3 ≤ X ^ 2 * X ^ 3 := by gcongr
      _ = X ^ 5 := by ring
  have h_le_hyp_6192 : 4 * X ^ 5 ≤ X ^ 7 := by
    calc 4 * X ^ 5 ≤ X ^ 2 * X ^ 5 := by gcongr
      _ = X ^ 7 := by ring
  have hP2 : 4 * P ^ 2 ≤ X ^ 6 := by nlinarith
  have hU : Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) + P + 1 ≤ X ^ 7 * S := by
    have a : Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) ≤ Q * (X ^ 5 * S + 2 * X ^ 3) := by gcongr
    have b : 2 * (Q * (X ^ 5 * S + 2 * X ^ 3)) ≤ X ^ 2 * (X ^ 5 * S + 2 * X ^ 3) := by
      rw [← mul_assoc]; gcongr
    have c : X ^ 2 * (X ^ 5 * S + 2 * X ^ 3) = X ^ 7 * S + 2 * X ^ 5 := by ring
    have d : X ^ 7 ≤ X ^ 7 * S := le_mul_of_one_le_right (by positivity) hS
    nlinarith
  have h_le_hyp_6554 : 0 ≤ Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) + P + 1 := by positivity
  calc (δ + 1) * ((m * δ * (δ + 1) + 1) * ((4 * (m * δ * (δ + 1)) + 4) *
      ((m * δ + 1) * ((m + δ + 2) ^ 5 * S + (2 * δ ^ 3 + 1)) + (m * δ * (δ + 1) + 1) + 1)))
      = (δ + 1) * (4 * P ^ 2) * (Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) + P + 1) := by
        rw [hX, hP, hQ]; ring
    _ ≤ X * X ^ 6 * (X ^ 7 * S) := by gcongr
    _ = (m + δ + 2) ^ 14 * S := by rw [hX]; ring

private theorem artin_galois_le_of_coeff_nat_deg_lem (M : ArtinGaloisNs80 K δ Λ) (A : (𝓞 K)[X][X]) (hA : Sized2 A m L) (hnm : n ≤ m)
    (hdvd : ∀ j, M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j)) ∣
      ((matrixDef_494 M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K)) :
    suppCoeffSumDef (IsCoeffNatDegSumLePred M A m n) ≤ (m + δ + 2) ^ 14 * (L + Λ + 1) := by
  have h_step_hyp_44218 : M.g.natDegree ≤ δ := M.degree
  have hL : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans ((hA.2 0).2 0)
  have h_tot_deg_le_hyp_72 := M.sized.2.2.1.2 0
  simp only [coeff_C_zero] at h_tot_deg_le_hyp_72
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans (h_tot_deg_le_hyp_72.2 0)
  have hℓ : Λ ≤ ((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) := by
    have : (1 : ℝ) ≤ ((m : ℝ) + δ + 2) ^ 5 :=
        one_le_pow₀ (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
    nlinarith
  have h_step_hyp_7750 : 0 ≤ ((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) := by positivity
  have h_abs_hyp_36 : ∀ j k, AbcStatement.ht ((coeffDef_90 M A n j).coeff k) ≤
      (4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ +
          1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
        (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1) := by
    intro j k
    refine (log_coeff_nat_deg_le_lem_6 (n * (M.g.natDegree - j)) M.ne_zero (hdvd j)
      (fun k => log_coeff_le_lem_2 M A hA j k) (fun k => (h_tot_deg_le_hyp_72.2 k).trans hℓ) k).trans ?_
    have hp : (((matrixDef_494 M.g A M.monic).coeff j).natDegree : ℝ) ≤ (m : ℝ) * δ * (δ + 1) := by
      exact_mod_cast (coeff_nat_deg_le_lem_40 M.g A M.monic δ m M.weight hA.1
          (fun i => (hA.2 i).1) j).trans
        (nat_deg_le_lem_214 M j)
    have hk : ((n * (M.g.natDegree - j) : ℕ) : ℝ) ≤ (m : ℝ) * δ := by
      exact_mod_cast Nat.mul_le_mul hnm (le_trans (Nat.sub_le _ _) h_step_hyp_44218)
    have hd : Real.log ((M.Δ.natDegree : ℝ) + 2) ≤ 2 * (δ : ℝ) ^ 3 + 1 := by
      have : (M.Δ.natDegree : ℝ) ≤ 2 * (δ : ℝ) ^ 3 := by exact_mod_cast h_tot_deg_le_hyp_72.1
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < M.Δ.natDegree + 2)
      linarith
    have combinatorics_graph_ne_zero_lem_98 : Real.log ((((matrixDef_494 M.g A M.monic).coeff j).natDegree : ℝ) + 2) ≤
        (m : ℝ) * δ * (δ + 1) + 1 := by
      have := Real.log_le_sub_one_of_pos
        (by positivity : (0 : ℝ) < ((matrixDef_494 M.g A M.monic).coeff j).natDegree + 2)
      linarith
    have h_lt_hyp_1120 : 0 ≤ Real.log ((M.Δ.natDegree : ℝ) + 2) :=
        Real.log_nonneg (by linarith [(M.Δ.natDegree.cast_nonneg : (0 : ℝ) ≤ _)])
    have h_log_lt_hyp_62 : 0 ≤ Real.log ((((matrixDef_494 M.g A M.monic).coeff j).natDegree : ℝ) + 2) :=
      Real.log_nonneg
          (by linarith [(((matrixDef_494 M.g A M.monic).coeff j).natDegree.cast_nonneg :
              (0 : ℝ) ≤ _)])
    gcongr
  have hB : 0 ≤ (4 * ((m : ℝ) * δ * (δ + 1)) +
      4) * (((m : ℝ) * δ + 1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
      (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1) := by positivity
  have hF := coeff_nat_deg_eq_lem_42 (n := n) M A hA
  have hsub : (IsCoeffNatDegSumLePred M A m n).support ⊆ Finset.range (M.g.natDegree + 1) := by
    rw [← hF.deg]; exact supp_subset_range_natDegree_succ
  have hsum : suppCoeffSumDef (IsCoeffNatDegSumLePred M A m n) = ∑ j ∈ Finset.range (M.g.natDegree + 1),
      ∑ k ∈ (coeffDef_90 M A n j).support, AbcStatement.ht ((coeffDef_90 M A n j).coeff k) := by
    rw [suppCoeffSumDef, Finset.sum_subset hsub fun j _ hj => by rw [notMem_support_iff.mp hj]; simp [hP_2]]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [coeff_nat_deg_le_lem_112, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), ↓reduceIte,
        supp_coeff_sum_mem_lem_6]
  rw [hsum]
  calc _ ≤ ∑ j ∈ Finset.range (M.g.natDegree + 1), (((m : ℝ) * δ * (δ + 1) + 1) *
        ((4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ +
            1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
          (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1))) := by
        refine Finset.sum_le_sum fun j _ => (Finset.sum_le_card_nsmul _ _ _ fun k _ =>
            h_abs_hyp_36 j k).trans ?_
        rw [nsmul_eq_mul]
        have hc : ((coeffDef_90 M A n j).support.card : ℝ) ≤ (m : ℝ) * δ * (δ + 1) + 1 := by
          exact_mod_cast (Finset.card_le_card supp_subset_range_natDegree_succ).trans
            (by simpa using (nat_deg_le_lem_288 M A hA j).trans (nat_deg_le_lem_214 M j))
        gcongr
    _ = (M.g.natDegree + 1 : ℝ) * (((m : ℝ) * δ * (δ + 1) + 1) *
        ((4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ +
            1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
          (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1))) := by
        simp [Finset.sum_const, Finset.card_range]
    _ ≤ (δ + 1 : ℝ) * (((m : ℝ) * δ * (δ + 1) + 1) *
        ((4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ +
            1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
          (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1))) := by
        gcongr
    _ ≤ _ := sum_le_lem_896 (Nat.cast_nonneg m) (Nat.cast_nonneg δ) (by linarith)

end WittSubspaceWeightNs6

theorem artin_galois_eq_lem_1656 : ArtinGaloisStruct124 := by
  intro K _ _ δ m n Λ L M i Ω _ _ C y A hgen hA hnm ev hint
  have hdvd := fun j => coeff_nat_deg_dvd_lem M i C y A n hgen hint j
  have hd : value_2 ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (.C M.Δ) ≠ 0 := by
    have coeff_ne_zero_of_val_lem : (M.Δ.map (algebraMap (𝓞 K) K)).map i ≠ 0 :=
      (Polynomial.map_ne_zero_iff i.injective).mpr
        ((Polynomial.map_ne_zero_iff (IsFractionRing.injective (𝓞 K) K)).mpr M.ne_zero)
    intro h
    apply C.transcendental
    refine ⟨_, coeff_ne_zero_of_val_lem, ?_⟩
    rw [aeval_def, eval₂_map, eval₂_map]
    simpa [value_2] using h
  refine ⟨IsCoeffNatDegSumLePred M A m n, hgen.2.2 ▸ coeff_nat_deg_eq_lem_42 M A hA, artin_galois_le_of_coeff_nat_deg_lem M A hA hnm hdvd,
    mvpoly_poly_eq_zero_of_coeff_nat_deg_lem M A _ C.t y hgen.1 hd hdvd, fun t₀ y₀ h0 => ?_⟩
  by_cases hz : value_2 (RingHom.id K) t₀ y₀ (.C M.Δ) = 0
  · left
    have h_tot_deg_le_hyp_72 := M.sized.2.2.1.2 0
    simp only [coeff_C_zero] at h_tot_deg_le_hyp_72
    refine witt_subspace_le_of_log_coeff_lem M.ne_zero h_tot_deg_le_hyp_72.2 ?_
    simpa [value_2, eval_map] using hz
  · exact Or.inr ⟨_, mvpoly_poly_eq_zero_of_coeff_nat_deg_lem M A (RingHom.id K) t₀ y₀ h0 hz hdvd⟩

end ExplicitBounds.ArtinGaloisNs1930
