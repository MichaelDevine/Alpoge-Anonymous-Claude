import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly96
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly94
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly87
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq34
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq36
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe55
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly133
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe51

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module WithZero aux_sym_5167.D

variable {K : Type} [Field K] [NumberField K]

private def aux_sym_10132 {δ : ℕ} {Λ : ℝ} (M : AuxNs400 K δ Λ) (A : (𝓞 K)[X][X]) (n j : ℕ) : K[X] :=
  ((polyDef_107 M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K) /
    M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j))

private def polyFinsetSumDef_4 {δ : ℕ} {Λ : ℝ} (M : AuxNs400 K δ Λ) (A : (𝓞 K)[X][X]) (m n : ℕ) : (AuxStruct153 K)[X] :=
  ∑ j ∈ Finset.range (M.g.natDegree + 1),
    monomial j (aux_sym_7374 (2 * δ * m * (M.g.natDegree - j)) (aux_sym_10132 M A n j))

section AuxNs5739
variable {δ m n : ℕ} {Λ L : ℝ} (M : AuxNs400 K δ Λ) (A : (𝓞 K)[X][X])

private theorem poly_coeff_le_lem_59 (i : ℕ) :
    (polyFinsetSumDef_4 M A m n).coeff i = if i ≤ M.g.natDegree then
      aux_sym_7374 (2 * δ * m * (M.g.natDegree - i)) (aux_sym_10132 M A n i) else 0 := by
  simp [polyFinsetSumDef_4, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']

private theorem poly_eq_lem_166 : aux_sym_10132 M A n M.g.natDegree = 1 := by
  have h := (poly_lem_92 M.g A M.monic).coeff_natDegree
  rw [poly_eq_lem_84] at h
  simp [aux_sym_10132, h]

private theorem poly_le_lem_191 (hA : AuxNs302 A m L) (j : ℕ) :
    (aux_sym_10132 M A n j).natDegree ≤ (m + δ * m) * (M.g.natDegree - j) :=
  (natDegree_le_natDegree (degree_div_le _ _)).trans (natDegree_map_le.trans
    (poly_coeff_le_lem_20 M.g A M.monic δ m M.weight hA.1 (fun i => (hA.2 i).1) j))

private theorem poly_le_lem_138 (j : ℕ) : (m + δ * m) * (M.g.natDegree - j) ≤ m * δ * (δ + 1) := by
  calc (m + δ * m) * (M.g.natDegree - j) ≤ (m + δ * m) * δ := by
        have := M.degree
        exact Nat.mul_le_mul_left _ (by omega)
    _ = m * δ * (δ + 1) := by ring

private theorem poly_lem_148 (hA : AuxNs302 A m L) :
    AuxNs781 (2 * δ * m) M.g.natDegree (polyFinsetSumDef_4 M A m n) := by
  have h_step_7475 : (polyFinsetSumDef_4 M A m n).coeff M.g.natDegree = 1 := by
    have h1 : (1 : K[X]).support = {0} := by simpa using support_C (one_ne_zero : (1 : K) ≠ 0)
    simp [poly_coeff_le_lem_59, poly_eq_lem_166, aux_sym_7374, h1]
  have hle : (polyFinsetSumDef_4 M A m n).natDegree ≤ M.g.natDegree :=
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [poly_coeff_le_lem_59, not_le.mpr hi]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one _ hle h_step_7475,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [h_step_7475]; exact one_ne_zero), fun i hi => ?_⟩
  simp only [poly_coeff_le_lem_59, hi, ↓reduceIte]
  refine aux_lem_19354 ((poly_le_lem_191 M A hA i).trans ?_)
  rcases Nat.eq_zero_or_pos (M.g.natDegree - i) with h | h
  · simp [h]
  · have h1 : 1 ≤ δ := by have := M.degree; omega
    calc (m + δ * m) * (M.g.natDegree - i) ≤ (δ * m + δ * m) * (M.g.natDegree - i) := by
          gcongr; nlinarith
      _ = 2 * δ * m * (M.g.natDegree - i) := by ring

private theorem mvpoly_eval_eq_zero_of_poly_lem_2 {F : Type} [Field F] (φ : K →+* F) (t y : F)
    (hy : aux_sym_42 φ t y M.g = 0)
    (hd : aux_sym_42 φ t y (.C M.Δ) ≠ 0)
    (hdvd : ∀ j, M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j)) ∣
      ((polyDef_107 M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K)) :
    (polyFinsetSumDef_4 M A m n).eval₂ (MvPolynomial.eval₂Hom φ ![1, t])
      (aux_sym_42 φ t y A / aux_sym_42 φ t y (.C M.Δ) ^ n) = 0 := by
  have hΔ : M.Δ.map (algebraMap (𝓞 K) K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective (𝓞 K) K)).mpr M.ne_zero
  have h_step_21337 : aux_sym_42 φ t y (.C M.Δ) = (M.Δ.map (algebraMap (𝓞 K) K)).eval₂ φ t := by
    simp [aux_sym_42, eval₂_map]
  have hc : ∀ j, ((polyDef_107 M.g A M.monic).coeff j).eval₂ (φ.comp (algebraMap (𝓞 K) K)) t =
      aux_sym_42 φ t y (.C M.Δ) ^ (n * (M.g.natDegree - j)) * (aux_sym_10132 M A n j).eval₂ φ t := by
    intro j
    rw [← eval₂_map, ← EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hΔ) (hdvd j), eval₂_mul,
        eval₂_pow,
      ← h_step_21337]
    rfl
  have hch := ring_hom_eval_eq_zero_of_poly_lem M.g A M.monic (φ.comp (algebraMap (𝓞 K) K)) t y hy
  rw [eval₂_eq_sum_range, poly_eq_lem_84] at hch
  simp only [coe_eval₂RingHom, hc] at hch
  rw [polyFinsetSumDef_4, eval₂_finsetSum]
  simp only [eval₂_monomial, mvpoly_eval_eq_of_poly_lem_5]
  rw [← mul_right_inj' (pow_ne_zero (n * M.g.natDegree) hd), mul_zero, Finset.mul_sum, ← hch]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h_step_29609 : j ≤ M.g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsplit : aux_sym_42 φ t y (.C M.Δ) ^ (n * M.g.natDegree) =
      aux_sym_42 φ t y (.C M.Δ) ^ (n * (M.g.natDegree - j)) * (aux_sym_42 φ t y (.C M.Δ) ^ n) ^ j := by
    rw [← pow_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel h_step_29609]
  rw [hsplit, div_pow]
  field_simp
  rfl

private theorem aux_le_lem_6237 {m δ S : ℝ} (hm : 0 ≤ m) (hδ : 0 ≤ δ) (hS : 1 ≤ S) :
    (δ + 1) * ((m * δ * (δ + 1) + 1) * ((4 * (m * δ * (δ + 1)) + 4) *
      ((m * δ + 1) * ((m + δ + 2) ^ 5 * S + (2 * δ ^ 3 + 1)) + (m * δ * (δ + 1) + 1) + 1))) ≤
      (m + δ + 2) ^ 14 * S := by
  obtain ⟨X, hX⟩ : ∃ X, X = m + δ + 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = m * δ * (δ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = m * δ + 1 := ⟨_, rfl⟩
  have hX2 : 2 ≤ X := by rw [hX]; linarith
  have hP1 : 1 ≤ P := by
    rw [hP]; have := mul_nonneg (mul_nonneg hm hδ) (by linarith : (0 : ℝ) ≤ δ + 1); linarith
  have h_step_8187 : 1 ≤ Q := by rw [hQ]; have := mul_nonneg hm hδ; linarith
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
  have h_step_51956 : δ + 1 ≤ X := by rw [hX]; linarith
  have h_step_31342 : 0 ≤ X ^ 3 := by positivity
  have h_step_15949 : 4 ≤ X ^ 2 := by nlinarith
  have h_step_50073 : 4 * X ^ 3 ≤ X ^ 5 := by
    calc 4 * X ^ 3 ≤ X ^ 2 * X ^ 3 := by gcongr
      _ = X ^ 5 := by ring
  have h_step_22240 : 4 * X ^ 5 ≤ X ^ 7 := by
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
  have h_step_23455 : 0 ≤ Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) + P + 1 := by positivity
  calc (δ + 1) * ((m * δ * (δ + 1) + 1) * ((4 * (m * δ * (δ + 1)) + 4) *
      ((m * δ + 1) * ((m + δ + 2) ^ 5 * S + (2 * δ ^ 3 + 1)) + (m * δ * (δ + 1) + 1) + 1)))
      = (δ + 1) * (4 * P ^ 2) * (Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) + P + 1) := by
        rw [hX, hP, hQ]; ring
    _ ≤ X * X ^ 6 * (X ^ 7 * S) := by gcongr
    _ = (m + δ + 2) ^ 14 * S := by rw [hX]; ring

private theorem le_of_poly_alg_hom_lem (M : AuxNs400 K δ Λ) (A : (𝓞 K)[X][X]) (hA : AuxNs302 A m L) (hnm : n ≤ m)
    (hdvd : ∀ j, M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j)) ∣
      ((polyDef_107 M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K)) :
    coeffSumDef (polyFinsetSumDef_4 M A m n) ≤ (m + δ + 2) ^ 14 * (L + Λ + 1) := by
  have h_step_39059 : M.g.natDegree ≤ δ := M.degree
  have hL : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans ((hA.2 0).2 0)
  have h_step_43856 := M.sized.2.2.1.2 0
  simp only [coeff_C_zero] at h_step_43856
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans (h_step_43856.2 0)
  have hℓ : Λ ≤ ((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) := by
    have : (1 : ℝ) ≤ ((m : ℝ) + δ + 2) ^ 5 :=
        one_le_pow₀ (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
    nlinarith
  have h_step_6812 : 0 ≤ ((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) := by positivity
  have h_step_12338 : ∀ j k, aux_sym_4157.ht ((aux_sym_10132 M A n j).coeff k) ≤
      (4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ +
          1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
        (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1) := by
    intro j k
    refine (poly_alg_hom_le_lem_5 (n * (M.g.natDegree - j)) M.ne_zero (hdvd j)
      (fun k => log_coeff_le_lem M A hA j k) (fun k => (h_step_43856.2 k).trans hℓ) k).trans ?_
    have hp : (((polyDef_107 M.g A M.monic).coeff j).natDegree : ℝ) ≤ (m : ℝ) * δ * (δ + 1) := by
      exact_mod_cast (poly_coeff_le_lem_20 M.g A M.monic δ m M.weight hA.1
          (fun i => (hA.2 i).1) j).trans
        (poly_le_lem_138 M j)
    have hk : ((n * (M.g.natDegree - j) : ℕ) : ℝ) ≤ (m : ℝ) * δ := by
      exact_mod_cast Nat.mul_le_mul hnm (le_trans (Nat.sub_le _ _) h_step_39059)
    have hd : Real.log ((M.Δ.natDegree : ℝ) + 2) ≤ 2 * (δ : ℝ) ^ 3 + 1 := by
      have : (M.Δ.natDegree : ℝ) ≤ 2 * (δ : ℝ) ^ 3 := by exact_mod_cast h_step_43856.1
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < M.Δ.natDegree + 2)
      linarith
    have aux_sym_2101 : Real.log ((((polyDef_107 M.g A M.monic).coeff j).natDegree : ℝ) + 2) ≤
        (m : ℝ) * δ * (δ + 1) + 1 := by
      have := Real.log_le_sub_one_of_pos
        (by positivity : (0 : ℝ) < ((polyDef_107 M.g A M.monic).coeff j).natDegree + 2)
      linarith
    have h_step_27787 : 0 ≤ Real.log ((M.Δ.natDegree : ℝ) + 2) :=
        Real.log_nonneg (by linarith [(M.Δ.natDegree.cast_nonneg : (0 : ℝ) ≤ _)])
    have h_step_49658 : 0 ≤ Real.log ((((polyDef_107 M.g A M.monic).coeff j).natDegree : ℝ) + 2) :=
      Real.log_nonneg
          (by linarith [(((polyDef_107 M.g A M.monic).coeff j).natDegree.cast_nonneg :
              (0 : ℝ) ≤ _)])
    gcongr
  have hB : 0 ≤ (4 * ((m : ℝ) * δ * (δ + 1)) +
      4) * (((m : ℝ) * δ + 1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
      (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1) := by positivity
  have hF := poly_lem_148 (n := n) M A hA
  have hsub : (polyFinsetSumDef_4 M A m n).support ⊆ Finset.range (M.g.natDegree + 1) := by
    rw [← hF.deg]; exact supp_subset_range_natDegree_succ
  have hsum : coeffSumDef (polyFinsetSumDef_4 M A m n) = ∑ j ∈ Finset.range (M.g.natDegree + 1),
      ∑ k ∈ (aux_sym_10132 M A n j).support, aux_sym_4157.ht ((aux_sym_10132 M A n j).coeff k) := by
    rw [coeffSumDef, Finset.sum_subset hsub fun j _ hj => by rw [notMem_support_iff.mp hj]; simp [mvpolyCoeffSumDef]]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [poly_coeff_le_lem_59, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), ↓reduceIte,
        coeff_sum_eq_of_number_field_lem]
  rw [hsum]
  calc _ ≤ ∑ j ∈ Finset.range (M.g.natDegree + 1), (((m : ℝ) * δ * (δ + 1) + 1) *
        ((4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ +
            1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
          (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1))) := by
        refine Finset.sum_le_sum fun j _ => (Finset.sum_le_card_nsmul _ _ _ fun k _ =>
            h_step_12338 j k).trans ?_
        rw [nsmul_eq_mul]
        have hc : ((aux_sym_10132 M A n j).support.card : ℝ) ≤ (m : ℝ) * δ * (δ + 1) + 1 := by
          exact_mod_cast (Finset.card_le_card supp_subset_range_natDegree_succ).trans
            (by simpa using (poly_le_lem_191 M A hA j).trans (poly_le_lem_138 M j))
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
    _ ≤ _ := aux_le_lem_6237 (Nat.cast_nonneg m) (Nat.cast_nonneg δ) (by linarith)

end AuxNs5739

theorem aux_lem_5368 : numberFieldMvpolyRingHomDef_3 := by
  intro K _ _ δ m n Λ L M i Ω _ _ C y A hgen hA hnm ev hint
  have hdvd := fun j => poly_alg_hom_of_ring_hom_lem M i C y A n hgen hint j
  have hd : aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) C.t y (.C M.Δ) ≠ 0 := by
    have aux_sym_8036 : (M.Δ.map (algebraMap (𝓞 K) K)).map i ≠ 0 :=
      (Polynomial.map_ne_zero_iff i.injective).mpr
        ((Polynomial.map_ne_zero_iff (IsFractionRing.injective (𝓞 K) K)).mpr M.ne_zero)
    intro h
    apply C.transcendental
    refine ⟨_, aux_sym_8036, ?_⟩
    rw [aeval_def, eval₂_map, eval₂_map]
    simpa [aux_sym_42] using h
  refine ⟨polyFinsetSumDef_4 M A m n, hgen.2.2 ▸ poly_lem_148 M A hA, le_of_poly_alg_hom_lem M A hA hnm hdvd,
    mvpoly_eval_eq_zero_of_poly_lem_2 M A _ C.t y hgen.1 hd hdvd, fun t₀ y₀ h0 => ?_⟩
  by_cases hz : aux_sym_42 (RingHom.id K) t₀ y₀ (.C M.Δ) = 0
  · left
    have h_step_43856 := M.sized.2.2.1.2 0
    simp only [coeff_C_zero] at h_step_43856
    refine le_of_eval_lem_2 M.ne_zero h_step_43856.2 ?_
    simpa [aux_sym_42, eval_map] using hz
  · exact Or.inr ⟨_, mvpoly_eval_eq_zero_of_poly_lem_2 M A (RingHom.id K) t₀ y₀ h0 hz hdvd⟩

end aux_sym_4781.AuxNs4211
