module
public import Proofs.ArtinGalois.ArtinGaloisNs3076ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs3076ArtinGaloisEqPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs3076

open Module Polynomial
open scoped NNReal

theorem sum_ne_zero_of_prime_lem_2 {k : Type} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p] {α : k}
    (hα : ∀ b : k, b ^ p ≠ α) (b : Fin p → k) {j₀ : Fin p} (prop_fld_236 : b j₀ ≠ 0) :
    ∑ j, b j ^ p * α ^ (j : ℕ) ≠ 0 := by
  intro hsum
  let K : Subfield k := (frobenius k p).fieldRange
  let tensorPower : k → K := fun x => ⟨x ^ p, x, by rw [frobenius_def]⟩
  have h_eq_hyp_6708 : ∀ x, algebraMap K k (tensorPower x) = x ^ p := fun x => rfl
  have hirr : Irreducible (X ^ p - C (tensorPower α)) := by
    apply X_pow_sub_C_irreducible_of_prime hp.out
    rintro ⟨_, c, rfl⟩ h
    apply hα c
    have h' := congrArg Subtype.val h
    simp only [SubmonoidClass.coe_pow, tensorPower] at h'
    apply frobenius_inj k p
    simpa [frobenius_def] using h'
  have h_step_hyp_18768 : (X ^ p - C (tensorPower α)).Monic := monic_X_pow_sub_C _ hp.out.ne_zero
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : aeval α (X ^ p - C (tensorPower α)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, h_eq_hyp_6708, sub_self]
  have hint : IsIntegral K α := ⟨_, h_step_hyp_18768, witt_subspace_prop_of_mvpoly_poly_lem_138⟩
  have artin_galois_exists_of_submodule_matrix_lem := minpoly.eq_of_irreducible_of_monic hirr witt_subspace_prop_of_mvpoly_poly_lem_138 h_step_hyp_18768
  let Q : K[X] := ∑ j : Fin p, C (tensorPower (b j)) * X ^ (j : ℕ)
  have hQ : aeval α Q = 0 := by
    simpa only [Q, map_sum, map_mul, aeval_C, map_pow, aeval_X, h_eq_hyp_6708] using hsum
  have matrix_linear_eq_lem_12664 : Q.coeff j₀ = tensorPower (b j₀) := by
    simp only [Q, finset_sum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      rw [if_neg]
      exact fun h => hj (Fin.ext h.symm)
    · simp
  have h_ne_zero_hyp_604 : Q ≠ 0 := by
    intro h
    rw [h, coeff_zero] at matrix_linear_eq_lem_12664
    apply prop_fld_236
    have h2 := congrArg Subtype.val matrix_linear_eq_lem_12664
    simp only [ZeroMemClass.coe_zero, tensorPower] at h2
    exact pow_eq_zero_iff hp.out.ne_zero |>.1 h2.symm
  have hdvd : minpoly K α ∣ Q := minpoly.dvd K α hQ
  have hle := natDegree_le_of_dvd hdvd h_ne_zero_hyp_604
  rw [← artin_galois_exists_of_submodule_matrix_lem, natDegree_X_pow_sub_C] at hle
  have hlt : Q.degree < p := degree_sum_fin_lt _
  have := natDegree_lt_iff_degree_lt h_ne_zero_hyp_604 |>.2 hlt
  omega

theorem sum_le_of_prime_lem {E : Type} [Field E] (w : Valuation E ℝ≥0) {p : ℕ} (hp : p.Prime)
    (hwp : w p < 1) {u : E} (hu : w u ≤ 1) (hnp : ∀ t, 1 ≤ w (u - t ^ p)) (a : Fin p → E)
    (ha : ∀ j, w (a j) ≤ 1) {j₀ : Fin p} (prop_fld_236 : w (a j₀) = 1) : 1 ≤ w (∑ j, a j ^ p * u ^ (j : ℕ)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_contra hlt
  push_neg at hlt
  let O := w.valuationSubring
  let res : O →+* IsLocalRing.ResidueField O := IsLocalRing.residue O
  have hres : ∀ x : O, res x = 0 ↔ w x < 1 := fun x => by
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  haveI : CharP (IsLocalRing.ResidueField O) p := by
    rw [CharP.charP_iff_prime_eq_zero hp]
    have := (hres (p : O)).2 (by simpa using hwp)
    simpa using this
  let artinGaloisDef_1218 : O := ⟨u, hu⟩
  let coreArithmeticDef_1982 : Fin p → O := fun j => ⟨a j, ha j⟩
  have hα : ∀ b, b ^ p ≠ res artinGaloisDef_1218 := by
    intro b hb
    obtain ⟨t, rfl⟩ := IsLocalRing.residue_surjective b
    have h0 : res (artinGaloisDef_1218 - t ^ p) = 0 := by rw [map_sub, map_pow, hb, sub_self]
    have := (hres _).1 h0
    have h1 := hnp t
    push_cast [artinGaloisDef_1218] at this
    exact absurd h1 (not_le.2 this)
  have polynomial_rings_eq_lem_496 : res (coreArithmeticDef_1982 j₀) ≠ 0 := by
    rw [Ne, hres]
    simp [coreArithmeticDef_1982, prop_fld_236]
  apply sum_ne_zero_of_prime_lem_2 hα (fun j => res (coreArithmeticDef_1982 j)) polynomial_rings_eq_lem_496
  have h0 : res (∑ j, coreArithmeticDef_1982 j ^ p * artinGaloisDef_1218 ^ (j : ℕ)) = 0 := by
    rw [hres]
    convert hlt using 2
    simp [coreArithmeticDef_1982, artinGaloisDef_1218]
  simpa [map_sum] using h0

section IsArtinGaloisLePred26

variable {E F : Type} [Field E] [Field F] [Algebra E F] (v : Valuation F ℝ≥0) {p : ℕ}

theorem abs_le_lem_2038 {R : Type} [Ring R] (w : Valuation R ℝ≥0) (n : ℕ) : w n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact le_trans (Valuation.map_add w _ _) (max_le ih (by simp))

theorem matrix_linear_le_lem_1876 {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (n : ℕ) : v (x ^ n - y ^ n) ≤ v (x - y) := by
  rw [← geom_sum₂_mul, map_mul]
  calc _ ≤ 1 * v (x - y) := by
        gcongr
        exact Valuation.map_sum_le v fun i _ => by
          rw [map_mul, map_pow, map_pow]
          exact mul_le_one' (pow_le_one₀ zero_le hx) (pow_le_one₀ zero_le hy)
    _ = _ := one_mul _

theorem matrix_linear_le_of_sum_lem_12 {y u : F} (β : ℕ → F) (hp : 0 < p) (hβ : ∀ j < p, v (β j) < 1) (hu : v u ≤ 1)
    (hy : y ^ p + ∑ j ∈ Finset.range p, β j * y ^ j = u) : v y ≤ 1 := by
  by_contra h
  push_neg at h
  have hy0 : v y ^ p ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one h))
  have hs : v (∑ j ∈ Finset.range p, β j * y ^ j) < v y ^ p :=
    Valuation.map_sum_lt v hy0 fun j hj => by
      rw [map_mul, map_pow]
      calc v (β j) * v y ^ j < 1 * v y ^ j :=
            mul_lt_mul_of_pos_right (hβ j (Finset.mem_range.1 hj)) (pow_pos (lt_trans zero_lt_one h) _)
        _ = v y ^ j := one_mul _
        _ ≤ v y ^ p := pow_le_pow_right₀ h.le (Finset.mem_range.1 hj).le
  have hyp : y ^ p = u - ∑ j ∈ Finset.range p, β j * y ^ j := by rw [← hy]; ring
  have : v (y ^ p) < v y ^ p := by
    rw [hyp]
    exact lt_of_le_of_lt (Valuation.map_sub v _ _) (max_lt (lt_of_le_of_lt hu (one_lt_pow₀ h hp.ne')) hs)
  rw [map_pow] at this
  exact lt_irrefl _ this

theorem matrix_linear_lt_of_sum_lem {y u : F} (β : ℕ → F) (hβ : ∀ j < p, v (β j) < 1)
    (hy : y ^ p + ∑ j ∈ Finset.range p, β j * y ^ j = u) (hy1 : v y ≤ 1) : v (y ^ p - u) < 1 := by
  have : y ^ p - u = -∑ j ∈ Finset.range p, β j * y ^ j := by rw [← hy]; ring
  rw [this, Valuation.map_neg]
  exact Valuation.map_sum_lt v one_ne_zero fun j hj => by
    rw [map_mul, map_pow]
    calc v (β j) * v y ^ j ≤ v (β j) * 1 := by gcongr; exact pow_le_one₀ zero_le hy1
      _ < 1 := by rw [mul_one]; exact hβ j (Finset.mem_range.1 hj)

theorem sum_lt_of_prime_lem (hp : p.Prime) (hvp : v p < 1) {ι : Type} (s : Finset ι) (x : ι → F)
    (hx : ∀ i ∈ s, v (x i) ≤ 1) : v ((∑ i ∈ s, x i) ^ p - ∑ i ∈ s, x i ^ p) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_pow_prime_eq hp]
    have hs : v (∑ j ∈ s, x j) ≤ 1 := Valuation.map_sum_le v fun j hj => hx j (Finset.mem_insert_of_mem hj)
    have hxi : v (x i) ≤ 1 := hx i (Finset.mem_insert_self i s)
    have h_prod_mem_hyp_4 := ih fun j hj => hx j (Finset.mem_insert_of_mem hj)
    set S := ∑ j ∈ s, x j
    set R := ∑ k ∈ Finset.Ioo 0 p, x i ^ (k - 1) * S ^ (p - k - 1) * ((p.choose k / p : ℕ) : F)
    have hR : v R ≤ 1 := Valuation.map_sum_le v fun k _ => by
      rw [map_mul, map_mul, map_pow, map_pow]
      exact mul_le_one' (mul_le_one' (pow_le_one₀ zero_le hxi) (pow_le_one₀ zero_le hs))
        (abs_le_lem_2038 v _)
    have h_abs_hyp_36 : v ((p : F) * x i * S * R) < 1 := by
      rw [map_mul, map_mul, map_mul]
      calc v (p : F) * v (x i) * v S * v R ≤ v (p : F) * 1 * 1 * 1 := by gcongr
        _ < 1 := by simpa using hvp
    have : x i ^ p + S ^ p + (p : F) * x i * S * R - (x i ^ p + ∑ j ∈ s, x j ^ p) =
        (S ^ p - ∑ j ∈ s, x j ^ p) + (p : F) * x i * S * R := by ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_add v _ _) (max_lt h_prod_mem_hyp_4 h_abs_hyp_36)

theorem sum_le_of_prime_lem_24 (hp : p.Prime) (hvp : v p < 1) {y : F} {u : E} (β : ℕ → F)
    (hβ : ∀ j < p, v (β j) < 1) (hy : y ^ p + ∑ j ∈ Finset.range p, β j * y ^ j = algebraMap E F u)
    (hu : v (algebraMap E F u) ≤ 1) (hnp : ∀ t : E, 1 ≤ v (algebraMap E F (u - t ^ p))) (a : Fin p → E)
    (j : Fin p) : v (algebraMap E F (a j)) ≤ v (∑ k, algebraMap E F (a k) * y ^ (k : ℕ)) := by
  have hy1 := matrix_linear_le_of_sum_lem_12 v β hp.pos hβ hu hy
  have h_step_hyp_306 := matrix_linear_lt_of_sum_lem v β hβ hy hy1
  obtain ⟨j₀, -, prop_fld_236⟩ := Finset.exists_max_image Finset.univ (fun k => v (algebraMap E F (a k)))
    ⟨j, Finset.mem_univ _⟩
  by_cases h0 : a j₀ = 0
  · have := prop_fld_236 j (Finset.mem_univ _)
    rw [h0, map_zero, map_zero] at this
    rw [le_antisymm this zero_le]
    exact zero_le
  set b : Fin p → E := fun k => a k / a j₀ with h_step_hyp_54758
  have abs_sum_le_lem_246 : v (algebraMap E F (a j₀)) ≠ 0 := by simpa using h0
  have hF0 : algebraMap E F (a j₀) ≠ 0 := by simpa using h0
  have hsum : ∑ k, algebraMap E F (a k) * y ^ (k : ℕ) =
      algebraMap E F (a j₀) * ∑ k, algebraMap E F (b k) * y ^ (k : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [h_step_hyp_54758, map_div₀]
    field_simp
  have hb : ∀ k, v (algebraMap E F (b k)) ≤ 1 := fun k => by
    simp only [h_step_hyp_54758, map_div₀]
    exact div_le_one_of_le₀ (prop_fld_236 k (Finset.mem_univ _)) zero_le
  have hbj : v (algebraMap E F (b j₀)) = 1 := by simp [h_step_hyp_54758, h0]
  have key : 1 ≤ v (∑ k, algebraMap E F (b k) * y ^ (k : ℕ)) := by
    by_contra hlt
    push_neg at hlt
    set x := ∑ k, algebraMap E F (b k) * y ^ (k : ℕ) with hx
    have h1 := sum_le_of_prime_lem (v.comap (algebraMap E F)) hp (by simpa using hvp) (by simpa using hu)
      (by simpa using hnp) b (by simpa using hb) (j₀ := j₀) (by simpa using hbj)
    have h_abs_hyp_36 : ∀ k ∈ Finset.univ, v (algebraMap E F (b k) * y ^ (k : ℕ)) ≤ 1 := fun k _ => by
      rw [map_mul, map_pow]
      exact mul_le_one' (hb k) (pow_le_one₀ zero_le hy1)
    have h2 := sum_lt_of_prime_lem v hp hvp Finset.univ (fun k => algebraMap E F (b k) * y ^ (k : ℕ)) h_abs_hyp_36
    have h3 : v (∑ k, (algebraMap E F (b k) * y ^ (k : ℕ)) ^ p -
        ∑ k, algebraMap E F (b k) ^ p * algebraMap E F u ^ (k : ℕ)) < 1 := by
      rw [← Finset.sum_sub_distrib]
      refine Valuation.map_sum_lt v one_ne_zero fun k _ => ?_
      rw [mul_pow, ← pow_mul, mul_comm (k : ℕ) p, pow_mul, ← mul_sub, map_mul, map_pow]
      calc v (algebraMap E F (b k)) ^ p * v ((y ^ p) ^ (k : ℕ) - algebraMap E F u ^ (k : ℕ))
          ≤ 1 * v (y ^ p - algebraMap E F u) := by
            gcongr
            · exact pow_le_one₀ zero_le (hb k)
            · exact matrix_linear_le_lem_1876 v (by rw [map_pow]; exact pow_le_one₀ zero_le hy1) hu k
        _ < 1 := by rw [one_mul]; exact h_step_hyp_306
    have h4 : v (x ^ p) < 1 := by
      rw [map_pow]
      exact pow_lt_one₀ zero_le hlt hp.ne_zero
    have h5 : ∑ k, algebraMap E F (b k) ^ p * algebraMap E F u ^ (k : ℕ) =
        x ^ p - (x ^ p - ∑ k, (algebraMap E F (b k) * y ^ (k : ℕ)) ^ p) -
          (∑ k, (algebraMap E F (b k) * y ^ (k : ℕ)) ^ p -
            ∑ k, algebraMap E F (b k) ^ p * algebraMap E F u ^ (k : ℕ)) := by ring
    have core_arithmetic_eq_lem_23628 : v (∑ k, algebraMap E F (b k) ^ p * algebraMap E F u ^ (k : ℕ)) < 1 := by
      rw [h5]
      refine lt_of_le_of_lt (Valuation.map_sub v _ _) (max_lt ?_ h3)
      exact lt_of_le_of_lt (Valuation.map_sub v _ _) (max_lt h4 h2)
    have h7 : ∑ k, algebraMap E F (b k) ^ p * algebraMap E F u ^ (k : ℕ) =
        algebraMap E F (∑ k, b k ^ p * u ^ (k : ℕ)) := by simp [map_sum]
    rw [h7] at core_arithmetic_eq_lem_23628
    exact absurd h1 (not_le.2 (by simpa using core_arithmetic_eq_lem_23628))
  calc v (algebraMap E F (a j)) ≤ v (algebraMap E F (a j₀)) := prop_fld_236 j (Finset.mem_univ _)
    _ = v (algebraMap E F (a j₀)) * 1 := (mul_one _).symm
    _ ≤ v (algebraMap E F (a j₀)) * v (∑ k, algebraMap E F (b k) * y ^ (k : ℕ)) := by gcongr
    _ = _ := by rw [hsum, map_mul]

theorem sum_eq_of_finrank_lem_4 (hfin : finrank E F = p) (hp : 0 < p) {y : F}
    (hind : ∀ a : Fin p → E, ∑ k, algebraMap E F (a k) * y ^ (k : ℕ) = 0 → ∀ k, a k = 0) (x : F) :
    ∃ a : Fin p → E, x = ∑ k, algebraMap E F (a k) * y ^ (k : ℕ) := by
  haveI : FiniteDimensional E F := Module.finite_of_finrank_pos (hfin ▸ hp)
  have hli : LinearIndependent E (fun k : Fin p => y ^ (k : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    exact hind g (by simpa [Algebra.smul_def] using hg)
  have h_mem_hyp_2074 := hli.span_eq_top_of_card_eq_finrank' (by simp [hfin])
  have hx : x ∈ Submodule.span E (Set.range fun k : Fin p => y ^ (k : ℕ)) := h_mem_hyp_2074 ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hx
  exact ⟨a, by rw [← ha]; simp [Algebra.smul_def]⟩

theorem matrix_linear_le_of_sum_lem_18 (σ : F ≃ₐ[E] F) {y : F} (hy1 : v y ≤ 1) (hσ1 : v (σ y) ≤ 1) {d e : ℝ≥0}
    (hd : v (σ y - y) * e ≤ d) (x : F) (a : Fin p → E) (hx : x = ∑ k, algebraMap E F (a k) * y ^ (k : ℕ))
    (ha : ∀ k, v (algebraMap E F (a k)) ≤ v x) : v (σ x - x) * e ≤ d * v x := by
  have h_step_hyp_32424 : σ x - x = ∑ k, algebraMap E F (a k) * (σ y ^ (k : ℕ) - y ^ (k : ℕ)) := by
    conv_lhs => rw [hx]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, AlgEquiv.commutes]
    ring
  have hle : v (σ x - x) ≤ v x * v (σ y - y) := by
    rw [h_step_hyp_32424]
    exact Valuation.map_sum_le v fun k _ => by
      rw [map_mul]
      exact mul_le_mul' (ha k) (matrix_linear_le_lem_1876 v hσ1 hy1 k)
  calc v (σ x - x) * e ≤ v x * v (σ y - y) * e := by gcongr
    _ = v x * (v (σ y - y) * e) := mul_assoc _ _ _
    _ ≤ v x * d := by gcongr
    _ = d * v x := mul_comm _ _

end IsArtinGaloisLePred26

theorem schemes_curves_mem_lem_314 (hP : IsSumExistsPred30) (hF : ArtinGaloisNs2834) : IsCoreArithmeticEqPred54 := by
  intro h_step_hyp_48964 h_le_hyp_1434 E F _ _ _ _ _ _ s v g T i z ζ c σ hfin h_step_hyp_14294 hframe hnp hζ h_step_hyp_47580 hc1 hz h_norm_lt_hyp_2 h_step_hyp_25610
  set p := s.p with h_step_hyp_13888
  have hp : p.Prime := s.prime
  have h_step_hyp_62422 : s.v (ζ - 1) ^ (p - 1) = s.v p := ((h_le_hyp_1434 s).2.2.2 p ζ hp hζ).1
  have hconst : ∀ c' : ArtinGaloisStruct462, v (algebraMap ArtinGaloisStruct462 F c') = s.v c' := fun c' => by
    rw [IsScalarTower.algebraMap_apply ArtinGaloisStruct462 E F c']
    exact h_step_hyp_14294.const c'
  have hcpos : 0 < s.v c := lt_of_le_of_lt zero_le h_step_hyp_47580
  set cF := algebraMap ArtinGaloisStruct462 F c with h_step_hyp_36668
  have hcF : cF ≠ 0 := by
    intro h
    have := hconst c
    rw [← h_step_hyp_36668, h, map_zero] at this
    exact (ne_of_gt hcpos) this.symm
  set y := (z - 1) / cF with h_step_hyp_12596
  let β : ℕ → ArtinGaloisStruct462 := fun j => if j = 0 then 0 else (p.choose j : ArtinGaloisStruct462) * c ^ j / c ^ p
  have hzy : z = cF * y + 1 := by rw [h_step_hyp_12596]; field_simp; ring
  have hrel : y ^ p + ∑ j ∈ Finset.range p, algebraMap ArtinGaloisStruct462 F (β j) * y ^ j = algebraMap E F (T i) := by
    have h_step_hyp_27254 : z ^ p = ∑ j ∈ Finset.range (p + 1), (cF * y) ^ j * (p.choose j : F) := by
      rw [hzy, add_pow]
      simp only [one_pow, mul_one]
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one] at h_step_hyp_27254
    have hsplit : ∑ j ∈ Finset.range p, (cF * y) ^ j * (p.choose j : F) =
        1 + cF ^ p * ∑ j ∈ Finset.range p, algebraMap ArtinGaloisStruct462 F (β j) * y ^ j := by
      have h_mem_hyp_1634 : 0 ∈ Finset.range p := Finset.mem_range.2 hp.pos
      have h_abs_hyp_36 : ∀ j ∈ (Finset.range p).erase 0,
          (cF * y) ^ j * (p.choose j : F) = cF ^ p * (algebraMap ArtinGaloisStruct462 F (β j) * y ^ j) := by
        intro j hj
        have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
        have hcp : cF ^ p ≠ 0 := pow_ne_zero _ hcF
        simp only [β, hj0, ↓reduceIte, map_div₀, map_mul, map_pow, map_natCast, ← h_step_hyp_36668]
        field_simp
        ring
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ h_mem_hyp_1634,
        ← Finset.add_sum_erase (Finset.range p) (fun j => cF ^ p * (algebraMap ArtinGaloisStruct462 F (β j) * y ^ j)) h_mem_hyp_1634,
        Finset.sum_congr rfl h_abs_hyp_36]
      simp [β]
    rw [hsplit, mul_pow] at h_step_hyp_27254
    refine mul_left_cancel₀ (pow_ne_zero p hcF) ?_
    linear_combination h_norm_lt_hyp_2 - h_step_hyp_27254
  have hβ : ∀ j < p, v (algebraMap ArtinGaloisStruct462 F (β j)) < 1 := by
    intro j hj
    rw [hconst]
    by_cases h0 : j = 0
    · simp [β, h0]
    simp only [β, h0, if_false, map_div₀, map_mul, map_pow]
    rw [div_lt_one (pow_pos hcpos _)]
    have hch : s.v (p.choose j : ArtinGaloisStruct462) ≤ s.v p := by
      obtain ⟨m, hm⟩ := hp.dvd_choose_self h0 hj
      rw [hm, Nat.cast_mul, map_mul]
      calc _ ≤ s.v p * 1 := by gcongr; exact abs_le_lem_2038 s.v m
        _ = _ := mul_one _
    have h_step_hyp_45388 : s.v p < s.v c ^ (p - 1) := by
      rw [← h_step_hyp_62422]
      exact pow_lt_pow_left₀ h_step_hyp_47580 zero_le (by have := hp.two_le; omega)
    have hcj : s.v c ^ j ≤ s.v c := pow_le_of_le_one zero_le hc1 h0
    calc s.v (p.choose j : ArtinGaloisStruct462) * s.v c ^ j ≤ s.v p * s.v c := by gcongr
      _ < s.v c ^ (p - 1) * s.v c := mul_lt_mul_of_pos_right h_step_hyp_45388 hcpos
      _ = s.v c ^ p := by rw [← pow_succ]; congr 1; have := hp.two_le; omega
  have hvp : v (p : F) < 1 := by
    rw [← map_natCast (algebraMap ArtinGaloisStruct462 F), hconst]
    exact s.lt
  have hu : v (algebraMap E F (T i)) ≤ 1 := hframe.mem i
  have h_step_hyp_43754 := sum_le_of_prime_lem_24 v hp hvp (fun j => algebraMap ArtinGaloisStruct462 F (β j)) hβ hrel hu hnp
  have hy1 : v y ≤ 1 := matrix_linear_le_of_sum_lem_12 v (fun j => algebraMap ArtinGaloisStruct462 F (β j)) hp.pos hβ hu hrel
  have hind : ∀ a : Fin p → E, ∑ k, algebraMap E F (a k) * y ^ (k : ℕ) = 0 → ∀ k, a k = 0 := by
    intro a ha k
    have := h_step_hyp_43754 a k
    rw [ha, map_zero] at this
    exact (algebraMap E F).injective (by simpa using this)
  have h_mem_hyp_2074 := sum_eq_of_finrank_lem_4 hfin hp.pos hind
  have hsup : ∀ a : Fin p → E, v (∑ j, algebraMap E F (a j) * y ^ (j : ℕ)) =
      Finset.univ.sup fun j => v (algebraMap E F (a j)) := by
    intro a
    refine le_antisymm (Valuation.map_sum_le v fun k _ => ?_) (Finset.sup_le fun k _ => h_step_hyp_43754 a k)
    rw [map_mul, map_pow]
    calc v (algebraMap E F (a k)) * v y ^ (k : ℕ) ≤ v (algebraMap E F (a k)) * 1 := by
          gcongr; exact pow_le_one₀ zero_le hy1
      _ ≤ _ := by rw [mul_one]; exact Finset.le_sup (f := fun j => v (algebraMap E F (a j))) (Finset.mem_univ k)
  haveI : FiniteDimensional E F := Module.finite_of_finrank_pos (hfin ▸ hp.pos)
  have h_cont_hyp_160 : σ cF = cF := by
    rw [h_step_hyp_36668, IsScalarTower.algebraMap_apply ArtinGaloisStruct462 E F c]
    exact σ.commutes _
  have h_step_hyp_11542 : σ y - y = algebraMap ArtinGaloisStruct462 F (ζ - 1) * z / cF := by
    rw [h_step_hyp_12596, map_div₀, map_sub, map_one, h_cont_hyp_160, h_step_hyp_25610, map_sub, map_one]
    field_simp
    ring
  have h_step_hyp_46226 : v (σ y - y) = s.v (ζ - 1) / s.v c := by
    rw [h_step_hyp_11542, map_div₀, map_mul, hconst, hz, h_step_hyp_36668, hconst, mul_one]
  have hσ1 : v (σ y) ≤ 1 := by
    have : σ y = y + (σ y - y) := by ring
    rw [this]
    refine le_trans (Valuation.map_add v _ _) (max_le hy1 ?_)
    rw [h_step_hyp_46226]
    exact div_le_one_of_le₀ h_step_hyp_47580.le zero_le
  refine ⟨hP E F s v p y β (T i) hp.pos h_step_hyp_14294 hrel h_mem_hyp_2074 hsup,
    hF E F v g p T i y β h_step_hyp_48964 inferInstance hframe hy1 (fun j hj => (hβ j hj).le) hrel ?_, ?_⟩
  · intro x hx
    obtain ⟨a, rfl⟩ := h_mem_hyp_2074 x
    exact ⟨a, rfl, fun j => le_trans (h_step_hyp_43754 a j) hx⟩
  · intro x
    obtain ⟨a, ha⟩ := h_mem_hyp_2074 x
    refine matrix_linear_le_of_sum_lem_18 v σ hy1 hσ1 (le_of_eq ?_) x a ha fun k => ha ▸ h_step_hyp_43754 a k
    rw [h_step_hyp_46226, div_mul_cancel₀ _ (ne_of_gt hcpos)]

public theorem _root_.Arithmetic2.AbelianHeights.Dual.matrix_linear_eq_lem_12854 : IsCoreArithmeticEqPred54 := schemes_curves_mem_lem_314 artin_galois_eq_lem_5524 artin_galois_eq_lem_6628

end Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs3076
