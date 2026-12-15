import Proofs.PolynomialRings.WittSubspaceNs904PolynomialRingsPred14
import Proofs.PolynomialRings.PolynomialRingsNs1794PolynomialRingsEqPart2
import Proofs.PolynomialRings.AbelianHeightsNs566MvpolyPolyDeriv
import Proofs.AbelianHeights.AbelianHeightsNs566MvpolyPolyMatrix
import Proofs.AbelianHeights.AbelianHeightsNs566MvpolyPolyEq
import Proofs.MatrixLinear.AbelianHeightsNs566MatrixLinearLt

noncomputable section

open MvPolynomial Arithmetic2.V NumberField Module Height

namespace Arithmetic2.WittSubspaceNs904.AbelianHeightsNs566

open Arithmetic2.WittSubspaceNs904 Arithmetic2.WittSubspaceNs904.PolynomialRingsNs1794

section WittSubspaceNs360

variable {F E : Type} [Field F] [Field E]

theorem matrix_linear_eq_zero_lem_688 (z : CoreArithmeticNs62 F E) : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.zero_mem]
  exact map_zero z.φ

theorem abelian_heights_mem_lem_40 {π : CoreArithmeticNs62 F E} (hπ : CoreArithmeticNs1794 π) {a : F} (ha : a ∈ π.A) (h0 : π.val a ≠ 0) :
    a⁻¹ ∈ π.A ∧ π.val a⁻¹ = (π.val a)⁻¹ := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact h0 (matrix_linear_eq_zero_lem_688 π)
  rcases hπ a⁻¹ with h | ⟨h1, h2⟩
  · refine ⟨h, ?_⟩
    have hm := artin_galois_mem_lem_24 π ha h
    rw [mul_inv_cancel₀ ha0, tensor_liouville_eq_zero_lem_2] at hm
    exact (eq_inv_of_mul_eq_one_right hm.symm)
  · rw [inv_inv] at h2
    exact absurd h2 h0

theorem sum_mem_lem_4 {α : Type} (z : CoreArithmeticNs62 F E) (s : Finset α) (c : α → F) (hc : ∀ x ∈ s, c x ∈ z.A) :
    (∑ x ∈ s, c x) ∈ z.A ∧ z.val (∑ x ∈ s, c x) = ∑ x ∈ s, z.val (c x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [z.A.zero_mem, matrix_linear_eq_zero_lem_688]
  | insert x s hx ih =>
    have hcx : c x ∈ z.A := hc x (Finset.mem_insert_self x s)
    have ih' := ih fun y hy => hc y (Finset.mem_insert_of_mem hy)
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact ⟨z.A.add_mem hcx ih'.1, by rw [artin_galois_mem_lem_22 z hcx ih'.1, ih'.2]⟩

variable [CharZero E]

theorem abelian_heights_mem_lem_100 [CharZero F] {π : CoreArithmeticNs62 F E} (hπ : CoreArithmeticNs1794 π) (q : ℚ) : (q : F) ∈ π.A ∧ π.val q = q := by
  have hint : ∀ m : ℤ, (m : F) ∈ π.A ∧ π.val m = m := fun m => by
    have hm : (m : F) ∈ π.A := intCast_mem π.A m
    refine ⟨hm, ?_⟩
    rw [polynomial_rings_eq_lem_4206 π hm]
    have : (⟨(m : F), hm⟩ : π.A) = (m : π.A) := Subtype.ext (by simp)
    rw [this, map_intCast]
  obtain ⟨hd, h_step_hyp_42908⟩ := hint q.den
  have core_arithmetic_exists_lem_828 : π.val ((q.den : ℤ) : F) ≠ 0 := by
    rw [h_step_hyp_42908]
    exact_mod_cast q.den_nz
  obtain ⟨hdi, log_height_le_lem_26⟩ := abelian_heights_mem_lem_40 hπ hd core_arithmetic_exists_lem_828
  obtain ⟨hn, h_eq_hyp_8556⟩ := hint q.num
  have hq : (q : F) = (q.num : F) * ((q.den : ℤ) : F)⁻¹ := by
    rw [← div_eq_mul_inv, Rat.cast_def]
    push_cast
    rfl
  rw [hq]
  refine ⟨π.A.mul_mem hn hdi, ?_⟩
  rw [artin_galois_mem_lem_24 π hn hdi, h_eq_hyp_8556, log_height_le_lem_26, h_step_hyp_42908, ← div_eq_mul_inv]
  push_cast
  exact_mod_cast (Rat.num_div_den q)

end WittSubspaceNs360

section SumStruct46

theorem abelian_heights_le_lem_864 {E : Type} [Field E] [NumberField E] (q : ℚ) : (q.den : ℝ) ≤ mulHeight₁ (q : E) := by
  obtain ⟨m, hm, hle, hint⟩ := NumberField.exists_nat_le_mulHeight₁ (q : E)
  have h1 : IsIntegral ℤ ((m : ℚ) * q) := by
    have : IsIntegral ℤ (algebraMap ℚ E ((m : ℚ) * q)) := by simpa using hint
    exact isIntegral_algebraMap_iff.mp this
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hq : q = Rat.divInt z m := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [eq_intCast] at hz
    rw [hz]
    field_simp
  have hd : (q.den : ℤ) ∣ m := hq ▸ Rat.den_dvd z m
  have : q.den ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (by exact_mod_cast hd)
  calc (q.den : ℝ) ≤ m := by exact_mod_cast this
    _ ≤ _ := hle

theorem log_height_le_lem_114 {E : Type} [Field E] [NumberField E] (q : ℚ) :
    logHeight₁ q ≤ logHeight₁ (algebraMap ℚ E q) := by
  have h1 := abelian_heights_le_lem_864 (E := E) q
  have h2 : (q.num.natAbs : ℝ) ≤ mulHeight₁ (q : E) := by
    rcases eq_or_ne q 0 with rfl | polynomial_rings_eq_lem_1442
    · simp
    · have := abelian_heights_le_lem_864 (E := E) q⁻¹
      rwa [Rat.cast_inv, mulHeight₁_inv, Rat.den_inv_of_ne_zero polynomial_rings_eq_lem_1442] at this
  rw [logHeight₁, logHeight₁, Rat.mulHeight₁_eq_max, eq_ratCast]
  apply Real.log_le_log
  · have : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    exact lt_of_lt_of_le this (by push_cast; exact le_max_right _ _)
  · push_cast
    exact max_le (by exact_mod_cast h2) (by exact_mod_cast h1)

end SumStruct46

section Values

variable {F E : Type} [Field F] [Field E]

theorem mvpoly_poly_abs_mem_lem_14 (z : CoreArithmeticNs62 F E) {a : F} (ha : a ∈ z.A) (j : ℕ) : a ^ j ∈ z.A ∧ z.val (a ^ j) = z.val a ^ j := by
  induction j with
  | zero => exact ⟨by rw [pow_zero]; exact z.A.one_mem, by simp [tensor_liouville_eq_zero_lem_2]⟩
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact ⟨z.A.mul_mem ih.1 ha, by rw [artin_galois_mem_lem_24 z ih.1 ha, ih.2]⟩

variable [CharZero F] [CharZero E]

theorem mvpoly_poly_mem_lem_168 {π : CoreArithmeticNs62 F E} (hπ : CoreArithmeticNs1794 π) {r : ℕ} {t : Fin r → F} {t₀ : Fin r → ℚ}
    (ht : ∀ j, t j ∈ π.A ∧ π.val (t j) = t₀ j) (R : MvPolynomial (Fin r) ℚ) :
    MvPolynomial.aeval t R ∈ π.A ∧ π.val (MvPolynomial.aeval t R) = (MvPolynomial.eval t₀ R : E) := by
  obtain ⟨h1, h2⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_264 π (abelian_heights_mem_lem_100 hπ) t (fun j => (ht j).1) R
  refine ⟨h1, ?_⟩
  rw [h2]
  simp only [fun j => (ht j).2]
  clear h1 h2
  induction R using MvPolynomial.induction_on with
  | C q => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem mvpoly_poly_sum_mem_lem_28 {π : CoreArithmeticNs62 F E} (hπ : CoreArithmeticNs1794 π) {r n : ℕ} {t : Fin r → F} {t₀ : Fin r → ℚ}
    (ht : ∀ j, t j ∈ π.A ∧ π.val (t j) = t₀ j) {θ : F} (hθ : θ ∈ π.A) (a : Fin n → MvPolynomial (Fin r) ℚ)
    (b : MvPolynomial (Fin r) ℚ) (hb : MvPolynomial.eval t₀ b ≠ 0) :
    (∑ j, MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ)) ∈ π.A ∧
      π.val (∑ j, MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ)) =
        ∑ j, ((MvPolynomial.eval t₀ (a j) / MvPolynomial.eval t₀ b : ℚ) : E) * π.val θ ^ (j : ℕ) := by
  obtain ⟨hb1, hb2⟩ := mvpoly_poly_mem_lem_168 (E := E) hπ ht b
  have polynomial_rings_eq_lem_496 : π.val (MvPolynomial.aeval t b) ≠ 0 := by
    rw [hb2]
    exact_mod_cast hb
  obtain ⟨hi1, norm_le_lem_352⟩ := abelian_heights_mem_lem_40 hπ hb1 polynomial_rings_eq_lem_496
  have h_abs_hyp_36 : ∀ j : Fin n, MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ) ∈ π.A ∧
      π.val (MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ)) =
        ((MvPolynomial.eval t₀ (a j) / MvPolynomial.eval t₀ b : ℚ) : E) * π.val θ ^ (j : ℕ) := fun j => by
    obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := mvpoly_poly_mem_lem_168 (E := E) hπ ht (a j)
    obtain ⟨hp1, hp2⟩ := mvpoly_poly_abs_mem_lem_14 π hθ j
    rw [div_eq_mul_inv]
    have hq : MvPolynomial.aeval t (a j) * (MvPolynomial.aeval t b)⁻¹ ∈ π.A := π.A.mul_mem polynomial_rings_lt_lem_106 hi1
    refine ⟨π.A.mul_mem hq hp1, ?_⟩
    rw [artin_galois_mem_lem_24 π hq hp1, artin_galois_mem_lem_24 π polynomial_rings_lt_lem_106 hi1, matrix_linear_eq_lem_2406, norm_le_lem_352, hb2, hp2]
    push_cast
    rw [div_eq_mul_inv]
  obtain ⟨hs1, det_eq_lem_132⟩ := sum_mem_lem_4 π Finset.univ _ fun j _ => (h_abs_hyp_36 j).1
  exact ⟨hs1, by rw [det_eq_lem_132]; exact Finset.sum_congr rfl fun j _ => (h_abs_hyp_36 j).2⟩

end Values

end Arithmetic2.WittSubspaceNs904.AbelianHeightsNs566

namespace Arithmetic2.WittSubspaceNs904

open AbelianHeightsNs566 PolynomialRingsNs1794 Polynomial

theorem abelian_heights_eq_lem_994 : IsPolynomialRingsEqPred474 := by
  intro h_eq_hyp_4406 h_mem_hyp_1210 F ι _ _ _ r t C hFG hT
  classical
  obtain ⟨θ, P, u, v, ρ, h_step_hyp_18768, hirr, IsPolyCoeffNatDegLePred6, witt_subspace_prop_of_mvpoly_poly_lem_138, hadj, hρ, huv, hrep⟩ := mvpoly_poly_deriv_exists_lem_10 hFG hT
  obtain ⟨A1, WittSubspaceNs1172, hB1, h_eq_hyp_5192⟩ := log_height_inj_sum_le_lem P.natDegree
  obtain ⟨A2, SchemesCurvesNs650, val_fld_2436, log_height_finrank_eq_zero_of_mvpoly_poly_lem⟩ := MvpolyPolyLogHeightStruct36 P h_step_hyp_18768 IsPolyCoeffNatDegLePred6
  obtain ⟨D, K, hD, h_step_hyp_7706⟩ := mvpoly_poly_log_height_eq_zero_lem P h_step_hyp_18768
  choose a b hb hx using hrep
  have h_poly_hyp_84 : ∀ c : MvPolynomial (Fin r) ℚ, c ≠ 0 → MvPolynomial.aeval t c ≠ 0 := fun c hc h0 =>
    hc (hT.1 (by rw [h0, map_zero]))
  have h_step_hyp_34780 : ∀ c : MvPolynomial (Fin r) ℚ, c ≠ 0 →
      algebraMap (MvPolynomial (Fin r) ℚ) (FractionRing (MvPolynomial (Fin r) ℚ)) c ≠ 0 := fun c hc =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hc
  let coord : (ι → F) → (ι × Fin P.natDegree → FractionRing (MvPolynomial (Fin r) ℚ)) := fun σ p =>
    algebraMap _ _ (a (σ p.1) p.2) / algebraMap _ _ (b (σ p.1))
  have h_step_hyp_50286 : ∀ (x : F) (a' : Fin P.natDegree → MvPolynomial (Fin r) ℚ) (b' : MvPolynomial (Fin r) ℚ), b' ≠ 0 →
      (∀ j, algebraMap _ (FractionRing (MvPolynomial (Fin r) ℚ)) (a x j) / algebraMap _ _ (b x) *
        algebraMap _ _ b' = algebraMap _ _ (a' j)) →
      x = ∑ j, MvPolynomial.aeval t (a' j) / MvPolynomial.aeval t b' * θ ^ (j : ℕ) := by
    intro x a' b' hb' h
    rw [hx x]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have h1 := h j
    rw [div_mul_eq_mul_div, div_eq_iff (h_step_hyp_34780 _ (hb x)), ← map_mul, ← map_mul] at h1
    have h2 := congrArg (MvPolynomial.aeval t) (IsFractionRing.injective _ _ h1)
    simp only [map_mul] at h2
    rw [div_eq_div_iff (h_poly_hyp_84 _ (hb x)) (h_poly_hyp_84 _ hb')]
    exact h2
  have hinj : Function.Injective coord := by
    intro σ σ' h
    funext i
    refine (h_step_hyp_50286 (σ i) (a (σ' i)) (b (σ' i)) (hb _) fun j => ?_).trans (hx (σ' i)).symm
    have hij := congrFun h (i, j)
    simp only [coord] at hij
    rw [hij, div_mul_cancel₀ _ (h_step_hyp_34780 _ (hb _))]
  let n := P.natDegree
  let N : ℕ := n ^ n
  let CoreArithmeticNs782 : ℝ := ∑ e ∈ Finset.range (N + 1), |C e|
  let PolynomialRingsNs2010 : ℝ := 2 * N * Real.log N + 2 * N * (n * n) * Real.log (1 + n) + 2 * N * (n * n) * |K|
  let PolynomialRingsPointsNs : ℝ := N * |A1| + WittSubspaceNs1172 * n * (N * |A2| + SchemesCurvesNs650 * N + CoreArithmeticNs782 * (1 + PolynomialRingsNs2010 + N))
  refine ((h_mem_hyp_1210 r (ι × Fin P.natDegree) ρ PolynomialRingsPointsNs hρ).preimage hinj.injOn).subset ?_
  intro σ hσ
  rw [Set.mem_ofPred_eq] at hσ
  rw [Set.mem_preimage, Set.mem_ofPred_eq]
  intro a' b' t0 hab coeff_ne_zero_of_val_lem p
  obtain ⟨i0, ideal_zmod_eventually_lem⟩ := p
  let h_step_hyp_56092 : Fin r → ℚ := fun j => (t0 j : ℚ)
  have h_lt_hyp_894 : MvPolynomial.eval h_step_hyp_56092 ρ ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem (by rw [map_mul]; exact mul_eq_zero_of_left h0 _)
  have polynomial_rings_eq_lem_496 : MvPolynomial.eval h_step_hyp_56092 b' ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem (by rw [map_mul]; exact mul_eq_zero_of_right _ h0)
  have h_ne_zero_hyp_1856 : b' ≠ 0 := fun h0 => polynomial_rings_eq_lem_496 (by rw [h0, map_zero])
  have h_step_hyp_40118 : ∀ i, σ i = ∑ j, MvPolynomial.aeval t (a' (i, j)) / MvPolynomial.aeval t b' * θ ^ (j : ℕ) :=
    fun i => h_step_hyp_50286 (σ i) (fun j => a' (i, j)) b' h_ne_zero_hyp_1856 fun j => hab (i, j)

  let f : Polynomial ℚ := P.map (MvPolynomial.eval h_step_hyp_56092)
  have h_step_hyp_55102 : f.Monic := h_step_hyp_18768.map _
  have h_step_hyp_35008 : f.natDegree = n := h_step_hyp_18768.natDegree_map _
  have h_separable_hyp_12 : f.Separable := by
    have h := congrArg (Polynomial.map (MvPolynomial.eval h_step_hyp_56092)) huv
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map] at h
    refine ⟨Polynomial.C (MvPolynomial.eval h_step_hyp_56092 ρ)⁻¹ * u.map (MvPolynomial.eval h_step_hyp_56092),
      Polynomial.C (MvPolynomial.eval h_step_hyp_56092 ρ)⁻¹ * v.map (MvPolynomial.eval h_step_hyp_56092), ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, h, ← Polynomial.C_mul, inv_mul_cancel₀ h_lt_hyp_894, Polynomial.C_1]
  let E := f.SplittingField
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  have : NumberField E := ⟨⟩
  have hcard : Fintype.card (f.rootSet E) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree h_separable_hyp_12 (Polynomial.SplittingField.splits f), h_step_hyp_35008]
  let e : Fin n ≃ f.rootSet E := (Fintype.equivFinOfCardEq hcard).symm
  let rk : Fin n → E := fun k => (e k : E)
  have tensor_liouville_lt_lem_4 : Function.Injective rk := Subtype.val_injective.comp e.injective
  have nat_deg_prop_of_poly_coeff_lem_2 : ∀ k, Polynomial.aeval (rk k) f = 0 := fun k => (Polynomial.mem_rootSet.mp (e k).2).2
  have h_step_hyp_14294 : ∀ k, ∃ π : CoreArithmeticNs62 F E, CoreArithmeticNs1794 π ∧ θ ∈ π.A ∧ π.val θ = rk k ∧
      ∀ i, t i ∈ π.A ∧ π.val (t i) = h_step_hyp_56092 i := fun k =>
    h_eq_hyp_4406 F E r t θ P h_step_hyp_56092 (rk k) hT.1 hadj h_step_hyp_18768 hirr witt_subspace_prop_of_mvpoly_poly_lem_138 (nat_deg_prop_of_poly_coeff_lem_2 k)
      (h_separable_hyp_12.aeval_derivative_ne_zero (nat_deg_prop_of_poly_coeff_lem_2 k))
  choose π hπ h_step_hyp_13372 h_step_hyp_13444 ht using h_step_hyp_14294
  have zmodDef_48 : ∀ k i, σ i ∈ (π k).A ∧ (π k).val (σ i) =
      ∑ j, ((MvPolynomial.eval h_step_hyp_56092 (a' (i, j)) / MvPolynomial.eval h_step_hyp_56092 b' : ℚ) : E) * rk k ^ (j : ℕ) := by
    intro k i
    rw [h_step_hyp_40118 i, ← h_step_hyp_13444 k]
    exact mvpoly_poly_sum_mem_lem_28 (hπ k) (ht k) (h_step_hyp_13372 k) (fun j => a' (i, j)) b' polynomial_rings_eq_lem_496

  obtain ⟨g, h_step_hyp_1340, h_nat_deg_le_hyp_24, h_poly_hyp_2, h_step_hyp_39294⟩ := h_step_hyp_7706 t0
  let PolynomialRingsNs1658 : ℝ := ∑ j, logHeight₁ ((t0 j : ℚ))
  let zmodDef_102 : ℝ := 1 + PolynomialRingsNs1658
  have h_le_hyp_3584 : 0 ≤ PolynomialRingsNs1658 := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hX1 : 1 ≤ zmodDef_102 := by simp only [zmodDef_102]; linarith
  have h_step_hyp_61424 : 0 ≤ zmodDef_102 := by linarith
  have hgen : Algebra.adjoin ℚ (Set.range fun k => (D : E) * rk k) = ⊤ := by
    rw [eq_top_iff, ← Polynomial.SplittingField.adjoin_rootSet f]
    refine Algebra.adjoin_le fun x hx => ?_
    have hD0 : (D : E) ≠ 0 := by exact_mod_cast hD.ne'
    have hx' : x = algebraMap ℚ E (D : ℚ)⁻¹ * ((D : E) * rk (e.symm ⟨x, hx⟩)) := by
      simp only [rk, Equiv.apply_symm_apply, map_inv₀, map_natCast]
      field_simp
    rw [hx']
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have hdisc := discr_finrank_le_of_poly_coeff_lem (E := E) (n := n) (m := n) (g := g) (x := fun k => (D : E) * rk k)
    (B := Real.exp (K * zmodDef_102)) h_step_hyp_1340 h_nat_deg_le_hyp_24 (fun k => h_poly_hyp_2 E (rk k) (nat_deg_prop_of_poly_coeff_lem_2 k)) hgen (Real.exp_pos _).le
    (fun i _ => h_step_hyp_39294 i)
  let d := finrank ℚ E
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := Module.finrank_pos
  have h_le_hyp_7720 : d ≤ N := hdisc.1
  have h_le_hyp_2468 : (d : ℝ) ≤ N := by exact_mod_cast h_le_hyp_7720
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast core_arithmetic_eq_lem_3242.trans h_le_hyp_7720
  have h_step_hyp_57022 : (totalWeight E : ℝ) = d := by exact_mod_cast NumberField.totalWeight_eq_finrank E
  let L : ℝ := Real.log |(discr E : ℝ)|
  have h_le_hyp_4022 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero E))
  have h_log_hyp_282 : Real.log (1 + n * Real.exp (K * zmodDef_102)) ≤ Real.log (1 + n) + |K| * zmodDef_102 := by
    have he1 : 1 ≤ Real.exp (|K| * zmodDef_102) := Real.one_le_exp (by positivity)
    have matrix_linear_eq_lem_6442 : Real.exp (K * zmodDef_102) ≤ Real.exp (|K| * zmodDef_102) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self K) h_step_hyp_61424)
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    calc Real.log (1 + n * Real.exp (K * zmodDef_102)) ≤ Real.log ((1 + n) * Real.exp (|K| * zmodDef_102)) := by
          apply Real.log_le_log (by positivity)
          nlinarith
      _ = Real.log (1 + n) + |K| * zmodDef_102 := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have h_le_hyp_10150 : L ≤ PolynomialRingsNs2010 * zmodDef_102 := by
    have h := hdisc.2
    have h_log_le_hyp_632 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have h_card_le_hyp_258 : 0 ≤ Real.log (1 + (n : ℝ)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have h_le_hyp_12796 : (0 : ℝ) ≤ 2 * N * (n * n) := by positivity
    have hcast : ((n ^ n : ℕ) : ℝ) = (n : ℝ) ^ n := by push_cast; rfl
    calc L ≤ 2 * (n : ℝ) ^ n * (Real.log ((n : ℝ) ^ n) + n * n * Real.log (1 + n * Real.exp (K * zmodDef_102))) := h
      _ = 2 * N * (Real.log N + n * n * Real.log (1 + n * Real.exp (K * zmodDef_102))) := by
          simp only [N]; push_cast; ring
      _ ≤ 2 * N * (Real.log N + n * n * (Real.log (1 + n) + |K| * zmodDef_102)) := by gcongr
      _ = 2 * N * Real.log N + 2 * N * (n * n) * Real.log (1 + n) + 2 * N * (n * n) * |K| * zmodDef_102 := by ring
      _ ≤ 2 * N * Real.log N * zmodDef_102 + 2 * N * (n * n) * Real.log (1 + n) * zmodDef_102 + 2 * N * (n * n) * |K| * zmodDef_102 := by
          have h1 : 0 ≤ 2 * N * Real.log N := by positivity
          have h2 : 0 ≤ 2 * N * (n * n) * Real.log (1 + n) := by positivity
          nlinarith
      _ = PolynomialRingsNs2010 * zmodDef_102 := by simp only [PolynomialRingsNs2010]; ring
  have h_log_height_hyp_30 : ∀ j, logHeight₁ ((h_step_hyp_56092 j : ℚ) : E) ≤ d * logHeight₁ ((t0 j : ℚ)) := by
    intro j
    have h1 := log_height_finrank_log_le_lem_4 (F := E) (t0 j)
    rw [h_step_hyp_57022] at h1
    have h2 : Real.log (t0 j).natAbs ≤ logHeight₁ ((t0 j : ℚ)) := by
      rw [Rat.logHeight₁_eq_log_max]
      rcases Nat.eq_zero_or_pos (t0 j).natAbs with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
      · apply Real.log_le_log (by exact_mod_cast h0)
        simp
    calc logHeight₁ ((h_step_hyp_56092 j : ℚ) : E) = logHeight₁ ((t0 j : ℤ) : E) := by simp [h_step_hyp_56092]
      _ ≤ d * Real.log (t0 j).natAbs := h1
      _ ≤ d * logHeight₁ ((t0 j : ℚ)) := by gcongr
  have hSE : ∑ j, logHeight₁ ((h_step_hyp_56092 j : ℚ) : E) ≤ N * PolynomialRingsNs1658 := by
    calc ∑ j, logHeight₁ ((h_step_hyp_56092 j : ℚ) : E) ≤ ∑ j, (d : ℝ) * logHeight₁ ((t0 j : ℚ)) :=
          Finset.sum_le_sum fun j _ => h_log_height_hyp_30 j
      _ = d * PolynomialRingsNs1658 := by rw [← Finset.mul_sum]
      _ ≤ N * PolynomialRingsNs1658 := by gcongr

  have hr : ∀ k, logHeight₁ (rk k) ≤ N * |A2| + SchemesCurvesNs650 * (N * PolynomialRingsNs1658) := by
    intro k
    have h := log_height_finrank_eq_zero_of_mvpoly_poly_lem E h_step_hyp_56092 (rk k) (nat_deg_prop_of_poly_coeff_lem_2 k)
    rw [h_step_hyp_57022] at h
    have h1 : (d : ℝ) * A2 ≤ N * |A2| :=
      (mul_le_mul_of_nonneg_left (le_abs_self A2) (Nat.cast_nonneg d)).trans
        (mul_le_mul_of_nonneg_right h_le_hyp_2468 (abs_nonneg A2))
    have h2 : SchemesCurvesNs650 * ∑ j, logHeight₁ ((h_step_hyp_56092 j : ℚ) : E) ≤ SchemesCurvesNs650 * (N * PolynomialRingsNs1658) := mul_le_mul_of_nonneg_left hSE val_fld_2436
    linarith
  let MatrixLinearNs1998 := C d
  have h_eq_hyp_7304 : |MatrixLinearNs1998| ≤ CoreArithmeticNs782 :=
    Finset.single_le_sum (f := fun e => |C e|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h_le_hyp_7720))
  have h_le_hyp_8794 : 0 ≤ CoreArithmeticNs782 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs : ∀ k, logHeight₁ ((π k).val (σ i0)) ≤ CoreArithmeticNs782 * (1 + PolynomialRingsNs2010 * zmodDef_102 + N * PolynomialRingsNs1658) := by
    intro k
    have h := hσ E (π k) (hπ k) (fun j => (ht k j).1) (fun i => (zmodDef_48 k i).1) i0
    simp only [fun j => (ht k j).2] at h
    have hY : 0 ≤ 1 + L + ∑ j, logHeight₁ ((h_step_hyp_56092 j : ℚ) : E) :=
      add_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _)
    calc logHeight₁ ((π k).val (σ i0)) ≤ MatrixLinearNs1998 * (1 + L + ∑ j, logHeight₁ ((h_step_hyp_56092 j : ℚ) : E)) := h
      _ ≤ |MatrixLinearNs1998| * (1 + L + ∑ j, logHeight₁ ((h_step_hyp_56092 j : ℚ) : E)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hY
      _ ≤ CoreArithmeticNs782 * (1 + L + ∑ j, logHeight₁ ((h_step_hyp_56092 j : ℚ) : E)) := mul_le_mul_of_nonneg_right h_eq_hyp_7304 hY
      _ ≤ CoreArithmeticNs782 * (1 + PolynomialRingsNs2010 * zmodDef_102 + N * PolynomialRingsNs1658) := by gcongr
  let γ : Fin n → ℚ := fun j => MvPolynomial.eval h_step_hyp_56092 (a' (i0, j)) / MvPolynomial.eval h_step_hyp_56092 b'
  have h_eq_hyp_4532 := h_eq_hyp_5192 E rk (fun k => (π k).val (σ i0)) (fun j => (γ j : E)) tensor_liouville_lt_lem_4 (fun k => (zmodDef_48 k i0).2) ideal_zmod_eventually_lem
  rw [h_step_hyp_57022] at h_eq_hyp_4532
  have hsum : ∑ k, (logHeight₁ (rk k) + logHeight₁ ((π k).val (σ i0))) ≤
      n * (N * |A2| + SchemesCurvesNs650 * (N * PolynomialRingsNs1658) + CoreArithmeticNs782 * (1 + PolynomialRingsNs2010 * zmodDef_102 + N * PolynomialRingsNs1658)) := by
    calc ∑ k, (logHeight₁ (rk k) + logHeight₁ ((π k).val (σ i0))) ≤
          ∑ _k : Fin n, (N * |A2| + SchemesCurvesNs650 * (N * PolynomialRingsNs1658) + CoreArithmeticNs782 * (1 + PolynomialRingsNs2010 * zmodDef_102 + N * PolynomialRingsNs1658)) :=
          Finset.sum_le_sum fun k _ => add_le_add (hr k) (hs k)
      _ = n * (N * |A2| + SchemesCurvesNs650 * (N * PolynomialRingsNs1658) + CoreArithmeticNs782 * (1 + PolynomialRingsNs2010 * zmodDef_102 + N * PolynomialRingsNs1658)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hA1 : (d : ℝ) * A1 ≤ N * |A1| * zmodDef_102 := by
    have h1 : (d : ℝ) * A1 ≤ N * |A1| :=
      (mul_le_mul_of_nonneg_left (le_abs_self A1) (Nat.cast_nonneg d)).trans
        (mul_le_mul_of_nonneg_right h_le_hyp_2468 (abs_nonneg A1))
    have h2 : (N : ℝ) * |A1| ≤ N * |A1| * zmodDef_102 := le_mul_of_one_le_right (by positivity) hX1
    linarith
  have h_le_hyp_9404 : 0 ≤ PolynomialRingsNs2010 := by
    have h_log_le_hyp_632 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have h_card_le_hyp_258 : 0 ≤ Real.log (1 + (n : ℝ)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    simp only [PolynomialRingsNs2010]
    positivity
  have hinner : N * |A2| + SchemesCurvesNs650 * (N * PolynomialRingsNs1658) + CoreArithmeticNs782 * (1 + PolynomialRingsNs2010 * zmodDef_102 + N * PolynomialRingsNs1658) ≤
      (N * |A2| + SchemesCurvesNs650 * N + CoreArithmeticNs782 * (1 + PolynomialRingsNs2010 + N)) * zmodDef_102 := by
    have h_le_hyp_12234 : PolynomialRingsNs1658 ≤ zmodDef_102 := by simp only [zmodDef_102]; linarith
    have e1 : (N : ℝ) * |A2| ≤ N * |A2| * zmodDef_102 := le_mul_of_one_le_right (by positivity) hX1
    have e2 : SchemesCurvesNs650 * (N * PolynomialRingsNs1658) ≤ SchemesCurvesNs650 * N * zmodDef_102 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_le_hyp_12234 (Nat.cast_nonneg N)) val_fld_2436
    have matrix_linear_eq_lem_9940 : 1 + PolynomialRingsNs2010 * zmodDef_102 + N * PolynomialRingsNs1658 ≤ (1 + PolynomialRingsNs2010 + N) * zmodDef_102 := by
      have : (N : ℝ) * PolynomialRingsNs1658 ≤ N * zmodDef_102 := mul_le_mul_of_nonneg_left h_le_hyp_12234 (Nat.cast_nonneg N)
      have h' : (1 + PolynomialRingsNs2010 + N) * zmodDef_102 = zmodDef_102 + PolynomialRingsNs2010 * zmodDef_102 + N * zmodDef_102 := by ring
      rw [h']
      linarith
    have matrix_linear_eq_lem_662 : CoreArithmeticNs782 * (1 + PolynomialRingsNs2010 * zmodDef_102 + N * PolynomialRingsNs1658) ≤ CoreArithmeticNs782 * ((1 + PolynomialRingsNs2010 + N) * zmodDef_102) := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_9940 h_le_hyp_8794
    calc N * |A2| + SchemesCurvesNs650 * (N * PolynomialRingsNs1658) + CoreArithmeticNs782 * (1 + PolynomialRingsNs2010 * zmodDef_102 + N * PolynomialRingsNs1658) ≤
          N * |A2| * zmodDef_102 + SchemesCurvesNs650 * N * zmodDef_102 + CoreArithmeticNs782 * ((1 + PolynomialRingsNs2010 + N) * zmodDef_102) := add_le_add (add_le_add e1 e2) matrix_linear_eq_lem_662
      _ = (N * |A2| + SchemesCurvesNs650 * N + CoreArithmeticNs782 * (1 + PolynomialRingsNs2010 + N)) * zmodDef_102 := by ring
  calc logHeight₁ (MvPolynomial.eval (fun j => (t0 j : ℚ)) (a' (i0, ideal_zmod_eventually_lem)) /
        MvPolynomial.eval (fun j => (t0 j : ℚ)) b') = logHeight₁ (γ ideal_zmod_eventually_lem) := rfl
    _ ≤ logHeight₁ (algebraMap ℚ E (γ ideal_zmod_eventually_lem)) := log_height_le_lem_114 _
    _ = logHeight₁ ((γ ideal_zmod_eventually_lem : ℚ) : E) := by rw [eq_ratCast]
    _ ≤ d * A1 + WittSubspaceNs1172 * ∑ k, (logHeight₁ (rk k) + logHeight₁ ((π k).val (σ i0))) := h_eq_hyp_4532
    _ ≤ N * |A1| * zmodDef_102 + WittSubspaceNs1172 * (n * ((N * |A2| + SchemesCurvesNs650 * N + CoreArithmeticNs782 * (1 + PolynomialRingsNs2010 + N)) * zmodDef_102)) := by
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg n))
    _ = PolynomialRingsPointsNs * (1 + ∑ j, logHeight₁ ((t0 j : ℚ))) := by simp only [PolynomialRingsPointsNs, zmodDef_102, PolynomialRingsNs1658]; ring

end Arithmetic2.WittSubspaceNs904
