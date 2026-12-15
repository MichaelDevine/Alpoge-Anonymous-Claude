import Proofs.WittSubspace.FieldWittSubspace646
import Proofs.AbelianHeights.PlaneOcticCoreArithmeticNs2126

noncomputable section

namespace Arithmetic2.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic2.LevelSeven Arithmetic2.LevelSeven.Field Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780

section h_step_hyp_52236

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem combinatorics_graph_prop_lem_1366 {x : L} (combinatoricsGraphDef_634 matrix_linear_eq_lem_12938 c2 c1 c0 : L) (polynomial_rings_le_lem_1128 : IsAlgebraic k combinatoricsGraphDef_634)
    (a3 : IsAlgebraic k matrix_linear_eq_lem_12938) (a2 : IsAlgebraic k c2) (a1 : IsAlgebraic k c1)
    (a0 : IsAlgebraic k c0) (coeff_ne_zero_of_val_lem : combinatoricsGraphDef_634 ≠ 0 ∨ matrix_linear_eq_lem_12938 ≠ 0)
    (h : combinatoricsGraphDef_634 * x ^ 4 + matrix_linear_eq_lem_12938 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 = 0) : IsAlgebraic k x := by
  by_contra hx
  have ht : Transcendental (algebraicClosure k L) x := Transcendental.algebraicClosure hx
  let e : ∀ c : L, IsAlgebraic k c → algebraicClosure k L :=
    fun c hc => ⟨c, mem_algebraicClosure_iff.mpr hc⟩
  let p : Polynomial (algebraicClosure k L) :=
    Polynomial.C (e combinatoricsGraphDef_634 polynomial_rings_le_lem_1128) * Polynomial.X ^ 4 + Polynomial.C (e matrix_linear_eq_lem_12938 a3) * Polynomial.X ^ 3 +
      Polynomial.C (e c2 a2) * Polynomial.X ^ 2 + Polynomial.C (e c1 a1) * Polynomial.X +
        Polynomial.C (e c0 a0)
  have hp : Polynomial.aeval x p = 0 := by simpa [p, e] using h
  have h0 := (transcendental_iff.mp ht) p hp
  have h4 : p.coeff 4 = e combinatoricsGraphDef_634 polynomial_rings_le_lem_1128 := by simp [p]
  have h3 : p.coeff 3 = e matrix_linear_eq_lem_12938 a3 := by simp [p]
  rw [h0, Polynomial.coeff_zero] at h4 h3
  rcases coeff_ne_zero_of_val_lem with coeff_ne_zero_of_val_lem | coeff_ne_zero_of_val_lem
  · exact coeff_ne_zero_of_val_lem (congrArg Subtype.val h4).symm
  · exact coeff_ne_zero_of_val_lem (congrArg Subtype.val h3).symm

theorem combinatorics_graph_eq_zero_lem_220 {a : Fin 4 → L} (h : ∀ i, a i = 0) : ¬ PolynomialRingsNs910 k a := by
  rintro ⟨i, j, hij⟩
  exact hij (by rw [h i, zero_div]; exact isAlgebraic_zero)

theorem combinatorics_graph_not_lem_38 {N : ℕ} (hN : 0 < N) {a : Fin 4 → L}
    (σ : Equiv.Perm (Fin 4)) (h : ∀ i, a (σ i) ^ N = 0) : ¬ PolynomialRingsNs910 k a :=
  combinatorics_graph_eq_zero_lem_220 fun i => by
    have := h (σ.symm i)
    rw [σ.apply_symm_apply] at this
    exact (pow_eq_zero_iff hN.ne').mp this

theorem combinatorics_graph_not_lem_2 {N : ℕ} (hN : 0 < N) {a : Fin 4 → L}
    (σ : Equiv.Perm (Fin 4)) (m : Fin 4) (hm : a (σ m) ≠ 0)
    (h : ∀ i, IsAlgebraic k (a (σ i) ^ N / a (σ m) ^ N)) : ¬ PolynomialRingsNs910 k a := by
  have h' : ∀ i, IsAlgebraic k (a i / a (σ m)) := fun i => by
    have := h (σ.symm i)
    rw [σ.apply_symm_apply, ← div_pow] at this
    exact this.of_pow hN
  rintro ⟨i, j, hij⟩
  apply hij
  by_cases hj : a j = 0
  · rw [hj, div_zero]; exact isAlgebraic_zero
  have e : a i / a j = (a i / a (σ m)) * (a j / a (σ m))⁻¹ := by field_simp
  rw [e]
  exact (h' i).mul (h' j).inv

theorem combinatorics_graph_eq_lem_1280 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (u : Fin 4 → R) : abelianHeightsDef_30 (fun i => f (u i)) = f (abelianHeightsDef_30 u) := by
  simp [abelianHeightsDef_30, sum_eq_lem_856, map_ofNat f]

theorem combinatorics_graph_eq_lem_4102 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : R × R) (i : Fin 4) : matrix_linear_eq_of_matrix_lem_4 (f P.1, f P.2) i = f (matrix_linear_eq_of_matrix_lem_4 P i) := by
  fin_cases i <;> simp [matrix_linear_eq_of_matrix_lem_4, map_ofNat f]

theorem combinatorics_graph_prop_lem_940 {E : Type} [Field E] [Algebra k E] (n : ℕ) :
    IsAlgebraic k (n : E) := by
  simpa using isAlgebraic_algebraMap (R := k) (A := E) (n : k)

theorem combinatorics_graph_prop_lem_478 {E : Type} [Field E] [Algebra k E] {P : E × E}
    (h1 : IsAlgebraic k P.1) (h2 : IsAlgebraic k P.2) (i : Fin 4) :
    IsAlgebraic k (matrix_linear_eq_of_matrix_lem_4 P i) := by
  have c2 : IsAlgebraic k (2 : E) := by simpa using combinatorics_graph_prop_lem_940 (k := k) (E := E) 2
  have matrix_linear_eq_lem_12938 : IsAlgebraic k (3 : E) := by simpa using combinatorics_graph_prop_lem_940 (k := k) (E := E) 3
  have h_coprime_hyp_6 : IsAlgebraic k (32 : E) := by
    simpa using combinatorics_graph_prop_lem_940 (k := k) (E := E) 32
  fin_cases i
  · exact (((h1.pow 2).add matrix_linear_eq_lem_12938).sub (c2.mul h2)).pow 2
  · exact (((h1.pow 2).add matrix_linear_eq_lem_12938).add (c2.mul h2)).pow 2
  · exact c2.neg.mul ((h1.add isAlgebraic_one).pow 4)
  · exact h_coprime_hyp_6.neg


theorem combinatorics_graph_prop_lem_830 (n : ℕ) [n.AtLeastTwo] :
    IsAlgebraic k (OfNat.ofNat n : L) := by
  convert combinatorics_graph_prop_lem_940 (k := k) (E := L) n using 1

variable [CharZero L]

theorem combinatorics_graph_prop_lem_1462 {x y w : L} (hxy : y ^ 2 = x ^ 3 + x + 2)
    (hw : IsAlgebraic k w) (hrel : (x ^ 2 + 3 - w) ^ 2 = 4 * y ^ 2) : IsAlgebraic k x := by
  refine combinatorics_graph_prop_lem_1366 1 (-4) (6 - 2 * w) (-4) ((3 - w) ^ 2 - 8)
    ?_ ?_ ?_ ?_ ?_ (Or.inl one_ne_zero) (by linear_combination hrel + 4 * hxy)
  all_goals
    repeat'
      first
      | exact isAlgebraic_one
      | assumption
      | apply combinatorics_graph_prop_lem_830
      | apply IsAlgebraic.neg
      | apply IsAlgebraic.add
      | apply IsAlgebraic.sub
      | apply IsAlgebraic.mul
      | apply IsAlgebraic.pow

theorem combinatorics_graph_prop_lem_1268 {x y r : L} (hxy : y ^ 2 = x ^ 3 + x + 2)
    (hr : IsAlgebraic k r) (hrel : (1 - r) * (x ^ 2 + 3) = 2 * (1 + r) * y) :
    IsAlgebraic k x := by
  refine combinatorics_graph_prop_lem_1366 ((1 - r) ^ 2) (-4 * (1 + r) ^ 2) (6 * (1 - r) ^ 2)
    (-4 * (1 + r) ^ 2) (9 * (1 - r) ^ 2 - 8 * (1 + r) ^ 2) ?_ ?_ ?_ ?_ ?_ ?_
    (by linear_combination ((1 - r) * (x ^ 2 + 3) + 2 * (1 + r) * y) * hrel +
      4 * (1 + r) ^ 2 * hxy)
  rotate_left 5
  · by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    have : r = 1 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
      linear_combination -this
    rw [this] at h2
    norm_num at h2
  all_goals
    repeat'
      first
      | exact isAlgebraic_one
      | assumption
      | apply combinatorics_graph_prop_lem_830
      | apply IsAlgebraic.neg
      | apply IsAlgebraic.add
      | apply IsAlgebraic.sub
      | apply IsAlgebraic.mul
      | apply IsAlgebraic.pow

theorem combinatorics_graph_prop_lem_586 {x y s : L} (hxy : y ^ 2 = x ^ 3 + x + 2)
    (hs : IsAlgebraic k s) (hrel : ((1 - s) * x ^ 2 - 2 * s * x + (3 - s)) ^ 2 = 4 * y ^ 2) :
    IsAlgebraic k x := by
  refine combinatorics_graph_prop_lem_1366 ((1 - s) ^ 2) (-4 * s * (1 - s) - 4)
    (4 * s ^ 2 + 2 * (1 - s) * (3 - s)) (-4 * s * (3 - s) - 4) ((3 - s) ^ 2 - 8)
    ?_ ?_ ?_ ?_ ?_ ?_ (by linear_combination hrel + 4 * hxy)
  rotate_left 5
  · by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    have : s = 1 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
      linear_combination -this
    rw [this] at h2
    norm_num at h2
  all_goals
    repeat'
      first
      | exact isAlgebraic_one
      | assumption
      | apply combinatorics_graph_prop_lem_830
      | apply IsAlgebraic.neg
      | apply IsAlgebraic.add
      | apply IsAlgebraic.sub
      | apply IsAlgebraic.mul
      | apply IsAlgebraic.pow

theorem combinatorics_graph_prop_lem_1086 {x y : L} (hxy : y ^ 2 = x ^ 3 + x + 2)
    (hxt : Transcendental k x) (i j : Fin 4) (hij : i ≠ j) :
    Transcendental k (matrix_linear_eq_of_matrix_lem_4 (x, y) i / matrix_linear_eq_of_matrix_lem_4 (x, y) j) := by
  have hX : x + 1 ≠ 0 := fun h => hxt (by
    have : x = -1 := by linear_combination h
    rw [this]; exact isAlgebraic_one.neg)
  have matrix_linear_eq_lem_2540 : ∀ p q : L, IsAlgebraic k (p / q) → IsAlgebraic k (q / p) := fun p q h => by
    rw [← inv_div]; exact h.inv
  have c2 : IsAlgebraic k (2 : L) := by simpa using combinatorics_graph_prop_lem_940 (k := k) (E := L) 2
  have h_step_hyp_22272 : IsAlgebraic k (16 : L) := by
    simpa using combinatorics_graph_prop_lem_940 (k := k) (E := L) 16
  have h_coprime_hyp_6 : IsAlgebraic k (32 : L) := by
    simpa using combinatorics_graph_prop_lem_940 (k := k) (E := L) 32
  have p0 : matrix_linear_eq_of_matrix_lem_4 (x, y) 0 = (x ^ 2 + 3 - 2 * y) ^ 2 := rfl
  have p1 : matrix_linear_eq_of_matrix_lem_4 (x, y) 1 = (x ^ 2 + 3 + 2 * y) ^ 2 := rfl
  have p2 : matrix_linear_eq_of_matrix_lem_4 (x, y) 2 = -2 * (x + 1) ^ 4 := rfl
  have core_arithmetic_ne_zero_lem_70 : matrix_linear_eq_of_matrix_lem_4 (x, y) 3 = -32 := rfl
  have h_step_hyp_35262 : IsAlgebraic k (matrix_linear_eq_of_matrix_lem_4 (x, y) 2 / matrix_linear_eq_of_matrix_lem_4 (x, y) 3) → IsAlgebraic k x := fun h => by
    rw [p2, core_arithmetic_ne_zero_lem_70] at h
    have h1 : IsAlgebraic k ((x + 1) ^ 4) := by
      have e : (x + 1) ^ 4 = 16 * (-2 * (x + 1) ^ 4 / -32) := by ring
      rw [e]; exact h_step_hyp_22272.mul h
    have e : x = (x + 1) - 1 := by ring
    rw [e]; exact (h1.of_pow (by norm_num)).sub isAlgebraic_one
  have h_eq_hyp_420 : IsAlgebraic k (matrix_linear_eq_of_matrix_lem_4 (x, y) 0 / matrix_linear_eq_of_matrix_lem_4 (x, y) 3) → IsAlgebraic k x := fun h => by
    rw [p0, core_arithmetic_ne_zero_lem_70] at h
    have hw : IsAlgebraic k (x ^ 2 + 3 - 2 * y) := by
      have e : (x ^ 2 + 3 - 2 * y) ^ 2 = -32 * ((x ^ 2 + 3 - 2 * y) ^ 2 / -32) := by ring
      exact IsAlgebraic.of_pow two_pos (by rw [e]; exact h_coprime_hyp_6.neg.mul h)
    exact combinatorics_graph_prop_lem_1462 hxy hw (by ring)
  have h_step_hyp_43398 : IsAlgebraic k (matrix_linear_eq_of_matrix_lem_4 (x, y) 1 / matrix_linear_eq_of_matrix_lem_4 (x, y) 3) → IsAlgebraic k x := fun h => by
    rw [p1, core_arithmetic_ne_zero_lem_70] at h
    have hw : IsAlgebraic k (x ^ 2 + 3 + 2 * y) := by
      have e : (x ^ 2 + 3 + 2 * y) ^ 2 = -32 * ((x ^ 2 + 3 + 2 * y) ^ 2 / -32) := by ring
      exact IsAlgebraic.of_pow two_pos (by rw [e]; exact h_coprime_hyp_6.neg.mul h)
    exact combinatorics_graph_prop_lem_1462 hxy hw (by ring)
  have h_eq_hyp_1190 : IsAlgebraic k (matrix_linear_eq_of_matrix_lem_4 (x, y) 0 / matrix_linear_eq_of_matrix_lem_4 (x, y) 1) → IsAlgebraic k x := fun h => by
    rw [p0, p1, ← div_pow] at h
    by_cases hw1 : x ^ 2 + 3 + 2 * y = 0
    · exact combinatorics_graph_prop_lem_1462 (w := 0) hxy isAlgebraic_zero
        (by linear_combination (x ^ 2 + 3 - 2 * y) * hw1)
    · have hr := div_mul_cancel₀ (x ^ 2 + 3 - 2 * y) hw1
      exact combinatorics_graph_prop_lem_1268 hxy (h.of_pow two_pos) (by linear_combination -hr)
  have h_step_hyp_49068 : IsAlgebraic k (matrix_linear_eq_of_matrix_lem_4 (x, y) 0 / matrix_linear_eq_of_matrix_lem_4 (x, y) 2) → IsAlgebraic k x := fun h => by
    rw [p0, p2] at h
    set s := (x ^ 2 + 3 - 2 * y) / (x + 1) ^ 2 with h_step_hyp_21154
    have det_eq_lem_132 : s ^ 2 = -2 * ((x ^ 2 + 3 - 2 * y) ^ 2 / (-2 * (x + 1) ^ 4)) := by
      rw [h_step_hyp_21154]; field_simp
    have hs : s * (x + 1) ^ 2 = x ^ 2 + 3 - 2 * y := div_mul_cancel₀ _ (pow_ne_zero 2 hX)
    refine combinatorics_graph_prop_lem_586 hxy (s := s)
      (IsAlgebraic.of_pow two_pos (by rw [det_eq_lem_132]; exact c2.neg.mul h)) ?_
    linear_combination -((1 - s) * x ^ 2 - 2 * s * x + (3 - s) + 2 * y) * hs
  have h_ideal_eq_zero_hyp_2 : IsAlgebraic k (matrix_linear_eq_of_matrix_lem_4 (x, y) 1 / matrix_linear_eq_of_matrix_lem_4 (x, y) 2) → IsAlgebraic k x := fun h => by
    rw [p1, p2] at h
    set s := (x ^ 2 + 3 + 2 * y) / (x + 1) ^ 2 with h_step_hyp_21154
    have det_eq_lem_132 : s ^ 2 = -2 * ((x ^ 2 + 3 + 2 * y) ^ 2 / (-2 * (x + 1) ^ 4)) := by
      rw [h_step_hyp_21154]; field_simp
    have hs : s * (x + 1) ^ 2 = x ^ 2 + 3 + 2 * y := div_mul_cancel₀ _ (pow_ne_zero 2 hX)
    refine combinatorics_graph_prop_lem_586 hxy (s := s)
      (IsAlgebraic.of_pow two_pos (by rw [det_eq_lem_132]; exact c2.neg.mul h)) ?_
    linear_combination -((1 - s) * x ^ 2 - 2 * s * x + (3 - s) - 2 * y) * hs
  intro h
  apply hxt
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact h_eq_hyp_1190 h | exact h_step_hyp_49068 h | exact h_eq_hyp_420 h | exact h_ideal_eq_zero_hyp_2 h | exact h_step_hyp_43398 h | exact h_step_hyp_35262 h
    | exact h_eq_hyp_1190 (matrix_linear_eq_lem_2540 _ _ h) | exact h_step_hyp_49068 (matrix_linear_eq_lem_2540 _ _ h) | exact h_eq_hyp_420 (matrix_linear_eq_lem_2540 _ _ h)
    | exact h_ideal_eq_zero_hyp_2 (matrix_linear_eq_lem_2540 _ _ h) | exact h_step_hyp_43398 (matrix_linear_eq_lem_2540 _ _ h) | exact h_step_hyp_35262 (matrix_linear_eq_lem_2540 _ _ h)

end h_step_hyp_52236

theorem combinatorics_graph_eq_lem_4038 : IsAbelianHeightsEqPred636 := by
  intro h_step_hyp_7376 h_step_hyp_41150 h_step_hyp_41266 k L _ _ _ _ N a hN hC hg h_step_hyp_44432 hsum h_val_hyp_110
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨j, hj⟩ := h_val_hyp_110
  set σ := derivDef_2 j with hσ
  have val_fld_4070 : 0 < N := by omega
  let b : Fin 4 → L := fun i => a (σ i) ^ N
  have h_sum_hyp_84 : ∑ i, b i = 0 := (Equiv.sum_comp σ (fun i => a i ^ N)).trans hsum
  have hbo : abelianHeightsDef_30 b = 0 := hj
  let f := algebraMap L (AlgebraicClosure L)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap f.injective
  obtain ⟨c, hc⟩ := (h_step_hyp_7376 (AlgebraicClosure L) (fun i => f (b i))).mp
    ⟨by rw [← map_sum, h_sum_hyp_84, map_zero], by rw [combinatorics_graph_eq_lem_1280, hbo, map_zero]⟩
  have witt_subspace_eq_zero_lem_174 : (∀ i, b i = 0) → False := fun h =>
    combinatorics_graph_not_lem_38 val_fld_4070 σ h h_step_hyp_44432
  have c2 : IsAlgebraic k (2 : L) := by simpa using combinatorics_graph_prop_lem_940 (k := k) (E := L) 2
  have h_coprime_hyp_6 : IsAlgebraic k (32 : L) := by
    simpa using combinatorics_graph_prop_lem_940 (k := k) (E := L) 32
  rcases hc with hc | ⟨P, hP, hc⟩
  · exfalso
    have e0 : f (b 0) = c * 1 := congrFun hc 0
    have e1 : f (b 1) = c * 1 := congrFun hc 1
    have e2 : f (b 2) = c * -2 := congrFun hc 2
    have matrix_linear_eq_lem_9940 : f (b 3) = c * 0 := congrFun hc 3
    have polynomial_rings_eq_lem_3516 : b 3 = 0 := f.injective (by rw [matrix_linear_eq_lem_9940, mul_zero, map_zero])
    have mvpoly_poly_eq_lem_1986 : b 1 = b 0 := f.injective (by rw [e1, e0])
    have polynomial_rings_eq_lem_4406 : b 2 = -2 * b 0 := f.injective (by rw [e2, map_mul, e0, map_neg, map_ofNat]; ring)
    by_cases h0 : b 0 = 0
    · apply witt_subspace_eq_zero_lem_174
      intro i
      fin_cases i
      · exact h0
      · exact mvpoly_poly_eq_lem_1986.trans h0
      · exact polynomial_rings_eq_lem_4406.trans (by rw [h0, mul_zero])
      · exact polynomial_rings_eq_lem_3516
    · have hm : a (σ 0) ≠ 0 := fun h => h0 (by show a (σ 0) ^ N = 0; rw [h, zero_pow val_fld_4070.ne'])
      refine combinatorics_graph_not_lem_2 val_fld_4070 σ 0 hm (fun i => ?_) h_step_hyp_44432
      fin_cases i
      · show IsAlgebraic k (b 0 / b 0); rw [div_self h0]; exact isAlgebraic_one
      · show IsAlgebraic k (b 1 / b 0); rw [mvpoly_poly_eq_lem_1986, div_self h0]; exact isAlgebraic_one
      · show IsAlgebraic k (b 2 / b 0); rw [polynomial_rings_eq_lem_4406, mul_div_assoc, div_self h0, mul_one]
        exact c2.neg
      · show IsAlgebraic k (b 3 / b 0); rw [polynomial_rings_eq_lem_3516, zero_div]; exact isAlgebraic_zero
  · have e : ∀ i, f (b i) = c * matrix_linear_eq_of_matrix_lem_4 P i := fun i => congrFun hc i
    have h32 : matrix_linear_eq_of_matrix_lem_4 P 3 = -32 := rfl
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact witt_subspace_eq_zero_lem_174 fun i => f.injective (by rw [e i, zero_mul, map_zero])
    have h_mem_hyp_4052 : b 3 ≠ 0 := by
      intro h
      have := e 3
      rw [h, map_zero, h32] at this
      exact hc0 (by linear_combination this / 32)
    have prop_fld_212 : a (σ 3) ≠ 0 := fun h => h_mem_hyp_4052 (by show a (σ 3) ^ N = 0; rw [h, zero_pow val_fld_4070.ne'])
    let v : Fin 4 → L := fun i => -32 * b i / b 3
    have core_arithmetic_eq_lem_15176 : ∀ i, matrix_linear_eq_of_matrix_lem_4 P i = f (v i) := by
      intro i
      show matrix_linear_eq_of_matrix_lem_4 P i = f (-32 * b i / b 3)
      simp only [map_div₀, map_mul, map_neg, map_ofNat]
      rw [e i, e 3, h32, eq_div_iff (mul_ne_zero hc0 (by norm_num))]
      ring
    have log_height_finrank_le_lem_62 : ∀ i, IsAlgebraic k (v i) → IsAlgebraic k (a (σ i) ^ N / a (σ 3) ^ N) := by
      intro i h
      have e' : a (σ i) ^ N / a (σ 3) ^ N = (-32 : L)⁻¹ * v i := by
        show b i / b 3 = (-32 : L)⁻¹ * (-32 * b i / b 3)
        rw [mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]
      rw [e']
      exact h_coprime_hyp_6.neg.inv.mul h
    obtain ⟨d, core_arithmetic_exists_lem_828, hd⟩ := h_step_hyp_41150
    by_cases hdP : Polynomial.aeval P.1 d = 0
    · exfalso
      have h_step_hyp_51816 : IsAlgebraic ℚ P.1 := ⟨d, core_arithmetic_exists_lem_828, hdP⟩
      have h1 : IsAlgebraic k P.1 := h_step_hyp_51816.tower_top k
      have h_step_hyp_57832 : IsAlgebraic k (2 : AlgebraicClosure L) := by
        simpa using combinatorics_graph_prop_lem_940 (k := k) (E := AlgebraicClosure L) 2
      have h2 : IsAlgebraic k P.2 := IsAlgebraic.of_pow two_pos (by
        rw [show P.2 ^ 2 = P.1 ^ 3 + P.1 + 2 from hP]
        exact ((h1.pow 3).add h1).add h_step_hyp_57832)
      have h_eq_hyp_7176 : ∀ i, IsAlgebraic k (v i) := fun i => (isAlgebraic_algebraMap_iff f.injective).mp
        (by rw [← core_arithmetic_eq_lem_15176 i]; exact combinatorics_graph_prop_lem_478 h1 h2 i)
      exact combinatorics_graph_not_lem_2 val_fld_4070 σ 3 prop_fld_212 (fun i => log_height_finrank_le_lem_62 i (h_eq_hyp_7176 i)) h_step_hyp_44432
    obtain ⟨hx, hy⟩ := hd (AlgebraicClosure L) f.fieldRange P hP hdP
      (fun i => RingHom.mem_fieldRange.mpr ⟨v i, (core_arithmetic_eq_lem_15176 i).symm⟩)
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.mp hx
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp hy
    have hxy : y ^ 2 = x ^ 3 + x + 2 := f.injective (by
      simp only [map_pow, map_add, map_ofNat]
      rw [hx, hy]
      exact hP)
    have h_step_hyp_45388 : ∀ i, matrix_linear_eq_of_matrix_lem_4 (x, y) i = v i := fun i => f.injective (by
      rw [← combinatorics_graph_eq_lem_4102, ← core_arithmetic_eq_lem_15176]
      congr 1
      exact Prod.ext hx hy)
    have hxt : Transcendental k x := fun hxa => by
      have hya : IsAlgebraic k y := IsAlgebraic.of_pow two_pos (by
        rw [hxy]; exact ((hxa.pow 3).add hxa).add c2)
      exact combinatorics_graph_not_lem_2 val_fld_4070 σ 3 prop_fld_212
        (fun i => log_height_finrank_le_lem_62 i (h_step_hyp_45388 i ▸ combinatorics_graph_prop_lem_478 (P := (x, y)) hxa hya i)) h_step_hyp_44432
    have hX : x + 1 ≠ 0 := fun h => hxt (by
      have : x = -1 := by linear_combination h
      rw [this]; exact isAlgebraic_one.neg)
    have hz : (a (σ 2) / a (σ 3)) ^ N = (x + 1) ^ 4 / 16 := by
      rw [div_pow]
      have h2 : -2 * (x + 1) ^ 4 = -32 * b 2 / b 3 := h_step_hyp_45388 2
      change b 2 / b 3 = _
      rw [eq_div_iff h_mem_hyp_4052] at h2
      rw [div_eq_div_iff h_mem_hyp_4052 (by norm_num)]
      linear_combination h2 / 2
    rcases (show N = 7 ∨ N = 8 ∨ 9 ≤ N by omega) with h7 | h_dvd_hyp_98 | h_eq_hyp_32
    · exfalso
      have := h_step_hyp_41266 k L (x, y) ((a (σ 2) / a (σ 3)) ^ 2 / (x + 1)) (1 / 256) 1 7 hC hxy hxt
        (by norm_num) (by norm_num) (by norm_num) (by
          rw [h7] at hz
          rw [Algebra.smul_def, div_pow, ← pow_mul, show 2 * 7 = 7 * 2 by norm_num, pow_mul, hz]
          dsimp only
          simp only [map_div₀, map_one, map_ofNat, pow_one]
          field_simp
          ring)
      omega
    · refine ⟨h_dvd_hyp_98, ?_⟩
      subst h_dvd_hyp_98
      intro i j hij
      have key : ∀ i' j', i' ≠ j' → Transcendental k (a (σ i') / a (σ j')) := by
        intro i' j' hij' halg
        have h_eq_hyp_8048 : IsAlgebraic k (b i' / b j') := by
          have := halg.pow 8
          rwa [div_pow] at this
        have e' : b i' / b j' = matrix_linear_eq_of_matrix_lem_4 (x, y) i' / matrix_linear_eq_of_matrix_lem_4 (x, y) j' := by
          rw [h_step_hyp_45388, h_step_hyp_45388]
          show b i' / b j' = (-32 * b i' / b 3) / (-32 * b j' / b 3)
          rw [div_div_div_cancel_right₀ h_mem_hyp_4052, mul_div_mul_left _ _ (by norm_num : (-32 : L) ≠ 0)]
        exact combinatorics_graph_prop_lem_1086 hxy hxt i' j' hij' (e' ▸ h_eq_hyp_8048)
      have := key (σ.symm i) (σ.symm j) (fun h => hij (σ.symm.injective h))
      simpa using this
    · exfalso
      have := h_step_hyp_41266 k L (x, y) (a (σ 2) / a (σ 3)) (1 / 16) 4 N hC hxy hxt
        (by norm_num) (by norm_num) (by omega) (by
          rw [hz, Algebra.smul_def]
          dsimp only
          simp only [map_div₀, map_one, map_ofNat]
          ring)
      omega

end Arithmetic2.PlaneOctic
