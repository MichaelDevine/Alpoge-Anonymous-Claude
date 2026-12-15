import Proofs.WittSubspace.FieldWittSubspace646
import Proofs.AbelianHeights.PlaneOcticCoreArithmeticNs2126

noncomputable section

namespace Arithmetic2.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic2.LevelSeven Arithmetic2.LevelSeven.Field Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780

namespace PolynomialRingsBasicNs

section Basic
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem polynomial_rings_prop_lem_1168 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := by
  intro i; fin_cases i <;> assumption

theorem polynomial_rings_prop_lem_1940 {t : L} {N : ℕ} (hN : 0 < N) (c : k) (h : t ^ N = algebraMap k L c) :
    IsAlgebraic k t :=
  IsAlgebraic.of_pow hN (h ▸ isAlgebraic_algebraMap c)

theorem polynomial_rings_prop_lem_1742 (c : k) {x : L} (h : IsAlgebraic k x) :
    IsAlgebraic k (algebraMap k L c * x) :=
  isAlgebraic_iff_isIntegral.mpr (isIntegral_algebraMap.mul (isAlgebraic_iff_isIntegral.mp h))

theorem polynomial_rings_not_lem_28 {a : Fin 4 → L} {N : ℕ} (hN : 0 < N) (w : L)
    (h : ∀ i, ∃ c : k, a i ^ N = algebraMap k L c * w) : ¬ PolynomialRingsNs910 k a := by
  rintro ⟨i, j, hij⟩
  apply hij
  by_cases hj : a j = 0
  · rw [hj, div_zero]; exact isAlgebraic_zero
  obtain ⟨ci, hi⟩ := h i
  obtain ⟨val_lt_lem_128, hcj⟩ := h j
  have coeff_ne_zero_of_val_lem : algebraMap k L val_lt_lem_128 * w ≠ 0 := hcj ▸ pow_ne_zero N hj
  have hw : w ≠ 0 := right_ne_zero_of_mul coeff_ne_zero_of_val_lem
  refine polynomial_rings_prop_lem_1940 hN (ci / val_lt_lem_128) ?_
  rw [div_pow, hi, hcj, map_div₀, mul_div_mul_right _ _ hw]

theorem polynomial_rings_prop_lem_122 {a b : Fin 4 → L}
    (h : ∀ i, ∃ (i' : Fin 4) (κ : k), a i = algebraMap k L κ * b i') (ha : PolynomialRingsNs910 k a) :
    PolynomialRingsNs910 k b := by
  obtain ⟨i, j, hij⟩ := ha
  obtain ⟨i', h_inj_hyp_306, hi⟩ := h i
  obtain ⟨j', h_step_hyp_28224, hj⟩ := h j
  refine ⟨i', j', fun hb => hij ?_⟩
  rw [hi, hj, mul_div_mul_comm, ← map_div₀]
  exact polynomial_rings_prop_lem_1742 _ hb

theorem polynomial_rings_prop_lem_706 {a : Fin 4 → L} (σ : Equiv.Perm (Fin 4)) (ha : PolynomialRingsNs910 k a) :
    PolynomialRingsNs910 k (a ∘ σ) := by
  obtain ⟨i, j, hij⟩ := ha
  exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem sum_prod_iff_of_submodule_lem (a : Fin 4 → L) (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → k) :
    x ∈ cone_2 k a ↔ x ∘ σ ∈ cone_2 k (a ∘ σ) := by
  unfold cone_2
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx n G hG h_le_hyp_4510
    have h1 := hx n (MvPolynomial.rename σ G) hG.rename_isHomogeneous
      (by rw [MvPolynomial.aeval_rename]; exact h_le_hyp_4510)
    rwa [MvPolynomial.eval_rename] at h1
  · intro hx n G hG h_le_hyp_4510
    have matrix_linear_eq_lem_13958 : (a ∘ σ) ∘ σ.symm = a := by funext i; simp
    have ex : (x ∘ σ) ∘ σ.symm = x := by funext i; simp
    have h1 := hx n (MvPolynomial.rename σ.symm G) hG.rename_isHomogeneous (by
      rw [MvPolynomial.aeval_rename, matrix_linear_eq_lem_13958]; exact h_le_hyp_4510)
    rwa [MvPolynomial.eval_rename, ex] at h1

theorem core_arithmetic_eq_lem_7242 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin 4 → R) :
    abelianHeightsDef_30 (f ∘ u) = f (abelianHeightsDef_30 u) := by
  simp only [abelianHeightsDef_30, sum_eq_lem_856, Function.comp_apply, map_sub, map_mul, map_add, map_pow, map_ofNat]

end Basic

theorem polynomial_rings_not_of_sum_lem (hP : IsAbsExistsPred44) (h_dvd_hyp_98 : SumStruct44) {k L : Type} [Field k] [CharZero k]
    [IsAlgClosed k] [Field L] [Algebra k L] {N : ℕ} (hN : 7 ≤ N) (a : Fin 4 → L)
    (hc : MatrixLinearNs232 k L) (hg : genus k L ≤ 1) (hm : PolynomialRingsNs910 k a) (hs : ∑ i, a i ^ N = 0)
    (h0 : a 0 = 0) : False := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have val_fld_4070 : 0 < N := by omega
  have hz : (0 : L) ^ N = 0 := zero_pow val_fld_4070.ne'
  rw [Fin.sum_univ_four, h0, hz, zero_add] at hs
  have K : ∀ (w : L) (c1 c2 matrix_linear_eq_lem_12938 : k), a 1 ^ N = algebraMap k L c1 * w →
      a 2 ^ N = algebraMap k L c2 * w → a 3 ^ N = algebraMap k L matrix_linear_eq_lem_12938 * w → False :=
    fun w c1 c2 matrix_linear_eq_lem_12938 e1 e2 matrix_linear_eq_lem_9940 => polynomial_rings_not_lem_28 val_fld_4070 w
      (polynomial_rings_prop_lem_1168 ⟨0, by simp [h0, hz]⟩ ⟨c1, e1⟩ ⟨c2, e2⟩ ⟨matrix_linear_eq_lem_12938, matrix_linear_eq_lem_9940⟩) hm
  by_cases h1 : a 1 = 0
  · exact K (a 2 ^ N) 0 1 (-1) (by simp [h1, hz]) (by simp)
      (by simp only [map_neg, map_one]; rw [h1, hz] at hs; linear_combination hs)
  by_cases h2 : a 2 = 0
  · exact K (a 1 ^ N) 1 0 (-1) (by simp) (by simp [h2, hz])
      (by simp only [map_neg, map_one]; rw [h2, hz] at hs; linear_combination hs)
  by_cases h3 : a 3 = 0
  · exact K (a 1 ^ N) 1 (-1) 0 (by simp)
      (by simp only [map_neg, map_one]; rw [h3, hz] at hs; linear_combination hs)
      (by simp [h3, hz])
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (2 : k) val_fld_4070
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) val_fld_4070
  have h_lt_hyp_894 : ρ ≠ 0 := by rintro rfl; simp [zero_pow val_fld_4070.ne'] at hρ
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 → L,
      b = ![algebraMap k L ρ * a 1, algebraMap k L σ * a 1, a 2, a 3] := ⟨_, rfl⟩
  have matrix_linear_eq_lem_4104 : b 0 = algebraMap k L ρ * a 1 := by simp [hb]
  have mvpoly_poly_eq_lem_1986 : b 1 = algebraMap k L σ * a 1 := by simp [hb]
  have polynomial_rings_eq_lem_4406 : b 2 = a 2 := by simp [hb]
  have polynomial_rings_eq_lem_3516 : b 3 = a 3 := by simp [hb]
  have e0 : b 0 ^ N = 2 * a 1 ^ N := by rw [matrix_linear_eq_lem_4104, mul_pow, ← map_pow, hρ, map_ofNat]
  have e1 : b 1 ^ N = -a 1 ^ N := by rw [mvpoly_poly_eq_lem_1986, mul_pow, ← map_pow, hσ, map_neg, map_one]; ring
  have p1 : a 1 ^ N ≠ 0 := pow_ne_zero _ h1
  have K' : ∀ c2 matrix_linear_eq_lem_12938 : k, a 2 ^ N = algebraMap k L c2 * a 1 ^ N →
      a 3 ^ N = algebraMap k L matrix_linear_eq_lem_12938 * a 1 ^ N → False :=
    fun c2 matrix_linear_eq_lem_12938 e2 matrix_linear_eq_lem_9940 => K (a 1 ^ N) 1 c2 matrix_linear_eq_lem_12938 (by simp) e2 matrix_linear_eq_lem_9940
  have hmb : PolynomialRingsNs910 k b := by
    refine polynomial_rings_prop_lem_122 (a := a) (polynomial_rings_prop_lem_1168 ⟨0, 0, by simp [h0]⟩ ⟨0, ρ⁻¹, ?_⟩
      ⟨2, 1, by simp [polynomial_rings_eq_lem_4406]⟩ ⟨3, 1, by simp [polynomial_rings_eq_lem_3516]⟩) hm
    rw [matrix_linear_eq_lem_4104, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h_lt_hyp_894, map_one, one_mul]
  have lt : ∀ i j : Fin 4, i < j → b i ^ N + b j ^ N ≠ 0 := by
    intro i j hij hc
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, e0, e1, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516] at hc
    · exact p1 (by linear_combination hc)
    · exact K' (-2) 1 (by simp only [map_neg, map_ofNat]; linear_combination hc)
        (by simp only [map_one]; linear_combination hs - hc)
    · exact K' 1 (-2) (by simp only [map_one]; linear_combination hs - hc)
        (by simp only [map_neg, map_ofNat]; linear_combination hc)
    · exact K' 1 (-2) (by simp only [map_one]; linear_combination hc)
        (by simp only [map_neg, map_ofNat]; linear_combination hs - hc)
    · exact K' (-2) 1 (by simp only [map_neg, map_ofNat]; linear_combination hs - hc)
        (by simp only [map_one]; linear_combination hc)
    · exact p1 (by linear_combination hs - hc)
  have hpr : IsPolynomialRingsPropPred2 fun i => b i ^ N := by
    refine ⟨?_, fun i => pow_ne_zero _ ?_, fun i j hij => ?_⟩
    · simp only [Fin.sum_univ_four, e0, e1, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516]; linear_combination hs
    · refine polynomial_rings_prop_lem_1168 (P := fun i => b i ≠ 0) ?_ ?_ ?_ ?_ i
      · rw [matrix_linear_eq_lem_4104]; exact mul_ne_zero ((algebraMap k L).injective.ne h_lt_hyp_894 |>.trans_eq (map_zero _))
          h1
      · rw [mvpoly_poly_eq_lem_1986]; refine mul_ne_zero ?_ h1
        rw [ne_eq, map_eq_zero]; rintro rfl; simp [zero_pow val_fld_4070.ne'] at hσ
      · rwa [polynomial_rings_eq_lem_4406]
      · rwa [polynomial_rings_eq_lem_3516]
    · rcases lt_or_gt_of_ne hij with h | h
      · exact lt i j h
      · rw [add_comm]; exact lt j i h
  have h_val_hyp_110 := hP k L N b hN hc hg hmb hpr
  have matrix_linear_mem_lem_1702 := (h_dvd_hyp_98 k L N b hN hc hg hmb hpr.1 h_val_hyp_110).2 0 1 (by decide)
  apply matrix_linear_mem_lem_1702
  rw [matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, mul_div_mul_right _ _ h1, ← map_div₀]
  exact isAlgebraic_algebraMap _


theorem artin_galois_eq_lem_56 {k L : Type} [Field k] [Field L] [Algebra k L] (hc : MatrixLinearNs232 k L) {N : ℕ}
    (hN : 0 < N) {u v : L} (core_arithmetic_eq_lem_15176 : v ≠ 0) (h : u ^ N + v ^ N = 0) :
    ∃ ζ : k, ζ ^ N = -1 ∧ u = ζ • v := by
  have ht : (u / v) ^ N = algebraMap k L (-1) := by
    rw [div_pow, map_neg, map_one, div_eq_iff (pow_ne_zero _ core_arithmetic_eq_lem_15176)]; linear_combination h
  obtain ⟨ζ, hζ⟩ := hc.2 _ (polynomial_rings_prop_lem_1940 hN (-1) ht)
  refine ⟨ζ, (algebraMap k L).injective ?_, ?_⟩
  · rw [map_pow, hζ, ht]
  · rw [Algebra.smul_def, hζ, div_mul_cancel₀ _ core_arithmetic_eq_lem_15176]

theorem polynomial_rings_eq_zero_lem_500 : (∀ j, derivDef_2 j 0 = 0) ∧ derivDef_2 0 1 = 1 ∧ derivDef_2 1 1 = 2 ∧
    derivDef_2 2 1 = 3 := by
  decide

theorem core_arithmetic_prop_lem_12 (hP : IsAbsExistsPred44) (h_dvd_hyp_98 : SumStruct44) (h_exists_hyp_392 : SumStruct84) (h_step_hyp_58122 : PolynomialRingsNs74)
    (h_ne_zero_hyp_538 : AbsStruct38) (h_ne_zero_hyp_1238 : AbsStruct116) {k L : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field L] [Algebra k L] {N : ℕ} (hN : 7 ≤ N) (a : Fin 4 → L) (hc : MatrixLinearNs232 k L)
    (hg : genus k L ≤ 1) (hm : PolynomialRingsNs910 k a) (hs : ∑ i, a i ^ N = 0) :
    cone_2 k a ∈ (if N = 8 then polynomial_rings_exists_of_prime_lem k N ∪ IsAbsExistsPred28 k else polynomial_rings_exists_of_prime_lem k N) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have val_fld_4070 : 0 < N := by omega
  have hnz : ∀ i, a i ≠ 0 := by
    intro m hm0
    exact polynomial_rings_not_of_sum_lem hP h_dvd_hyp_98 hN (a ∘ Equiv.swap 0 m) hc hg (polynomial_rings_prop_lem_706 _ hm)
      ((Equiv.sum_comp (Equiv.swap 0 m) (fun i => a i ^ N)).trans hs) (by simp [hm0])
  have line : ∀ j : Fin 3, (a ∘ derivDef_2 j) 0 ^ N + (a ∘ derivDef_2 j) 1 ^ N = 0 →
      cone_2 k a ∈ polynomial_rings_exists_of_prime_lem k N := by
    intro j matrix_linear_le_lem_662
    have hsj : ∑ i, (a ∘ derivDef_2 j) i ^ N = 0 :=
      (Equiv.sum_comp (derivDef_2 j) (fun i => a i ^ N)).trans hs
    rw [Fin.sum_univ_four] at hsj
    obtain ⟨ζ, hζ, e0⟩ := artin_galois_eq_lem_56 hc val_fld_4070 (hnz _) matrix_linear_le_lem_662
    have h23 : (a ∘ derivDef_2 j) 2 ^ N + (a ∘ derivDef_2 j) 3 ^ N = 0 := by
      linear_combination hsj - matrix_linear_le_lem_662
    obtain ⟨η, hη, e2⟩ := artin_galois_eq_lem_56 hc val_fld_4070 (hnz _) h23
    have hcone := h_ne_zero_hyp_538 k L ζ η (a ∘ derivDef_2 j) (polynomial_rings_prop_lem_706 _ hm) ⟨e0, e2⟩
    exact ⟨j, ζ, η, hζ, hη, Set.ext fun x =>
      (sum_prod_iff_of_submodule_lem a (derivDef_2 j) x).trans (Set.ext_iff.mp hcone (x ∘ derivDef_2 j))⟩
  by_cases hpr : IsPolynomialRingsPropPred2 fun i => a i ^ N
  · have h_val_hyp_110 := hP k L N a hN hc hg hm hpr
    obtain ⟨rfl, -⟩ := h_dvd_hyp_98 k L N a hN hc hg hm hs h_val_hyp_110
    have hY := h_exists_hyp_392 (AlgebraicClosure L) (fun i => algebraMap L (AlgebraicClosure L) (a i ^ 8))
      (by have := congrArg (algebraMap L (AlgebraicClosure L)) hs; rwa [map_sum, map_zero] at this)
      (by
        obtain ⟨j, hj⟩ := h_val_hyp_110
        exact ⟨j, (core_arithmetic_eq_lem_7242 (algebraMap L (AlgebraicClosure L))
          ((fun i => a i ^ 8) ∘ derivDef_2 j)).trans (by rw [hj, map_zero])⟩)
    obtain ⟨j, δ, β, γ, hδ, hβ, hγ, hq⟩ := h_step_hyp_58122 k L a hY
    have hcone := h_ne_zero_hyp_1238 k L δ β γ (a ∘ derivDef_2 j) hδ hβ hγ (polynomial_rings_prop_lem_706 _ hm) hq
    simp only [↓reduceIte]
    exact Or.inr ⟨j, δ, β, γ, hδ, hβ, hγ, Set.ext fun x =>
      (sum_prod_iff_of_submodule_lem a (derivDef_2 j) x).trans (Set.ext_iff.mp hcone (x ∘ derivDef_2 j))⟩
  · have key : ∃ j : Fin 3, (a ∘ derivDef_2 j) 0 ^ N + (a ∘ derivDef_2 j) 1 ^ N = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      rw [not_exists] at coeff_ne_zero_of_val_lem
      obtain ⟨q0, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := polynomial_rings_eq_zero_lem_500
      have linear_recurrence_eq_lem_96 : a 0 ^ N + a 1 ^ N ≠ 0 := by simpa [q0, witt_subspace_eq_lem_336] using coeff_ne_zero_of_val_lem 0
      have f1 : a 0 ^ N + a 2 ^ N ≠ 0 := by simpa [q0, core_arithmetic_exists_lem_182] using coeff_ne_zero_of_val_lem 1
      have f2 : a 0 ^ N + a 3 ^ N ≠ 0 := by simpa [q0, matrix_linear_ne_zero_lem_334] using coeff_ne_zero_of_val_lem 2
      have h_le_hyp_1842 := hs
      rw [Fin.sum_univ_four] at h_le_hyp_1842
      refine hpr ⟨hs, fun i => pow_ne_zero _ (hnz i), fun i j hij hc => ?_⟩
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc <;>
        first
        | exact linear_recurrence_eq_lem_96 (by linear_combination hc)
        | exact linear_recurrence_eq_lem_96 (by linear_combination h_le_hyp_1842 - hc)
        | exact f1 (by linear_combination hc)
        | exact f1 (by linear_combination h_le_hyp_1842 - hc)
        | exact f2 (by linear_combination hc)
        | exact f2 (by linear_combination h_le_hyp_1842 - hc)
    obtain ⟨j, hj⟩ := key
    split_ifs
    · exact Or.inl (line j hj)
    · exact line j hj

theorem supp_sum_iff_lem {k L : Type} [Field k] [Field L] [Algebra k L] {N : ℕ}
    (σ : Equiv.Perm (Fin 4)) (b : Fin 4 → L) (hc : MatrixLinearNs232 k L) (hg : genus k L ≤ 1)
    (hm : PolynomialRingsNs910 k b) (hs : ∑ i, b i ^ N = 0) (S : Set (Fin 4 → k)) (hS : cone_2 k b = S) :
    {x | x ∘ σ ∈ S} ∈ IsAbsSumExistsPred2 k N := by
  have e : (b ∘ σ.symm) ∘ σ = b := by funext i; simp
  refine ⟨L, inferInstance, inferInstance, b ∘ σ.symm, hc, hg, polynomial_rings_prop_lem_706 _ hm,
    (Equiv.sum_comp σ.symm (fun i => b i ^ N)).trans hs, ?_⟩
  ext x
  show x ∘ σ ∈ S ↔ x ∈ cone_2 k (b ∘ σ.symm)
  rw [sum_prod_iff_of_submodule_lem (b ∘ σ.symm) σ x, e, hS]

theorem matrix_linear_le_of_matrix_lem_70 (h_ne_zero_hyp_538 : AbsStruct38) (h_ne_zero_hyp_1238 : AbsStruct116) (hQP : SumStruct152) {k : Type} [Field k]
    [CharZero k] [IsAlgClosed k] {N : ℕ} {C : Set (Fin 4 → k)}
    (hC : C ∈ (if N = 8 then polynomial_rings_exists_of_prime_lem k N ∪ IsAbsExistsPred28 k else polynomial_rings_exists_of_prime_lem k N)) : C ∈ IsAbsSumExistsPred2 k N := by
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (-2 : k) (by norm_num : 0 < 2)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (4 : k) (by norm_num : 0 < 8)
  obtain ⟨L, _, _, b, hc, hg, hm, -, -⟩ := hQP k δ β β hδ hβ hβ
  have h_step_hyp_45128 : C ∈ polynomial_rings_exists_of_prime_lem k N → C ∈ IsAbsSumExistsPred2 k N := by
    rintro ⟨j, ζ, η, hζ, hη, rfl⟩
    obtain ⟨i, i', ht⟩ := hm
    obtain ⟨y, hy⟩ : ∃ y : Fin 4 → L,
        y = ![ζ • (b i / b i'), b i / b i', η • (1 : L), 1] := ⟨_, rfl⟩
    have h_step_hyp_32508 : PolynomialRingsNs910 k y := ⟨1, 3, by simpa [hy] using ht⟩
    have hsy : ∑ i, y i ^ N = 0 := by
      simp [hy, Fin.sum_univ_four, smul_pow, hζ, hη]
    have hcone := h_ne_zero_hyp_538 k L ζ η y h_step_hyp_32508 (by simp [IsAbelianHeightsEqPred152, hy])
    exact supp_sum_iff_lem (derivDef_2 j) y hc hg.le h_step_hyp_32508 hsy _ hcone
  split_ifs at hC with h_dvd_hyp_98
  · subst h_dvd_hyp_98
    rcases hC with hC | ⟨j, δ', β', γ', prop_fld_1140, hβ', hγ', rfl⟩
    · exact h_step_hyp_45128 hC
    · obtain ⟨L', _, _, b', hc', hg', hm', hq', hs'⟩ := hQP k δ' β' γ' prop_fld_1140 hβ' hγ'
      exact supp_sum_iff_lem (derivDef_2 j) b' hc' hg'.le hm' hs' _
        (h_ne_zero_hyp_1238 k L' δ' β' γ' b' prop_fld_1140 hβ' hγ' hm' hq')
  · exact h_step_hyp_45128 hC

end PolynomialRingsBasicNs

theorem PolynomialRingsBasicNs : IsCoreArithmeticEqPred1414 := by
  intro hP h_dvd_hyp_98 h_exists_hyp_392 h_step_hyp_58122 h_ne_zero_hyp_538 h_ne_zero_hyp_1238 hQP k _ _ _ N hN
  ext C
  constructor
  · rintro ⟨L, _, _, a, hc, hg, hm, hs, rfl⟩
    exact PolynomialRingsBasicNs.core_arithmetic_prop_lem_12 hP h_dvd_hyp_98 h_exists_hyp_392 h_step_hyp_58122 h_ne_zero_hyp_538 h_ne_zero_hyp_1238 hN a hc hg hm hs
  · exact PolynomialRingsBasicNs.matrix_linear_le_of_matrix_lem_70 h_ne_zero_hyp_538 h_ne_zero_hyp_1238 hQP

end Arithmetic2.PlaneOctic
