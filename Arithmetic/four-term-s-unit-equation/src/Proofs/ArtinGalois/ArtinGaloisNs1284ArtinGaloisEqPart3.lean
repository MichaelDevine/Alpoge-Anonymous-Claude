import Proofs.ArtinGalois.ArtinGaloisNs1284AbsSumNe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1284

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 IntermediateField

namespace ArtinGaloisNs1216

theorem artin_galois_eq_lem_6692 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    matrixLinearDef_900 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  rw [matrixLinearDef_900, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem combinatorics_graph_eq_lem_802 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    IsPolynomialRingsIffPred48 (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  rw [IsPolynomialRingsIffPred48, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem artin_galois_le_lem_1172 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, artin_galois_eq_lem_6692, artin_galois_eq_lem_6692, artin_galois_eq_lem_6692, toAdd_mul]
  rfl

theorem log_le_lem_40 {x : Γ} (hx : x ≠ 0) : matrixLinearDef_900 x⁻¹ = -matrixLinearDef_900 x := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv, artin_galois_eq_lem_6692, artin_galois_eq_lem_6692, toAdd_inv]
  rfl

theorem abs_eq_zero_lem_464 {x y : Γ} (hy : y ≠ 0) (h : matrixLinearDef_900 x < matrixLinearDef_900 y) : x < y := by
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  by_cases hx : x = 0
  · rw [hx]; exact WithZero.zero_lt_coe v
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [artin_galois_eq_lem_6692, artin_galois_eq_lem_6692] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, ← toLex_ofLex (Multiplicative.toAdd u),
    ← toLex_ofLex (Multiplicative.toAdd v), Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem log_sum_prod_ne_zero_lem {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : matrixLinearDef_900 x ≤ matrixLinearDef_900 y := by
  have hy : y ≠ 0 := fun e => hx (le_antisymm (e ▸ h) zero_le)
  by_contra c
  exact absurd h (not_le.mpr (abs_eq_zero_lem_464 hx (not_le.mp c)))

theorem abs_ne_zero_lem_110 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : matrixLinearDef_900 (max x y) = max (matrixLinearDef_900 x) (matrixLinearDef_900 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (log_sum_prod_ne_zero_lem hx h)]
  · rw [max_eq_left h, max_eq_left (log_sum_prod_ne_zero_lem hy h)]

theorem artin_galois_iff_lem_12 {x y : Γ} : max x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    exact ⟨le_antisymm (h ▸ le_max_left x y) zero_le, le_antisymm (h ▸ le_max_right x y) zero_le⟩
  · rintro ⟨rfl, rfl⟩; exact max_self 0

def CoreArithmeticNs1194 (x y : Γ) : Prop := (x = 0 ↔ y = 0) ∧ matrixLinearDef_900 x = matrixLinearDef_900 y

theorem CoreArithmeticNs1194.core_arithmetic_eq_lem_114 (x : Γ) : CoreArithmeticNs1194 x x := ⟨Iff.rfl, rfl⟩

theorem CoreArithmeticNs1194.symm {x y : Γ} (h : CoreArithmeticNs1194 x y) : CoreArithmeticNs1194 y x := ⟨h.1.symm, h.2.symm⟩

theorem CoreArithmeticNs1194.trans {x y z : Γ} (h : CoreArithmeticNs1194 x y) (h' : CoreArithmeticNs1194 y z) : CoreArithmeticNs1194 x z :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem CoreArithmeticNs1194.mul {x y x' y' : Γ} (h : CoreArithmeticNs1194 x x') (h' : CoreArithmeticNs1194 y y') : CoreArithmeticNs1194 (x * y) (x' * y') := by
  refine ⟨by simp only [mul_eq_zero, h.1, h'.1], ?_⟩
  by_cases hx : x = 0
  · rw [hx, h.1.mp hx, zero_mul, zero_mul]
  by_cases hy : y = 0
  · rw [hy, h'.1.mp hy, mul_zero, mul_zero]
  rw [artin_galois_le_lem_1172 hx hy, artin_galois_le_lem_1172 (mt h.1.mpr hx) (mt h'.1.mpr hy), h.2, h'.2]

theorem CoreArithmeticNs1194.core_arithmetic_eq_lem_90 {x x' : Γ} (h : CoreArithmeticNs1194 x x') : CoreArithmeticNs1194 x⁻¹ x'⁻¹ := by
  refine ⟨by simp only [inv_eq_zero, h.1], ?_⟩
  by_cases hx : x = 0
  · rw [hx, h.1.mp hx, inv_zero]
  rw [log_le_lem_40 hx, log_le_lem_40 (mt h.1.mpr hx), h.2]

theorem CoreArithmeticNs1194.core_arithmetic_eq_lem_300 {x y x' y' : Γ} (h : CoreArithmeticNs1194 x x') (h' : CoreArithmeticNs1194 y y') : CoreArithmeticNs1194 (x / y) (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact h.mul h'.core_arithmetic_eq_lem_90

theorem CoreArithmeticNs1194.pow {x x' : Γ} (h : CoreArithmeticNs1194 x x') (n : ℕ) : CoreArithmeticNs1194 (x ^ n) (x' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact CoreArithmeticNs1194.core_arithmetic_eq_lem_114 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem CoreArithmeticNs1194.max {x y x' y' : Γ} (h : CoreArithmeticNs1194 x x') (h' : CoreArithmeticNs1194 y y') : CoreArithmeticNs1194 (max x y) (max x' y') := by
  refine ⟨?_, ?_⟩
  · rw [artin_galois_iff_lem_12, artin_galois_iff_lem_12, h.1, h'.1]
  by_cases hx : x = 0
  · rw [hx, h.1.mp hx, max_eq_right zero_le, max_eq_right zero_le]; exact h'.2
  by_cases hy : y = 0
  · rw [hy, h'.1.mp hy, max_eq_left zero_le, max_eq_left zero_le]; exact h.2
  rw [abs_ne_zero_lem_110 hx hy, abs_ne_zero_lem_110 (mt h.1.mpr hx) (mt h'.1.mpr hy), h.2, h'.2]

theorem CoreArithmeticNs1194.abs_eq_lem_14 {ι : Type*} (s : Finset ι) {f g : ι → Γ} (h : ∀ i ∈ s, CoreArithmeticNs1194 (f i) (g i)) :
    CoreArithmeticNs1194 (s.sup f) (s.sup g) := by
  induction s using Finset.cons_induction with
  | empty => exact CoreArithmeticNs1194.core_arithmetic_eq_lem_114 _
  | cons i s hi ih =>
    rw [Finset.sup_cons, Finset.sup_cons]
    exact (h i (Finset.mem_cons_self i s)).max (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem artin_galois_eq_lem_5390 {x y c : Γ} (h : CoreArithmeticNs1194 x y) : matrixLinearDef_900 (max x c) = matrixLinearDef_900 (max y c) := by
  have := (h.max (CoreArithmeticNs1194.core_arithmetic_eq_lem_114 c)).2
  exact this

theorem artin_galois_prop_lem_598 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (g : F) : CoreArithmeticNs1194 (S.w d g) (S.polynomial_rings_lt_lem_158 g) :=
  ⟨by simp only [map_eq_zero], S.size d g⟩

theorem core_arithmetic_eq_lem_5866 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : matrixLinearDef_900 x = matrixLinearDef_900 y) (h2 : IsPolynomialRingsIffPred48 x = IsPolynomialRingsIffPred48 y) :
    x = y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [artin_galois_eq_lem_6692, artin_galois_eq_lem_6692] at h1
  rw [combinatorics_graph_eq_lem_802, combinatorics_graph_eq_lem_802, neg_inj] at h2
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2

theorem artin_galois_eq_lem_2840 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : S.w d 2 = S.polynomial_rings_lt_lem_158 2 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  refine core_arithmetic_eq_lem_5866 (by simp [h2]) (by simp [h2]) (S.size d 2) ?_
  rw [S.prop_fld_810]
  have := S.const d 2
  rwa [map_ofNat] at this

end ArtinGaloisNs1216

namespace ArtinGaloisNs1216

theorem artin_galois_ne_zero_lem_252 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, combinatorics_graph_eq_lem_802, combinatorics_graph_eq_lem_802, combinatorics_graph_eq_lem_802, toAdd_mul]
  show -((ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd v)).2) = _
  ring

theorem polynomial_rings_eq_lem_1778 {x : Γ} (hx : x ≠ 0) : IsPolynomialRingsIffPred48 x⁻¹ = -IsPolynomialRingsIffPred48 x := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv, combinatorics_graph_eq_lem_802, combinatorics_graph_eq_lem_802, toAdd_inv]
  rfl

theorem combinatorics_graph_lt_lem_342 {x y : Γ} (hx : x ≠ 0) (h0x : IsPolynomialRingsIffPred48 x = 0) (h_step_hyp_18096 : IsPolynomialRingsIffPred48 y = 0) (h : x < y) :
    matrixLinearDef_900 x < matrixLinearDef_900 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rcases lt_or_eq_of_le (log_sum_prod_ne_zero_lem hx h.le) with h' | h'
  · exact h'
  · exact absurd (core_arithmetic_eq_lem_5866 hx hy h' (h0x.trans h_step_hyp_18096.symm)) h.ne

theorem artin_galois_lt_lem_916 {x y x' y' : Γ} (hx : CoreArithmeticNs1194 x x') (hy : CoreArithmeticNs1194 y y') (hy0 : y ≠ 0)
    (h : matrixLinearDef_900 x < matrixLinearDef_900 y) : x' < y' :=
  abs_eq_zero_lem_464 (mt hy.1.mpr hy0) (hx.2 ▸ hy.2 ▸ h)

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  {w w' : Valuation F Γ} (hw : ∀ g, CoreArithmeticNs1194 (w g) (w' g)) (δ : F → F) (a : Fin 4 → F)
include hw

theorem artin_galois_eq_lem_462 : CoreArithmeticNs1194 (norm_le_lem w a) (norm_le_lem w' a) := CoreArithmeticNs1194.abs_eq_lem_14 _ fun i _ => hw (a i)

theorem artin_galois_eq_lem_5508 : CoreArithmeticNs1194 (tensor_liouville_eq_lem D w a) (tensor_liouville_eq_lem D w' a) :=
  (CoreArithmeticNs1194.abs_eq_lem_14 _ fun _ _ => hw _).core_arithmetic_eq_lem_300 ((artin_galois_eq_lem_462 hw a).pow 2)

theorem artin_galois_eq_lem_8318 : CoreArithmeticNs1194 (polynomial_rings_eq_lem_2 D w a) (polynomial_rings_eq_lem_2 D w' a) :=
  ((hw _).max (hw _)).core_arithmetic_eq_lem_300 ((artin_galois_eq_lem_462 hw a).pow 2)

theorem artin_galois_eq_lem_9648 : CoreArithmeticNs1194 (matrix_linear_eq_of_mvpoly_poly_lem_4 w a) (matrix_linear_eq_of_mvpoly_poly_lem_4 w' a) := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  refine CoreArithmeticNs1194.core_arithmetic_eq_lem_300 ?_ (artin_galois_eq_lem_462 hw a)
  have h1 := (hw (a 0)).max (hw (a 1))
  have h2 := (hw (a 2)).max (hw (a 3))
  refine ⟨?_, ?_⟩
  · rcases le_total (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h
    · rw [min_eq_left h]
      constructor
      · intro e; rw [h1.1.mp e]; exact min_eq_left zero_le
      · intro e
        rcases min_choice (max (w' (a 0)) (w' (a 1))) (max (w' (a 2)) (w' (a 3))) with m | m
        · rw [m] at e; exact h1.1.mpr e
        · rw [m] at e; exact le_antisymm (h.trans (le_of_eq (h2.1.mpr e))) zero_le
    · rw [min_eq_right h]
      constructor
      · intro e; rw [h2.1.mp e]; exact min_eq_right zero_le
      · intro e
        rcases min_choice (max (w' (a 0)) (w' (a 1))) (max (w' (a 2)) (w' (a 3))) with m | m
        · rw [m] at e; exact le_antisymm (h.trans (le_of_eq (h1.1.mpr e))) zero_le
        · rw [m] at e; exact h2.1.mpr e
  · by_cases e1 : max (w (a 0)) (w (a 1)) = 0
    · have h_step_hyp_50370 := h1.1.mp e1
      rw [e1, h_step_hyp_50370, min_eq_left zero_le, min_eq_left zero_le]
    by_cases e2 : max (w (a 2)) (w (a 3)) = 0
    · have h_finrank_eq_hyp_16 := h2.1.mp e2
      rw [e2, h_finrank_eq_hyp_16, min_eq_right zero_le, min_eq_right zero_le]
    have n1 := mt h1.1.mpr e1
    have polynomial_rings_not_lem_24 := mt h2.1.mpr e2
    rcases lt_trichotomy (matrixLinearDef_900 (max (w (a 0)) (w (a 1)))) (matrixLinearDef_900 (max (w (a 2)) (w (a 3)))) with
      l | l | l
    · rw [min_eq_left (abs_eq_zero_lem_464 e2 l).le,
        min_eq_left (artin_galois_lt_lem_916 h1 h2 e2 l).le, h1.2]
    · rcases le_total (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h <;>
      rcases le_total (max (w' (a 0)) (w' (a 1))) (max (w' (a 2)) (w' (a 3))) with h' | h' <;>
      simp only [min_eq_left, min_eq_right, h, h'] <;> linarith [h1.2, h2.2]
    · rw [min_eq_right (abs_eq_zero_lem_464 e1 l).le,
        min_eq_right (artin_galois_lt_lem_916 h2 h1 e1 l).le, h2.2]

theorem artin_galois_eq_lem_10002 : CoreArithmeticNs1194 (IsCoreArithmeticEqPred w a) (IsCoreArithmeticEqPred w' a) := ((hw _).max (hw _)).core_arithmetic_eq_lem_300 (artin_galois_eq_lem_462 hw a)

theorem artin_galois_eq_lem_4880 : CoreArithmeticNs1194 (absDef w a) (absDef w' a) := (hw _).core_arithmetic_eq_lem_300 ((artin_galois_eq_lem_462 hw a).pow 8)

theorem artin_galois_eq_lem_3322 : CoreArithmeticNs1194 (suppCoeffSumDef_2 D w a) (suppCoeffSumDef_2 D w' a) := (hw _).core_arithmetic_eq_lem_300 ((artin_galois_eq_lem_462 hw a).pow 2)

theorem artin_galois_eq_lem_10076 (k : Fin 4) : CoreArithmeticNs1194 (mvpolyPolySumDef_62 D w δ a k) (mvpolyPolySumDef_62 D w' δ a k) :=
  (hw _).core_arithmetic_eq_lem_300 ((artin_galois_eq_lem_462 hw a).pow 3)

theorem artin_galois_eq_lem_2520 : CoreArithmeticNs1194 (matrix_linear_ne_zero_lem_760 D w δ a) (matrix_linear_ne_zero_lem_760 D w' δ a) := CoreArithmeticNs1194.abs_eq_lem_14 _ fun k _ => artin_galois_eq_lem_10076 D hw δ a k

theorem artin_galois_eq_lem_9386 : CoreArithmeticNs1194 (coreArithmeticDef D w a) (coreArithmeticDef D w' a) :=
  (((artin_galois_eq_lem_5508 D hw a).pow 4).mul ((artin_galois_eq_lem_4880 hw a).pow 2)).core_arithmetic_eq_lem_300
    (((artin_galois_eq_lem_10002 hw a).pow 4).mul ((artin_galois_eq_lem_4880 hw a).max ((hw 4).mul ((artin_galois_eq_lem_10002 hw a).pow 8))))

end
end ArtinGaloisNs1216

namespace ArtinGaloisNs1216

def IsMatrixLinearPropPred40 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) : Prop :=
  IsCoreArithmeticLtPred20 D w δ b ≤ (w 2 * (IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) ^ 2) ^ 2

theorem artin_galois_eq_lem_648 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    IsCoreArithmeticLePred184 D w δ b = if IsMatrixLinearPropPred40 D w δ b then polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b else coreArithmeticDef_458 D w δ b := by
  unfold IsCoreArithmeticLePred184; exact if_congr Iff.rfl rfl rfl

theorem artin_galois_eq_lem_2600 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) : complex_analytic_eq_lem_4 a ζ (0, false) = a := by
  simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]

theorem artin_galois_eq_lem_3288 {F : Type} [Field F] (b : Fin 4 → F) (i : Fin 4) :
    core_arithmetic_prop_lem_170 b i = b ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) := by
  fin_cases i <;> rfl

theorem artin_galois_eq_lem_5460 (i : Fin 4) :
    (![2, 3, 0, 1] : Fin 4 → Fin 4) ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) = i := by
  fin_cases i <;> rfl

theorem artin_galois_eq_lem_9924 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    norm_le_lem w (core_arithmetic_prop_lem_170 b) = norm_le_lem w b := by
  unfold norm_le_lem
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    simp only [artin_galois_eq_lem_3288]
    exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 b i))
      (Finset.mem_univ ((![2, 3, 0, 1] : Fin 4 → Fin 4) i))
    simp only [artin_galois_eq_lem_3288, artin_galois_eq_lem_5460] at this
    exact this

theorem artin_galois_eq_lem_176 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (i j : Fin 4) :
    mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 b) i j =
      mvpoly_poly_coeff_ne_zero_lem D b ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) ((![2, 3, 0, 1] : Fin 4 → Fin 4) j) := by
  simp only [mvpoly_poly_coeff_ne_zero_lem, artin_galois_eq_lem_3288]

theorem artin_galois_eq_lem_3722 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) : tensor_liouville_eq_lem D w (core_arithmetic_prop_lem_170 b) = tensor_liouville_eq_lem D w b := by
  unfold tensor_liouville_eq_lem
  rw [artin_galois_eq_lem_9924]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    simp only [artin_galois_eq_lem_176]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
      (Finset.mem_univ (((![2, 3, 0, 1] : Fin 4 → Fin 4) q.1), (![2, 3, 0, 1] : Fin 4 → Fin 4) q.2))
  · refine Finset.sup_le fun q _ => ?_
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 b) q.1 q.2))
      (Finset.mem_univ (((![2, 3, 0, 1] : Fin 4 → Fin 4) q.1), (![2, 3, 0, 1] : Fin 4 → Fin 4) q.2))
    simp only [artin_galois_eq_lem_176, artin_galois_eq_lem_5460] at this
    exact this

theorem artin_galois_eq_lem_4162 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) : polynomial_rings_eq_lem_2 D w (core_arithmetic_prop_lem_170 b) = polynomial_rings_eq_lem_2 D w b := by
  unfold polynomial_rings_eq_lem_2
  rw [artin_galois_eq_lem_9924, show mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 b) 0 1 = mvpoly_poly_coeff_ne_zero_lem D b 2 3 from rfl,
    show mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 b) 2 3 = mvpoly_poly_coeff_ne_zero_lem D b 0 1 from rfl, max_comm]

theorem artin_galois_eq_lem_2564 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (s : Bool) :
    polynomial_rings_eq_lem_2 D w (fourCycleEndpoints s b) * tensor_liouville_eq_lem D w (fourCycleEndpoints s b) = polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b := by
  cases s
  · rfl
  · show polynomial_rings_eq_lem_2 D w (core_arithmetic_prop_lem_170 b) * tensor_liouville_eq_lem D w (core_arithmetic_prop_lem_170 b) = _
    rw [artin_galois_eq_lem_4162, artin_galois_eq_lem_3722]

theorem artin_galois_prop_lem_508 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (ζ : F) (d : S.Dir) (i : Fin 3) (s s0 : Bool) :
    CoreArithmeticNs1194 (polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a ζ (i, s)) * tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a ζ (i, s)))
      (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i, s0)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i, s0))) := by
  unfold complex_analytic_eq_lem_4
  rw [artin_galois_eq_lem_2564, artin_galois_eq_lem_2564]
  exact (artin_galois_eq_lem_8318 D (artin_galois_prop_lem_598 S d) _).mul (artin_galois_eq_lem_5508 D (artin_galois_prop_lem_598 S d) _)

theorem artin_galois_eq_lem_2694 {F : Type} [Field F] (k : Fin 4) (b : Fin 4 → F) :
    coreArithmeticDef_182 k (core_arithmetic_prop_lem_170 b) = coreArithmeticDef_182 (k + 2) b := by
  fin_cases k <;> ext j <;> fin_cases j <;> rfl

theorem artin_galois_eq_lem_2208 {F : Type} [Field F] (k : Fin 4) (b : Fin 4 → F) :
    coreArithmeticDef_182 k b = coreArithmeticDef_182 (k + 2) (core_arithmetic_prop_lem_170 b) := by
  fin_cases k <;> ext j <;> fin_cases j <;> rfl

theorem artin_galois_eq_lem_3968 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (i : Fin 3) (s : Bool) :
    coreArithmeticDef_458 D w δ (complex_analytic_eq_lem_4 a ζ (i, s)) = coreArithmeticDef_458 D w δ (complex_analytic_eq_lem_4 a ζ (i, false)) := by
  cases s
  · rfl
  · show Finset.univ.sup (fun k => derivDef_100 D w δ (coreArithmeticDef_182 k (fourCycleEndpoints true (lin_indep_exists_lem ζ i a)))) =
      Finset.univ.sup (fun k => derivDef_100 D w δ (coreArithmeticDef_182 k (fourCycleEndpoints false (lin_indep_exists_lem ζ i a))))
    simp only [fourCycleEndpoints, ite_true, Bool.false_eq_true, ite_false]
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      rw [artin_galois_eq_lem_2694]
      exact Finset.le_sup (f := fun k => derivDef_100 D w δ (coreArithmeticDef_182 k (lin_indep_exists_lem ζ i a))) (Finset.mem_univ _)
    · refine Finset.sup_le fun k _ => ?_
      rw [artin_galois_eq_lem_2208]
      exact Finset.le_sup (f := fun k => derivDef_100 D w δ (coreArithmeticDef_182 k (core_arithmetic_prop_lem_170 (lin_indep_exists_lem ζ i a))))
        (Finset.mem_univ _)

theorem artin_galois_eq_lem_9554 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h_dvd_hyp_98 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h | h | h
  · exact absurd h_dvd_hyp_98 (pow_lt_one₀ zero_le h (by norm_num)).ne
  · exact h
  · exact absurd h_dvd_hyp_98 (one_lt_pow₀ h (by norm_num)).ne'

theorem artin_galois_le_lem_206 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (q : Fin 3 × Bool) (i : Fin 4) : w (complex_analytic_eq_lem_4 a ζ q i) ≤ norm_le_lem w a := by
  have hle : ∀ j, w (a j) ≤ norm_le_lem w a := fun j =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ j)
  obtain ⟨k, s⟩ := q
  fin_cases k <;> cases s <;> fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, hζ, hle]

theorem artin_galois_lt_lem_150 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0) (q : Fin 3 × Bool) (h : IsCoreArithmeticEqPred w (complex_analytic_eq_lem_4 a ζ q) < 1) :
    w (complex_analytic_eq_lem_4 a ζ q 0) < norm_le_lem w a ∧ w (complex_analytic_eq_lem_4 a ζ q 1) < norm_le_lem w a := by
  have hb : norm_le_lem w (complex_analytic_eq_lem_4 a ζ q) ≤ norm_le_lem w a := Finset.sup_le fun i _ => artin_galois_le_lem_206 w a ζ hζ q i
  have hM : 0 < norm_le_lem w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (coeff_ne_zero_of_val_lem 0))
    (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
  have h0 : w (complex_analytic_eq_lem_4 a ζ q 0) ≤ norm_le_lem w (complex_analytic_eq_lem_4 a ζ q) :=
    Finset.le_sup (f := fun i => w (complex_analytic_eq_lem_4 a ζ q i)) (Finset.mem_univ 0)
  have h1 : w (complex_analytic_eq_lem_4 a ζ q 1) ≤ norm_le_lem w (complex_analytic_eq_lem_4 a ζ q) :=
    Finset.le_sup (f := fun i => w (complex_analytic_eq_lem_4 a ζ q i)) (Finset.mem_univ 1)
  by_cases hz : norm_le_lem w (complex_analytic_eq_lem_4 a ζ q) = 0
  · rw [hz] at h0 h1
    exact ⟨lt_of_le_of_lt h0 hM, lt_of_le_of_lt h1 hM⟩
  have hp : 0 < norm_le_lem w (complex_analytic_eq_lem_4 a ζ q) := lt_of_le_of_ne zero_le (Ne.symm hz)
  have hm := (div_lt_one₀ hp).mp h
  exact ⟨lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hm) hb,
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hm) hb⟩

theorem artin_galois_lt_lem_716 {F : Type} [Field F] (w : Valuation F Γ) {x : F} {M : Γ} (h : w x < M) :
    w (x ^ 8) < M ^ 8 := by
  rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)

theorem artin_galois_not_lem {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (hs : CoreArithmeticOneNs D a) (k : Fin 4)
    (h : ∀ j, j ≠ k → w (a j) < norm_le_lem w a) : False := by
  obtain ⟨linear_recurrence_eq_lem_476, -, core_arithmetic_exists_lem_758⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (a i))
  have h_le_hyp_568 : w (a linear_recurrence_eq_lem_476) = norm_le_lem w a := core_arithmetic_exists_lem_758.symm
  have hk : linear_recurrence_eq_lem_476 = k := by
    by_contra c; exact absurd h_le_hyp_568 (h linear_recurrence_eq_lem_476 c).ne
  subst hk
  have e := hs.eq
  have key : w (a linear_recurrence_eq_lem_476 ^ 8) < norm_le_lem w a ^ 8 := by
    fin_cases linear_recurrence_eq_lem_476 <;> dsimp only at h ⊢ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at h ⊢
    · have : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (artin_galois_lt_lem_716 w (h 1 (by decide)))
        (artin_galois_lt_lem_716 w (h 2 (by decide)))) (artin_galois_lt_lem_716           w (h 3 (by decide)))
    · have : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (artin_galois_lt_lem_716 w (h 0 (by decide)))
        (artin_galois_lt_lem_716 w (h 3 (by decide)))) (artin_galois_lt_lem_716           w (h 2 (by decide)))
    · have : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (artin_galois_lt_lem_716 w (h 0 (by decide)))
        (artin_galois_lt_lem_716 w (h 3 (by decide)))) (artin_galois_lt_lem_716           w (h 1 (by decide)))
    · have : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (artin_galois_lt_lem_716 w (h 1 (by decide)))
        (artin_galois_lt_lem_716 w (h 2 (by decide)))) (artin_galois_lt_lem_716           w (h 0 (by decide)))
  rw [map_pow] at key
  rw [h_le_hyp_568] at key
  exact lt_irrefl _ key

theorem artin_galois_eq_lem_1072 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (q q' : Fin 3 × Bool) (h : IsCoreArithmeticEqPred w (complex_analytic_eq_lem_4 a ζ q) < 1) (h' : IsCoreArithmeticEqPred w (complex_analytic_eq_lem_4 a ζ q') < 1) : q = q' := by
  have hw := artin_galois_eq_lem_9554 w ζ hζ
  obtain ⟨h0, h1⟩ := artin_galois_lt_lem_150 w a ζ hw hs.ne q h
  obtain ⟨h_deriv_hyp_28, h_eq_hyp_8490⟩ := artin_galois_lt_lem_150 w a ζ hw hs.ne q' h'
  clear h h'
  obtain ⟨k, s⟩ := q
  obtain ⟨k', s'⟩ := q'
  fin_cases k <;> cases s <;> fin_cases k' <;> cases s' <;>
    simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, hw] at h0 h1 h_deriv_hyp_28 h_eq_hyp_8490 <;>
    try rfl
  all_goals first
    | (exfalso; refine artin_galois_not_lem w a hs 0 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)
    | (exfalso; refine artin_galois_not_lem w a hs 1 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)
    | (exfalso; refine artin_galois_not_lem w a hs 2 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)
    | (exfalso; refine artin_galois_not_lem w a hs 3 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)

theorem artin_galois_eq_zero_lem_180 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (b : Fin 4 → F) : IsPolynomialRingsIffPred48 (norm_le_lem S.polynomial_rings_lt_lem_158 b) = 0 := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.polynomial_rings_lt_lem_158 (b i))
  show IsPolynomialRingsIffPred48 (Finset.univ.sup fun i => S.polynomial_rings_lt_lem_158 (b i)) = 0
  rw [hi]
  exact S.prop_fld_810 _

theorem artin_galois_eq_zero_lem_998 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (b : Fin 4 → F) (h0 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b ≠ 0) : IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b) = 0 := by
  have hN : norm_le_lem S.polynomial_rings_lt_lem_158 b ≠ 0 := by
    intro e; apply h0; unfold IsCoreArithmeticEqPred; rw [e, div_zero]
  have hM : max (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1)) ≠ 0 := by
    intro e; apply h0; unfold IsCoreArithmeticEqPred; rw [e, zero_div]
  have h_step_hyp_3734 : IsPolynomialRingsIffPred48 (max (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1))) = 0 := by
    rcases max_choice (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1)) with e | e <;> rw [e] <;> exact S.prop_fld_810 _
  unfold IsCoreArithmeticEqPred
  rw [div_eq_mul_inv, artin_galois_ne_zero_lem_252 hM (inv_ne_zero hN), polynomial_rings_eq_lem_1778 hN, h_step_hyp_3734, artin_galois_eq_zero_lem_180 S b]
  simp

theorem artin_galois_lt_lem_462 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (b : Fin 4 → F) (h : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b < 1) : IsCoreArithmeticEqPred (S.w d) b < 1 := by
  have hs : CoreArithmeticNs1194 (IsCoreArithmeticEqPred (S.w d) b) (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b) := artin_galois_eq_lem_10002 (fun g => artin_galois_prop_lem_598 S d g) b
  by_cases h0 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b = 0
  · rw [hs.1.mpr h0]; exact zero_lt_one
  have h1 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by simpa using S.prop_fld_810 1
  have hl := combinatorics_graph_lt_lem_342 h0 (artin_galois_eq_zero_lem_998 S b h0) h1 h
  exact artin_galois_lt_lem_916 hs.symm (CoreArithmeticNs1194.core_arithmetic_eq_lem_114 1) one_ne_zero hl

theorem artin_galois_eq_lem_10500 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a y e : Fin 4 → F) (φ : F) (k : Fin 4) :
    mvpolyPolyMvpolyDef D a (fun i => y i + φ * D (a i) + e i) k = mvpolyPolyMvpolyDef D a y k + mvpolyPolyMvpolyDef D a e k := by
  simp only [mvpolyPolyMvpolyDef, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem artin_galois_eq_lem_3594 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a e : Fin 4 → F) (k : Fin 4) :
    mvpolyPolyMvpolyDef D a e k = e (k.succAbove 2) * mvpoly_poly_coeff_ne_zero_lem D a (k.succAbove 0) (k.succAbove 1) -
      e (k.succAbove 1) * mvpoly_poly_coeff_ne_zero_lem D a (k.succAbove 0) (k.succAbove 2) +
      e (k.succAbove 0) * mvpoly_poly_coeff_ne_zero_lem D a (k.succAbove 1) (k.succAbove 2) := by
  simp only [mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem artin_galois_eq_lem_4840 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a e : Fin 4 → F) (c : Γ) (k : Fin 4)
    (he : ∀ i, w (e i) ≤ c * w (a i)) :
    w (mvpolyPolyMvpolyDef D a e k) ≤
      c * norm_le_lem w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) := by
  rw [artin_galois_eq_lem_3594]
  have hM : ∀ i s t, w (e i * mvpoly_poly_coeff_ne_zero_lem D a s t) ≤
      c * norm_le_lem w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) := by
    intro i s t
    rw [map_mul]
    exact mul_le_mul' ((he i).trans (mul_le_mul_right
      (Finset.le_sup (f := fun j => w (a j)) (Finset.mem_univ i)) c))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) (Finset.mem_univ (s, t)))
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hM _ _ _) (hM _ _ _)) (hM _ _ _)

theorem artin_galois_le_lem_3708 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (b : Fin 4 → F) (k : Fin 4) :
    S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D (S.δ d) b k - polynomial_rings_eq_lem D S.δ0 b k) ≤ S.polynomial_rings_lt_lem_158 8 * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b * norm_le_lem S.polynomial_rings_lt_lem_158 b ^ 3) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ i, S.polynomial_rings_lt_lem_158 (S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (b i) := by
    intro i
    have := hφ (b i)
    rwa [Nat.cast_ofNat] at this
  have hcol : (S.δ d ∘ b) = fun i => (S.δ0 ∘ b) i + φ * D (b i) +
      (S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) := by
    funext i; simp only [Function.comp]; ring
  have hdiff : polynomial_rings_eq_lem D (S.δ d) b k - polynomial_rings_eq_lem D S.δ0 b k =
      4 * mvpolyPolyMvpolyDef D b (fun i => S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) k := by
    unfold polynomial_rings_eq_lem; rw [hcol, artin_galois_eq_lem_10500]; ring
  have supp_coeff_le_of_mvpoly_poly_lem_80 := artin_galois_eq_lem_4840 D S.polynomial_rings_lt_lem_158 b (fun i => S.δ d (b i) - S.δ0 (b i) - φ * D (b i))
    (S.polynomial_rings_lt_lem_158 2) k hφ'
  have h_dvd_hyp_98 : S.polynomial_rings_lt_lem_158 8 = S.polynomial_rings_lt_lem_158 4 * S.polynomial_rings_lt_lem_158 2 := by rw [← map_mul]; norm_num
  rw [hdiff, map_mul, h_dvd_hyp_98, mul_assoc]
  refine mul_le_mul_right (supp_coeff_le_of_mvpoly_poly_lem_80.trans ?_) _
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  by_cases h0 : norm_le_lem S.polynomial_rings_lt_lem_158 b = 0
  · simp [h0]
  · apply le_of_eq
    unfold tensor_liouville_eq_lem
    rw [show norm_le_lem S.polynomial_rings_lt_lem_158 b ^ 3 = norm_le_lem S.polynomial_rings_lt_lem_158 b ^ 2 * norm_le_lem S.polynomial_rings_lt_lem_158 b from pow_succ _ 2, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 h0), mul_comm]

theorem artin_galois_eq_lem_7352 {ι : Type*} (s : Finset ι) (f g : ι → Γ) {c : Γ} (hc : c ≠ 0)
    (h : ∀ i ∈ s, matrixLinearDef_900 (max (f i) c) = matrixLinearDef_900 (max (g i) c)) :
    matrixLinearDef_900 (max (s.sup f) c) = matrixLinearDef_900 (max (s.sup g) c) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons i s hi ih =>
    rw [Finset.sup_cons, Finset.sup_cons]
    have e : ∀ x y : Γ, max (x ⊔ y) c = max (max x c) (max y c) := fun x y =>
      sup_sup_distrib_right x y c
    have n : ∀ x : Γ, max x c ≠ 0 := fun x m => hc (artin_galois_iff_lem_12.mp m).2
    rw [e, e, abs_ne_zero_lem_110 (n _) (n _), abs_ne_zero_lem_110 (n _) (n _), h i (Finset.mem_cons_self i s),
      ih fun j hj => h j (Finset.mem_cons_of_mem hj)]

theorem artin_galois_eq_lem_6614 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (δ δ' : F → F) (b : Fin 4 → F) {c : Γ} (hc : c ≠ 0)
    (h : ∀ k, matrixLinearDef_900 (max (derivDef_100 D w δ (coreArithmeticDef_182 k b)) c) = matrixLinearDef_900 (max (derivDef_100 D w' δ' (coreArithmeticDef_182 k b)) c)) :
    matrixLinearDef_900 (max (coreArithmeticDef_458 D w δ b) c) = matrixLinearDef_900 (max (coreArithmeticDef_458 D w' δ' b) c) :=
  artin_galois_eq_lem_7352 _ _ _ hc fun k _ => h k

theorem artin_galois_eq_zero_lem_242 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) : IsPolynomialRingsIffPred48 (norm_le_lem S.polynomial_rings_lt_lem_158 c) = 0 := by
  obtain ⟨j, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => S.polynomial_rings_lt_lem_158 (c i)
  unfold norm_le_lem; rw [e]; exact S.prop_fld_810 _

theorem artin_galois_eq_lem_8270 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : Fin 4 → F) (i : Fin 4)
    (h : S.w d (c i) = norm_le_lem (S.w d) c) : S.polynomial_rings_lt_lem_158 (c i) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by
  have hs := artin_galois_eq_lem_462 (artin_galois_prop_lem_598 S d) c
  by_cases h0 : c i = 0
  · have e : norm_le_lem (S.w d) c = 0 := by rw [← h, h0, map_zero]
    rw [h0, map_zero, hs.1.mp e]
  have n0 : S.polynomial_rings_lt_lem_158 (c i) ≠ 0 := (map_ne_zero _).mpr h0
  have h_ne_zero_hyp_724 : norm_le_lem S.polynomial_rings_lt_lem_158 c ≠ 0 := fun e =>
    n0 (le_antisymm (e ▸ Finset.le_sup (f := fun j => S.polynomial_rings_lt_lem_158 (c j)) (Finset.mem_univ i)) zero_le)
  refine core_arithmetic_eq_lem_5866 n0 h_ne_zero_hyp_724 ?_ ?_
  · rw [← S.size d, h]; exact hs.2
  · rw [S.prop_fld_810, artin_galois_eq_zero_lem_242]

theorem artin_galois_eq_lem_8072 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (r c : Γ)
    (h : r * v (x - y) ≤ c) : max (r * v x) c = max (r * v y) c := by
  have key : ∀ x y : F, r * v (x - y) ≤ c → max (r * v x) c ≤ max (r * v y) c := by
    intro x y h
    refine max_le ?_ (le_max_right _ _)
    have core_arithmetic_eq_lem_15176 : v x ≤ max (v y) (v (x - y)) := by
      have e : x = y + (x - y) := by ring
      calc v x = v (y + (x - y)) := by rw [← e]
        _ ≤ max (v y) (v (x - y)) := v.map_add _ _
    rcases le_total (v y) (v (x - y)) with m | m
    · rw [max_eq_right m] at core_arithmetic_eq_lem_15176
      exact (mul_le_mul_right core_arithmetic_eq_lem_15176 r).trans (h.trans (le_max_right _ _))
    · rw [max_eq_left m] at core_arithmetic_eq_lem_15176
      exact (mul_le_mul_right core_arithmetic_eq_lem_15176 r).trans (le_max_left _ _)
  refine le_antisymm (key x y h) (key y x ?_)
  rwa [← Valuation.map_neg, neg_sub]

theorem artin_galois_eq_lem_2070 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (r c : Γ)
    (h : v (x - y) < v y) : max (r * v x) c = max (r * v y) c := by
  rw [Valuation.map_eq_of_sub_lt v h]

theorem artin_galois_eq_lem_8664 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ) (h_step_hyp_28894 schemesCurvesDef_408 : F)
    (h : norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 (h_step_hyp_28894 - schemesCurvesDef_408) ≤ x0) :
    matrixLinearDef_900 (max (norm_le_lem (S.w d) c * S.w d h_step_hyp_28894) x0) = matrixLinearDef_900 (max (norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 schemesCurvesDef_408) x0) := by
  rw [artin_galois_eq_lem_5390 ((artin_galois_eq_lem_462 (artin_galois_prop_lem_598 S d) c).mul (artin_galois_prop_lem_598 S d h_step_hyp_28894)),
    artin_galois_eq_lem_8072 S.polynomial_rings_lt_lem_158 h_step_hyp_28894 schemesCurvesDef_408 _ x0 h]

theorem artin_galois_prop_lem_936 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ)
    (t0 : S.w d (c 0) = norm_le_lem (S.w d) c ↔ S.polynomial_rings_lt_lem_158 (c 0) = norm_le_lem S.polynomial_rings_lt_lem_158 c)
    (t2 : S.w d (c 2) = norm_le_lem (S.w d) c ↔ S.polynomial_rings_lt_lem_158 (c 2) = norm_le_lem S.polynomial_rings_lt_lem_158 c)
    (hA : S.polynomial_rings_lt_lem_158 (c 0) = norm_le_lem S.polynomial_rings_lt_lem_158 c → norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 (coreArithmeticDef_394 D (S.δ d) c - coreArithmeticDef_394 D S.δ0 c) ≤ x0)
    (hB : S.polynomial_rings_lt_lem_158 (c 2) = norm_le_lem S.polynomial_rings_lt_lem_158 c →
      norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 (coreArithmeticDef_1270 D (S.δ d) c - coreArithmeticDef_1270 D S.δ0 c) ≤ x0)
    (hB' : S.polynomial_rings_lt_lem_158 (c 0) ≠ norm_le_lem S.polynomial_rings_lt_lem_158 c → S.polynomial_rings_lt_lem_158 (c 2) ≠ norm_le_lem S.polynomial_rings_lt_lem_158 c →
      norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 (coreArithmeticDef_1270 D (S.δ d) ![c 0, c 2, c 1, c 3] -
      coreArithmeticDef_1270 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0) :
    matrixLinearDef_900 (max (derivDef_100 D (S.w d) (S.δ d) c) x0) = matrixLinearDef_900 (max (derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 c) x0) := by
  unfold derivDef_100
  by_cases e0 : S.polynomial_rings_lt_lem_158 (c 0) = norm_le_lem S.polynomial_rings_lt_lem_158 c
  · rw [if_pos e0, if_pos (t0.mpr e0)]; exact artin_galois_eq_lem_8664 S d c x0 _ _ (hA e0)
  rw [if_neg e0, if_neg (mt t0.mp e0)]
  by_cases e2 : S.polynomial_rings_lt_lem_158 (c 2) = norm_le_lem S.polynomial_rings_lt_lem_158 c
  · rw [if_pos e2, if_pos (t2.mpr e2)]; exact artin_galois_eq_lem_8664 S d c x0 _ _ (hB e2)
  rw [if_neg e2, if_neg (mt t2.mp e2)]
  exact artin_galois_eq_lem_8664 S d c x0 _ _ (hB' e0 e2)

theorem abs_eq_lem_756 (x y n : Γ) : max (x * n) (y * n) = max x y * n := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_left h n)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_left h n)]

theorem artin_galois_eq_lem_4656 {F : Type} [Field F] (x y : F) :
    x ^ 2 - y ^ 2 = (x - y) * ((x - y) + 2 * y) := by ring

theorem artin_galois_le_lem_2548 {F : Type} [Field F] (v : Valuation F Γ) (u m : F) (E M n : Γ)
    (hu : v u ≤ E * n ^ 3) (hm : v m = M * n ^ 3) :
    v (u * (u + 2 * m)) ≤ E * max E (v 2 * M) * (n ^ 3 * n ^ 3) := by
  have h2 : v (u + 2 * m) ≤ max E (v 2 * M) * n ^ 3 := by
    refine (v.map_add _ _).trans ?_
    rw [map_mul, hm, ← abs_eq_lem_756, ← mul_assoc]
    exact max_le_max hu le_rfl
  rw [map_mul]
  calc v u * v (u + 2 * m) ≤ (E * n ^ 3) * (max E (v 2 * M) * n ^ 3) :=
        mul_le_mul' hu h2
    _ = E * max E (v 2 * M) * (n ^ 3 * n ^ 3) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]

theorem artin_galois_le_lem_2444 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : Fin 4 → F) (h0 : S.polynomial_rings_lt_lem_158 (c 0) = norm_le_lem S.polynomial_rings_lt_lem_158 c) :
    norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 (coreArithmeticDef_394 D (S.δ d) c - coreArithmeticDef_394 D S.δ0 c) ≤
      S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * max (S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) (S.polynomial_rings_lt_lem_158 2 * mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 0) := by
  by_cases hn : norm_le_lem S.polynomial_rings_lt_lem_158 c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : coreArithmeticDef_394 D (S.δ d) c - coreArithmeticDef_394 D S.δ0 c =
      (polynomial_rings_eq_lem D (S.δ d) c 0 - polynomial_rings_eq_lem D S.δ0 c 0) *
        ((polynomial_rings_eq_lem D (S.δ d) c 0 - polynomial_rings_eq_lem D S.δ0 c 0) + 2 * polynomial_rings_eq_lem D S.δ0 c 0) / c 0 ^ 7 := by
    unfold coreArithmeticDef_394; rw [← artin_galois_eq_lem_4656]; ring
  have hm : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 c 0) = mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 0 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 := by
    unfold mvpolyPolySumDef_62; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
  have hu : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D (S.δ d) c 0 - polynomial_rings_eq_lem D S.δ0 c 0) ≤
      S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 := by
    rw [mul_assoc]; exact artin_galois_le_lem_3708 S d c 0
  have hp := artin_galois_le_lem_2548 S.polynomial_rings_lt_lem_158 _ _ _ _ _ hu hm
  rw [e, map_div₀, map_pow, h0]
  have hpos : (0 : Γ) < norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  calc norm_le_lem S.polynomial_rings_lt_lem_158 c * (S.polynomial_rings_lt_lem_158 ((polynomial_rings_eq_lem D (S.δ d) c 0 - polynomial_rings_eq_lem D S.δ0 c 0) *
        ((polynomial_rings_eq_lem D (S.δ d) c 0 - polynomial_rings_eq_lem D S.δ0 c 0) + 2 * polynomial_rings_eq_lem D S.δ0 c 0)) / norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 7)
      ≤ norm_le_lem S.polynomial_rings_lt_lem_158 c * (S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c *
          max (S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) (S.polynomial_rings_lt_lem_158 2 * mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 0) *
          (norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3) / norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 7) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right hp (le_of_lt hpos)
    _ = _ := by
        have h_eq_hyp_5750 : norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 7 = norm_le_lem S.polynomial_rings_lt_lem_158 c * (norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3) := by
          rw [← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), h_eq_hyp_5750]
        ac_rfl

theorem artin_galois_le_lem_2432 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : Fin 4 → F) (h2 : S.polynomial_rings_lt_lem_158 (c 2) = norm_le_lem S.polynomial_rings_lt_lem_158 c) :
    norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 (coreArithmeticDef_1270 D (S.δ d) c - coreArithmeticDef_1270 D S.δ0 c) ≤
      S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * max (S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) (S.polynomial_rings_lt_lem_158 2 * mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2) := by
  by_cases hn : norm_le_lem S.polynomial_rings_lt_lem_158 c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : coreArithmeticDef_1270 D (S.δ d) c - coreArithmeticDef_1270 D S.δ0 c = c 0 ^ 7 *
      ((polynomial_rings_eq_lem D (S.δ d) c 2 - polynomial_rings_eq_lem D S.δ0 c 2) *
        ((polynomial_rings_eq_lem D (S.δ d) c 2 - polynomial_rings_eq_lem D S.δ0 c 2) + 2 * polynomial_rings_eq_lem D S.δ0 c 2)) / c 2 ^ 14 := by
    unfold coreArithmeticDef_1270; rw [← artin_galois_eq_lem_4656]; ring
  have hm : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 c 2) = mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 := by
    unfold mvpolyPolySumDef_62; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
  have hu : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D (S.δ d) c 2 - polynomial_rings_eq_lem D S.δ0 c 2) ≤
      S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 := by
    rw [mul_assoc]; exact artin_galois_le_lem_3708 S d c 2
  have hp := artin_galois_le_lem_2548 S.polynomial_rings_lt_lem_158 _ _ _ _ _ hu hm
  have h0 : S.polynomial_rings_lt_lem_158 (c 0) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 c :=
    Finset.le_sup (f := fun j => S.polynomial_rings_lt_lem_158 (c j)) (Finset.mem_univ 0)
  rw [e, map_div₀, map_mul, map_pow, map_pow, h2]
  have hpos : (0 : Γ) < norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 14 := pow_pos (zero_lt_iff.mpr hn) 14
  calc norm_le_lem S.polynomial_rings_lt_lem_158 c * (S.polynomial_rings_lt_lem_158 (c 0) ^ 7 * S.polynomial_rings_lt_lem_158 ((polynomial_rings_eq_lem D (S.δ d) c 2 - polynomial_rings_eq_lem D S.δ0 c 2) *
        ((polynomial_rings_eq_lem D (S.δ d) c 2 - polynomial_rings_eq_lem D S.δ0 c 2) + 2 * polynomial_rings_eq_lem D S.δ0 c 2)) / norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 14)
      ≤ norm_le_lem S.polynomial_rings_lt_lem_158 c * (norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 7 * (S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c *
          max (S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) (S.polynomial_rings_lt_lem_158 2 * mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2) *
          (norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3)) / norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 14) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right (mul_le_mul' (pow_le_pow_left₀ zero_le h0 7) hp)
          (le_of_lt hpos)
    _ = _ := by
        have h_le_hyp_2366 : norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 14 =
            norm_le_lem S.polynomial_rings_lt_lem_158 c * (norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 7 * (norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3)) := by
          rw [← pow_add, ← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), h_le_hyp_2366]
        ac_rfl

theorem artin_galois_eq_lem_1224 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
  simp [Fin.univ_succ, Finset.sup_insert]


theorem artin_galois_eq_lem_9248 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    norm_le_lem w (coreArithmeticDef_182 k c) = norm_le_lem w c := by
  fin_cases k <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170, norm_le_lem, artin_galois_eq_lem_1224] <;> ac_rfl


theorem artin_galois_exists_lem_472 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k : Fin 4) (hk : w (a k) = norm_le_lem w a) :
    ∃ j, j ≠ k ∧ w (a j) = norm_le_lem w a := by
  by_contra hc
  push Not at hc
  have lt : ∀ j, j ≠ k → w (a j ^ 8) < norm_le_lem w a ^ 8 := fun j hj => by
    rw [map_pow]
    exact pow_lt_pow_left₀ (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (a i))
      (Finset.mem_univ j)) (hc j hj)) zero_le (by norm_num)
  have top : w (a k ^ 8) = norm_le_lem w a ^ 8 := by rw [map_pow, hk]
  have key : ∀ x y t : F, w x < norm_le_lem w a ^ 8 → w y < norm_le_lem w a ^ 8 → w t < norm_le_lem w a ^ 8 →
      w (x + y - t) < norm_le_lem w a ^ 8 := fun x y t hx hy ht =>
    (w.map_sub _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt hx hy)) ht)
  have h_step_hyp_56432 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases h_step_hyp_56432 with rfl | rfl | rfl | rfl
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 3 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 2 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 1 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 0 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this


theorem artin_galois_eq_lem_300 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k l : Fin 4) (artin_galois_exists_lem_838 : k ≠ l)
    (hs : ∀ m, m ≠ k → m ≠ l → w (a m) < norm_le_lem w a) :
    w (a k) = norm_le_lem w a ∧ w (a l) = norm_le_lem w a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (a i))
  have ht' : w (a t) = norm_le_lem w a := ht.symm
  obtain ⟨t', htt', ht''⟩ := artin_galois_exists_lem_472 w a heq t ht'
  have mem : ∀ m, w (a m) = norm_le_lem w a → m = k ∨ m = l := fun m hm => by
    by_contra hc
    push Not at hc
    exact (hs m hc.1 hc.2).ne hm
  rcases mem t ht' with rfl | rfl <;> rcases mem t' ht'' with rfl | rfl
  · exact absurd rfl htt'
  · exact ⟨ht', ht''⟩
  · exact ⟨ht'', ht'⟩
  · exact absurd rfl htt'


theorem artin_galois_lt_lem_808 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (h : IsCoreArithmeticEqPred w b < 1) : w (b 0) < norm_le_lem w b ∧ w (b 1) < norm_le_lem w b := by
  have h0 : 0 < norm_le_lem w b := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  rw [IsCoreArithmeticEqPred, div_lt_one₀ h0] at h
  exact max_lt_iff.mp h


theorem artin_galois_iff_lem_562 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hb : c 0 ≠ 0) (h : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c < 1)
    (j : Fin 4) : S.w d (c j) = norm_le_lem (S.w d) c ↔ S.polynomial_rings_lt_lem_158 (c j) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by
  have cls : ∀ v : Valuation F Γ, IsCoreArithmeticEqPred v c < 1 →
      v (c 0) < norm_le_lem v c ∧ v (c 1) < norm_le_lem v c ∧ v (c 2) = norm_le_lem v c ∧ v (c 3) = norm_le_lem v c := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨convexMeasureDef_642, l1⟩ := artin_galois_lt_lem_808 v c hb core_arithmetic_eq_lem_15176
    obtain ⟨e2, matrix_linear_eq_lem_9940⟩ := artin_galois_eq_lem_300 v c heq 2 3 (by decide) fun m h2 h3 => by
      fin_cases m
      · exact convexMeasureDef_642
      · exact l1
      · exact absurd rfl h2
      · exact absurd rfl h3
    exact ⟨convexMeasureDef_642, l1, e2, matrix_linear_eq_lem_9940⟩
  obtain ⟨a0, a1, a2, a3⟩ := cls _ (artin_galois_lt_lem_462 S d c h)
  obtain ⟨matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := cls _ h
  fin_cases j
  · exact ⟨fun e => absurd e a0.ne, fun e => absurd e matrix_linear_eq_lem_4104.ne⟩
  · exact ⟨fun e => absurd e a1.ne, fun e => absurd e mvpoly_poly_eq_lem_1986.ne⟩
  · exact ⟨fun _ => polynomial_rings_eq_lem_4406, fun _ => a2⟩
  · exact ⟨fun _ => polynomial_rings_eq_lem_3516, fun _ => a3⟩

theorem artin_galois_iff_lem_802 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hb : c 0 ≠ 0) (h : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c < 1)
    (k i : Fin 4) :
    S.w d (coreArithmeticDef_182 k c i) = norm_le_lem (S.w d) (coreArithmeticDef_182 k c) ↔ S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k c i) = norm_le_lem S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k c) := by
  rw [artin_galois_eq_lem_9248, artin_galois_eq_lem_9248]
  have key := artin_galois_iff_lem_562 S d c heq hb h
  fin_cases k <;> fin_cases i <;>
    first | exact key 0 | exact key 1 | exact key 2 | exact key 3

theorem artin_galois_eq_lem_2686 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a y e : Fin 4 → F) (φ : F) (k : Fin 4) :
    mvpolyPolyMvpolyDef D a (fun i => y i + φ * D (a i) + e i) k = mvpolyPolyMvpolyDef D a y k + mvpolyPolyMvpolyDef D a e k := by
  simp only [mvpolyPolyMvpolyDef, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem artin_galois_eq_lem_7840 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a e : Fin 4 → F) (k : Fin 4) :
    mvpolyPolyMvpolyDef D a e k = e (k.succAbove 2) * mvpoly_poly_coeff_ne_zero_lem D a (k.succAbove 0) (k.succAbove 1) -
      e (k.succAbove 1) * mvpoly_poly_coeff_ne_zero_lem D a (k.succAbove 0) (k.succAbove 2) +
      e (k.succAbove 0) * mvpoly_poly_coeff_ne_zero_lem D a (k.succAbove 1) (k.succAbove 2) := by
  simp only [mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem artin_galois_le_lem_1168 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (b : Fin 4 → F) (k : Fin 4) :
    S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D (S.δ d) b k - polynomial_rings_eq_lem D S.δ0 b k) ≤ S.polynomial_rings_lt_lem_158 8 * max (max
      (S.polynomial_rings_lt_lem_158 (b (k.succAbove 2)) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b (k.succAbove 0) (k.succAbove 1)))
      (S.polynomial_rings_lt_lem_158 (b (k.succAbove 1)) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b (k.succAbove 0) (k.succAbove 2))))
      (S.polynomial_rings_lt_lem_158 (b (k.succAbove 0)) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b (k.succAbove 1) (k.succAbove 2))) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  set e : Fin 4 → F := fun i => S.δ d (b i) - S.δ0 (b i) - φ * D (b i) with he
  have hφ' : ∀ i, S.polynomial_rings_lt_lem_158 (e i) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (b i) := by
    intro i
    have := hφ (b i)
    rwa [Nat.cast_ofNat] at this
  have hcol : (S.δ d ∘ b) = fun i => (S.δ0 ∘ b) i + φ * D (b i) + e i := by
    funext i; simp only [Function.comp, he]; ring
  have hdiff : polynomial_rings_eq_lem D (S.δ d) b k - polynomial_rings_eq_lem D S.δ0 b k = 4 * mvpolyPolyMvpolyDef D b e k := by
    unfold polynomial_rings_eq_lem; rw [hcol, artin_galois_eq_lem_2686]; ring
  have term : ∀ i s t, S.polynomial_rings_lt_lem_158 (e i * mvpoly_poly_coeff_ne_zero_lem D b s t) ≤
      S.polynomial_rings_lt_lem_158 2 * (S.polynomial_rings_lt_lem_158 (b i) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b s t)) := by
    intro i s t
    rw [map_mul, ← mul_assoc]
    exact mul_le_mul_left (hφ' i) _
  rw [hdiff, map_mul, artin_galois_eq_lem_7840]
  have h_dvd_hyp_98 : S.polynomial_rings_lt_lem_158 8 = S.polynomial_rings_lt_lem_158 4 * S.polynomial_rings_lt_lem_158 2 := by rw [← map_mul]; norm_num
  rw [h_dvd_hyp_98, mul_assoc]
  refine mul_le_mul_right ?_ _
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · exact (term _ _ _).trans (mul_le_mul_right ((le_max_left _ _).trans (le_max_left _ _)) _)
  · exact (term _ _ _).trans (mul_le_mul_right ((le_max_right _ _).trans (le_max_left _ _)) _)
  · exact (term _ _ _).trans (mul_le_mul_right (le_max_right _ _) _)

namespace ArtinGaloisNs754

theorem artin_galois_eq_lem_3170 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ)
    (h_step_hyp_28894 schemesCurvesDef_408 : F) (h : norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 (h_step_hyp_28894 - schemesCurvesDef_408) ≤ x0 ∨ S.polynomial_rings_lt_lem_158 (h_step_hyp_28894 - schemesCurvesDef_408) < S.polynomial_rings_lt_lem_158 schemesCurvesDef_408) :
    matrixLinearDef_900 (max (norm_le_lem (S.w d) c * S.w d h_step_hyp_28894) x0) = matrixLinearDef_900 (max (norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 schemesCurvesDef_408) x0) := by
  rw [artin_galois_eq_lem_5390 ((artin_galois_eq_lem_462 (artin_galois_prop_lem_598 S d) c).mul (artin_galois_prop_lem_598 S d h_step_hyp_28894))]
  rcases h with h | h
  · rw [artin_galois_eq_lem_8072 S.polynomial_rings_lt_lem_158 h_step_hyp_28894 schemesCurvesDef_408 _ x0 h]
  · rw [artin_galois_eq_lem_2070 S.polynomial_rings_lt_lem_158 h_step_hyp_28894 schemesCurvesDef_408 _ x0 h]

theorem artin_galois_prop_lem_2404 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (x0 : Γ)
    (hA : S.polynomial_rings_lt_lem_158 (c 0) = norm_le_lem S.polynomial_rings_lt_lem_158 c →
      norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 (coreArithmeticDef_394 D (S.δ d) c - coreArithmeticDef_394 D S.δ0 c) ≤ x0 ∨
        S.polynomial_rings_lt_lem_158 (coreArithmeticDef_394 D (S.δ d) c - coreArithmeticDef_394 D S.δ0 c) < S.polynomial_rings_lt_lem_158 (coreArithmeticDef_394 D S.δ0 c))
    (hB : S.polynomial_rings_lt_lem_158 (c 2) = norm_le_lem S.polynomial_rings_lt_lem_158 c →
      norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 (coreArithmeticDef_1270 D (S.δ d) c - coreArithmeticDef_1270 D S.δ0 c) ≤ x0 ∨
        S.polynomial_rings_lt_lem_158 (coreArithmeticDef_1270 D (S.δ d) c - coreArithmeticDef_1270 D S.δ0 c) < S.polynomial_rings_lt_lem_158 (coreArithmeticDef_1270 D S.δ0 c))
    (hB' : S.polynomial_rings_lt_lem_158 (c 1) = norm_le_lem S.polynomial_rings_lt_lem_158 c → S.polynomial_rings_lt_lem_158 (c 3) = norm_le_lem S.polynomial_rings_lt_lem_158 c →
      norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 (coreArithmeticDef_1270 D (S.δ d) ![c 0, c 2, c 1, c 3] -
          coreArithmeticDef_1270 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0 ∨
        S.polynomial_rings_lt_lem_158 (coreArithmeticDef_1270 D (S.δ d) ![c 0, c 2, c 1, c 3] - coreArithmeticDef_1270 D S.δ0 ![c 0, c 2, c 1, c 3]) <
          S.polynomial_rings_lt_lem_158 (coreArithmeticDef_1270 D S.δ0 ![c 0, c 2, c 1, c 3]))
    (h_eq_hyp_5200 : S.polynomial_rings_lt_lem_158 (c 0) = norm_le_lem S.polynomial_rings_lt_lem_158 c → S.polynomial_rings_lt_lem_158 (c 2) = norm_le_lem S.polynomial_rings_lt_lem_158 c →
      norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 (coreArithmeticDef_394 D S.δ0 c - coreArithmeticDef_1270 D S.δ0 c) ≤ x0)
    (h_step_hyp_33218 : S.polynomial_rings_lt_lem_158 (c 0) = norm_le_lem S.polynomial_rings_lt_lem_158 c → S.polynomial_rings_lt_lem_158 (c 1) = norm_le_lem S.polynomial_rings_lt_lem_158 c → S.polynomial_rings_lt_lem_158 (c 3) = norm_le_lem S.polynomial_rings_lt_lem_158 c →
      norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 (coreArithmeticDef_394 D S.δ0 c - coreArithmeticDef_1270 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0)
    (h_step_hyp_48156 : S.polynomial_rings_lt_lem_158 (c 0) < norm_le_lem S.polynomial_rings_lt_lem_158 c → S.polynomial_rings_lt_lem_158 (c 1) = norm_le_lem S.polynomial_rings_lt_lem_158 c → S.polynomial_rings_lt_lem_158 (c 2) = norm_le_lem S.polynomial_rings_lt_lem_158 c →
      S.polynomial_rings_lt_lem_158 (c 3) = norm_le_lem S.polynomial_rings_lt_lem_158 c →
      norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 (coreArithmeticDef_1270 D S.δ0 c - coreArithmeticDef_1270 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0) :
    matrixLinearDef_900 (max (derivDef_100 D (S.w d) (S.δ d) c) x0) = matrixLinearDef_900 (max (derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 c) x0) := by
  have matrix_linear_mem_lem_1976 : ∀ v : Valuation F Γ, ∀ i, v (c i) ≤ norm_le_lem v c := fun v i =>
    Finset.le_sup (f := fun j => v (c j)) (Finset.mem_univ i)
  unfold derivDef_100
  by_cases d0 : S.w d (c 0) = norm_le_lem (S.w d) c
  · have a0 := artin_galois_eq_lem_8270 S d c 0 d0
    rw [if_pos d0, if_pos a0]
    exact artin_galois_eq_lem_3170 S d c x0 _ _ (hA a0)
  rw [if_neg d0]
  by_cases d2 : S.w d (c 2) = norm_le_lem (S.w d) c
  · have a2 := artin_galois_eq_lem_8270 S d c 2 d2
    rw [if_pos d2, artin_galois_eq_lem_3170 S d c x0 _ _ (hB a2)]
    by_cases a0 : S.polynomial_rings_lt_lem_158 (c 0) = norm_le_lem S.polynomial_rings_lt_lem_158 c
    · rw [if_pos a0, artin_galois_eq_lem_8072 S.polynomial_rings_lt_lem_158 _ _ _ x0 (h_eq_hyp_5200 a0 a2)]
    · rw [if_neg a0, if_pos a2]
  rw [if_neg d2]
  obtain ⟨d1, d3⟩ := artin_galois_eq_lem_300 (S.w d) c heq 1 3 (by decide) fun m h1 h3 => by
    fin_cases m
    · exact lt_of_le_of_ne (matrix_linear_mem_lem_1976 _ 0) d0
    · exact absurd rfl h1
    · exact lt_of_le_of_ne (matrix_linear_mem_lem_1976 _ 2) d2
    · exact absurd rfl h3
  have a1 := artin_galois_eq_lem_8270 S d c 1 d1
  have a3 := artin_galois_eq_lem_8270 S d c 3 d3
  rw [artin_galois_eq_lem_3170 S d c x0 _ _ (hB' a1 a3)]
  by_cases a0 : S.polynomial_rings_lt_lem_158 (c 0) = norm_le_lem S.polynomial_rings_lt_lem_158 c
  · rw [if_pos a0, artin_galois_eq_lem_8072 S.polynomial_rings_lt_lem_158 _ _ _ x0 (h_step_hyp_33218 a0 a1 a3)]
  rw [if_neg a0]
  by_cases a2 : S.polynomial_rings_lt_lem_158 (c 2) = norm_le_lem S.polynomial_rings_lt_lem_158 c
  · rw [if_pos a2,
      artin_galois_eq_lem_8072 S.polynomial_rings_lt_lem_158 _ _ _ x0 (h_step_hyp_48156 (lt_of_le_of_ne (matrix_linear_mem_lem_1976 _ 0) a0) a1 a2 a3)]
  rw [if_neg a2]

theorem artin_galois_eq_of_surj_lem_28 {ι : Type*} [Fintype ι] (σ : ι → ι) (hσ : Function.Surjective σ)
    (f : ι → Γ) : Finset.univ.sup (fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun j _ => ?_
    obtain ⟨i, rfl⟩ := hσ j
    exact Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ i)

theorem artin_galois_eq_of_surj_lem_26 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : Function.Surjective σ) :
    norm_le_lem w (c ∘ σ) = norm_le_lem w c ∧ tensor_liouville_eq_lem D w (c ∘ σ) = tensor_liouville_eq_lem D w c := by
  have h1 : norm_le_lem w (c ∘ σ) = norm_le_lem w c :=
    artin_galois_eq_of_surj_lem_28 σ hσ (fun i => w (c i))
  refine ⟨h1, ?_⟩
  unfold tensor_liouville_eq_lem
  rw [h1]
  congr 1
  have hs : Function.Surjective (fun q : Fin 4 × Fin 4 => (σ q.1, σ q.2)) := by
    intro q
    obtain ⟨i, hi⟩ := hσ q.1
    obtain ⟨j, hj⟩ := hσ q.2
    exact ⟨(i, j), by simp [hi, hj]⟩
  exact artin_galois_eq_of_surj_lem_28 _ hs (fun q => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))

theorem artin_galois_eq_of_surj_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Surjective σ)
    (hm : ∀ k, w (polynomial_rings_eq_lem D δ (c ∘ σ) k) = w (polynomial_rings_eq_lem D δ c (σ k))) :
    matrix_linear_ne_zero_lem_760 D w δ (c ∘ σ) = matrix_linear_ne_zero_lem_760 D w δ c := by
  unfold matrix_linear_ne_zero_lem_760
  have h1 := (artin_galois_eq_of_surj_lem_26 D w c σ hσ).1
  have : mvpolyPolySumDef_62 D w δ (c ∘ σ) = fun k => mvpolyPolySumDef_62 D w δ c (σ k) := by
    funext k
    simp only [mvpolyPolySumDef_62, h1, hm]
  rw [this]
  exact artin_galois_eq_of_surj_lem_28 σ hσ (mvpolyPolySumDef_62 D w δ c)

theorem artin_galois_eq_lem_5002 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : x = y ∨ x = -y) : w x = w y := by
  rcases h with h | h
  · rw [h]
  · rw [h, Valuation.map_neg]

theorem artin_galois_eq_lem_10532 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (σ : Fin 4 → Fin 4)
    (hσ : σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3])
    (k : Fin 4) : w (polynomial_rings_eq_lem D δ (c ∘ σ) k) = w (polynomial_rings_eq_lem D δ c (σ k)) := by
  apply artin_galois_eq_lem_5002
  apply mul_self_eq_mul_self_iff.1
  rcases hσ with rfl | rfl | rfl | rfl <;> fin_cases k <;>
    simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, Function.comp,
      -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
    ring1

theorem artin_galois_eq_lem_9580 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    polynomial_rings_eq_lem D δ ![c 0, c 2, c 1, c 3] 0 = -polynomial_rings_eq_lem D δ c 0 := by
  simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, Function.comp]
  ring
theorem artin_galois_eq_lem_702 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    (∀ k, norm_le_lem w (coreArithmeticDef_182 k c) = norm_le_lem w c ∧ tensor_liouville_eq_lem D w (coreArithmeticDef_182 k c) = tensor_liouville_eq_lem D w c ∧
      matrix_linear_ne_zero_lem_760 D w δ (coreArithmeticDef_182 k c) = matrix_linear_ne_zero_lem_760 D w δ c) ∧
    norm_le_lem w ![c 0, c 2, c 1, c 3] = norm_le_lem w c ∧ tensor_liouville_eq_lem D w ![c 0, c 2, c 1, c 3] = tensor_liouville_eq_lem D w c ∧
      matrix_linear_ne_zero_lem_760 D w δ ![c 0, c 2, c 1, c 3] = matrix_linear_ne_zero_lem_760 D w δ c ∧ coreArithmeticDef_394 D δ ![c 0, c 2, c 1, c 3] = coreArithmeticDef_394 D δ c := by
  have hK : ∀ k : Fin 4, ∃ σ : Fin 4 → Fin 4, coreArithmeticDef_182 k c = c ∘ σ ∧
      (σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3]) ∨
      coreArithmeticDef_182 k c = c := by
    intro k
    fin_cases k
    · exact ⟨id, Or.inr rfl⟩
    · exact ⟨![1, 0, 3, 2], Or.inl ⟨by funext i; fin_cases i <;> rfl, Or.inl rfl⟩⟩
    · exact ⟨![2, 3, 0, 1], Or.inl ⟨by funext i; fin_cases i <;> rfl, Or.inr (Or.inl rfl)⟩⟩
    · exact ⟨![3, 2, 1, 0], Or.inl ⟨by funext i; fin_cases i <;> rfl,
        Or.inr (Or.inr (Or.inl rfl))⟩⟩
  have hsurj : ∀ σ : Fin 4 → Fin 4,
      (σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3]) →
      Function.Surjective σ := by
    intro σ hσ
    rcases hσ with rfl | rfl | rfl | rfl <;> decide
  have core_arithmetic_eq_lem_7230 : ∀ σ : Fin 4 → Fin 4,
      (σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3]) →
      norm_le_lem w (c ∘ σ) = norm_le_lem w c ∧ tensor_liouville_eq_lem D w (c ∘ σ) = tensor_liouville_eq_lem D w c ∧ matrix_linear_ne_zero_lem_760 D w δ (c ∘ σ) = matrix_linear_ne_zero_lem_760 D w δ c :=
    fun σ hσ => ⟨(artin_galois_eq_of_surj_lem_26 D w c σ (hsurj σ hσ)).1,
      (artin_galois_eq_of_surj_lem_26 D w c σ (hsurj σ hσ)).2,
      artin_galois_eq_of_surj_lem_2 D w δ c σ (hsurj σ hσ) (artin_galois_eq_lem_10532 D w δ c σ hσ)⟩
  have h_step_hyp_14074 : (![c 0, c 2, c 1, c 3] : Fin 4 → F) = c ∘ ![0, 2, 1, 3] := by
    funext i; fin_cases i <;> rfl
  have hS := core_arithmetic_eq_lem_7230 ![0, 2, 1, 3] (Or.inr (Or.inr (Or.inr rfl)))
  rw [← h_step_hyp_14074] at hS
  refine ⟨fun k => ?_, hS.1, hS.2.1, hS.2.2, ?_⟩
  · obtain ⟨σ, ⟨h, hσ⟩ | h⟩ := hK k
    · rw [h]; exact core_arithmetic_eq_lem_7230 σ hσ
    · rw [h]; exact ⟨rfl, rfl, rfl⟩
  · unfold coreArithmeticDef_394
    rw [artin_galois_eq_lem_9580]
    simp only [mvpoly_poly_coeff_ne_zero_lem, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring

theorem artin_galois_le_lem_856 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (k : Fin 4) (x0 : Γ)
    (h : S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * max (S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) (S.polynomial_rings_lt_lem_158 2 * matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 c) ≤ x0) :
    S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * max (S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) (S.polynomial_rings_lt_lem_158 2 * mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c k) ≤ x0 := by
  refine le_trans ?_ h
  have hk : mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c k ≤ matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 c :=
    Finset.le_sup (f := mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c) (Finset.mem_univ k)
  gcongr


theorem artin_galois_le_lem_1434 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ)
    (h : S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * max (S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) (S.polynomial_rings_lt_lem_158 2 * matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 c) ≤ x0) :
    (S.polynomial_rings_lt_lem_158 (c 0) = norm_le_lem S.polynomial_rings_lt_lem_158 c → norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 (coreArithmeticDef_394 D (S.δ d) c - coreArithmeticDef_394 D S.δ0 c) ≤ x0) ∧
    (S.polynomial_rings_lt_lem_158 (c 2) = norm_le_lem S.polynomial_rings_lt_lem_158 c → norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 (coreArithmeticDef_1270 D (S.δ d) c - coreArithmeticDef_1270 D S.δ0 c) ≤ x0) ∧
    (S.polynomial_rings_lt_lem_158 (c 1) = norm_le_lem S.polynomial_rings_lt_lem_158 c → norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 (coreArithmeticDef_1270 D (S.δ d) ![c 0, c 2, c 1, c 3] -
      coreArithmeticDef_1270 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0) := by
  refine ⟨fun h0 => (artin_galois_le_lem_2444 S d c h0).trans (artin_galois_le_lem_856 S c 0 x0 h),
    fun h2 => (artin_galois_le_lem_2432 S d c h2).trans (artin_galois_le_lem_856 S c 2 x0 h), fun h1 => ?_⟩
  obtain ⟨-, hnA, hep, hjm, -⟩ := artin_galois_eq_lem_702 D S.polynomial_rings_lt_lem_158 S.δ0 c
  have h2' : S.polynomial_rings_lt_lem_158 (![c 0, c 2, c 1, c 3] 2) = norm_le_lem S.polynomial_rings_lt_lem_158 ![c 0, c 2, c 1, c 3] := by
    rw [hnA]; exact h1
  have hb := artin_galois_le_lem_2432 S d ![c 0, c 2, c 1, c 3] h2'
  rw [hnA, hep] at hb
  refine hb.trans (le_trans ?_ h)
  have hk : mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 ![c 0, c 2, c 1, c 3] 2 ≤ matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 c := by
    rw [← hjm]; exact Finset.le_sup (f := mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 _) (Finset.mem_univ 2)
  gcongr

theorem artin_galois_prop_lem_272 {F : Type} [Field F] [CharZero F]
    (a0 a1 a2 a3 d0 d1 d2 d3 e0 e1 e2 matrix_linear_eq_lem_9940 : F)
    (h0 : a0 ^ 8 + a3 ^ 8 = a1 ^ 8 + a2 ^ 8)
    (h1 : a0 ^ 7 * d0 + a3 ^ 7 * d3 = a1 ^ 7 * d1 + a2 ^ 7 * d2)
    {witt_subspace_lt_lem_56 core_arithmetic_eq_lem_1894 matrix_linear_iff_lem_1236 h_step_hyp_13354 h_le_hyp_14884 m0 log_sum_prod_exists_lem H y K G : F}
    (h_step_hyp_18944 : witt_subspace_lt_lem_56 = a0 * d1 - a1 * d0) (h_le_hyp_1970 : core_arithmetic_eq_lem_1894 = a0 * d3 - a3 * d0)
    (h_coprime_hyp_30 : matrix_linear_iff_lem_1236 = a1 * d2 - a2 * d1) (h_le_hyp_10920 : h_step_hyp_13354 = a1 * d3 - a3 * d1)
    (h_step_hyp_15068 : h_le_hyp_14884 = a2 * d3 - a3 * d2)
    (hm0 : m0 = 4 * (matrix_linear_eq_lem_9940 * matrix_linear_iff_lem_1236 - e2 * h_step_hyp_13354 + e1 * h_le_hyp_14884))
    (matrix_linear_eq_zero_lem_508 : log_sum_prod_exists_lem = 4 * (matrix_linear_eq_lem_9940 * witt_subspace_lt_lem_56 - e1 * core_arithmetic_eq_lem_1894 + e0 * h_step_hyp_13354))
    (hH : H = 4 * (a0 ^ 7 * e0 + a3 ^ 7 * matrix_linear_eq_lem_9940 - a1 ^ 7 * e1 - a2 ^ 7 * e2) +
      (a0 ^ 4 + a3 ^ 4 - a1 ^ 4 - a2 ^ 4) ^ 2 / 2)
    (hy : y = (a0 ^ 4 - a1 ^ 4) * (a0 ^ 4 - a2 ^ 4) +
      (a0 ^ 4 + a3 ^ 4 - a1 ^ 4 - a2 ^ 4) * a3 ^ 4)
    (hK : K = (a0 ^ 8 - a1 ^ 8) * (a0 ^ 8 - a2 ^ 8))
    (hG : G = (a0 ^ 4 - a1 ^ 4) * (a0 ^ 4 - a2 ^ 4) *
      ((a0 ^ 4 + a3 ^ 4 - a1 ^ 4 - a2 ^ 4) * a3 ^ 4 - a0 ^ 4 * (a1 ^ 4 + a2 ^ 4)) + a3 ^ 8 * y) :
    (m0 ^ 2 + a1 * a2 * h_step_hyp_13354 * h_le_hyp_14884) * a2 ^ 14 -
        a0 ^ 7 * (a0 ^ 7 * log_sum_prod_exists_lem ^ 2 + h_step_hyp_13354 * (a2 ^ 8 * a3 * witt_subspace_lt_lem_56 + (a0 ^ 8 - a1 ^ 8) * a0 * h_step_hyp_13354)) =
      2 * (a2 ^ 7 * m0 * (H - y) * h_step_hyp_13354 + H * y * h_step_hyp_13354 ^ 2 - (K + G) * h_step_hyp_13354 ^ 2) -
        H ^ 2 * h_step_hyp_13354 ^ 2 := by
  have r1 : a2 ^ 7 * m0 + a0 ^ 7 * log_sum_prod_exists_lem = (H - y) * h_step_hyp_13354 := by
    subst h_step_hyp_18944 h_le_hyp_1970 h_coprime_hyp_30 h_le_hyp_10920 h_step_hyp_15068 hm0 matrix_linear_eq_zero_lem_508 hH hy
    linear_combination (a1 * d3 / 2 - a3 * d1 / 2 + 4 * d1 * matrix_linear_eq_lem_9940 - 4 * d3 * e1) * h0 +
      (-4 * a1 * matrix_linear_eq_lem_9940 + 4 * a3 * e1) * h1
  have r2 : a1 * a2 ^ 15 * h_le_hyp_14884 - a0 ^ 7 * a2 ^ 8 * a3 * witt_subspace_lt_lem_56 -
      a0 ^ 8 * (a0 ^ 8 - a1 ^ 8) * h_step_hyp_13354 = -K * h_step_hyp_13354 := by
    subst h_step_hyp_18944 h_le_hyp_10920 h_step_hyp_15068 hK
    linear_combination (-a1 * a2 ^ 8 * d3) * h0 + (a1 * a2 ^ 8 * a3) * h1
  have matrix_linear_le_lem_238 : y ^ 2 = K + 2 * G := by
    subst hG hK hy
    linear_combination (-a3 ^ 8) * h0
  linear_combination (a2 ^ 7 * m0 - a0 ^ 7 * log_sum_prod_exists_lem - (H - y) * h_step_hyp_13354) * r1 + h_step_hyp_13354 * r2 +
    (-h_step_hyp_13354 ^ 2) * matrix_linear_le_lem_238

theorem artin_galois_le_lem_1900 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (coeff_ne_zero_of_val_lem : ∀ j, c j ≠ 0) (h0 : w (c 0) = norm_le_lem w c) (h2' : w (c 2) = norm_le_lem w c) :
    norm_le_lem w c * w (coreArithmeticDef_394 D δ c - coreArithmeticDef_1270 D δ c) ≤ w 2 * max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) ^ 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have val_fld_4070 : norm_le_lem w c ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 0)
  have h_le_hyp_1950 : (0 : Γ) < norm_le_lem w c := zero_lt_iff.mpr val_fld_4070
  have h21 : w 2 ≤ 1 := h2.le
  have hc : ∀ i, w (c i) ≤ norm_le_lem w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hp : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) * norm_le_lem w c ^ 2 := by
    intro i j
    have e : tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 =
        Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2) := by
      unfold tensor_liouville_eq_lem; rw [div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070)]
    have h1 : w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
      rw [e]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hm : ∀ k, w (polynomial_rings_eq_lem D δ c k) ≤ max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) * norm_le_lem w c ^ 3 := by
    intro k
    have h1 : mvpolyPolySumDef_62 D w δ c k ≤ matrix_linear_ne_zero_lem_760 D w δ c := Finset.le_sup (f := mvpolyPolySumDef_62 D w δ c) (Finset.mem_univ k)
    have e : w (polynomial_rings_eq_lem D δ c k) = mvpolyPolySumDef_62 D w δ c k * norm_le_lem w c ^ 3 := by
      unfold mvpolyPolySumDef_62; rw [div_mul_cancel₀ _ (pow_ne_zero 3 val_fld_4070)]
    rw [e]; exact mul_le_mul' (h1.trans (le_max_right _ _)) le_rfl
  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have e := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub] at e
    linear_combination e / 8
  have hm0 : polynomial_rings_eq_lem D δ c 0 = 4 * (δ (c 3) * mvpoly_poly_coeff_ne_zero_lem D c 1 2 - δ (c 2) * mvpoly_poly_coeff_ne_zero_lem D c 1 3 +
      δ (c 1) * mvpoly_poly_coeff_ne_zero_lem D c 2 3) := by
    unfold polynomial_rings_eq_lem; rw [artin_galois_eq_lem_7840]; rfl
  have matrix_linear_eq_zero_lem_508 : polynomial_rings_eq_lem D δ c 2 = 4 * (δ (c 3) * mvpoly_poly_coeff_ne_zero_lem D c 0 1 - δ (c 1) * mvpoly_poly_coeff_ne_zero_lem D c 0 3 +
      δ (c 0) * mvpoly_poly_coeff_ne_zero_lem D c 1 3) := by
    unfold polynomial_rings_eq_lem; rw [artin_galois_eq_lem_7840]; rfl
  obtain ⟨H, h_step_hyp_52890⟩ : ∃ H : F, H = 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) -
      c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 :=
    ⟨_, rfl⟩
  obtain ⟨y, h_step_hyp_37684⟩ : ∃ y : F, y = (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
      (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := ⟨_, rfl⟩
  obtain ⟨K', h_step_hyp_15468⟩ : ∃ K' : F, K' = (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) := ⟨_, rfl⟩
  obtain ⟨G, h_eq_hyp_7670⟩ : ∃ G : F, G = (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) *
      ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 - c 0 ^ 4 * (c 1 ^ 4 + c 2 ^ 4)) +
      c 3 ^ 8 * y := ⟨_, rfl⟩
  have key := artin_galois_prop_lem_272 (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2))
    (D (c 3)) (δ (c 0)) (δ (c 1)) (δ (c 2)) (δ (c 3)) heq hD (witt_subspace_lt_lem_56 := mvpoly_poly_coeff_ne_zero_lem D c 0 1)
    (core_arithmetic_eq_lem_1894 := mvpoly_poly_coeff_ne_zero_lem D c 0 3) (matrix_linear_iff_lem_1236 := mvpoly_poly_coeff_ne_zero_lem D c 1 2) (h_step_hyp_13354 := mvpoly_poly_coeff_ne_zero_lem D c 1 3) (h_le_hyp_14884 := mvpoly_poly_coeff_ne_zero_lem D c 2 3)
    rfl rfl rfl rfl rfl hm0 matrix_linear_eq_zero_lem_508 h_step_hyp_52890 h_step_hyp_37684 h_step_hyp_15468 h_eq_hyp_7670
  have h_step_hyp_60686 : w H ≤ w 2 * norm_le_lem w c ^ 8 := by rw [h_step_hyp_52890]; exact (hR K F w δ h2 hap).1 c heq
  have polynomial_rings_exists_lem_690 : ∀ i, w (c i ^ 4) ≤ norm_le_lem w c ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hc i) 4
  have h_eq_hyp_6982 : ∀ i, w (c i ^ 8) ≤ norm_le_lem w c ^ 8 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hc i) 8
  have witt_subspace_eq_lem_2668 : norm_le_lem w c ^ 8 = norm_le_lem w c ^ 4 * norm_le_lem w c ^ 4 := by rw [← pow_add]
  have h_eq_hyp_2928 : norm_le_lem w c ^ 16 = norm_le_lem w c ^ 8 * norm_le_lem w c ^ 8 := by rw [← pow_add]
  have hS : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ norm_le_lem w c ^ 4 :=
    w.map_sub_le (w.map_sub_le (w.map_add_le (polynomial_rings_exists_lem_690 0) (polynomial_rings_exists_lem_690 3)) (polynomial_rings_exists_lem_690 1)) (polynomial_rings_exists_lem_690 2)
  have hP : w (c 0 ^ 4 - c 1 ^ 4) ≤ norm_le_lem w c ^ 4 := w.map_sub_le (polynomial_rings_exists_lem_690 0) (polynomial_rings_exists_lem_690 1)
  have hQ : w (c 0 ^ 4 - c 2 ^ 4) ≤ norm_le_lem w c ^ 4 := w.map_sub_le (polynomial_rings_exists_lem_690 0) (polynomial_rings_exists_lem_690 2)
  have hPQ : w ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4)) ≤ norm_le_lem w c ^ 8 := by
    rw [map_mul, witt_subspace_eq_lem_2668]; exact mul_le_mul' hP hQ
  have hyb : w y ≤ norm_le_lem w c ^ 8 := by
    rw [h_step_hyp_37684]
    refine w.map_add_le hPQ ?_
    rw [map_mul, witt_subspace_eq_lem_2668]; exact mul_le_mul' hS (polynomial_rings_exists_lem_690 3)
  have h_le_hyp_9416 : w K' ≤ norm_le_lem w c ^ 16 := by
    rw [h_step_hyp_15468, map_mul, h_eq_hyp_2928]
    exact mul_le_mul' (w.map_sub_le (h_eq_hyp_6982 0) (h_eq_hyp_6982 1)) (w.map_sub_le (h_eq_hyp_6982 0) (h_eq_hyp_6982 2))
  have h_eq_hyp_696 : w G ≤ norm_le_lem w c ^ 16 := by
    rw [h_eq_hyp_7670]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, h_eq_hyp_2928]
      refine mul_le_mul' hPQ ?_
      refine w.map_sub_le ?_ ?_
      · rw [map_mul, witt_subspace_eq_lem_2668]; exact mul_le_mul' hS (polynomial_rings_exists_lem_690 3)
      · rw [map_mul, witt_subspace_eq_lem_2668]; exact mul_le_mul' (polynomial_rings_exists_lem_690 0) (w.map_add_le (polynomial_rings_exists_lem_690 1) (polynomial_rings_exists_lem_690 2))
    · rw [map_mul, h_eq_hyp_2928]; exact mul_le_mul' (h_eq_hyp_6982 3) hyb
  have h_le_hyp_196 : w H ≤ norm_le_lem w c ^ 8 := h_step_hyp_60686.trans (mul_le_of_le_one_left' h21)
  have h_matrix_mem_hyp_2 : w (H - y) ≤ norm_le_lem w c ^ 8 := w.map_sub_le h_le_hyp_196 hyb
  have hKG : w (K' + G) ≤ norm_le_lem w c ^ 16 := w.map_add_le h_le_hyp_9416 h_eq_hyp_696
  have hU : w (c 2 ^ 7 * polynomial_rings_eq_lem D δ c 0) ≤
      norm_le_lem w c ^ 7 * (max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) * norm_le_lem w c ^ 3) := by
    rw [map_mul, map_pow]; exact mul_le_mul' (pow_le_pow_left' (hc 2) 7) (hm 0)
  have hp2 : w (mvpoly_poly_coeff_ne_zero_lem D c 1 3 ^ 2) ≤ (max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) * norm_le_lem w c ^ 2) ^ 2 := by
    rw [map_pow]; exact pow_le_pow_left' (hp 1 3) 2
  have hX : w (c 2 ^ 7 * polynomial_rings_eq_lem D δ c 0 * (H - y) * mvpoly_poly_coeff_ne_zero_lem D c 1 3 + H * y * mvpoly_poly_coeff_ne_zero_lem D c 1 3 ^ 2 -
      (K' + G) * mvpoly_poly_coeff_ne_zero_lem D c 1 3 ^ 2) ≤ max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) ^ 2 * norm_le_lem w c ^ 20 := by
    refine w.map_sub_le (w.map_add_le ?_ ?_) ?_
    · rw [map_mul, map_mul]
      refine (mul_le_mul' (mul_le_mul' hU h_matrix_mem_hyp_2) (hp 1 3)).trans (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · rw [map_mul, map_mul]
      refine (mul_le_mul' (mul_le_mul' h_le_hyp_196 hyb) hp2).trans (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · rw [map_mul]
      refine (mul_le_mul' hKG hp2).trans (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hT : w (2 * (c 2 ^ 7 * polynomial_rings_eq_lem D δ c 0 * (H - y) * mvpoly_poly_coeff_ne_zero_lem D c 1 3 + H * y * mvpoly_poly_coeff_ne_zero_lem D c 1 3 ^ 2 -
      (K' + G) * mvpoly_poly_coeff_ne_zero_lem D c 1 3 ^ 2) - H ^ 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 ^ 2) ≤
      w 2 * (max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) ^ 2 * norm_le_lem w c ^ 20) := by
    refine w.map_sub_le ?_ ?_
    · rw [map_mul]; exact mul_le_mul' le_rfl hX
    · rw [map_mul, map_pow]
      calc w H ^ 2 * w (mvpoly_poly_coeff_ne_zero_lem D c 1 3 ^ 2)
          ≤ (w 2 * norm_le_lem w c ^ 8) ^ 2 * (max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) * norm_le_lem w c ^ 2) ^ 2 :=
            mul_le_mul' (pow_le_pow_left' h_step_hyp_60686 2) hp2
        _ = w 2 * (w 2 * (max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) ^ 2 * norm_le_lem w c ^ 20)) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w 2 * (max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) ^ 2 * norm_le_lem w c ^ 20) :=
            mul_le_mul' le_rfl (mul_le_of_le_one_left' h21)
  have e1 : coreArithmeticDef_394 D δ c - coreArithmeticDef_1270 D δ c = (2 * (c 2 ^ 7 * polynomial_rings_eq_lem D δ c 0 * (H - y) * mvpoly_poly_coeff_ne_zero_lem D c 1 3 +
      H * y * mvpoly_poly_coeff_ne_zero_lem D c 1 3 ^ 2 - (K' + G) * mvpoly_poly_coeff_ne_zero_lem D c 1 3 ^ 2) - H ^ 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 ^ 2) /
      (c 0 ^ 7 * c 2 ^ 14) := by
    unfold coreArithmeticDef_394 coreArithmeticDef_1270 artinGaloisDef_44
    rw [div_sub_div _ _ (pow_ne_zero 7 (coeff_ne_zero_of_val_lem 0)) (pow_ne_zero 14 (coeff_ne_zero_of_val_lem 2)), key]
  rw [e1, map_div₀, map_mul, map_pow, map_pow, h0, h2', mul_div_assoc',
    div_le_iff₀ (mul_pos (pow_pos h_le_hyp_1950 7) (pow_pos h_le_hyp_1950 14))]
  calc norm_le_lem w c * w (2 * (c 2 ^ 7 * polynomial_rings_eq_lem D δ c 0 * (H - y) * mvpoly_poly_coeff_ne_zero_lem D c 1 3 +
        H * y * mvpoly_poly_coeff_ne_zero_lem D c 1 3 ^ 2 - (K' + G) * mvpoly_poly_coeff_ne_zero_lem D c 1 3 ^ 2) - H ^ 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 ^ 2)
      ≤ norm_le_lem w c * (w 2 * (max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) ^ 2 * norm_le_lem w c ^ 20)) :=
        mul_le_mul' le_rfl hT
    _ = w 2 * max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) ^ 2 * (norm_le_lem w c ^ 7 * norm_le_lem w c ^ 14) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem artin_galois_prop_lem_1662 {F : Type} [Field F] (x0 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 m1 log_sum_prod_exists_lem H witt_subspace_lt_lem_56 h_le_hyp_4778 core_arithmetic_eq_lem_1894 h_step_hyp_13354 h_le_hyp_14884 : F)
    (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : core_arithmetic_le_lem_5742 ≠ 0) (h3 : core_arithmetic_le_lem_5916 ≠ 0)
    (h_step_hyp_14068 : x0 ^ 7 * core_arithmetic_eq_lem_1894 = x1 ^ 7 * h_step_hyp_13354 + core_arithmetic_le_lem_5742 ^ 7 * h_le_hyp_14884)
    (h_step_hyp_9322 : x0 ^ 7 * core_arithmetic_le_lem_5916 * witt_subspace_lt_lem_56 = x1 * core_arithmetic_le_lem_5742 ^ 7 * h_le_hyp_14884 - (x0 ^ 8 - x1 ^ 8) * h_step_hyp_13354)
    (h_le_hyp_5894 : x0 ^ 7 * core_arithmetic_le_lem_5916 * h_le_hyp_4778 = core_arithmetic_le_lem_5742 * x1 ^ 7 * h_step_hyp_13354 - (x0 ^ 8 - core_arithmetic_le_lem_5742 ^ 8) * h_le_hyp_14884)
    (hM : x1 ^ 7 * log_sum_prod_exists_lem + core_arithmetic_le_lem_5742 ^ 7 * m1 = H * core_arithmetic_eq_lem_1894) :
    (x0 ^ 7 * log_sum_prod_exists_lem ^ 2 + h_step_hyp_13354 * (core_arithmetic_le_lem_5742 ^ 8 * core_arithmetic_le_lem_5916 * witt_subspace_lt_lem_56 + (x0 ^ 8 - x1 ^ 8) * x0 * h_step_hyp_13354)) / core_arithmetic_le_lem_5742 ^ 14 -
      (x0 ^ 7 * m1 ^ 2 + h_le_hyp_14884 * (x1 ^ 8 * core_arithmetic_le_lem_5916 * h_le_hyp_4778 + (x0 ^ 8 - core_arithmetic_le_lem_5742 ^ 8) * x0 * h_le_hyp_14884)) / x1 ^ 14 =
      ((H ^ 2 - (x0 ^ 8 - x1 ^ 8) * (x0 ^ 8 - core_arithmetic_le_lem_5742 ^ 8)) * core_arithmetic_eq_lem_1894 * (core_arithmetic_le_lem_5742 ^ 7 * h_le_hyp_14884 - x1 ^ 7 * h_step_hyp_13354) +
        2 * H * (log_sum_prod_exists_lem * h_step_hyp_13354 * x1 ^ 14 - m1 * h_le_hyp_14884 * core_arithmetic_le_lem_5742 ^ 14)) / (x1 ^ 14 * core_arithmetic_le_lem_5742 ^ 14) := by
  have e1 : m1 = (H * core_arithmetic_eq_lem_1894 - x1 ^ 7 * log_sum_prod_exists_lem) / core_arithmetic_le_lem_5742 ^ 7 := by
    field_simp
    linear_combination hM
  have h_step_hyp_61866 : core_arithmetic_eq_lem_1894 = (x1 ^ 7 * h_step_hyp_13354 + core_arithmetic_le_lem_5742 ^ 7 * h_le_hyp_14884) / x0 ^ 7 := by
    field_simp
    linear_combination h_step_hyp_14068
  have h_eq_hyp_6922 : witt_subspace_lt_lem_56 = (x1 * core_arithmetic_le_lem_5742 ^ 7 * h_le_hyp_14884 - (x0 ^ 8 - x1 ^ 8) * h_step_hyp_13354) / (x0 ^ 7 * core_arithmetic_le_lem_5916) := by
    field_simp
    linear_combination h_step_hyp_9322
  have h_step_hyp_17738 : h_le_hyp_4778 = (core_arithmetic_le_lem_5742 * x1 ^ 7 * h_step_hyp_13354 - (x0 ^ 8 - core_arithmetic_le_lem_5742 ^ 8) * h_le_hyp_14884) / (x0 ^ 7 * core_arithmetic_le_lem_5916) := by
    field_simp
    linear_combination h_le_hyp_5894
  subst e1
  subst h_step_hyp_61866
  subst h_eq_hyp_6922
  subst h_step_hyp_17738
  field_simp
  ring

theorem artin_galois_le_lem_638 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {a b : Γ}
    (hx : w x ≤ a) (hy : w y ≤ b) : w (x * y) ≤ a * b := by
  rw [map_mul]
  exact mul_le_mul' hx hy

theorem artin_galois_le_lem_330 {F : Type} [Field F] (w : Valuation F Γ) {x : F} {a : Γ}
    (hx : w x ≤ a) (n : ℕ) : w (x ^ n) ≤ a ^ n := by
  rw [map_pow]
  exact pow_le_pow_left' hx n

theorem artin_galois_le_lem_726 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (coeff_ne_zero_of_val_lem : ∀ j, c j ≠ 0) (h0 : w (c 0) < norm_le_lem w c) (h1 : w (c 1) = norm_le_lem w c)
    (h2' : w (c 2) = norm_le_lem w c) :
    norm_le_lem w c * w (coreArithmeticDef_1270 D δ c - coreArithmeticDef_1270 D δ ![c 0, c 2, c 1, c 3]) ≤
      w 2 * max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) ^ 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hN : norm_le_lem w c ≠ 0 := by rw [← h1]; exact (map_ne_zero w).mpr (coeff_ne_zero_of_val_lem 1)
  have h_val_le_hyp_16 : w 2 ≤ 1 := h2.le
  have hci : ∀ i, w (c i) ≤ norm_le_lem w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have h_eq_hyp_1426 : ∀ i, w (c i ^ 4) ≤ norm_le_lem w c ^ 4 := fun i => artin_galois_le_lem_330 w (hci i) 4
  have matrix_linear_eq_lem_8968 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) * norm_le_lem w c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
      (Finset.mem_univ (i, j))
    have e : tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 =
        Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2) := by
      simp only [tensor_liouville_eq_lem]
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
    calc w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by rw [e]; exact h
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  have hmi : ∀ k, w (polynomial_rings_eq_lem D δ c k) ≤ max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) * norm_le_lem w c ^ 3 := by
    intro k
    have h : mvpolyPolySumDef_62 D w δ c k ≤ matrix_linear_ne_zero_lem_760 D w δ c := Finset.le_sup (f := mvpolyPolySumDef_62 D w δ c) (Finset.mem_univ k)
    have e : mvpolyPolySumDef_62 D w δ c k * norm_le_lem w c ^ 3 = w (polynomial_rings_eq_lem D δ c k) := by
      simp only [mvpolyPolySumDef_62]
      exact div_mul_cancel₀ _ (pow_ne_zero 3 hN)
    rw [← e]
    exact mul_le_mul' (h.trans (le_max_right _ _)) le_rfl
  have h_le_hyp_13712 : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have h := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h_dvd_hyp_98 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_dvd_hyp_98
    norm_num at h
    linear_combination h
  have h_step_hyp_14068 : c 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 0 3 = c 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 + c 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 := by
    simp only [mvpoly_poly_coeff_ne_zero_lem]
    linear_combination D (c 3) * heq - c 3 * h_le_hyp_13712
  have h_step_hyp_9322 : c 0 ^ 7 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 =
      c 1 * c 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 - (c 0 ^ 8 - c 1 ^ 8) * mvpoly_poly_coeff_ne_zero_lem D c 1 3 := by
    simp only [mvpoly_poly_coeff_ne_zero_lem]
    linear_combination (c 1 * D (c 3)) * heq - (c 1 * c 3) * h_le_hyp_13712
  have h_le_hyp_5894 : c 0 ^ 7 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 2 =
      c 2 * c 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 - (c 0 ^ 8 - c 2 ^ 8) * mvpoly_poly_coeff_ne_zero_lem D c 2 3 := by
    simp only [mvpoly_poly_coeff_ne_zero_lem]
    linear_combination (c 2 * D (c 3)) * heq - (c 2 * c 3) * h_le_hyp_13712
  have hM : c 1 ^ 7 * polynomial_rings_eq_lem D δ c 2 + c 2 ^ 7 * polynomial_rings_eq_lem D δ c 1 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        mvpoly_poly_coeff_ne_zero_lem D c 0 3 := by
    simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    linear_combination (4 * (D (c 0) * δ (c 3) - D (c 3) * δ (c 0))) * heq -
      (4 * (c 0 * δ (c 3) - c 3 * δ (c 0))) * h_le_hyp_13712
  obtain ⟨H, hH⟩ : ∃ H : F, H =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) :=
    ⟨_, rfl⟩
  rw [← hH] at hM
  have core_arithmetic_eq_lem_21646 := (hR K F w δ h2 hap).1 c heq
  rw [← hH] at core_arithmetic_eq_lem_21646
  have key : coreArithmeticDef_1270 D δ c - coreArithmeticDef_1270 D δ ![c 0, c 2, c 1, c 3] =
      ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * mvpoly_poly_coeff_ne_zero_lem D c 0 3 *
          (c 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 - c 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 1 3) +
        2 * H * (polynomial_rings_eq_lem D δ c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 * c 1 ^ 14 - polynomial_rings_eq_lem D δ c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 * c 2 ^ 14)) /
        (c 1 ^ 14 * c 2 ^ 14) := by
    have e1 : coreArithmeticDef_1270 D δ ![c 0, c 2, c 1, c 3] = (c 0 ^ 7 * polynomial_rings_eq_lem D δ c 1 ^ 2 + mvpoly_poly_coeff_ne_zero_lem D c 2 3 *
        (c 1 ^ 8 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 2 + (c 0 ^ 8 - c 2 ^ 8) * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 2 3)) / c 1 ^ 14 := rfl
    have e2 : coreArithmeticDef_1270 D δ c = (c 0 ^ 7 * polynomial_rings_eq_lem D δ c 2 ^ 2 + mvpoly_poly_coeff_ne_zero_lem D c 1 3 *
        (c 2 ^ 8 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 + (c 0 ^ 8 - c 1 ^ 8) * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 3)) / c 2 ^ 14 := rfl
    rw [e1, e2]
    exact artin_galois_prop_lem_1662 (c 0) (c 1) (c 2) (c 3) (polynomial_rings_eq_lem D δ c 1) (polynomial_rings_eq_lem D δ c 2) H (mvpoly_poly_coeff_ne_zero_lem D c 0 1)
      (mvpoly_poly_coeff_ne_zero_lem D c 0 2) (mvpoly_poly_coeff_ne_zero_lem D c 0 3) (mvpoly_poly_coeff_ne_zero_lem D c 1 3) (mvpoly_poly_coeff_ne_zero_lem D c 2 3) (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)
      h_step_hyp_14068 h_step_hyp_9322 h_le_hyp_5894 hM
  rw [key, map_div₀, map_mul, map_pow, map_pow, h1, h2']
  have hY : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := by
    rw [div_eq_iff two_ne_zero]
    linear_combination (-1 : F) * heq
  rw [hY] at core_arithmetic_eq_lem_21646
  have het : H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) =
      (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) ^ 2 -
      2 * (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) *
        ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) +
      2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) *
          c 3 ^ 4 + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) * (c 3 ^ 4) ^ 2 -
        (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) *
          (c 1 ^ 4 * (c 0 ^ 4 - c 2 ^ 4) + c 2 ^ 4 * (c 0 ^ 4 - c 1 ^ 4)) -
        2 * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * c 1 ^ 4 * c 2 ^ 4) := by
    linear_combination (-(c 3 ^ 4) ^ 2) * heq
  generalize h_tot_deg_le_hyp_6 : norm_le_lem w c = N at *
  generalize h_step_hyp_26526 : max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) = T at *
  generalize h_eq_hyp_4996 : c 0 ^ 4 - c 1 ^ 4 = P at *
  generalize h_step_hyp_19510 : c 0 ^ 4 - c 2 ^ 4 = Q at *
  generalize h_eq_hyp_7670 : c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4 = G at *
  have hP : w P ≤ N ^ 4 := h_eq_hyp_4996 ▸ w.map_sub_le (h_eq_hyp_1426 0) (h_eq_hyp_1426 1)
  have hQ : w Q ≤ N ^ 4 := h_step_hyp_19510 ▸ w.map_sub_le (h_eq_hyp_1426 0) (h_eq_hyp_1426 2)
  have hG : w G ≤ N ^ 4 :=
    h_eq_hyp_7670 ▸ w.map_sub_le (w.map_sub_le (w.map_add_le (h_eq_hyp_1426 0) (h_eq_hyp_1426 3)) (h_eq_hyp_1426 1)) (h_eq_hyp_1426 2)
  have h_le_hyp_1480 : w (P * Q + G * c 3 ^ 4) ≤ N ^ 8 :=
    w.map_add_le ((artin_galois_le_lem_638 w hP hQ).trans_eq (by rw [← pow_add]))
      ((artin_galois_le_lem_638 w hG (h_eq_hyp_1426 3)).trans_eq (by rw [← pow_add]))
  generalize h_tot_deg_le_hyp_96 : P * Q + G * c 3 ^ 4 = Y at *
  have hr : w (H + Y) ≤ w 2 * N ^ 8 := core_arithmetic_eq_lem_21646
  have h_step_hyp_60686 : w H ≤ N ^ 8 := by
    have e : H = (H + Y) - Y := by ring
    rw [e]
    exact w.map_sub_le (hr.trans (mul_le_of_le_one_left' h_val_le_hyp_16)) h_le_hyp_1480
  have IsConvexMeasureExistsPred82 : w (P * Q * G * c 3 ^ 4 + Y * (c 3 ^ 4) ^ 2 - P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P) -
      2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 := by
    have a1 : w (P * Q * G * c 3 ^ 4) ≤ N ^ 16 :=
      (artin_galois_le_lem_638 w (artin_galois_le_lem_638 w (artin_galois_le_lem_638 w hP hQ) hG) (h_eq_hyp_1426 3)).trans_eq
        (by simp only [← pow_add])
    have a2 : w (Y * (c 3 ^ 4) ^ 2) ≤ N ^ 16 :=
      (artin_galois_le_lem_638 w h_le_hyp_1480 (artin_galois_le_lem_330 w (h_eq_hyp_1426 3) 2)).trans_eq
        (by simp only [← pow_add, ← pow_mul])
    have a3 : w (P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P)) ≤ N ^ 16 :=
      (artin_galois_le_lem_638 w (artin_galois_le_lem_638 w hP hQ)
        (w.map_add_le (artin_galois_le_lem_638 w (h_eq_hyp_1426 1) hQ) (artin_galois_le_lem_638 w (h_eq_hyp_1426 2) hP))).trans_eq
        (by simp only [← pow_add])
    have polynomial_rings_le_lem_1128 : w (2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 :=
      (artin_galois_le_lem_638 w (artin_galois_le_lem_638 w (artin_galois_le_lem_638 w
        (artin_galois_le_lem_638 w h_val_le_hyp_16 hP) hQ) (h_eq_hyp_1426 1)) (h_eq_hyp_1426 2)).trans_eq
        (by simp only [one_mul, ← pow_add])
    exact w.map_sub_le (w.map_sub_le (w.map_add_le a1 a2) a3) polynomial_rings_le_lem_1128
  have h_step_hyp_61384 : w (H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) ≤ w 2 * N ^ 16 := by
    rw [het]
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_
    · calc w ((H + Y) ^ 2) ≤ (w 2 * N ^ 8) ^ 2 := artin_galois_le_lem_330 w hr 2
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_pow, pow_two (w 2), ← pow_mul, mul_assoc]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h_val_le_hyp_16)
    · calc w (2 * (H + Y) * Y) ≤ w 2 * (w 2 * N ^ 8) * N ^ 8 :=
            artin_galois_le_lem_638 w (artin_galois_le_lem_638 w le_rfl hr) h_le_hyp_1480
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_assoc, mul_assoc, ← pow_add]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h_val_le_hyp_16)
    · exact artin_galois_le_lem_638 w le_rfl IsConvexMeasureExistsPred82
  have hD : w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * mvpoly_poly_coeff_ne_zero_lem D c 0 3 *
          (c 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 - c 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 1 3) +
        2 * H * (polynomial_rings_eq_lem D δ c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 * c 1 ^ 14 - polynomial_rings_eq_lem D δ c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 * c 2 ^ 14)) ≤
      w 2 * T ^ 2 * N ^ 27 := by
    refine w.map_add_le ?_ ?_
    · refine (artin_galois_le_lem_638 w (artin_galois_le_lem_638 w h_step_hyp_61384 (matrix_linear_eq_lem_8968 0 3))
        (w.map_sub_le (artin_galois_le_lem_638 w (artin_galois_le_lem_330 w (hci 2) 7) (matrix_linear_eq_lem_8968 2 3))
          (artin_galois_le_lem_638 w (artin_galois_le_lem_330 w (hci 1) 7) (matrix_linear_eq_lem_8968 1 3)))).trans_eq ?_
      rw [show (27 : ℕ) = 16 + 2 + 7 + 2 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    · refine (artin_galois_le_lem_638 w (artin_galois_le_lem_638 w le_rfl h_step_hyp_60686)
        (w.map_sub_le
          (artin_galois_le_lem_638 w (artin_galois_le_lem_638 w (hmi 2) (matrix_linear_eq_lem_8968 1 3))
            (artin_galois_le_lem_330 w (hci 1) 14))
          (artin_galois_le_lem_638 w (artin_galois_le_lem_638 w (hmi 1) (matrix_linear_eq_lem_8968 2 3))
            (artin_galois_le_lem_330 w (hci 2) 14)))).trans_eq ?_
      rw [show (27 : ℕ) = 8 + 3 + 2 + 14 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
  calc N * (w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * mvpoly_poly_coeff_ne_zero_lem D c 0 3 *
          (c 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 - c 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 1 3) +
        2 * H * (polynomial_rings_eq_lem D δ c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 * c 1 ^ 14 - polynomial_rings_eq_lem D δ c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 * c 2 ^ 14)) /
        (N ^ 14 * N ^ 14)) ≤ N * (w 2 * T ^ 2 * N ^ 27 / (N ^ 14 * N ^ 14)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' le_rfl (mul_le_mul' hD le_rfl)
    _ = w 2 * T ^ 2 * (N ^ 27 * (N ^ 27)⁻¹) * (N * N⁻¹) := by
        rw [← pow_add, show 14 + 14 = 27 + 1 from rfl, pow_succ N 27, div_eq_mul_inv, mul_inv]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = w 2 * T ^ 2 := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hN), mul_inv_cancel₀ hN, mul_one, mul_one]

theorem artin_galois_eq_lem_6178 {F : Type} [Field F] [CharZero F] (a b s ρ p CoreArithmeticNs2152 CoreArithmeticNs1616 CoreArithmeticNs3740 MatrixLinearNs1676 : F)
    (hab : a + b = s * p) (hs : s = ρ - (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) ^ 2 / 2)
    (h1 : CoreArithmeticNs2152 ^ 2 + MatrixLinearNs1676 ^ 2 = CoreArithmeticNs1616 ^ 2 + CoreArithmeticNs3740 ^ 2) :
    a ^ 2 - b ^ 2 + p * (p * (CoreArithmeticNs2152 ^ 2 - CoreArithmeticNs1616 ^ 2) * (CoreArithmeticNs3740 ^ 2 - CoreArithmeticNs2152 ^ 2)) =
      2 * (a * p * ρ - a * p * ((CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) + (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) * MatrixLinearNs1676) +
        p ^ 2 * ρ * ((CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) + (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) * MatrixLinearNs1676) -
        p ^ 2 * ((CoreArithmeticNs2152 - CoreArithmeticNs1616) ^ 2 * (CoreArithmeticNs2152 - CoreArithmeticNs3740) ^ 2 + (CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) * (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) * MatrixLinearNs1676 +
          ((CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) + (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) * MatrixLinearNs1676) * MatrixLinearNs1676 ^ 2 +
          (CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) * ((CoreArithmeticNs2152 - CoreArithmeticNs1616) * CoreArithmeticNs3740 + (CoreArithmeticNs2152 - CoreArithmeticNs3740) * CoreArithmeticNs1616) +
          2 * (CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) * CoreArithmeticNs1616 * CoreArithmeticNs3740)) -
      p ^ 2 * ρ ^ 2 := by
  subst hs
  linear_combination (a - b - (ρ - (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) ^ 2 / 2) * p) * hab +
    (p * (4 * a - 4 * p * ρ + 3 * p * CoreArithmeticNs2152 ^ 2 - 4 * p * CoreArithmeticNs2152 * CoreArithmeticNs1616 - 4 * p * CoreArithmeticNs2152 * CoreArithmeticNs3740 +
      4 * p * CoreArithmeticNs2152 * MatrixLinearNs1676 + p * CoreArithmeticNs1616 ^ 2 + 4 * p * CoreArithmeticNs1616 * CoreArithmeticNs3740 - 4 * p * CoreArithmeticNs1616 * MatrixLinearNs1676 + p * CoreArithmeticNs3740 ^ 2 -
      4 * p * CoreArithmeticNs3740 * MatrixLinearNs1676 + 7 * p * MatrixLinearNs1676 ^ 2) / 4) * h1

theorem artin_galois_prop_lem_1374 {F : Type} [Field F] [CharZero F]
    (x0 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 d0 d1 d2 d3 matrixLinearDef_936 g1 g2 coreArithmeticDef_2204 m0 log_sum_prod_exists_lem ρ : F)
    (h1 : x0 ^ 8 + core_arithmetic_le_lem_5916 ^ 8 = x1 ^ 8 + core_arithmetic_le_lem_5742 ^ 8)
    (h2 : x0 ^ 7 * d0 + core_arithmetic_le_lem_5916 ^ 7 * d3 = x1 ^ 7 * d1 + core_arithmetic_le_lem_5742 ^ 7 * d2)
    (hm0 : m0 = 4 * (coreArithmeticDef_2204 * (x1 * d2 - core_arithmetic_le_lem_5742 * d1) - g2 * (x1 * d3 - core_arithmetic_le_lem_5916 * d1) +
      g1 * (core_arithmetic_le_lem_5742 * d3 - core_arithmetic_le_lem_5916 * d2)))
    (matrix_linear_eq_zero_lem_508 : log_sum_prod_exists_lem = 4 * (coreArithmeticDef_2204 * (x0 * d1 - x1 * d0) - g1 * (x0 * d3 - core_arithmetic_le_lem_5916 * d0) +
      matrixLinearDef_936 * (x1 * d3 - core_arithmetic_le_lem_5916 * d1)))
    (hρ : ρ = 4 * (x0 ^ 7 * matrixLinearDef_936 + core_arithmetic_le_lem_5916 ^ 7 * coreArithmeticDef_2204 - x1 ^ 7 * g1 - core_arithmetic_le_lem_5742 ^ 7 * g2) +
      (x0 ^ 4 + core_arithmetic_le_lem_5916 ^ 4 - x1 ^ 4 - core_arithmetic_le_lem_5742 ^ 4) ^ 2 / 2) :
    core_arithmetic_le_lem_5742 ^ 14 * (m0 ^ 2 + x1 * core_arithmetic_le_lem_5742 * (x1 * d3 - core_arithmetic_le_lem_5916 * d1) * (core_arithmetic_le_lem_5742 * d3 - core_arithmetic_le_lem_5916 * d2)) -
      x0 ^ 7 * (x0 ^ 7 * log_sum_prod_exists_lem ^ 2 + (x1 * d3 - core_arithmetic_le_lem_5916 * d1) * (core_arithmetic_le_lem_5742 ^ 8 * core_arithmetic_le_lem_5916 * (x0 * d1 - x1 * d0) +
        (x0 ^ 8 - x1 ^ 8) * x0 * (x1 * d3 - core_arithmetic_le_lem_5916 * d1))) =
      2 * ((core_arithmetic_le_lem_5742 ^ 7 * m0) * (x1 * d3 - core_arithmetic_le_lem_5916 * d1) * ρ - (core_arithmetic_le_lem_5742 ^ 7 * m0) * (x1 * d3 -
          core_arithmetic_le_lem_5916 * d1) * (((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (core_arithmetic_le_lem_5742 ^ 4)) + ((x0 ^ 4) + (core_arithmetic_le_lem_5916 ^ 4) -
          (x1 ^ 4) - (core_arithmetic_le_lem_5742 ^ 4)) * (core_arithmetic_le_lem_5916 ^ 4)) +
        (x1 * d3 - core_arithmetic_le_lem_5916 * d1) ^ 2 * ρ * (((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (core_arithmetic_le_lem_5742 ^ 4)) + ((x0 ^ 4) +
            (core_arithmetic_le_lem_5916 ^ 4) - (x1 ^ 4) - (core_arithmetic_le_lem_5742 ^ 4)) * (core_arithmetic_le_lem_5916 ^ 4)) -
        (x1 * d3 - core_arithmetic_le_lem_5916 * d1) ^ 2 * (((x0 ^ 4) - (x1 ^ 4)) ^ 2 * ((x0 ^ 4) - (core_arithmetic_le_lem_5742 ^ 4)) ^ 2 +
            ((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (core_arithmetic_le_lem_5742 ^ 4)) * ((x0 ^ 4) + (core_arithmetic_le_lem_5916 ^ 4) - (x1 ^ 4) -
            (core_arithmetic_le_lem_5742 ^ 4)) * (core_arithmetic_le_lem_5916 ^ 4) +
          (((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (core_arithmetic_le_lem_5742 ^ 4)) + ((x0 ^ 4) + (core_arithmetic_le_lem_5916 ^ 4) - (x1 ^ 4) -
              (core_arithmetic_le_lem_5742 ^ 4)) * (core_arithmetic_le_lem_5916 ^ 4)) * (core_arithmetic_le_lem_5916 ^ 4) ^ 2 +
          ((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (core_arithmetic_le_lem_5742 ^ 4)) * (((x0 ^ 4) - (x1 ^ 4)) * (core_arithmetic_le_lem_5742 ^ 4) +
              ((x0 ^ 4) - (core_arithmetic_le_lem_5742 ^ 4)) * (x1 ^ 4)) +
          2 * ((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (core_arithmetic_le_lem_5742 ^ 4)) * (x1 ^ 4) * (core_arithmetic_le_lem_5742 ^ 4))) -
      (x1 * d3 - core_arithmetic_le_lem_5916 * d1) ^ 2 * ρ ^ 2 := by
  have hab : core_arithmetic_le_lem_5742 ^ 7 * m0 + x0 ^ 7 * log_sum_prod_exists_lem =
      4 * (x0 ^ 7 * matrixLinearDef_936 + core_arithmetic_le_lem_5916 ^ 7 * coreArithmeticDef_2204 - x1 ^ 7 * g1 - core_arithmetic_le_lem_5742 ^ 7 * g2) * (x1 * d3 - core_arithmetic_le_lem_5916 * d1) := by
    subst hm0 matrix_linear_eq_zero_lem_508
    linear_combination 4 * (g1 * core_arithmetic_le_lem_5916 - coreArithmeticDef_2204 * x1) * h2 + 4 * (d1 * coreArithmeticDef_2204 - d3 * g1) * h1
  have hq : x1 * core_arithmetic_le_lem_5742 ^ 15 * (core_arithmetic_le_lem_5742 * d3 - core_arithmetic_le_lem_5916 * d2) - x0 ^ 7 * core_arithmetic_le_lem_5742 ^ 8 * core_arithmetic_le_lem_5916 * (x0 * d1 - x1 * d0) -
      x0 ^ 8 * (x0 ^ 8 - x1 ^ 8) * (x1 * d3 - core_arithmetic_le_lem_5916 * d1) =
      (x1 * d3 - core_arithmetic_le_lem_5916 * d1) * (x0 ^ 8 - x1 ^ 8) * (core_arithmetic_le_lem_5742 ^ 8 - x0 ^ 8) := by
    linear_combination (x1 * core_arithmetic_le_lem_5742 ^ 8 * core_arithmetic_le_lem_5916) * h2 - (d3 * x1 * core_arithmetic_le_lem_5742 ^ 8) * h1
  have h_eq_hyp_8490 : (x0 ^ 4) ^ 2 + (core_arithmetic_le_lem_5916 ^ 4) ^ 2 = (x1 ^ 4) ^ 2 + (core_arithmetic_le_lem_5742 ^ 4) ^ 2 := by
    linear_combination h1
  have hs : 4 * (x0 ^ 7 * matrixLinearDef_936 + core_arithmetic_le_lem_5916 ^ 7 * coreArithmeticDef_2204 - x1 ^ 7 * g1 - core_arithmetic_le_lem_5742 ^ 7 * g2) =
      ρ - (x0 ^ 4 + core_arithmetic_le_lem_5916 ^ 4 - x1 ^ 4 - core_arithmetic_le_lem_5742 ^ 4) ^ 2 / 2 := by
    rw [hρ]; ring
  rw [← artin_galois_eq_lem_6178 _ _ _ ρ _ _ _ _ _ hab hs h_eq_hyp_8490]
  linear_combination (x1 * d3 - core_arithmetic_le_lem_5916 * d1) * hq

theorem artin_galois_le_lem_3734 {F : Type} [Field F] (w : Valuation F Γ) (CoreArithmeticNs2152 CoreArithmeticNs1616 CoreArithmeticNs3740 MatrixLinearNs1676 : F)
    (h : CoreArithmeticNs2152 ^ 2 + MatrixLinearNs1676 ^ 2 = CoreArithmeticNs1616 ^ 2 + CoreArithmeticNs3740 ^ 2) (h0 : w CoreArithmeticNs2152 ≤ 1) (h2 : w CoreArithmeticNs3740 ≤ 1) (h3 : w MatrixLinearNs1676 ≤ 1) :
    w (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) ≤ max (w (CoreArithmeticNs2152 - CoreArithmeticNs1616)) (w 2) := by
  have key : (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) ^ 2 =
      2 * ((CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) + (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) * MatrixLinearNs1676) := by
    linear_combination (-1 : F) * h
  by_contra hc
  push Not at hc
  have hpos : 0 < w (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) := lt_of_le_of_lt zero_le hc
  have hP : w (CoreArithmeticNs2152 - CoreArithmeticNs1616) < w (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) := lt_of_le_of_lt (le_max_left _ _) hc
  have hR : w (CoreArithmeticNs2152 - CoreArithmeticNs3740) ≤ 1 := (w.map_sub _ _).trans (max_le h0 h2)
  have hS : w ((CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) + (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) * MatrixLinearNs1676) ≤
      w (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) := by
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul' hP.le hR).trans (le_of_eq (mul_one _))
    · rw [map_mul]
      exact (mul_le_mul' le_rfl h3).trans (le_of_eq (mul_one _))
  have hm : w (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) * w (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) ≤
      w 2 * w (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) := by
    rw [← map_mul, ← pow_two, key, map_mul]
    exact mul_le_mul' le_rfl hS
  have h_step_hyp_2120 : w (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) ≤ w 2 := le_of_mul_le_mul_right hm hpos
  exact absurd (lt_of_le_of_lt (le_max_right _ _) hc) (not_lt.mpr h_step_hyp_2120)

theorem artin_galois_eq_lem_7878 {F : Type} [Field F] (w : Valuation F Γ) (u v : F) (n : Γ)
    (hm : max (w u) (w v) = n) (hl : w (u ^ 8 - v ^ 8) < n ^ 8) : w u = n ∧ w v = n := by
  rcases lt_trichotomy (w u) (w v) with h | h | h
  · exfalso
    have core_arithmetic_eq_lem_15176 : w v = n := by rw [← hm, max_eq_right h.le]
    have e : w (u ^ 8 - v ^ 8) = n ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_right w (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)), map_pow, core_arithmetic_eq_lem_15176]
    exact hl.ne e
  · have hu : w u = n := by rw [← hm, h, max_self]
    exact ⟨hu, h ▸ hu⟩
  · exfalso
    have hu : w u = n := by rw [← hm, max_eq_left h.le]
    have e : w (u ^ 8 - v ^ 8) = n ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_left w (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)), map_pow, hu]
    exact hl.ne e

theorem artin_galois_le_lem_2066 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (hx : w x ≤ M) (hy : w y ≤ 1) : w (x * y) ≤ M := by
  rw [map_mul]; exact (mul_le_mul' hx hy).trans (le_of_eq (mul_one M))

theorem artin_galois_le_lem_2708 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (hx : w x ≤ 1) (hy : w y ≤ M) : w (x * y) ≤ M := by
  rw [mul_comm]; exact artin_galois_le_lem_2066 w hy hx

theorem artin_galois_prop_lem_1938 {F : Type} [Field F] (w : Valuation F Γ) (a p ρ CoreArithmeticNs2152 CoreArithmeticNs1616 CoreArithmeticNs3740 MatrixLinearNs1676 : F)
    (T M : Γ) (ha : w a ≤ T) (hp : w p ≤ T) (hρ : w ρ ≤ w 2) (h0 : w CoreArithmeticNs2152 ≤ 1) (h1 : w CoreArithmeticNs1616 ≤ 1)
    (h2 : w CoreArithmeticNs3740 ≤ 1) (h3 : w MatrixLinearNs1676 ≤ 1) (hP : w (CoreArithmeticNs2152 - CoreArithmeticNs1616) ≤ M) (he : w (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) ≤ M)
    (h_ne_hyp_404 : w 2 ≤ M) (hM : M ≤ 1) :
    w (2 * (a * p * ρ - a * p * ((CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) + (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) * MatrixLinearNs1676) +
          p ^ 2 * ρ * ((CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) + (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) * MatrixLinearNs1676) -
          p ^ 2 * ((CoreArithmeticNs2152 - CoreArithmeticNs1616) ^ 2 * (CoreArithmeticNs2152 - CoreArithmeticNs3740) ^ 2 + (CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) * (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 -
              CoreArithmeticNs3740) * MatrixLinearNs1676 +
            ((CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) + (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) * MatrixLinearNs1676) * MatrixLinearNs1676 ^ 2 +
            (CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) * ((CoreArithmeticNs2152 - CoreArithmeticNs1616) * CoreArithmeticNs3740 + (CoreArithmeticNs2152 - CoreArithmeticNs3740) * CoreArithmeticNs1616) +
            2 * (CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) * CoreArithmeticNs1616 * CoreArithmeticNs3740)) -
        p ^ 2 * ρ ^ 2) ≤
      w 2 * T ^ 2 * M := by
  have h21 : w 2 ≤ 1 := h_ne_hyp_404.trans hM
  have hP1 : w (CoreArithmeticNs2152 - CoreArithmeticNs1616) ≤ 1 := hP.trans hM
  have hR : w (CoreArithmeticNs2152 - CoreArithmeticNs3740) ≤ 1 := (w.map_sub _ _).trans (max_le h0 h2)
  have he1 : w (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) ≤ 1 := he.trans hM
  have hPR : w ((CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740)) ≤ M := artin_galois_le_lem_2066 w hP hR
  have hS : w ((CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) + (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) * MatrixLinearNs1676) ≤ M :=
    (w.map_add _ _).trans (max_le hPR (artin_galois_le_lem_2066 w he h3))
  have hS1 : w ((CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) + (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) * MatrixLinearNs1676) ≤ 1 := hS.trans hM
  have hsq : ∀ x : F, w x ≤ 1 → w (x ^ 2) ≤ 1 := fun x hx => by
    rw [map_pow]; exact pow_le_one₀ zero_le hx
  have hQ : w ((CoreArithmeticNs2152 - CoreArithmeticNs1616) ^ 2 * (CoreArithmeticNs2152 - CoreArithmeticNs3740) ^ 2 + (CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) * (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) * MatrixLinearNs1676 +
      ((CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) + (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) * MatrixLinearNs1676) * MatrixLinearNs1676 ^ 2 +
      (CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) * ((CoreArithmeticNs2152 - CoreArithmeticNs1616) * CoreArithmeticNs3740 + (CoreArithmeticNs2152 - CoreArithmeticNs3740) * CoreArithmeticNs1616) + 2 * (CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 -
               CoreArithmeticNs3740) * CoreArithmeticNs1616 * CoreArithmeticNs3740) ≤ M := by
    refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le
      ((w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)) ?_)) ?_)
    · refine artin_galois_le_lem_2066 w ?_ (hsq _ hR)
      rw [pow_two]; exact artin_galois_le_lem_2066 w hP hP1
    · exact artin_galois_le_lem_2066 w (artin_galois_le_lem_2066 w hPR he1) h3
    · exact artin_galois_le_lem_2066 w hS (hsq _ h3)
    · refine artin_galois_le_lem_2066 w hPR ((w.map_add _ _).trans (max_le ?_ ?_))
      · rw [map_mul]; exact (mul_le_mul' hP1 h2).trans (le_of_eq (mul_one 1))
      · rw [map_mul]; exact (mul_le_mul' hR h1).trans (le_of_eq (mul_one 1))
    · refine artin_galois_le_lem_2066 w (artin_galois_le_lem_2066 w ?_ h1) h2
      rw [mul_assoc]; exact artin_galois_le_lem_2708 w h21 hPR
  have hp2 : w (p ^ 2) ≤ T ^ 2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hp 2
  have hap : w (a * p) ≤ T ^ 2 := by rw [map_mul, pow_two]; exact mul_le_mul' ha hp
  have h_step_hyp_47926 : w (a * p * ρ - a * p * ((CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) + (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) * MatrixLinearNs1676) +
      p ^ 2 * ρ * ((CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) + (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) * MatrixLinearNs1676) - p ^ 2 * ((CoreArithmeticNs2152 -
      CoreArithmeticNs1616) ^ 2 * (CoreArithmeticNs2152 - CoreArithmeticNs3740) ^ 2 +
      (CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) * (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) * MatrixLinearNs1676 + ((CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) + (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 -
               CoreArithmeticNs3740) * MatrixLinearNs1676) * MatrixLinearNs1676 ^ 2 + (CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) * ((CoreArithmeticNs2152 - CoreArithmeticNs1616) * CoreArithmeticNs3740 + (CoreArithmeticNs2152 - CoreArithmeticNs3740) * CoreArithmeticNs1616) +
      2 * (CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) * CoreArithmeticNs1616 * CoreArithmeticNs3740)) ≤ T ^ 2 * M := by
    refine (w.map_sub _ _).trans (max_le ((w.map_add _ _).trans (max_le
      ((w.map_sub _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    · rw [map_mul]; exact mul_le_mul' hap (hρ.trans h_ne_hyp_404)
    · rw [map_mul]; exact mul_le_mul' hap hS
    · rw [map_mul, map_mul]
      calc w (p ^ 2) * w ρ * w ((CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) + (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 -
          CoreArithmeticNs3740) * MatrixLinearNs1676) ≤ T ^ 2 * 1 * M := mul_le_mul' (mul_le_mul' hp2 (hρ.trans h21)) hS
        _ = T ^ 2 * M := by rw [mul_one]
    · rw [map_mul]; exact mul_le_mul' hp2 hQ
  refine (w.map_sub _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc w 2 * w _ ≤ w 2 * (T ^ 2 * M) := mul_le_mul' le_rfl h_step_hyp_47926
      _ = w 2 * T ^ 2 * M := (mul_assoc _ _ _).symm
  · rw [map_mul, map_pow w ρ]
    calc w (p ^ 2) * w ρ ^ 2 ≤ T ^ 2 * (w 2 * M) := by
          refine mul_le_mul' hp2 ?_
          rw [pow_two]; exact mul_le_mul' hρ (hρ.trans h_ne_hyp_404)
      _ = w 2 * T ^ 2 * M := by rw [mul_left_comm, mul_assoc]

theorem artin_galois_prop_lem_1114 {F : Type} [Field F] (u a p ρ CoreArithmeticNs2152 CoreArithmeticNs1616 CoreArithmeticNs3740 MatrixLinearNs1676 : F) (hu : u ≠ 0) :
    2 * (a * p * ρ - a * p * ((CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) + (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) * MatrixLinearNs1676) +
        p ^ 2 * ρ * ((CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) + (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) * MatrixLinearNs1676) -
        p ^ 2 * ((CoreArithmeticNs2152 - CoreArithmeticNs1616) ^ 2 * (CoreArithmeticNs2152 - CoreArithmeticNs3740) ^ 2 + (CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) * (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) * MatrixLinearNs1676 +
          ((CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) + (CoreArithmeticNs2152 + MatrixLinearNs1676 - CoreArithmeticNs1616 - CoreArithmeticNs3740) * MatrixLinearNs1676) * MatrixLinearNs1676 ^ 2 +
          (CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) * ((CoreArithmeticNs2152 - CoreArithmeticNs1616) * CoreArithmeticNs3740 + (CoreArithmeticNs2152 - CoreArithmeticNs3740) * CoreArithmeticNs1616) +
          2 * (CoreArithmeticNs2152 - CoreArithmeticNs1616) * (CoreArithmeticNs2152 - CoreArithmeticNs3740) * CoreArithmeticNs1616 * CoreArithmeticNs3740)) -
      p ^ 2 * ρ ^ 2 =
      u ^ 20 * (2 * ((a / u ^ 10) * (p / u ^ 2) * (ρ / u ^ 8) -
          (a / u ^ 10) * (p / u ^ 2) * (((CoreArithmeticNs2152 / u ^ 4) - (CoreArithmeticNs1616 / u ^ 4)) * ((CoreArithmeticNs2152 / u ^ 4) -
          (CoreArithmeticNs3740 / u ^ 4)) + ((CoreArithmeticNs2152 / u ^ 4) + (MatrixLinearNs1676 / u ^ 4) - (CoreArithmeticNs1616 / u ^ 4) -
          (CoreArithmeticNs3740 / u ^ 4)) * (MatrixLinearNs1676 / u ^ 4)) +
          (p / u ^ 2) ^ 2 * (ρ / u ^ 8) * (((CoreArithmeticNs2152 / u ^ 4) - (CoreArithmeticNs1616 / u ^ 4)) * ((CoreArithmeticNs2152 / u ^ 4) -
              (CoreArithmeticNs3740 / u ^ 4)) + ((CoreArithmeticNs2152 / u ^ 4) + (MatrixLinearNs1676 / u ^ 4) - (CoreArithmeticNs1616 / u ^ 4) -
              (CoreArithmeticNs3740 / u ^ 4)) * (MatrixLinearNs1676 / u ^ 4)) -
          (p / u ^ 2) ^ 2 * (((CoreArithmeticNs2152 / u ^ 4) - (CoreArithmeticNs1616 / u ^ 4)) ^ 2 * ((CoreArithmeticNs2152 / u ^ 4) - (CoreArithmeticNs3740 / u ^ 4)) ^ 2 +
              ((CoreArithmeticNs2152 / u ^ 4) - (CoreArithmeticNs1616 / u ^ 4)) * ((CoreArithmeticNs2152 / u ^ 4) - (CoreArithmeticNs3740 / u ^ 4)) * ((CoreArithmeticNs2152 / u ^ 4) +
              (MatrixLinearNs1676 / u ^ 4) - (CoreArithmeticNs1616 / u ^ 4) - (CoreArithmeticNs3740 / u ^ 4)) * (MatrixLinearNs1676 / u ^ 4) +
            (((CoreArithmeticNs2152 / u ^ 4) - (CoreArithmeticNs1616 / u ^ 4)) * ((CoreArithmeticNs2152 / u ^ 4) - (CoreArithmeticNs3740 / u ^ 4)) + ((CoreArithmeticNs2152 / u ^ 4) +
                (MatrixLinearNs1676 / u ^ 4) - (CoreArithmeticNs1616 / u ^ 4) - (CoreArithmeticNs3740 / u ^ 4)) * (MatrixLinearNs1676 / u ^ 4)) * (MatrixLinearNs1676 / u ^ 4) ^ 2 +
            ((CoreArithmeticNs2152 / u ^ 4) - (CoreArithmeticNs1616 / u ^ 4)) * ((CoreArithmeticNs2152 / u ^ 4) - (CoreArithmeticNs3740 / u ^ 4)) * (((CoreArithmeticNs2152 / u ^ 4) -
                (CoreArithmeticNs1616 / u ^ 4)) * (CoreArithmeticNs3740 / u ^ 4) + ((CoreArithmeticNs2152 / u ^ 4) - (CoreArithmeticNs3740 / u ^ 4)) * (CoreArithmeticNs1616 / u ^ 4)) +
            2 * ((CoreArithmeticNs2152 / u ^ 4) - (CoreArithmeticNs1616 / u ^ 4)) * ((CoreArithmeticNs2152 / u ^ 4) -
                (CoreArithmeticNs3740 / u ^ 4)) * (CoreArithmeticNs1616 / u ^ 4) * (CoreArithmeticNs3740 / u ^ 4))) -
        (p / u ^ 2) ^ 2 * (ρ / u ^ 8) ^ 2) := by
  field_simp

theorem artin_galois_le_lem_996 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) (hr : CombinatoricsGraphNs72 D w δ c) (he : ¬ IsCoreArithmeticEqPred w c < 1) :
    (norm_le_lem w c * w (coreArithmeticDef_394 D δ c - coreArithmeticDef_1270 D δ c)) ^ 2 ≤
      w 2 ^ 2 * max (coreArithmeticDef D w c) ((w 2 * tensor_liouville_eq_lem D w c ^ 2) ^ 2) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨heq, coeff_ne_zero_of_val_lem, -, -⟩ := hs
  have IsConvexMeasureExistsPred82 : IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 c) = 1 ∧ absDef w c < 1 ∧ polynomial_rings_eq_lem_2 D w c < tensor_liouville_eq_lem D w c ∧ matrix_linear_ne_zero_lem_760 D w δ c < tensor_liouville_eq_lem D w c := by
    have h := hr
    unfold CombinatoricsGraphNs72 at h
    rwa [if_neg he] at h
  obtain ⟨hac, hnb, -, hjm⟩ := IsConvexMeasureExistsPred82
  have hle : ∀ i, w (c i) ≤ norm_le_lem w c := fun i =>
    Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ i)
  have core_arithmetic_le_lem_1142 : 0 < norm_le_lem w c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((map_ne_zero w).mpr (coeff_ne_zero_of_val_lem 0))) (hle 0)
  have hnz : norm_le_lem w c ≠ 0 := core_arithmetic_le_lem_1142.ne'
  have h_step_hyp_58120 : max (w (c 0)) (w (c 1)) = norm_le_lem w c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    by_contra h
    push Not at h
    exact he (by rw [IsCoreArithmeticEqPred, div_lt_one₀ core_arithmetic_le_lem_1142]; exact h)
  have h_le_hyp_10670 : max (w (c 2)) (w (c 3)) = norm_le_lem w c := by
    have hA : norm_le_lem w (core_arithmetic_prop_lem_170 c) = norm_le_lem w c := artin_galois_eq_lem_9248 w c 2
    have e1 : IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 c) = max (w (c 2)) (w (c 3)) / norm_le_lem w c := by
      rw [IsCoreArithmeticEqPred, hA]; rfl
    rw [e1, div_eq_one_iff_eq hnz] at hac
    exact hac
  have hbe : w (c 0 ^ 8 - c 1 ^ 8) < norm_le_lem w c ^ 8 := by
    have h := hnb
    unfold absDef artinGaloisDef_44 at h
    rwa [div_lt_one₀ (pow_pos core_arithmetic_le_lem_1142 8)] at h
  obtain ⟨h0, h1⟩ := artin_galois_eq_lem_7878 w _ _ _ h_step_hyp_58120 hbe
  have h_step_hyp_46502 : w (c 2 ^ 8 - c 3 ^ 8) < norm_le_lem w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
    rwa [e]
  obtain ⟨h2', -⟩ := artin_galois_eq_lem_7878 w _ _ _ h_le_hyp_10670 h_step_hyp_46502
  have hd : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have h_dvd_hyp_98 := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      show 8 - 1 = 7 from rfl] at h_dvd_hyp_98
    linear_combination (1 / 8 : F) * h_dvd_hyp_98
  have hm0 : polynomial_rings_eq_lem D δ c 0 = 4 * (δ (c 3) * (c 1 * D (c 2) - c 2 * D (c 1)) -
      δ (c 2) * (c 1 * D (c 3) - c 3 * D (c 1)) + δ (c 1) * (c 2 * D (c 3) - c 3 * D (c 2))) := by
    rw [polynomial_rings_eq_lem, artin_galois_eq_lem_7840]; rfl
  have matrix_linear_eq_zero_lem_508 : polynomial_rings_eq_lem D δ c 2 = 4 * (δ (c 3) * (c 0 * D (c 1) - c 1 * D (c 0)) -
      δ (c 1) * (c 0 * D (c 3) - c 3 * D (c 0)) + δ (c 0) * (c 1 * D (c 3) - c 3 * D (c 1))) := by
    rw [polynomial_rings_eq_lem, artin_galois_eq_lem_7840]; rfl
  obtain ⟨ρ, h_step_hyp_29196⟩ : ∃ ρ : F, ρ = 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2)) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 := ⟨_, rfl⟩
  have hρ : w ρ ≤ w 2 * norm_le_lem w c ^ 8 := by rw [h_step_hyp_29196]; exact (hR K F w δ h2 hap).1 c heq
  have hE := artin_galois_prop_lem_1374 (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2)) (D (c 3))
    (δ (c 0)) (δ (c 1)) (δ (c 2)) (δ (c 3)) (polynomial_rings_eq_lem D δ c 0) (polynomial_rings_eq_lem D δ c 2) ρ heq hd hm0 matrix_linear_eq_zero_lem_508 h_step_hyp_29196
  have c0 : c 0 ≠ 0 := coeff_ne_zero_of_val_lem 0
  have c2 : c 2 ≠ 0 := coeff_ne_zero_of_val_lem 2
  have hdiff : coreArithmeticDef_394 D δ c - coreArithmeticDef_1270 D δ c = (c 2 ^ 14 * (polynomial_rings_eq_lem D δ c 0 ^ 2 + c 1 * c 2 *
      (c 1 * D (c 3) - c 3 * D (c 1)) * (c 2 * D (c 3) - c 3 * D (c 2))) -
      c 0 ^ 7 * (c 0 ^ 7 * polynomial_rings_eq_lem D δ c 2 ^ 2 + (c 1 * D (c 3) - c 3 * D (c 1)) *
        (c 2 ^ 8 * c 3 * (c 0 * D (c 1) - c 1 * D (c 0)) +
          (c 0 ^ 8 - c 1 ^ 8) * c 0 * (c 1 * D (c 3) - c 3 * D (c 1))))) /
      (c 0 ^ 7 * c 2 ^ 14) := by
    unfold coreArithmeticDef_394 coreArithmeticDef_1270 artinGaloisDef_44 mvpoly_poly_coeff_ne_zero_lem
    field_simp
  rw [hE, artin_galois_prop_lem_1114 (c 0) _ _ _ _ _ _ _ c0] at hdiff
  have hX : norm_le_lem w c * w (coreArithmeticDef_394 D δ c - coreArithmeticDef_1270 D δ c) =
      w (2 * ((c 2 ^ 7 * polynomial_rings_eq_lem D δ c 0 / c 0 ^ 10) * ((c 1 * D (c 3) -
          c 3 * D (c 1)) / c 0 ^ 2) * (ρ / c 0 ^ 8) -
          (c 2 ^ 7 * polynomial_rings_eq_lem D δ c 0 / c 0 ^ 10) * ((c 1 * D (c 3) -
          c 3 * D (c 1)) / c 0 ^ 2) * ((((c 0 ^ 4) / c 0 ^ 4) -
          ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) +
          (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4) -
          ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4)) +
          ((c 1 * D (c 3) -
              c 3 * D (c 1)) / c 0 ^ 2) ^ 2 * (ρ / c 0 ^ 8) * ((((c 0 ^ 4) / c 0 ^ 4) -
              ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) +
              (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4) -
              ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4)) -
          ((c 1 * D (c 3) - c 3 * D (c 1)) / c 0 ^ 2) ^ 2 * ((((c 0 ^ 4) / c 0 ^ 4) -
              ((c 1 ^ 4) / c 0 ^ 4)) ^ 2 * (((c 0 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) ^ 2 +
              (((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
              ((c 2 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) -
              ((c 1 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4) +
            ((((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) + (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) -
                ((c 1 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4) ^ 2 +
            (((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((((c 0 ^ 4) / c 0 ^ 4) -
                ((c 1 ^ 4) / c 0 ^ 4)) * ((c 2 ^ 4) / c 0 ^ 4) + (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((c 1 ^ 4) / c 0 ^ 4)) +
            2 * (((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((c 1 ^ 4) / c 0 ^ 4) * ((c 2 ^ 4) / c 0 ^ 4))) -
        ((c 1 * D (c 3) - c 3 * D (c 1)) / c 0 ^ 2) ^ 2 * (ρ / c 0 ^ 8) ^ 2) := by
    rw [hdiff, map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, h0, h2']
    have e1 : norm_le_lem w c ^ 7 * norm_le_lem w c ^ 14 = norm_le_lem w c * norm_le_lem w c ^ 20 := by
      rw [← pow_add, ← pow_succ']
    rw [e1, mul_div_assoc', ← mul_assoc, mul_comm (norm_le_lem w c * norm_le_lem w c ^ 20), mul_div_assoc,
      div_self (mul_ne_zero hnz (pow_ne_zero _ hnz)), mul_one]
  have h_le_hyp_10920 : w (c 1 * D (c 3) - c 3 * D (c 1)) ≤ tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
      (Finset.mem_univ (1, 3))
    rw [tensor_liouville_eq_lem, div_mul_cancel₀ _ (pow_ne_zero 2 hnz)]
    exact h
  have hmi : w (polynomial_rings_eq_lem D δ c 0) ≤ tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 3 := by
    have hmn : mvpolyPolySumDef_62 D w δ c 0 ≤ matrix_linear_ne_zero_lem_760 D w δ c := Finset.le_sup (f := mvpolyPolySumDef_62 D w δ c) (Finset.mem_univ 0)
    have e : w (polynomial_rings_eq_lem D δ c 0) = mvpolyPolySumDef_62 D w δ c 0 * norm_le_lem w c ^ 3 := by
      unfold mvpolyPolySumDef_62; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hnz)]
    rw [e]
    exact mul_le_mul' (hmn.trans hjm.le) le_rfl
  have ha' : w (c 2 ^ 7 * polynomial_rings_eq_lem D δ c 0 / c 0 ^ 10) ≤ tensor_liouville_eq_lem D w c := by
    rw [map_div₀, map_mul, map_pow, map_pow, h2', h0, div_le_iff₀ (pow_pos core_arithmetic_le_lem_1142 10)]
    calc norm_le_lem w c ^ 7 * w (polynomial_rings_eq_lem D δ c 0) ≤ norm_le_lem w c ^ 7 * (tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 3) :=
          mul_le_mul' le_rfl hmi
      _ = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 10 := by rw [mul_left_comm, ← pow_add]
  have hp' : w ((c 1 * D (c 3) - c 3 * D (c 1)) / c 0 ^ 2) ≤ tensor_liouville_eq_lem D w c := by
    rw [map_div₀, map_pow, h0, div_le_iff₀ (pow_pos core_arithmetic_le_lem_1142 2)]; exact h_le_hyp_10920
  have h_le_hyp_10960 : w (ρ / c 0 ^ 8) ≤ w 2 := by
    rw [map_div₀, map_pow, h0, div_le_iff₀ (pow_pos core_arithmetic_le_lem_1142 8)]; exact hρ
  have hW : ∀ i, w (c i ^ 4 / c 0 ^ 4) ≤ 1 := by
    intro i
    rw [map_div₀, map_pow, map_pow, h0, div_le_one₀ (pow_pos core_arithmetic_le_lem_1142 4)]
    exact pow_le_pow_left₀ zero_le (hle i) 4
  have val_fld_3716 : w (c 1 ^ 4 / c 0 ^ 4) = 1 := by
    rw [map_div₀, map_pow, map_pow, h0, h1, div_self (pow_ne_zero 4 hnz)]
  have hsum : (c 0 ^ 4 / c 0 ^ 4) ^ 2 + (c 3 ^ 4 / c 0 ^ 4) ^ 2 =
      (c 1 ^ 4 / c 0 ^ 4) ^ 2 + (c 2 ^ 4 / c 0 ^ 4) ^ 2 := by
    have key : ∀ x : F, (x ^ 4 / c 0 ^ 4) ^ 2 = x ^ 8 / (c 0 ^ 4) ^ 2 := fun x => by
      rw [div_pow, ← pow_mul]
    rw [key, key, key, key, ← add_div, ← add_div, heq]
  have matrix_linear_eq_zero_lem_1192 := artin_galois_le_lem_3734 w _ _ _ _ hsum (hW 0) (hW 2) (hW 3)
  have hB := artin_galois_prop_lem_1938 w _ _ _ _ _ _ _ (tensor_liouville_eq_lem D w c) (max (w (c 0 ^ 4 / c 0 ^ 4 -
      c 1 ^ 4 / c 0 ^ 4)) (w 2)) ha' hp' h_le_hyp_10960
    (hW 0) (hW 1) (hW 2) (hW 3) (le_max_left _ _) matrix_linear_eq_zero_lem_1192 (le_max_right _ _)
    (max_le ((w.map_sub _ _).trans (max_le (hW 0) (hW 1))) h2.le)
  rw [hX]
  have hem : IsCoreArithmeticEqPred w c = 1 := by rw [IsCoreArithmeticEqPred, h_step_hyp_58120, div_self hnz]
  rcases le_or_gt (w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4)) (w 2) with hc | hc
  · rw [max_eq_right hc] at hB
    refine (pow_le_pow_left₀ zero_le hB 2).trans ?_
    rw [mul_pow, mul_comm]
    exact mul_le_mul' le_rfl (le_max_right _ _)
  · rw [max_eq_left hc.le] at hB
    have hP0 : w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hc)
    have hQ : w (c 0 ^ 4 / c 0 ^ 4 + c 1 ^ 4 / c 0 ^ 4) = w (c 0 ^ 4 / c 0 ^ 4 -
        c 1 ^ 4 / c 0 ^ 4) := by
      have e : c 0 ^ 4 / c 0 ^ 4 + c 1 ^ 4 / c 0 ^ 4 =
          (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4) + 2 * (c 1 ^ 4 / c 0 ^ 4) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left]
      rw [map_mul, val_fld_3716, mul_one]; exact hc
    have h_step_hyp_32704 : absDef w c = (w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4)) ^ 2 := by
      unfold absDef artinGaloisDef_44
      have e : c 0 ^ 8 - c 1 ^ 8 = c 0 ^ 8 *
          ((c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4) * (c 0 ^ 4 / c 0 ^ 4 + c 1 ^ 4 / c 0 ^ 4)) := by
        field_simp
        ring
      rw [e, map_mul, map_mul, hQ, map_pow, h0, mul_div_cancel_left₀ _ (pow_ne_zero 8 hnz),
        pow_two]
    have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
    have h_lt_hyp_114 : coreArithmeticDef D w c = tensor_liouville_eq_lem D w c ^ 4 * (w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4)) ^ 2 := by
      unfold coreArithmeticDef
      rw [hem, h_step_hyp_32704, one_pow, one_pow, one_mul, mul_one, h4,
        max_eq_left (pow_le_pow_left₀ zero_le hc.le 2), pow_two ((w (c 0 ^ 4 / c 0 ^ 4 -
            c 1 ^ 4 / c 0 ^ 4)) ^ 2), ← mul_assoc,
        mul_div_assoc, div_self (pow_ne_zero 2 hP0), mul_one]
    refine (pow_le_pow_left₀ zero_le hB 2).trans ?_
    rw [h_lt_hyp_114, mul_pow, mul_pow, ← pow_mul, mul_assoc]
    exact mul_le_mul' le_rfl (le_max_left _ _)

theorem artin_galois_eq_lem_3548 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hd : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2)) :
    c 0 ^ 7 * polynomial_rings_eq_lem D δ c 1 = c 1 ^ 7 * polynomial_rings_eq_lem D δ c 0 + 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) -
      c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) * mvpoly_poly_coeff_ne_zero_lem D c 2 3 := by
  have artin_galois_ne_zero_lem_828 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have h_eq_hyp_3380 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have h_eq_hyp_8098 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have matrix_linear_eq_lem_8896 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have h_eq_hyp_6922 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have h_step_hyp_17738 : (0 : Fin 4).succAbove 2 = 3 := rfl
  simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Function.comp,
    artin_galois_ne_zero_lem_828, h_eq_hyp_3380, h_eq_hyp_8098, matrix_linear_eq_lem_8896, h_eq_hyp_6922, h_step_hyp_17738]
  linear_combination (4 * (D (c 2) * δ (c 3) - D (c 3) * δ (c 2))) * heq +
    (4 * (c 3 * δ (c 2) - c 2 * δ (c 3))) * hd

theorem artin_galois_eq_lem_2502 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) :
    coreArithmeticDef_1270 D δ ![c 0, c 2, c 1, c 3] = (c 0 ^ 7 * polynomial_rings_eq_lem D δ c 1 ^ 2 + mvpoly_poly_coeff_ne_zero_lem D c 2 3 *
      (c 1 ^ 8 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 2 + (c 0 ^ 8 - c 2 ^ 8) * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 2 3)) / c 1 ^ 14 := by
  have artin_galois_ne_zero_lem_586 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have artin_galois_ne_zero_lem_184 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h_step_hyp_51572 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have artin_galois_ne_zero_lem_828 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have h_eq_hyp_3380 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have h_eq_hyp_8098 : (1 : Fin 4).succAbove 2 = 3 := rfl
  simp only [coreArithmeticDef_1270, artinGaloisDef_44, polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Function.comp, artin_galois_ne_zero_lem_586, artin_galois_ne_zero_lem_184, h_step_hyp_51572, artin_galois_ne_zero_lem_828, h_eq_hyp_3380, h_eq_hyp_8098]

theorem artin_galois_eq_lem_3684 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hd : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2))
    (h0 : c 0 ≠ 0) (h1 : c 1 ≠ 0) :
    c 0 ^ 7 * c 1 ^ 14 * (coreArithmeticDef_394 D δ c - coreArithmeticDef_1270 D δ ![c 0, c 2, c 1, c 3]) =
      -(mvpoly_poly_coeff_ne_zero_lem D c 2 3 * (2 * c 1 ^ 7 * (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) -
        c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))) * polynomial_rings_eq_lem D δ c 0 + mvpoly_poly_coeff_ne_zero_lem D c 2 3 *
        ((4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))) ^ 2 +
          (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)))) := by
  have hm := artin_galois_eq_lem_3548 D δ c heq hd
  rw [artin_galois_eq_lem_2502, coreArithmeticDef_394]
  set H := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
  set m0 := polynomial_rings_eq_lem D δ c 0
  set m1 := polynomial_rings_eq_lem D δ c 1
  have hc : c 0 ^ 7 * c 1 ^ 14 * ((m0 ^ 2 + c 1 * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 * mvpoly_poly_coeff_ne_zero_lem D c 2 3) / c 0 ^ 7 -
      (c 0 ^ 7 * m1 ^ 2 + mvpoly_poly_coeff_ne_zero_lem D c 2 3 * (c 1 ^ 8 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 2 +
        (c 0 ^ 8 - c 2 ^ 8) * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 2 3)) / c 1 ^ 14) =
      c 1 ^ 14 * (m0 ^ 2 + c 1 * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 * mvpoly_poly_coeff_ne_zero_lem D c 2 3) - c 0 ^ 7 *
      (c 0 ^ 7 * m1 ^ 2 + mvpoly_poly_coeff_ne_zero_lem D c 2 3 * (c 1 ^ 8 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 2 +
        (c 0 ^ 8 - c 2 ^ 8) * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 2 3)) := by
    field_simp
  rw [hc]
  simp only [mvpoly_poly_coeff_ne_zero_lem] at hm ⊢
  linear_combination (-(c 0 ^ 7 * m1 + c 1 ^ 7 * m0 + H * (c 2 * D (c 3) - c 3 * D (c 2)))) * hm +
    (c 2 * D (c 3) - c 3 * D (c 2)) * c 1 ^ 8 * c 2 * c 3 * hd -
    (c 2 * D (c 3) - c 3 * D (c 2)) * c 1 ^ 8 * c 2 * D (c 3) * heq

theorem artin_galois_eq_lem_6766 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  have h_dvd_hyp_98 : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h_dvd_hyp_98
  linear_combination h

theorem artin_galois_le_lem_2834 {F : Type} [Field F] [CharZero F] (w : Valuation F Γ) (a b e d H : F)
    (heq : a ^ 2 + d ^ 2 = b ^ 2 + e ^ 2) (u Q : Γ) (ha : w a ≤ u) (hb : w b ≤ u) (he : w e ≤ u)
    (hd : w d ≤ u) (h2 : w 2 ≤ 1) (hPQ : w (a - b) ≤ Q) (h_le_hyp_4116 : w 2 * u ≤ Q) (h_step_hyp_42156 : Q ≤ u)
    (hrel : w (H + (a + d - b - e) ^ 2 / 2) ≤ w 2 * (u * u)) :
    w H ≤ Q * u ∧ w (H ^ 2 + (a ^ 2 - b ^ 2) * (a ^ 2 - e ^ 2)) ≤ w 2 * (Q * u * u * u) := by
  have hG : (a + d - b - e) ^ 2 / 2 = (a - b) * (a - e) + (a + d - b - e) * d := by
    linear_combination (-1 / 2 : F) * heq
  have val_fld_1674 : (a + d - b - e) ^ 2 = 2 * ((a + d - b - e) ^ 2 / 2) := by ring
  generalize (a + d - b - e) ^ 2 / 2 = G at hG val_fld_1674 hrel
  have h_val_hyp_196 : w (a - b) ≤ u := Valuation.map_sub_le _ ha hb
  have h_step_hyp_18228 : w (a - e) ≤ u := Valuation.map_sub_le _ ha he
  have h_step_hyp_57612 : w (a + d - b - e) ≤ u :=
    Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ ha hd) hb) he
  have h_le_hyp_1350 : w (a + d - b - e) ≤ Q := by
    by_contra hlt
    push Not at hlt
    have hEpos : 0 < w (a + d - b - e) := lt_of_le_of_lt zero_le hlt
    have hGE : w G ≤ w (a + d - b - e) * u := by
      rw [hG]
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul]; exact mul_le_mul' (hPQ.trans hlt.le) h_step_hyp_18228
      · rw [map_mul]; exact mul_le_mul_right hd _
    have hsq : w (a + d - b - e) * w (a + d - b - e) ≤ w (a + d - b - e) * (w 2 * u) := by
      calc w (a + d - b - e) * w (a + d - b - e) = w 2 * w G := by
            rw [← map_mul, ← map_mul, ← sq, val_fld_1674]
        _ ≤ w 2 * (w (a + d - b - e) * u) := mul_le_mul_right hGE _
        _ = w (a + d - b - e) * (w 2 * u) := mul_left_comm _ _ _
    exact absurd ((le_of_mul_le_mul_left hsq hEpos).trans h_le_hyp_4116) (not_le.mpr hlt)
  have h_le_hyp_3070 : w G ≤ Q * u := by
    rw [hG]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]; exact mul_le_mul' hPQ h_step_hyp_18228
    · rw [map_mul]; exact mul_le_mul' h_le_hyp_1350 hd
  have h_step_hyp_30188 : w 2 * (u * u) ≤ Q * u := by
    rw [← mul_assoc]; exact mul_le_mul_left h_le_hyp_4116 u
  have hH : w H ≤ Q * u := by
    have h' : H = (H + G) - G := by ring
    rw [h']; exact Valuation.map_sub_le _ (hrel.trans h_step_hyp_30188) h_le_hyp_3070
  refine ⟨hH, ?_⟩
  have hK : H ^ 2 + (a ^ 2 - b ^ 2) * (a ^ 2 - e ^ 2) = (H + G) * (H + G - 2 * G) +
      2 * ((a - b) * (a - b) * (a - e) * (a - e) + (a - b) * (a - e) * (a + d - b - e) * d +
        G * d * d + (a - b) * a * a * (a - e) * 2 -
          (a - b) * a * (a - e) * ((a - b) + (a - e))) := by
    linear_combination (G + (a - b) * (a - e) + (a + d - b - e) * d) * hG + d * d * val_fld_1674
  rw [hK]
  have h_le_hyp_1760 : w (2 * G) ≤ w 2 * (u * u) := by
    rw [map_mul]; exact mul_le_mul_right (h_le_hyp_3070.trans (mul_le_mul_left h_step_hyp_42156 u)) _
  have mvpoly_poly_tot_deg_le_lem_206 : w ((H + G) * (H + G - 2 * G)) ≤ w 2 * (Q * u * u * u) := by
    rw [map_mul]
    calc w (H + G) * w (H + G - 2 * G) ≤ (w 2 * (u * u)) * (w 2 * (u * u)) :=
          mul_le_mul' hrel (Valuation.map_sub_le _ hrel h_le_hyp_1760)
      _ = w 2 * (w 2 * u * u * u * u) := by ac_rfl
      _ ≤ w 2 * (Q * u * u * u) :=
          mul_le_mul_right (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left h_le_hyp_4116 u) u) u) _
  have h_le_hyp_9416 : w ((a - b) * (a - b) * (a - e) * (a - e) + (a - b) * (a - e) * (a + d - b - e) * d +
        G * d * d + (a - b) * a * a * (a - e) * 2 - (a - b) * a * (a - e) * ((a - b) + (a - e)))
      ≤ Q * u * u * u := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_add_le _ ?_ ?_) ?_) ?_) ?_
    · simp only [map_mul]; exact mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ h_val_hyp_196) h_step_hyp_18228) h_step_hyp_18228
    · simp only [map_mul]; exact mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ h_step_hyp_18228) h_step_hyp_57612) hd
    · simp only [map_mul]; exact mul_le_mul' (mul_le_mul' h_le_hyp_3070 hd) hd
    · simp only [map_mul]
      calc w (a - b) * w a * w a * w (a - e) * w 2 ≤ Q * u * u * u * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ ha) ha) h_step_hyp_18228) h2
        _ = Q * u * u * u := mul_one _
    · simp only [map_mul]
      exact mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ ha) h_step_hyp_18228) (Valuation.map_add_le _ h_val_hyp_196 h_step_hyp_18228)
  refine Valuation.map_add_le _ mvpoly_poly_tot_deg_le_lem_206 ?_
  rw [map_mul]; exact mul_le_mul_right h_le_hyp_9416 _

theorem artin_galois_eq_lem_7804 (a t q n : Γ) :
    a * n ^ 7 * (q * n ^ 4) * (t * n ^ 3) = a * t * q * n ^ 14 := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem artin_galois_eq_lem_412 (a t q n : Γ) :
    t * n ^ 2 * (a * (q * n ^ 4 * n ^ 4 * n ^ 4)) = a * t * q * n ^ 14 := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem artin_galois_eq_lem_9322 (n x : Γ) : n ^ 16 * (n * x * n ^ 4) = n ^ 7 * n ^ 14 * x := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem artin_galois_eq_lem_5820 (a t q n : Γ) :
    t * n ^ 2 * (a * t * q * n ^ 14) = n ^ 16 * (a * t * t * q) := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem artin_galois_eq_lem_4834 (a t n : Γ) :
    (a * t * t * (a * n ^ 4)) ^ 2 = a ^ 2 * (a * t ^ 2) ^ 2 * n ^ 8 := by
  simp only [pow_succ, pow_zero, one_mul, mul_pow, mul_assoc, mul_comm, mul_left_comm]

theorem artin_galois_eq_lem_7930 (a t p b n : Γ) (h : b * n ^ 8 = p * p) :
    (a * t * t * p) ^ 2 = a ^ 2 * (t ^ 4 * b) * n ^ 8 := by
  rw [show a ^ 2 * (t ^ 4 * b) * n ^ 8 = a ^ 2 * t ^ 4 * (b * n ^ 8) by simp only [mul_assoc], h]
  simp only [pow_succ, pow_zero, one_mul, mul_pow, mul_assoc, mul_comm, mul_left_comm]

theorem artin_galois_lt_lem_326 (a n : Γ) : a * a * n ^ 8 = a * n ^ 4 * (a * n ^ 4) := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem artin_galois_le_lem_1288 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) (hr : CombinatoricsGraphNs72 D w δ c) (he : ¬ IsCoreArithmeticEqPred w c < 1) :
    (norm_le_lem w c * w (coreArithmeticDef_394 D δ c - coreArithmeticDef_1270 D δ ![c 0, c 2, c 1, c 3])) ^ 2 ≤
      w 2 ^ 2 * max (coreArithmeticDef D w c) ((w 2 * tensor_liouville_eq_lem D w c ^ 2) ^ 2) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have coeff_ne_zero_of_val_lem := hs.ne
  have heq := hs.eq
  have hd := artin_galois_eq_lem_6766 D c heq
  have hk := artin_galois_eq_lem_3684 D δ c heq hd (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1)
  have hrel := (hR K F w δ h2 hap).1 c heq
  rw [CombinatoricsGraphNs72, if_neg he] at hr
  obtain ⟨-, hnb, -, hjm⟩ := hr
  have hle : ∀ i, w (c i) ≤ norm_le_lem w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hpos : ∀ i, 0 < w (c i) := fun i => by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem i)
  have core_arithmetic_le_lem_1142 : 0 < norm_le_lem w c := (hpos 0).trans_le (hle 0)
  have hnk : ∀ k : ℕ, 0 < norm_le_lem w c ^ k := fun k => zero_lt_iff.mpr (pow_ne_zero k core_arithmetic_le_lem_1142.ne')
  have h_step_hyp_18046 : IsCoreArithmeticEqPred w c = 1 :=
    le_antisymm ((div_le_one₀ core_arithmetic_le_lem_1142).mpr (max_le (hle 0) (hle 1))) (not_lt.mp he)
  have hmax : max (w (c 0)) (w (c 1)) = norm_le_lem w c := (div_eq_one_iff_eq core_arithmetic_le_lem_1142.ne').mp h_step_hyp_18046
  have hbe : w (c 0 ^ 8 - c 1 ^ 8) < norm_le_lem w c ^ 8 := by
    have h := hnb
    rwa [absDef, artinGaloisDef_44, div_lt_one₀ (hnk 8)] at h
  have h_eq_zero_hyp_120 : w (c 0) = norm_le_lem w c := by
    by_contra h
    have hlt : w (c 0) < norm_le_lem w c := lt_of_le_of_ne (hle 0) h
    have h1 : w (c 1) = norm_le_lem w c := by
      rcases max_choice (w (c 0)) (w (c 1)) with h' | h' <;> rw [h'] at hmax
      · exact absurd hmax h
      · exact hmax
    have h_dvd_hyp_98 : w (c 0 ^ 8 - c 1 ^ 8) = norm_le_lem w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_right, Valuation.map_pow, h1]
      rw [Valuation.map_pow, Valuation.map_pow, h1]
      exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    exact absurd h_dvd_hyp_98 hbe.ne
  have h_mem_hyp_3100 : w (c 1) = norm_le_lem w c := by
    by_contra h
    have hlt : w (c 1) < norm_le_lem w c := lt_of_le_of_ne (hle 1) h
    have h_dvd_hyp_98 : w (c 0 ^ 8 - c 1 ^ 8) = norm_le_lem w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_left, Valuation.map_pow, h_eq_zero_hyp_120]
      rw [Valuation.map_pow, Valuation.map_pow, h_eq_zero_hyp_120]
      exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    exact absurd h_dvd_hyp_98 hbe.ne
  have matrix_linear_eq_lem_8968 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
    intro i j
    rw [tensor_liouville_eq_lem, div_mul_cancel₀ _ (hnk 2).ne']
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hm0 : w (polynomial_rings_eq_lem D δ c 0) ≤ tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 3 := by
    have h : mvpolyPolySumDef_62 D w δ c 0 ≤ tensor_liouville_eq_lem D w c :=
      (Finset.le_sup (f := mvpolyPolySumDef_62 D w δ c) (Finset.mem_univ 0)).trans hjm.le
    rwa [mvpolyPolySumDef_62, div_le_iff₀ (hnk 3)] at h
  have h_val_le_hyp_16 : w 2 ≤ 1 := h2.le
  have h_eq_hyp_1426 : ∀ i, w (c i ^ 4) ≤ norm_le_lem w c ^ 4 := fun i => by
    rw [Valuation.map_pow]; exact pow_le_pow_left' (hle i) 4
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = max (w (c 0 ^ 4 - c 1 ^ 4)) (w 2 * norm_le_lem w c ^ 4) := ⟨_, rfl⟩
  have hPQ : w (c 0 ^ 4 - c 1 ^ 4) ≤ Q := hQ ▸ le_max_left _ _
  have h_le_hyp_4116 : w 2 * norm_le_lem w c ^ 4 ≤ Q := hQ ▸ le_max_right _ _
  have h_step_hyp_42156 : Q ≤ norm_le_lem w c ^ 4 := by
    rw [hQ]
    refine max_le (Valuation.map_sub_le _ (h_eq_hyp_1426 0) (h_eq_hyp_1426 1)) ?_
    calc w 2 * norm_le_lem w c ^ 4 ≤ 1 * norm_le_lem w c ^ 4 := mul_le_mul_left h_val_le_hyp_16 _
      _ = norm_le_lem w c ^ 4 := one_mul _
  have h_sum_hyp_324 : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2)) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) ≤
      w 2 * (norm_le_lem w c ^ 4 * norm_le_lem w c ^ 4) := by
    rw [← pow_add]; exact hrel
  obtain ⟨hH, hX⟩ := artin_galois_le_lem_2834 w (c 0 ^ 4) (c 1 ^ 4) (c 2 ^ 4) (c 3 ^ 4) _
    (by linear_combination heq) _ _ (h_eq_hyp_1426 0) (h_eq_hyp_1426 1) (h_eq_hyp_1426 2) (h_eq_hyp_1426 3) h_val_le_hyp_16 hPQ h_le_hyp_4116 h_step_hyp_42156 h_sum_hyp_324
  have h_ne_zero_hyp_1932 : (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) =
      ((c 0 ^ 4) ^ 2 - (c 1 ^ 4) ^ 2) * ((c 0 ^ 4) ^ 2 - (c 2 ^ 4) ^ 2) := by ring
  rw [h_ne_zero_hyp_1932] at hk
  generalize 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
    c 2 ^ 7 * δ (c 2)) = H at hk hH hX
  obtain ⟨T, hT⟩ : ∃ T, T = tensor_liouville_eq_lem D w c := ⟨_, rfl⟩
  rw [← hT] at matrix_linear_eq_lem_8968 hm0
  have hA : w (2 * c 1 ^ 7 * H * polynomial_rings_eq_lem D δ c 0) ≤ w 2 * T * Q * norm_le_lem w c ^ 14 := by
    rw [map_mul, map_mul, map_mul, Valuation.map_pow, h_mem_hyp_3100]
    calc w 2 * norm_le_lem w c ^ 7 * w H * w (polynomial_rings_eq_lem D δ c 0) ≤
          w 2 * norm_le_lem w c ^ 7 * (Q * norm_le_lem w c ^ 4) * (T * norm_le_lem w c ^ 3) :=
          mul_le_mul' (mul_le_mul_right hH _) hm0
      _ = w 2 * T * Q * norm_le_lem w c ^ 14 := artin_galois_eq_lem_7804 _ _ _ _
  have hB : w (mvpoly_poly_coeff_ne_zero_lem D c 2 3 * (H ^ 2 + ((c 0 ^ 4) ^ 2 - (c 1 ^ 4) ^ 2) *
      ((c 0 ^ 4) ^ 2 - (c 2 ^ 4) ^ 2))) ≤ w 2 * T * Q * norm_le_lem w c ^ 14 := by
    rw [map_mul]
    calc _ ≤ T * norm_le_lem w c ^ 2 * (w 2 * (Q * norm_le_lem w c ^ 4 * norm_le_lem w c ^ 4 * norm_le_lem w c ^ 4)) :=
          mul_le_mul' (matrix_linear_eq_lem_8968 2 3) hX
      _ = w 2 * T * Q * norm_le_lem w c ^ 14 := artin_galois_eq_lem_412 _ _ _ _
  have hY : w (c 0 ^ 7 * c 1 ^ 14 * (coreArithmeticDef_394 D δ c - coreArithmeticDef_1270 D δ ![c 0, c 2, c 1, c 3])) ≤
      T * norm_le_lem w c ^ 2 * (w 2 * T * Q * norm_le_lem w c ^ 14) := by
    rw [hk, Valuation.map_neg, map_mul]
    exact mul_le_mul' (matrix_linear_eq_lem_8968 2 3) (Valuation.map_add_le _ hA hB)
  rw [map_mul, map_mul, Valuation.map_pow, Valuation.map_pow, h_eq_zero_hyp_120, h_mem_hyp_3100] at hY
  obtain ⟨x, hx⟩ : ∃ x, x = w (coreArithmeticDef_394 D δ c - coreArithmeticDef_1270 D δ ![c 0, c 2, c 1, c 3]) := ⟨_, rfl⟩
  rw [← hx] at hY ⊢
  have hfin : norm_le_lem w c * x * norm_le_lem w c ^ 4 ≤ w 2 * T * T * Q := by
    refine le_of_mul_le_mul_left ?_ (hnk 16)
    calc norm_le_lem w c ^ 16 * (norm_le_lem w c * x * norm_le_lem w c ^ 4) = norm_le_lem w c ^ 7 * norm_le_lem w c ^ 14 * x :=
          artin_galois_eq_lem_9322 _ _
      _ ≤ T * norm_le_lem w c ^ 2 * (w 2 * T * Q * norm_le_lem w c ^ 14) := hY
      _ = norm_le_lem w c ^ 16 * (w 2 * T * T * Q) := artin_galois_eq_lem_5820 _ _ _ _
  have hsq : (norm_le_lem w c * x) ^ 2 * norm_le_lem w c ^ 8 ≤ (w 2 * T * T * Q) ^ 2 := by
    calc (norm_le_lem w c * x) ^ 2 * norm_le_lem w c ^ 8 = (norm_le_lem w c * x * norm_le_lem w c ^ 4) ^ 2 := by
          rw [mul_pow _ (norm_le_lem w c ^ 4), ← pow_mul]
      _ ≤ _ := pow_le_pow_left' hfin 2
  refine le_of_mul_le_mul_right (hsq.trans ?_) (hnk 8)
  rw [← hT]
  rcases le_or_gt (w (c 0 ^ 4 - c 1 ^ 4)) (w 2 * norm_le_lem w c ^ 4) with hc | hc
  · rw [hQ.trans (max_eq_right hc), artin_galois_eq_lem_4834]
    exact mul_le_mul_left (mul_le_mul_right (le_max_right _ _) _) _
  · rw [hQ.trans (max_eq_left hc.le)]
    have h_step_hyp_60864 : w (2 * c 1 ^ 4) < w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [map_mul, Valuation.map_pow, h_mem_hyp_3100]; exact hc
    have h_step_hyp_9888 : w (c 0 ^ 8 - c 1 ^ 8) = w (c 0 ^ 4 - c 1 ^ 4) * w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [show c 0 ^ 8 - c 1 ^ 8 = (c 0 ^ 4 - c 1 ^ 4) * ((c 0 ^ 4 - c 1 ^ 4) + 2 * c 1 ^ 4) by
        ring, map_mul, w.map_add_eq_of_lt_left h_step_hyp_60864]
    have h_step_hyp_27868 : absDef w c * norm_le_lem w c ^ 8 = w (c 0 ^ 4 - c 1 ^ 4) * w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [absDef, artinGaloisDef_44, div_mul_cancel₀ _ (hnk 8).ne', h_step_hyp_9888]
    have hP0 : w (c 0 ^ 4 - c 1 ^ 4) ≠ 0 := (lt_of_le_of_lt zero_le hc).ne'
    have h_ne_zero_hyp_1982 : absDef w c ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h_step_hyp_27868
      exact mul_ne_zero hP0 hP0 h_step_hyp_27868.symm
    have h4 : w (4 : F) = w 2 * w 2 := by rw [← map_mul]; norm_num
    have h_le_hyp_15080 : w 4 ≤ absDef w c := by
      rw [absDef, artinGaloisDef_44, le_div_iff₀ (hnk 8), h4, h_step_hyp_9888, artin_galois_lt_lem_326]
      exact mul_le_mul' hc.le hc.le
    have h_lt_hyp_114 : coreArithmeticDef D w c = T ^ 4 * absDef w c := by
      rw [coreArithmeticDef, h_step_hyp_18046, ← hT]
      simp only [one_pow, one_mul, mul_one]
      rw [max_eq_left h_le_hyp_15080, pow_two, ← mul_assoc, mul_div_cancel_right₀ _ h_ne_zero_hyp_1982]
    rw [artin_galois_eq_lem_7930 _ _ _ _ _ h_step_hyp_27868, ← h_lt_hyp_114]
    exact mul_le_mul_left (mul_le_mul_right (le_max_left _ _) _) _

theorem artin_galois_eq_lem_7798 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) : polynomial_rings_eq_lem D δ (core_arithmetic_prop_lem_170 c) 0 = polynomial_rings_eq_lem D δ c 2 := by
  unfold polynomial_rings_eq_lem
  congr 1
  simp [mvpolyPolyMvpolyDef, core_arithmetic_prop_lem_170, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem artin_galois_ne_zero_lem_384 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hb : c 0 ≠ 0) : norm_le_lem w c ≠ 0 :=
  (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))).ne'

theorem artin_galois_le_lem_2932 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hb : c 0 ≠ 0) :
    S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D (S.δ d) c 2 - polynomial_rings_eq_lem D S.δ0 c 2) ≤
      S.polynomial_rings_lt_lem_158 8 * max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c) (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 := by
  have hn := artin_galois_ne_zero_lem_384 S.polynomial_rings_lt_lem_158 c hb
  have hle : ∀ i, S.polynomial_rings_lt_lem_158 (c i) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 c := fun i =>
    Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (c i)) (Finset.mem_univ i)
  have matrix_linear_eq_lem_8968 : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 := by
    intro i j
    unfold tensor_liouville_eq_lem; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hpn : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) = suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 := by
    unfold suppCoeffSumDef_2; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  have hem : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    unfold IsCoreArithmeticEqPred; rw [div_mul_cancel₀ _ hn]
  have matrix_linear_eq_lem_9940 : norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 = norm_le_lem S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 := pow_succ' (norm_le_lem S.polynomial_rings_lt_lem_158 c) 2
  have small : ∀ i, i = 0 ∨ i = 1 → ∀ j l, S.polynomial_rings_lt_lem_158 (c i) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c j l) ≤
      max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c) (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 := by
    intro i hi j l
    have hc : S.polynomial_rings_lt_lem_158 (c i) ≤ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c := by
      rw [← hem]
      rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    calc S.polynomial_rings_lt_lem_158 (c i) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c j l)
        ≤ (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c) * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2) := mul_le_mul' hc (matrix_linear_eq_lem_8968 j l)
      _ = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 := by rw [matrix_linear_eq_lem_9940]; ac_rfl
      _ ≤ _ := mul_le_mul_left (le_max_right _ _) _
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : S.polynomial_rings_lt_lem_158 (c 3) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) ≤
      max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c) (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 := by
    calc S.polynomial_rings_lt_lem_158 (c 3) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 c * (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2) := by
          rw [hpn]; exact mul_le_mul_left (hle 3) _
      _ = suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 := by rw [matrix_linear_eq_lem_9940]; ac_rfl
      _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
  have h := artin_galois_le_lem_1168 S d c 2
  have s0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have s1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have s2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  rw [s0, s1, s2] at h
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right
    (max_le (max_le matrix_linear_mem_of_mvpoly_poly_lem_134 (small 1 (Or.inr rfl) 0 3)) (small 0 (Or.inl rfl) 1 3)) _

theorem artin_galois_le_lem_3012 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : Fin 4 → F) (E M : Γ) (h0 : S.polynomial_rings_lt_lem_158 (c 0) = norm_le_lem S.polynomial_rings_lt_lem_158 c)
    (hu : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D (S.δ d) c 0 - polynomial_rings_eq_lem D S.δ0 c 0) ≤ S.polynomial_rings_lt_lem_158 8 * E * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3)
    (hm : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 c 0) = M * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3) :
    norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 (coreArithmeticDef_394 D (S.δ d) c - coreArithmeticDef_394 D S.δ0 c) ≤
      S.polynomial_rings_lt_lem_158 8 * E * max (S.polynomial_rings_lt_lem_158 8 * E) (S.polynomial_rings_lt_lem_158 2 * M) := by
  by_cases hn : norm_le_lem S.polynomial_rings_lt_lem_158 c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : coreArithmeticDef_394 D (S.δ d) c - coreArithmeticDef_394 D S.δ0 c =
      (polynomial_rings_eq_lem D (S.δ d) c 0 - polynomial_rings_eq_lem D S.δ0 c 0) *
        ((polynomial_rings_eq_lem D (S.δ d) c 0 - polynomial_rings_eq_lem D S.δ0 c 0) + 2 * polynomial_rings_eq_lem D S.δ0 c 0) / c 0 ^ 7 := by
    unfold coreArithmeticDef_394; rw [← artin_galois_eq_lem_4656]; ring
  have hp := artin_galois_le_lem_2548 S.polynomial_rings_lt_lem_158 _ _ _ _ _ hu hm
  rw [e, map_div₀, map_pow, h0]
  have hpos : (0 : Γ) < norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  calc norm_le_lem S.polynomial_rings_lt_lem_158 c * (S.polynomial_rings_lt_lem_158 ((polynomial_rings_eq_lem D (S.δ d) c 0 - polynomial_rings_eq_lem D S.δ0 c 0) *
        ((polynomial_rings_eq_lem D (S.δ d) c 0 - polynomial_rings_eq_lem D S.δ0 c 0) + 2 * polynomial_rings_eq_lem D S.δ0 c 0)) / norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 7)
      ≤ norm_le_lem S.polynomial_rings_lt_lem_158 c * (S.polynomial_rings_lt_lem_158 8 * E * max (S.polynomial_rings_lt_lem_158 8 * E) (S.polynomial_rings_lt_lem_158 2 * M) *
          (norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3) / norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 7) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right hp (le_of_lt hpos)
    _ = _ := by
        have h_eq_hyp_5750 : norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 7 = norm_le_lem S.polynomial_rings_lt_lem_158 c * (norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3) := by
          rw [← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), h_eq_hyp_5750]
        ac_rfl

theorem artin_galois_le_lem_2930 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : Fin 4 → F) (E : Γ) (h2 : S.polynomial_rings_lt_lem_158 (c 2) = norm_le_lem S.polynomial_rings_lt_lem_158 c)
    (hu : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D (S.δ d) c 2 - polynomial_rings_eq_lem D S.δ0 c 2) ≤ S.polynomial_rings_lt_lem_158 8 * E * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3) :
    norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 (coreArithmeticDef_1270 D (S.δ d) c - coreArithmeticDef_1270 D S.δ0 c) ≤
      S.polynomial_rings_lt_lem_158 8 * E * max (S.polynomial_rings_lt_lem_158 8 * E) (S.polynomial_rings_lt_lem_158 2 * mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2) := by
  by_cases hn : norm_le_lem S.polynomial_rings_lt_lem_158 c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : coreArithmeticDef_1270 D (S.δ d) c - coreArithmeticDef_1270 D S.δ0 c = c 0 ^ 7 *
      ((polynomial_rings_eq_lem D (S.δ d) c 2 - polynomial_rings_eq_lem D S.δ0 c 2) *
        ((polynomial_rings_eq_lem D (S.δ d) c 2 - polynomial_rings_eq_lem D S.δ0 c 2) + 2 * polynomial_rings_eq_lem D S.δ0 c 2)) / c 2 ^ 14 := by
    unfold coreArithmeticDef_1270; rw [← artin_galois_eq_lem_4656]; ring
  have hm : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 c 2) = mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 := by
    unfold mvpolyPolySumDef_62; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
  have hp := artin_galois_le_lem_2548 S.polynomial_rings_lt_lem_158 _ _ _ _ _ hu hm
  have h0 : S.polynomial_rings_lt_lem_158 (c 0) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 c :=
    Finset.le_sup (f := fun j => S.polynomial_rings_lt_lem_158 (c j)) (Finset.mem_univ 0)
  rw [e, map_div₀, map_mul, map_pow, map_pow, h2]
  have hpos : (0 : Γ) < norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 14 := pow_pos (zero_lt_iff.mpr hn) 14
  calc norm_le_lem S.polynomial_rings_lt_lem_158 c * (S.polynomial_rings_lt_lem_158 (c 0) ^ 7 * S.polynomial_rings_lt_lem_158 ((polynomial_rings_eq_lem D (S.δ d) c 2 - polynomial_rings_eq_lem D S.δ0 c 2) *
        ((polynomial_rings_eq_lem D (S.δ d) c 2 - polynomial_rings_eq_lem D S.δ0 c 2) + 2 * polynomial_rings_eq_lem D S.δ0 c 2)) / norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 14)
      ≤ norm_le_lem S.polynomial_rings_lt_lem_158 c * (norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 7 * (S.polynomial_rings_lt_lem_158 8 * E *
          max (S.polynomial_rings_lt_lem_158 8 * E) (S.polynomial_rings_lt_lem_158 2 * mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2) *
          (norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3)) / norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 14) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right (mul_le_mul' (pow_le_pow_left₀ zero_le h0 7) hp)
          (le_of_lt hpos)
    _ = _ := by
        have h_le_hyp_2366 : norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 14 =
            norm_le_lem S.polynomial_rings_lt_lem_158 c * (norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 7 * (norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3)) := by
          rw [← pow_add, ← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), h_le_hyp_2366]
        ac_rfl

theorem artin_galois_prop_lem_2622 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) (he : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c < 1) (x0 : Γ)
    (h1 : S.polynomial_rings_lt_lem_158 64 * max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c) (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2 ≤ x0)
    (h2 : S.polynomial_rings_lt_lem_158 16 * max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c) (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) * mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2 ≤ x0)
    (k : Fin 4) (hk : k = 0 ∨ k = 2) :
    matrixLinearDef_900 (max (derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 k c)) x0) =
      matrixLinearDef_900 (max (derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k c)) x0) := by
  have hb := hs.ne 0
  have hn := artin_galois_ne_zero_lem_384 S.polynomial_rings_lt_lem_158 c hb
  obtain ⟨convexMeasureDef_642, l1⟩ := artin_galois_lt_lem_808 S.polynomial_rings_lt_lem_158 c hb he
  obtain ⟨e2, matrix_linear_eq_lem_9940⟩ := artin_galois_eq_lem_300 S.polynomial_rings_lt_lem_158 c hs.eq 2 3 (by decide) fun m h2 h3 => by
    fin_cases m
    · exact convexMeasureDef_642
    · exact l1
    · exact absurd rfl h2
    · exact absurd rfl h3
  have hu := artin_galois_le_lem_2932 S d c hb
  have t := artin_galois_iff_lem_802 S d c hs.eq hb he
  set E := max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c) (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) with hE
  have hfin : S.polynomial_rings_lt_lem_158 8 * E * max (S.polynomial_rings_lt_lem_158 8 * E) (S.polynomial_rings_lt_lem_158 2 * mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2) ≤ x0 := by
    have h_le_hyp_118 : S.polynomial_rings_lt_lem_158 64 = S.polynomial_rings_lt_lem_158 8 * S.polynomial_rings_lt_lem_158 8 := by rw [← map_mul]; norm_num
    have h_norm_lt_hyp_22 : S.polynomial_rings_lt_lem_158 16 = S.polynomial_rings_lt_lem_158 8 * S.polynomial_rings_lt_lem_158 2 := by rw [← map_mul]; norm_num
    rcases le_total (S.polynomial_rings_lt_lem_158 8 * E) (S.polynomial_rings_lt_lem_158 2 * mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2) with m | m
    · rw [max_eq_right m]; refine le_trans (le_of_eq ?_) h2; rw [h_norm_lt_hyp_22]; ac_rfl
    · rw [max_eq_left m]; refine le_trans (le_of_eq ?_) h1; rw [h_le_hyp_118, pow_two]; ac_rfl
  rcases hk with rfl | rfl
  · have linear_recurrence_eq_lem_476 : coreArithmeticDef_182 0 c = c := rfl
    have t0 := t 0 0
    have t2 := t 0 2
    rw [linear_recurrence_eq_lem_476] at t0 t2 ⊢
    refine artin_galois_prop_lem_936 S d c x0 t0 t2 (fun h => absurd h convexMeasureDef_642.ne)
      (fun _ => (artin_galois_le_lem_2930 S d c E e2 hu).trans hfin) (fun _ h => absurd e2 h)
  · have linear_recurrence_eq_lem_500 : coreArithmeticDef_182 2 c = core_arithmetic_prop_lem_170 c := rfl
    have t0 := t 2 0
    have t2 := t 2 2
    rw [linear_recurrence_eq_lem_500] at t0 t2 ⊢
    have nb : norm_le_lem S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 c) = norm_le_lem S.polynomial_rings_lt_lem_158 c := artin_galois_eq_lem_9248 S.polynomial_rings_lt_lem_158 c 2
    have h_deriv_hyp_28 : S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 c 0) = norm_le_lem S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 c) := by rw [nb]; exact e2
    have hu' : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D (S.δ d) (core_arithmetic_prop_lem_170 c) 0 - polynomial_rings_eq_lem D S.δ0 (core_arithmetic_prop_lem_170 c) 0) ≤
        S.polynomial_rings_lt_lem_158 8 * E * norm_le_lem S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 c) ^ 3 := by
      rw [artin_galois_eq_lem_7798, artin_galois_eq_lem_7798, nb]; exact hu
    have hm' : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (core_arithmetic_prop_lem_170 c) 0) =
        mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2 * norm_le_lem S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 c) ^ 3 := by
      rw [artin_galois_eq_lem_7798, nb]; unfold mvpolyPolySumDef_62; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
    refine artin_galois_prop_lem_936 S d (core_arithmetic_prop_lem_170 c) x0 t0 t2
      (fun _ => (artin_galois_le_lem_3012 S d (core_arithmetic_prop_lem_170 c) E _ h_deriv_hyp_28 hu' hm').trans hfin)
      (fun h => absurd (h.trans nb) convexMeasureDef_642.ne) (fun h _ => absurd h_deriv_hyp_28 h)

theorem artin_galois_le_lem_2086 (n : Γ) : n ^ 3 = n * n ^ 2 := by rw [← pow_succ']

theorem artin_galois_le_lem_3536 {x y A B X n : Γ} (hx : x ≤ A * n) (hy : y ≤ B * n ^ 2)
    (h : A * B ≤ X) : x * y ≤ X * n ^ 3 :=
  calc x * y ≤ A * n * (B * n ^ 2) := mul_le_mul' hx hy
    _ = A * B * n ^ 3 := by rw [artin_galois_le_lem_2086]; ac_rfl
    _ ≤ X * n ^ 3 := mul_le_mul' h le_rfl

theorem artin_galois_le_lem_3578 {a b : Γ} (h : a < b) : a * a < b * b :=
  lt_of_le_of_lt (mul_le_mul' le_rfl h.le)
    (mul_lt_mul_of_pos_right h (lt_of_le_of_lt zero_le h))

theorem artin_galois_lt_lem_252 {a E M x0 : Γ} (h3 : a * a * E ^ 4 ≤ x0 ^ 2) (h : x0 < a * E * M) :
    E < M := by
  by_contra hc
  push Not at hc
  have h' : x0 < a * E * E := h.trans_le (mul_le_mul' le_rfl hc)
  have hx := pow_lt_pow_left₀ h' zero_le two_ne_zero
  have e : (a * E * E) ^ 2 = a * a * E ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [e] at hx
  exact lt_irrefl _ (h3.trans_lt hx)

theorem artin_galois_lt_lem_660 {a E M x0 mu r B : Γ} (h_eq_hyp_9392 : mu ≤ r)
    (h4 : a * a * r * B * E ^ 3 ≤ x0 ^ 2) (h : x0 < mu * (a * E * M)) : B * E < mu * M ^ 2 := by
  by_contra hc
  push Not at hc
  have hx := pow_lt_pow_left₀ h zero_le two_ne_zero
  have e : (mu * (a * E * M)) ^ 2 = a * a * E * E * mu * (mu * M ^ 2) := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have le : a * a * E * E * mu * (mu * M ^ 2) ≤ a * a * r * B * E ^ 3 :=
    calc a * a * E * E * mu * (mu * M ^ 2) ≤ a * a * E * E * mu * (B * E) :=
          mul_le_mul' le_rfl hc
      _ ≤ a * a * E * E * r * (B * E) := mul_le_mul' (mul_le_mul' le_rfl h_eq_hyp_9392) le_rfl
      _ = a * a * r * B * E ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [e] at hx
  exact lt_irrefl _ ((hx.trans_le le).trans_le h4)

theorem artin_galois_le_lem_2954 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 ≤ 1)
    (q u m O t : F) (n E mu M x0 : Γ) (j : ℕ) (hn : n ≠ 0) (hq : v q = mu * n ^ j)
    (ht : v t = n ^ (j + 7)) (h_eq_hyp_9392 : mu ≤ 1) (hu : v u ≤ v 8 * E * n ^ 3)
    (hm : v m = M * n ^ 3) (h1 : v 64 * E ^ 2 ≤ x0)
    (hO : x0 < mu * (v 16 * E * M) → v O < v q * v m ^ 2) :
    n * v (q * (u * (u + 2 * m)) / t) ≤ x0 ∨
      v (q * (u * (u + 2 * m)) / t) < v ((q * m ^ 2 + O) / t) := by
  have hn3 : (0 : Γ) < n ^ 3 := pow_pos (zero_lt_iff.mpr hn) 3
  have htp : (0 : Γ) < v t := by rw [ht]; exact pow_pos (zero_lt_iff.mpr hn) _
  have h_step_hyp_30720 : v 64 = v 8 * v 8 := by rw [← map_mul]; norm_num
  have h_eq_hyp_2928 : v 16 = v 8 * v 2 := by rw [← map_mul]; norm_num
  have witt_subspace_eq_lem_2668 : v 8 = v 2 * v 4 := by rw [← map_mul]; norm_num
  by_cases hA : mu * (v 16 * E * M) ≤ x0
  · left
    have hp := artin_galois_le_lem_2548 v u m (v 8 * E) M n hu hm
    have hmax : mu * (v 8 * E * max (v 8 * E) (v 2 * M)) ≤ x0 := by
      rcases le_total (v 8 * E) (v 2 * M) with hl | hl
      · rw [max_eq_right hl]
        calc mu * (v 8 * E * (v 2 * M)) = mu * (v 16 * E * M) := by rw [h_eq_hyp_2928]; ac_rfl
          _ ≤ x0 := hA
      · rw [max_eq_left hl]
        calc mu * (v 8 * E * (v 8 * E)) ≤ v 8 * E * (v 8 * E) :=
              mul_le_of_le_one_left zero_le h_eq_hyp_9392
          _ = v 64 * E ^ 2 := by rw [h_step_hyp_30720, pow_two]; ac_rfl
          _ ≤ x0 := h1
    refine le_trans ?_ hmax
    rw [map_div₀, map_mul, hq, ht]
    have h_eq_hyp_5750 : n ^ (j + 7) = n ^ j * (n * (n ^ 3 * n ^ 3)) := by
      rw [pow_add]; congr 1; rw [← pow_add, ← pow_succ']
    calc n * (mu * n ^ j * v (u * (u + 2 * m)) / n ^ (j + 7))
        ≤ n * (mu * n ^ j * (v 8 * E * max (v 8 * E) (v 2 * M) * (n ^ 3 * n ^ 3)) /
            n ^ (j + 7)) :=
          mul_le_mul' le_rfl ((div_le_div_iff_of_pos_right (ht ▸ htp)).mpr
            (mul_le_mul' le_rfl hp))
      _ = mu * (v 8 * E * max (v 8 * E) (v 2 * M)) := by
          rw [mul_div_assoc', div_eq_iff (ne_of_gt (ht ▸ htp)), h_eq_hyp_5750]
          ac_rfl
  · right
    push Not at hA
    have h_eq_hyp_4800 := hO hA
    have polynomial_rings_eq_lem_1442 : v q ≠ 0 := fun e => by
      rw [e, zero_mul] at h_eq_hyp_4800
      exact absurd h_eq_hyp_4800 (not_lt_of_ge zero_le)
    have h_lt_hyp_714 : v 4 * E < M := by
      have h_le_hyp_8766 : mu * (v 16 * E * M) ≤ v 16 * E * M := mul_le_of_le_one_left zero_le h_eq_hyp_9392
      have : v 16 * E * (v 4 * E) < v 16 * E * M := by
        calc v 16 * E * (v 4 * E) = v 64 * E ^ 2 := by
              rw [show v 64 = v 16 * v 4 by rw [← map_mul]; norm_num, pow_two]; ac_rfl
          _ ≤ x0 := h1
          _ < v 16 * E * M := hA.trans_le h_le_hyp_8766
      exact lt_of_mul_lt_mul_left' this
    have hum : v u < v m := by
      calc v u ≤ v 8 * E * n ^ 3 := hu
        _ ≤ v 4 * E * n ^ 3 := by
            rw [witt_subspace_eq_lem_2668, mul_assoc (v 2)]
            exact mul_le_mul' (mul_le_of_le_one_left zero_le h2) le_rfl
        _ < M * n ^ 3 := mul_lt_mul_of_pos_right h_lt_hyp_714 hn3
        _ = v m := hm.symm
    have hmp : (0 : Γ) < v m := lt_of_le_of_lt zero_le hum
    have h_le_hyp_4158 : v (u + 2 * m) ≤ v m := by
      refine (v.map_add _ _).trans (max_le hum.le ?_)
      rw [map_mul]; exact mul_le_of_le_one_left zero_le h2
    have h_iff_hyp_14 : v O < v (q * m ^ 2) := by rw [map_mul, map_pow]; exact h_eq_hyp_4800
    have hlt : v (q * (u * (u + 2 * m))) < v (q * m ^ 2 + O) := by
      rw [v.map_add_eq_of_lt_left h_iff_hyp_14, map_mul, map_mul, map_mul, map_pow, pow_two]
      refine mul_lt_mul_of_pos_left ?_ (zero_lt_iff.mpr polynomial_rings_eq_lem_1442)
      exact lt_of_le_of_lt (mul_le_mul' le_rfl h_le_hyp_4158) (mul_lt_mul_of_pos_right hum hmp)
    rw [map_div₀, map_div₀]
    exact (div_lt_div_iff_of_pos_right htp).mpr hlt

theorem artin_galois_eq_lem_3048 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ) (h_step_hyp_28894 schemesCurvesDef_408 : F)
    (h : norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 (h_step_hyp_28894 - schemesCurvesDef_408) ≤ x0 ∨ S.polynomial_rings_lt_lem_158 (h_step_hyp_28894 - schemesCurvesDef_408) < S.polynomial_rings_lt_lem_158 schemesCurvesDef_408) :
    matrixLinearDef_900 (max (norm_le_lem (S.w d) c * S.w d h_step_hyp_28894) x0) = matrixLinearDef_900 (max (norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 schemesCurvesDef_408) x0) := by
  rcases h with h | h
  · exact artin_galois_eq_lem_8664 S d c x0 _ _ h
  · rw [artin_galois_eq_lem_5390 ((artin_galois_eq_lem_462 (artin_galois_prop_lem_598 S d) c).mul (artin_galois_prop_lem_598 S d h_step_hyp_28894)),
      Valuation.map_eq_of_sub_lt S.polynomial_rings_lt_lem_158 h]

theorem artin_galois_lt_lem_48 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) (he : IsCoreArithmeticEqPred w c < 1) :
    w (c 0) < norm_le_lem w c ∧ w (c 1) < norm_le_lem w c ∧ w (c 2) = norm_le_lem w c ∧ w (c 3) = norm_le_lem w c := by
  obtain ⟨convexMeasureDef_642, l1⟩ := artin_galois_lt_lem_808 w c (hs.ne 0) he
  obtain ⟨e2, matrix_linear_eq_lem_9940⟩ := artin_galois_eq_lem_300 w c hs.eq 2 3 (by decide) fun m h2 h3 => by
    fin_cases m
    · exact convexMeasureDef_642
    · exact l1
    · exact absurd rfl h2
    · exact absurd rfl h3
  exact ⟨convexMeasureDef_642, l1, e2, matrix_linear_eq_lem_9940⟩

theorem artin_galois_le_lem_3378 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hn : norm_le_lem w c ≠ 0) :
    (∀ i, w (c i) ≤ 1 * norm_le_lem w c) ∧ w (c 0) ≤ IsCoreArithmeticEqPred w c * norm_le_lem w c ∧ w (c 1) ≤ IsCoreArithmeticEqPred w c * norm_le_lem w c ∧
    (∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) ∧
    w (mvpoly_poly_coeff_ne_zero_lem D c 1 0) ≤ suppCoeffSumDef_2 D w c * norm_le_lem w c ^ 2 := by
  have hm : max (w (c 0)) (w (c 1)) = IsCoreArithmeticEqPred w c * norm_le_lem w c := by
    unfold IsCoreArithmeticEqPred; rw [div_mul_cancel₀ _ hn]
  refine ⟨fun i => ?_, (le_max_left _ _).trans hm.le, (le_max_right _ _).trans hm.le,
    fun i j => ?_, ?_⟩
  · rw [one_mul]; exact Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ i)
  · unfold tensor_liouville_eq_lem; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
      (Finset.mem_univ (i, j))
  · have e : mvpoly_poly_coeff_ne_zero_lem D c 1 0 = -mvpoly_poly_coeff_ne_zero_lem D c 0 1 := by unfold mvpoly_poly_coeff_ne_zero_lem; ring
    unfold suppCoeffSumDef_2; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn), e, Valuation.map_neg]

theorem artin_galois_prop_lem_756 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) (he : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c < 1) (x0 : Γ)
    (h2 : S.polynomial_rings_lt_lem_158 2 < 1)
    (h1 : S.polynomial_rings_lt_lem_158 64 * max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c) (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2 ≤ x0)
    (h4 : S.polynomial_rings_lt_lem_158 256 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 7 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c *
      max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c) (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 3 ≤ x0 ^ 2) :
    norm_le_lem S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 1 c) * S.polynomial_rings_lt_lem_158 (coreArithmeticDef_1270 D (S.δ d) (coreArithmeticDef_182 1 c) - coreArithmeticDef_1270 D S.δ0 (coreArithmeticDef_182 1 c)) ≤ x0 ∨
      S.polynomial_rings_lt_lem_158 (coreArithmeticDef_1270 D (S.δ d) (coreArithmeticDef_182 1 c) - coreArithmeticDef_1270 D S.δ0 (coreArithmeticDef_182 1 c)) <
        S.polynomial_rings_lt_lem_158 (coreArithmeticDef_1270 D S.δ0 (coreArithmeticDef_182 1 c)) := by
  obtain ⟨convexMeasureDef_642, -, -, matrix_linear_eq_lem_9940⟩ := artin_galois_lt_lem_48 S.polynomial_rings_lt_lem_158 c hs he
  have hn : norm_le_lem S.polynomial_rings_lt_lem_158 c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le convexMeasureDef_642)
  obtain ⟨complexAnalyticDef_134, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, bp, h_step_hyp_15166⟩ := artin_galois_le_lem_3378 D S.polynomial_rings_lt_lem_158 c hn
  rw [artin_galois_eq_lem_9248]
  obtain ⟨b, hb⟩ : ∃ b, b = coreArithmeticDef_182 1 c := ⟨_, rfl⟩
  rw [← hb]
  have linear_recurrence_eq_lem_476 : b 0 = c 1 := by rw [hb]; rfl
  have linear_recurrence_eq_lem_486 : b 1 = c 0 := by rw [hb]; rfl
  have linear_recurrence_eq_lem_500 : b 2 = c 3 := by rw [hb]; rfl
  have linear_recurrence_eq_lem_320 : b 3 = c 2 := by rw [hb]; rfl
  have witt_subspace_lt_lem_56 : mvpoly_poly_coeff_ne_zero_lem D b 0 1 = mvpoly_poly_coeff_ne_zero_lem D c 1 0 := by rw [hb]; rfl
  have core_arithmetic_eq_lem_1894 : mvpoly_poly_coeff_ne_zero_lem D b 0 3 = mvpoly_poly_coeff_ne_zero_lem D c 1 2 := by rw [hb]; rfl
  have h_step_hyp_13354 : mvpoly_poly_coeff_ne_zero_lem D b 1 3 = mvpoly_poly_coeff_ne_zero_lem D c 0 2 := by rw [hb]; rfl
  set n := norm_le_lem S.polynomial_rings_lt_lem_158 c with hnd
  set E := max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c) (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) with hE
  have T1 : S.polynomial_rings_lt_lem_158 (c 2) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 0) ≤ E * n ^ 3 :=
    artin_galois_le_lem_3536 (complexAnalyticDef_134 2) h_step_hyp_15166 (by rw [one_mul]; exact le_max_left _ _)
  have MatrixLinearNs352 : S.polynomial_rings_lt_lem_158 (c 0) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 2) ≤ E * n ^ 3 :=
    artin_galois_le_lem_3536 matrix_linear_eq_lem_4104 (bp 1 2) (le_max_right _ _)
  have PolynomialRingsNs1402 : S.polynomial_rings_lt_lem_158 (c 1) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 2) ≤ E * n ^ 3 :=
    artin_galois_le_lem_3536 mvpoly_poly_eq_lem_1986 (bp 0 2) (le_max_right _ _)
  have hdm := artin_galois_le_lem_1168 S d b 2
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  rw [s0, s1, s2, linear_recurrence_eq_lem_320, witt_subspace_lt_lem_56, linear_recurrence_eq_lem_486, core_arithmetic_eq_lem_1894, linear_recurrence_eq_lem_476, h_step_hyp_13354] at hdm
  have hu : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D (S.δ d) b 2 - polynomial_rings_eq_lem D S.δ0 b 2) ≤ S.polynomial_rings_lt_lem_158 8 * E * n ^ 3 := by
    rw [mul_assoc]
    exact hdm.trans (mul_le_mul' le_rfl (max_le (max_le T1 MatrixLinearNs352) PolynomialRingsNs1402))
  have h_step_hyp_7860 : coreArithmeticDef_1270 D (S.δ d) b - coreArithmeticDef_1270 D S.δ0 b = b 0 ^ 7 *
      ((polynomial_rings_eq_lem D (S.δ d) b 2 - polynomial_rings_eq_lem D S.δ0 b 2) *
        ((polynomial_rings_eq_lem D (S.δ d) b 2 - polynomial_rings_eq_lem D S.δ0 b 2) + 2 * polynomial_rings_eq_lem D S.δ0 b 2)) / b 2 ^ 14 := by
    unfold coreArithmeticDef_1270; ring
  have det_deriv_eq_zero_lem : coreArithmeticDef_1270 D S.δ0 b = (b 0 ^ 7 * polynomial_rings_eq_lem D S.δ0 b 2 ^ 2 +
      mvpoly_poly_coeff_ne_zero_lem D b 1 3 * (b 2 ^ 8 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 + artinGaloisDef_44 b * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 3)) / b 2 ^ 14 := rfl
  rw [h_step_hyp_7860, det_deriv_eq_zero_lem]
  have hn3 : (0 : Γ) < n ^ 3 := pow_pos (zero_lt_iff.mpr hn) 3
  have h_step_hyp_18046 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ≤ 1 := he.le
  have h_le_hyp_14186 : (S.polynomial_rings_lt_lem_158 (c 1) / n) ^ 7 ≤ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 7 :=
    pow_le_pow_left₀ zero_le ((div_le_iff₀ (zero_lt_iff.mpr hn)).mpr mvpoly_poly_eq_lem_1986) 7
  have hq : S.polynomial_rings_lt_lem_158 (b 0 ^ 7) = (S.polynomial_rings_lt_lem_158 (c 1) / n) ^ 7 * n ^ 7 := by
    rw [map_pow, linear_recurrence_eq_lem_476, div_pow, div_mul_cancel₀ _ (pow_ne_zero 7 hn)]
  have ht : S.polynomial_rings_lt_lem_158 (b 2 ^ 14) = n ^ (7 + 7) := by
    show _ = n ^ 14
    rw [map_pow, linear_recurrence_eq_lem_500, matrix_linear_eq_lem_9940]
  have hm : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 b 2) = S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 b 2) / n ^ 3 * n ^ 3 :=
    (div_mul_cancel₀ _ (pow_ne_zero 3 hn)).symm
  refine artin_galois_le_lem_2954 S.polynomial_rings_lt_lem_158 h2.le _ _ _ _ _ n E _ _ x0 7 hn hq ht
    (h_le_hyp_14186.trans (pow_le_one₀ zero_le h_step_hyp_18046)) hu hm h1 fun hx => ?_
  have h_step_hyp_60388 : S.polynomial_rings_lt_lem_158 16 * S.polynomial_rings_lt_lem_158 16 = S.polynomial_rings_lt_lem_158 256 := by rw [← map_mul]; norm_num
  have h_eq_hyp_1048 : S.polynomial_rings_lt_lem_158 16 * S.polynomial_rings_lt_lem_158 16 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 7 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * E ^ 3 ≤ x0 ^ 2 := by
    rw [h_step_hyp_60388]; exact h4
  have hlt := artin_galois_lt_lem_660 h_le_hyp_14186 h_eq_hyp_1048 hx
  have hbe : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 b) ≤ n ^ 8 := by
    unfold artinGaloisDef_44
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_pow, linear_recurrence_eq_lem_476]; exact pow_le_pow_left₀ zero_le ((complexAnalyticDef_134 _).trans (one_mul n).le) 8
    · rw [map_pow, linear_recurrence_eq_lem_486]; exact pow_le_pow_left₀ zero_le ((complexAnalyticDef_134 _).trans (one_mul n).le) 8
  have hsum : S.polynomial_rings_lt_lem_158 (b 2 ^ 8 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 + artinGaloisDef_44 b * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 3) ≤
      n ^ 8 * (E * n ^ 3) := by
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_mul, map_pow, linear_recurrence_eq_lem_500, matrix_linear_eq_lem_9940, linear_recurrence_eq_lem_320, witt_subspace_lt_lem_56, mul_assoc]
      exact mul_le_mul' le_rfl T1
    · rw [map_mul, map_mul, linear_recurrence_eq_lem_476, h_step_hyp_13354, mul_assoc]
      exact mul_le_mul' hbe PolynomialRingsNs1402
  have hP : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 1 3 * (b 2 ^ 8 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 + artinGaloisDef_44 b * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 3)) ≤
      tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * E * n ^ 13 := by
    rw [map_mul]
    calc S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 1 3) * S.polynomial_rings_lt_lem_158 (b 2 ^ 8 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 + artinGaloisDef_44 b * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 3)
        ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * n ^ 2 * (n ^ 8 * (E * n ^ 3)) :=
          mul_le_mul' (by rw [h_step_hyp_13354]; exact bp 0 2) hsum
      _ = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * E * n ^ 13 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine lt_of_le_of_lt hP ?_
  have e : S.polynomial_rings_lt_lem_158 (b 0 ^ 7) * S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 b 2) ^ 2 =
      (S.polynomial_rings_lt_lem_158 (c 1) / n) ^ 7 * (S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 b 2) / n ^ 3) ^ 2 * n ^ 13 := by
    rw [hq]
    conv_lhs => rw [hm]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [e]
  exact mul_lt_mul_of_pos_right hlt (pow_pos (zero_lt_iff.mpr hn) 13)

theorem artin_galois_prop_lem_160 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c)
    (he : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c < 1) (x0 : Γ) (h2 : S.polynomial_rings_lt_lem_158 2 < 1)
    (h1 : S.polynomial_rings_lt_lem_158 64 * max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c) (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2 ≤ x0)
    (h3 : S.polynomial_rings_lt_lem_158 256 * max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c) (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 4 ≤ x0 ^ 2) :
    norm_le_lem S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 3 c) * S.polynomial_rings_lt_lem_158 (coreArithmeticDef_394 D (S.δ d) (coreArithmeticDef_182 3 c) - coreArithmeticDef_394 D S.δ0 (coreArithmeticDef_182 3 c)) ≤ x0 ∨
      S.polynomial_rings_lt_lem_158 (coreArithmeticDef_394 D (S.δ d) (coreArithmeticDef_182 3 c) - coreArithmeticDef_394 D S.δ0 (coreArithmeticDef_182 3 c)) <
        S.polynomial_rings_lt_lem_158 (coreArithmeticDef_394 D S.δ0 (coreArithmeticDef_182 3 c)) := by
  obtain ⟨convexMeasureDef_642, -, -, matrix_linear_eq_lem_9940⟩ := artin_galois_lt_lem_48 S.polynomial_rings_lt_lem_158 c hs he
  have hn : norm_le_lem S.polynomial_rings_lt_lem_158 c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le convexMeasureDef_642)
  obtain ⟨complexAnalyticDef_134, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, bp, h_step_hyp_15166⟩ := artin_galois_le_lem_3378 D S.polynomial_rings_lt_lem_158 c hn
  rw [artin_galois_eq_lem_9248]
  obtain ⟨b, hb⟩ : ∃ b, b = coreArithmeticDef_182 3 c := ⟨_, rfl⟩
  rw [← hb]
  have linear_recurrence_eq_lem_476 : b 0 = c 3 := by rw [hb]; rfl
  have linear_recurrence_eq_lem_486 : b 1 = c 2 := by rw [hb]; rfl
  have linear_recurrence_eq_lem_500 : b 2 = c 1 := by rw [hb]; rfl
  have linear_recurrence_eq_lem_320 : b 3 = c 0 := by rw [hb]; rfl
  have matrix_linear_iff_lem_1236 : mvpoly_poly_coeff_ne_zero_lem D b 1 2 = mvpoly_poly_coeff_ne_zero_lem D c 2 1 := by rw [hb]; rfl
  have h_step_hyp_13354 : mvpoly_poly_coeff_ne_zero_lem D b 1 3 = mvpoly_poly_coeff_ne_zero_lem D c 2 0 := by rw [hb]; rfl
  have h_le_hyp_14884 : mvpoly_poly_coeff_ne_zero_lem D b 2 3 = mvpoly_poly_coeff_ne_zero_lem D c 1 0 := by rw [hb]; rfl
  set n := norm_le_lem S.polynomial_rings_lt_lem_158 c with hnd
  set E := max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c) (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) with hE
  have T1 : S.polynomial_rings_lt_lem_158 (c 2) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 0) ≤ E * n ^ 3 :=
    artin_galois_le_lem_3536 (complexAnalyticDef_134 2) h_step_hyp_15166 (by rw [one_mul]; exact le_max_left _ _)
  have MatrixLinearNs352 : S.polynomial_rings_lt_lem_158 (c 0) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 1) ≤ E * n ^ 3 :=
    artin_galois_le_lem_3536 matrix_linear_eq_lem_4104 (bp 2 1) (le_max_right _ _)
  have PolynomialRingsNs1402 : S.polynomial_rings_lt_lem_158 (c 1) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 0) ≤ E * n ^ 3 :=
    artin_galois_le_lem_3536 mvpoly_poly_eq_lem_1986 (bp 2 0) (le_max_right _ _)
  have hdm := artin_galois_le_lem_1168 S d b 0
  have s0 : (0 : Fin 4).succAbove 0 = 1 := by decide
  have s1 : (0 : Fin 4).succAbove 1 = 2 := by decide
  have s2 : (0 : Fin 4).succAbove 2 = 3 := by decide
  rw [s0, s1, s2, linear_recurrence_eq_lem_320, matrix_linear_iff_lem_1236, linear_recurrence_eq_lem_500, h_step_hyp_13354, linear_recurrence_eq_lem_486, h_le_hyp_14884] at hdm
  have hu : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D (S.δ d) b 0 - polynomial_rings_eq_lem D S.δ0 b 0) ≤ S.polynomial_rings_lt_lem_158 8 * E * n ^ 3 := by
    rw [mul_assoc]
    exact hdm.trans (mul_le_mul' le_rfl (max_le (max_le MatrixLinearNs352 PolynomialRingsNs1402) T1))
  have h_step_hyp_7860 : coreArithmeticDef_394 D (S.δ d) b - coreArithmeticDef_394 D S.δ0 b = 1 *
      ((polynomial_rings_eq_lem D (S.δ d) b 0 - polynomial_rings_eq_lem D S.δ0 b 0) *
        ((polynomial_rings_eq_lem D (S.δ d) b 0 - polynomial_rings_eq_lem D S.δ0 b 0) + 2 * polynomial_rings_eq_lem D S.δ0 b 0)) / b 0 ^ 7 := by
    unfold coreArithmeticDef_394; ring
  have det_deriv_eq_zero_lem : coreArithmeticDef_394 D S.δ0 b = (1 * polynomial_rings_eq_lem D S.δ0 b 0 ^ 2 +
      b 1 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 * mvpoly_poly_coeff_ne_zero_lem D b 2 3) / b 0 ^ 7 := by
    unfold coreArithmeticDef_394; ring
  rw [h_step_hyp_7860, det_deriv_eq_zero_lem]
  have hn3 : (0 : Γ) < n ^ 3 := pow_pos (zero_lt_iff.mpr hn) 3
  have hq : S.polynomial_rings_lt_lem_158 (1 : F) = 1 * n ^ 0 := by rw [map_one, pow_zero, one_mul]
  have ht : S.polynomial_rings_lt_lem_158 (b 0 ^ 7) = n ^ (0 + 7) := by
    show _ = n ^ 7
    rw [map_pow, linear_recurrence_eq_lem_476, matrix_linear_eq_lem_9940]
  have hm : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 b 0) = S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 b 0) / n ^ 3 * n ^ 3 :=
    (div_mul_cancel₀ _ (pow_ne_zero 3 hn)).symm
  refine artin_galois_le_lem_2954 S.polynomial_rings_lt_lem_158 h2.le _ _ _ _ _ n E 1 _ x0 0 hn hq ht le_rfl hu hm h1
    fun hx => ?_
  have h_step_hyp_60388 : S.polynomial_rings_lt_lem_158 16 * S.polynomial_rings_lt_lem_158 16 = S.polynomial_rings_lt_lem_158 256 := by rw [← map_mul]; norm_num
  have h_eq_hyp_9622 : S.polynomial_rings_lt_lem_158 16 * S.polynomial_rings_lt_lem_158 16 * E ^ 4 ≤ x0 ^ 2 := by rw [h_step_hyp_60388]; exact h3
  have h_step_hyp_51080 := artin_galois_lt_lem_252 h_eq_hyp_9622 (by rwa [one_mul] at hx)
  have h_le_hyp_810 : E * n ^ 3 < S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 b 0) / n ^ 3 * n ^ 3 :=
    mul_lt_mul_of_pos_right h_step_hyp_51080 hn3
  rw [← hm] at h_le_hyp_810
  rw [map_one, one_mul, pow_two, map_mul, map_mul, map_mul, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, h_step_hyp_13354, h_le_hyp_14884]
  calc S.polynomial_rings_lt_lem_158 (c 2) * S.polynomial_rings_lt_lem_158 (c 1) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 0) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 0)
      = (S.polynomial_rings_lt_lem_158 (c 2) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 0)) * (S.polynomial_rings_lt_lem_158 (c 1) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 0)) := by ac_rfl
    _ ≤ (E * n ^ 3) * (E * n ^ 3) := mul_le_mul' T1 PolynomialRingsNs1402
    _ < S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 b 0) * S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 b 0) := artin_galois_le_lem_3578 h_le_hyp_810

theorem artin_galois_prop_lem_2840 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) (he : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c < 1) (x0 : Γ)
    (h1 : S.polynomial_rings_lt_lem_158 64 * max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c) (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2 ≤ x0)
    (h3 : S.polynomial_rings_lt_lem_158 256 * max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c) (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 4 ≤ x0 ^ 2)
    (h4 : S.polynomial_rings_lt_lem_158 256 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 7 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c *
      max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c) (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 3 ≤ x0 ^ 2)
    (k : Fin 4) (hk : k = 1 ∨ k = 3) :
    matrixLinearDef_900 (max (derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 k c)) x0) =
      matrixLinearDef_900 (max (derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k c)) x0) := by
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  obtain ⟨-, l1, -, matrix_linear_eq_lem_9940⟩ := artin_galois_lt_lem_48 S.polynomial_rings_lt_lem_158 c hs he
  rcases hk with rfl | rfl
  · have t0 := artin_galois_iff_lem_802 S d c hs.eq (hs.ne 0) he 1 0
    have t2 := artin_galois_iff_lem_802 S d c hs.eq (hs.ne 0) he 1 2
    have n0 : ¬ S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 1 c 0) = norm_le_lem S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 1 c) := by
      rw [artin_galois_eq_lem_9248]; exact l1.ne
    have y2 : S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 1 c 2) = norm_le_lem S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 1 c) := by
      rw [artin_galois_eq_lem_9248]; exact matrix_linear_eq_lem_9940
    unfold derivDef_100
    rw [if_neg n0, if_neg (mt t0.mp n0), if_pos y2, if_pos (t2.mpr y2)]
    exact artin_galois_eq_lem_3048 S d _ x0 _ _ (artin_galois_prop_lem_756 S d c hs he x0 h2 h1 h4)
  · have t0 := artin_galois_iff_lem_802 S d c hs.eq (hs.ne 0) he 3 0
    have sumDef_200 : S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 3 c 0) = norm_le_lem S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 3 c) := by
      rw [artin_galois_eq_lem_9248]; exact matrix_linear_eq_lem_9940
    unfold derivDef_100
    rw [if_pos sumDef_200, if_pos (t0.mpr sumDef_200)]
    exact artin_galois_eq_lem_3048 S d _ x0 _ _ (artin_galois_prop_lem_160 S d c hs he x0 h2 h1 h3)

theorem artin_galois_eq_lem_4170 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · have hy : w y = N := by rw [← hm, max_eq_right h.le]
    have h_dvd_hyp_98 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w h_dvd_hyp_98, map_pow, hy] at hb
    exact absurd hb (lt_irrefl _)
  · have hx : w x = N := by rw [← hm, h, max_self]
    exact ⟨hx, h ▸ hx⟩
  · have hx : w x = N := by rw [← hm, max_eq_left h.le]
    have h_dvd_hyp_98 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w h_dvd_hyp_98, map_pow, hx] at hb
    exact absurd hb (lt_irrefl _)

theorem artin_galois_le_lem_1958 (x y : Γ) (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  not_lt.mp fun hlt => absurd h (not_le.mpr (pow_lt_pow_left₀ hlt zero_le two_ne_zero))

theorem artin_galois_eq_lem_7576 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) : w (mvpoly_poly_coeff_ne_zero_lem D a j i) = w (mvpoly_poly_coeff_ne_zero_lem D a i j) := by
  rw [show mvpoly_poly_coeff_ne_zero_lem D a j i = -mvpoly_poly_coeff_ne_zero_lem D a i j by unfold mvpoly_poly_coeff_ne_zero_lem; ring, Valuation.map_neg]

theorem artin_galois_prop_lem_1020 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) (k : Fin 4) : CoreArithmeticOneNs D (coreArithmeticDef_182 k c) := by
  obtain ⟨heq, coeff_ne_zero_of_val_lem, ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩, hm⟩ := hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases k <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170] <;>
      first | linear_combination heq | linear_combination -heq
  · intro i; fin_cases k <;> fin_cases i <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170, coeff_ne_zero_of_val_lem]
  · fin_cases k
    · exact ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩
    · show c 1 ^ 8 ≠ c 0 ^ 8 ∧ c 1 ^ 8 ≠ c 3 ^ 8 ∧ c 1 ^ 8 + c 2 ^ 8 ≠ 0
      exact ⟨fun h => matrix_linear_le_lem_2040 h.symm, fun h => polynomial_rings_le_lem_1078 (by linear_combination heq + h),
        fun h => core_arithmetic_le_lem_1400 (by linear_combination heq + h)⟩
    · show c 2 ^ 8 ≠ c 3 ^ 8 ∧ c 2 ^ 8 ≠ c 0 ^ 8 ∧ c 2 ^ 8 + c 1 ^ 8 ≠ 0
      exact ⟨fun h => matrix_linear_le_lem_2040 (by linear_combination heq + h), fun h => polynomial_rings_le_lem_1078 h.symm,
        fun h => core_arithmetic_le_lem_1400 (by linear_combination heq + h)⟩
    · show c 3 ^ 8 ≠ c 2 ^ 8 ∧ c 3 ^ 8 ≠ c 1 ^ 8 ∧ c 3 ^ 8 + c 0 ^ 8 ≠ 0
      exact ⟨fun h => matrix_linear_le_lem_2040 (by linear_combination heq - h),
        fun h => polynomial_rings_le_lem_1078 (by linear_combination heq - h),
        fun h => core_arithmetic_le_lem_1400 (by linear_combination h)⟩
  · intro i j hij
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170] at hij ⊢ <;>
      exact hm _ _ (by decide)

theorem artin_galois_eq_lem_2866 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (k : Fin 4) :
    w (artinGaloisDef_44 (coreArithmeticDef_182 k c)) = w (artinGaloisDef_44 c) := by
  fin_cases k
  · rfl
  · show w (c 1 ^ 8 - c 0 ^ 8) = w (c 0 ^ 8 - c 1 ^ 8)
    rw [show c 1 ^ 8 - c 0 ^ 8 = -(c 0 ^ 8 - c 1 ^ 8) by ring, Valuation.map_neg]
  · show w (c 2 ^ 8 - c 3 ^ 8) = w (c 0 ^ 8 - c 1 ^ 8)
    rw [show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 by linear_combination -heq]
  · show w (c 3 ^ 8 - c 2 ^ 8) = w (c 0 ^ 8 - c 1 ^ 8)
    rw [show c 3 ^ 8 - c 2 ^ 8 = -(c 0 ^ 8 - c 1 ^ 8) by linear_combination heq,
      Valuation.map_neg]

theorem artin_galois_eq_lem_3412 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) : polynomial_rings_eq_lem_2 D w (coreArithmeticDef_182 k c) = polynomial_rings_eq_lem_2 D w c := by
  unfold polynomial_rings_eq_lem_2
  rw [artin_galois_eq_lem_9248]
  congr 1
  fin_cases k
  · rfl
  · show max (w (mvpoly_poly_coeff_ne_zero_lem D c 1 0)) (w (mvpoly_poly_coeff_ne_zero_lem D c 3 2)) = max (w (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D c 2 3))
    rw [artin_galois_eq_lem_7576 D w c 0 1, artin_galois_eq_lem_7576 D w c 2 3]
  · show max (w (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) (w (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) = max (w (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D c 2 3))
    exact max_comm _ _
  · show max (w (mvpoly_poly_coeff_ne_zero_lem D c 3 2)) (w (mvpoly_poly_coeff_ne_zero_lem D c 1 0)) = max (w (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D c 2 3))
    rw [artin_galois_eq_lem_7576 D w c 2 3, artin_galois_eq_lem_7576 D w c 0 1, max_comm]

theorem artin_galois_eq_lem_606 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (hs : CoreArithmeticOneNs D c) (hr : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 c) (he : ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c < 1)
    (hnd : ¬ IsMatrixLinearPropPred40 D S.polynomial_rings_lt_lem_158 S.δ0 c) (X : Γ) (hX : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 c ≤ X ^ 2) (k : Fin 4) :
    matrixLinearDef_900 (max (derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 k c)) (S.polynomial_rings_lt_lem_158 2 * X)) =
      matrixLinearDef_900 (max (derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k c)) (S.polynomial_rings_lt_lem_158 2 * X)) := by
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := S.small
  have heq := hs.eq
  have hc0 : c 0 ≠ 0 := hs.ne 0
  have hle : ∀ i, S.polynomial_rings_lt_lem_158 (c i) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 c := fun i =>
    Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (c i)) (Finset.mem_univ i)
  have hnpos : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc0)) (hle 0)
  have hn : norm_le_lem S.polynomial_rings_lt_lem_158 c ≠ 0 := hnpos.ne'
  have hr' := hr
  unfold CombinatoricsGraphNs72 at hr'
  rw [if_neg he] at hr'
  obtain ⟨h_step_hyp_34094, hnb, hnn, hjm⟩ := hr'
  have h_step_hyp_58120 : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) (not_lt.mp fun hlt => he ?_)
    unfold IsCoreArithmeticEqPred; rw [div_lt_one₀ hnpos]; exact hlt
  have h_lt_hyp_1712 : norm_le_lem S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 c) = norm_le_lem S.polynomial_rings_lt_lem_158 c := artin_galois_eq_lem_9248 S.polynomial_rings_lt_lem_158 c 2
  have h_le_hyp_10670 : max (S.polynomial_rings_lt_lem_158 (c 2)) (S.polynomial_rings_lt_lem_158 (c 3)) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    unfold IsCoreArithmeticEqPred at h_step_hyp_34094
    rw [h_lt_hyp_1712] at h_step_hyp_34094
    exact (div_eq_one_iff_eq hn).mp h_step_hyp_34094
  have h_lt_hyp_2200 : S.polynomial_rings_lt_lem_158 (c 0 ^ 8 - c 1 ^ 8) < norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 8 := by
    unfold absDef at hnb
    rw [div_lt_one₀ (pow_pos hnpos 8)] at hnb
    exact hnb
  obtain ⟨e0, e1⟩ := artin_galois_eq_lem_4170 S.polynomial_rings_lt_lem_158 _ _ _ h_step_hyp_58120 h_lt_hyp_2200
  have h_step_hyp_22422 : S.polynomial_rings_lt_lem_158 (c 2 ^ 8 - c 3 ^ 8) < norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 8 := by
    rwa [show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 by linear_combination -heq]
  obtain ⟨e2, matrix_linear_eq_lem_9940⟩ := artin_galois_eq_lem_4170 S.polynomial_rings_lt_lem_158 _ _ _ h_le_hyp_10670 h_step_hyp_22422
  have core_arithmetic_eq_lem_7230 : ∀ i, S.polynomial_rings_lt_lem_158 (c i) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    intro i; fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact matrix_linear_eq_lem_9940
  have hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c = 1 := by unfold IsCoreArithmeticEqPred; rw [h_step_hyp_58120, div_self hn]
  have h_le_hyp_13234 : (S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 2) ^ 2 < X ^ 2 := by
    unfold IsMatrixLinearPropPred40 at hnd
    rw [hem, one_mul] at hnd
    exact (not_le.mp hnd).trans_le hX
  have h_step_hyp_28392 : S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 2 ≤ X := artin_galois_le_lem_1958 _ _ h_le_hyp_13234.le
  have h_lt_hyp_114 : coreArithmeticDef D S.polynomial_rings_lt_lem_158 c ≤ X ^ 2 := by
    refine le_trans ?_ hX
    unfold IsCoreArithmeticLtPred20
    exact (le_max_right _ _).trans (le_max_left _ _)
  have h_le_hyp_2710 : S.polynomial_rings_lt_lem_158 8 ≤ S.polynomial_rings_lt_lem_158 2 := by
    have e : S.polynomial_rings_lt_lem_158 8 = S.polynomial_rings_lt_lem_158 2 * (S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 2) := by
      rw [← map_mul, ← map_mul]; norm_num
    rw [e]
    exact mul_le_one' le_rfl (mul_le_one' h2.le h2.le)
  obtain ⟨h_step_hyp_32168, h_step_hyp_8202, h_lt_hyp_2206⟩ := (artin_galois_eq_lem_702 D S.polynomial_rings_lt_lem_158 S.δ0 c).1 k
  have h_ne_zero_hyp_1982 : norm_le_lem S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k c) ≠ 0 := by rw [h_step_hyp_32168]; exact hn
  have h_step_hyp_19232 : ∀ i, S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k c i) = norm_le_lem S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k c) := by
    intro i
    rw [h_step_hyp_32168]
    fin_cases k <;> fin_cases i <;> exact core_arithmetic_eq_lem_7230 _
  have emb : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k c) = 1 := by
    unfold IsCoreArithmeticEqPred; rw [h_step_hyp_19232 0, h_step_hyp_19232 1, max_self, div_self h_ne_zero_hyp_1982]
  have h_step_hyp_48370 : ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k c) < 1 := by rw [emb]; exact lt_irrefl 1
  have h_step_hyp_28226 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 (coreArithmeticDef_182 k c)) = 1 := by
    have hA : norm_le_lem S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 (coreArithmeticDef_182 k c)) = norm_le_lem S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k c) :=
      artin_galois_eq_lem_9248 S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k c) 2
    have hM : max (S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 (coreArithmeticDef_182 k c) 0)) (S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 (coreArithmeticDef_182 k c) 1)) =
        norm_le_lem S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k c) := by
      show max (S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k c 2)) (S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k c 3)) = _
      rw [h_step_hyp_19232 2, h_step_hyp_19232 3, max_self]
    unfold IsCoreArithmeticEqPred
    rw [hA, hM, div_self h_ne_zero_hyp_1982]
  have h_step_hyp_6780 : absDef S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k c) = absDef S.polynomial_rings_lt_lem_158 c := by
    unfold absDef; rw [artin_galois_eq_lem_2866 S.polynomial_rings_lt_lem_158 c heq k, h_step_hyp_32168]
  have core_arithmetic_eq_lem_22782 : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k c) := by
    unfold CombinatoricsGraphNs72
    rw [if_neg h_step_hyp_48370]
    refine ⟨h_step_hyp_28226, h_step_hyp_6780 ▸ hnb, ?_, ?_⟩
    · rw [artin_galois_eq_lem_3412, h_step_hyp_8202]; exact hnn
    · rw [h_lt_hyp_2206, h_step_hyp_8202]; exact hjm
  have posb : coreArithmeticDef D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k c) = coreArithmeticDef D S.polynomial_rings_lt_lem_158 c := by
    unfold coreArithmeticDef; rw [h_step_hyp_8202, h_step_hyp_6780, emb, hem]
  have finrank_le_lem_260 := artin_galois_prop_lem_1020 c hs k
  have h_step_hyp_9860 : S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k c) *
      max (S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k c)) (S.polynomial_rings_lt_lem_158 2 * matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k c)) ≤
      S.polynomial_rings_lt_lem_158 2 * X := by
    rw [h_step_hyp_8202, h_lt_hyp_2206]
    calc S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * max (S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) (S.polynomial_rings_lt_lem_158 2 * matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 c)
        ≤ S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * (S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) :=
          mul_le_mul' le_rfl (max_le (mul_le_mul' h_le_hyp_2710 le_rfl) (mul_le_mul' le_rfl hjm.le))
      _ = S.polynomial_rings_lt_lem_158 8 * (S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 2) := by rw [sq]; ac_rfl
      _ ≤ S.polynomial_rings_lt_lem_158 2 * X := mul_le_mul' h_le_hyp_2710 h_step_hyp_28392
  obtain ⟨coreArithmeticDef_2748, artinGaloisDef_92, h_step_hyp_11942⟩ := artin_galois_le_lem_1434 S d (coreArithmeticDef_182 k c) (S.polynomial_rings_lt_lem_158 2 * X) h_step_hyp_9860
  have h_step_hyp_60084 : max (coreArithmeticDef D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k c)) ((S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k c) ^ 2) ^ 2) ≤
      X ^ 2 := by
    rw [posb, h_step_hyp_8202]; exact max_le h_lt_hyp_114 h_le_hyp_13234.le
  have artinGaloisDef_74 : norm_le_lem S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k c) *
      S.polynomial_rings_lt_lem_158 (coreArithmeticDef_394 D S.δ0 (coreArithmeticDef_182 k c) - coreArithmeticDef_1270 D S.δ0 (coreArithmeticDef_182 k c)) ≤ S.polynomial_rings_lt_lem_158 2 * X := by
    refine artin_galois_le_lem_1958 _ _ ((artin_galois_le_lem_996 hR D S.polynomial_rings_lt_lem_158 S.δ0 h2 S.matrix_linear_eq_lem_1908 _ finrank_le_lem_260 core_arithmetic_eq_lem_22782 h_step_hyp_48370).trans ?_)
    rw [mul_pow (S.polynomial_rings_lt_lem_158 2) X]; exact mul_le_mul' le_rfl h_step_hyp_60084
  have tendstoDef_4 : norm_le_lem S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k c) * S.polynomial_rings_lt_lem_158 (coreArithmeticDef_394 D S.δ0 (coreArithmeticDef_182 k c) -
      coreArithmeticDef_1270 D S.δ0 ![coreArithmeticDef_182 k c 0, coreArithmeticDef_182 k c 2, coreArithmeticDef_182 k c 1, coreArithmeticDef_182 k c 3]) ≤ S.polynomial_rings_lt_lem_158 2 * X := by
    refine artin_galois_le_lem_1958 _ _ ((artin_galois_le_lem_1288 hR D S.polynomial_rings_lt_lem_158 S.δ0 h2 S.matrix_linear_eq_lem_1908 _ finrank_le_lem_260 core_arithmetic_eq_lem_22782 h_step_hyp_48370).trans ?_)
    rw [mul_pow (S.polynomial_rings_lt_lem_158 2) X]; exact mul_le_mul' le_rfl h_step_hyp_60084
  exact artin_galois_prop_lem_2404 S d (coreArithmeticDef_182 k c) finrank_le_lem_260.eq (S.polynomial_rings_lt_lem_158 2 * X) (fun h => Or.inl (coreArithmeticDef_2748 h))
    (fun h => Or.inl (artinGaloisDef_92 h)) (fun h _ => Or.inl (h_step_hyp_11942 h)) (fun _ _ => artinGaloisDef_74) (fun _ _ _ => tendstoDef_4)
    (fun h => absurd (h_step_hyp_19232 0) h.ne)

theorem artin_galois_ne_zero_lem_82 {M X : Γ} (h : M ^ 4 ≤ X ^ 2) : M ^ 2 ≤ X := by
  refine le_of_pow_le_pow_left₀ two_ne_zero zero_le ?_
  rw [← pow_mul]
  exact h

theorem artin_galois_ne_zero_lem_592 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {c : Fin 4 → F} (hs : CoreArithmeticOneNs D c) (k : Fin 4) :
    (coreArithmeticDef_182 k c 0 ^ 8 + coreArithmeticDef_182 k c 3 ^ 8 = coreArithmeticDef_182 k c 1 ^ 8 + coreArithmeticDef_182 k c 2 ^ 8) ∧
      ∀ j, coreArithmeticDef_182 k c j ≠ 0 := by
  have e := hs.eq
  have n := hs.ne
  refine ⟨?_, fun j => ?_⟩
  · fin_cases k <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170] <;>
    first | linear_combination e | linear_combination (-1 : F) * e
  · fin_cases k <;> fin_cases j <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170, n]

theorem artin_galois_eq_lem_9396 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (hs : CoreArithmeticOneNs D c) (X : Γ) (hX : max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 c) ^ 4 ≤ X ^ 2) (k : Fin 4) :
    matrixLinearDef_900 (max (derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 k c)) (S.polynomial_rings_lt_lem_158 2 * X)) =
      matrixLinearDef_900 (max (derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k c)) (S.polynomial_rings_lt_lem_158 2 * X)) := by
  obtain ⟨heq, coeff_ne_zero_of_val_lem⟩ := artin_galois_ne_zero_lem_592 hs k
  set c' := coreArithmeticDef_182 k c with hc'
  have hM := artin_galois_ne_zero_lem_82 hX
  obtain ⟨hnA, hep, hjm⟩ := (artin_galois_eq_lem_702 D S.polynomial_rings_lt_lem_158 S.δ0 c).1 k
  obtain ⟨-, h_step_hyp_63442, sep, h_step_hyp_53062, h_step_hyp_59048⟩ := artin_galois_eq_lem_702 D S.polynomial_rings_lt_lem_158 S.δ0 c'
  rw [← hc'] at hnA hep hjm
  have h21 : S.polynomial_rings_lt_lem_158 2 ≤ 1 := by
    have := S.small
    rw [Nat.cast_ofNat] at this
    exact this.le
  have h_le_hyp_2710 : S.polynomial_rings_lt_lem_158 8 ≤ S.polynomial_rings_lt_lem_158 2 := by
    have witt_subspace_eq_lem_2668 : (8 : F) = 2 * (2 * 2) := by norm_num
    rw [witt_subspace_eq_lem_2668, map_mul, map_mul]
    exact mul_le_of_le_one_right' (mul_le_one' h21 h21)
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : S.polynomial_rings_lt_lem_158 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  set M := max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 c) with h_step_hyp_22732
  have hbound : ∀ y : Γ, y ≤ S.polynomial_rings_lt_lem_158 2 * max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c') (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 c') ^ 2 →
      y ≤ S.polynomial_rings_lt_lem_158 2 * X := by
    intro y hy
    rw [hep, hjm] at hy
    exact hy.trans (mul_le_mul_right hM _)
  have hC : S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c' * max (S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c') (S.polynomial_rings_lt_lem_158 2 * matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 c') ≤
      S.polynomial_rings_lt_lem_158 2 * X := by
    rw [hep, hjm]
    have a1 : S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ≤ M :=
      (mul_le_of_le_one_left' (h_le_hyp_2710.trans h21)).trans (le_max_left _ _)
    have a2 : max (S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) (S.polynomial_rings_lt_lem_158 2 * matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 c) ≤ S.polynomial_rings_lt_lem_158 2 * M :=
      max_le ((mul_le_mul_left h_le_hyp_2710 _).trans (mul_le_mul_right (le_max_left _ _) _))
        (mul_le_mul_right (le_max_right _ _) _)
    calc S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * max (S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) (S.polynomial_rings_lt_lem_158 2 * matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 c)
        ≤ M * (S.polynomial_rings_lt_lem_158 2 * M) := mul_le_mul' a1 a2
      _ = S.polynomial_rings_lt_lem_158 2 * M ^ 2 := by rw [sq]; exact mul_left_comm _ _ _
      _ ≤ S.polynomial_rings_lt_lem_158 2 * X := mul_le_mul_right hM _
  obtain ⟨coreArithmeticDef_2748, artinGaloisDef_92, h_step_hyp_11942⟩ := artin_galois_le_lem_1434 S d c' _ hC
  have heq' : c' 0 ^ 8 + c' 3 ^ 8 = c' 2 ^ 8 + c' 1 ^ 8 := by rw [heq]; ring
  refine artin_galois_prop_lem_2404 S d c' heq _ (fun h => Or.inl (coreArithmeticDef_2748 h)) (fun h => Or.inl (artinGaloisDef_92 h))
    (fun h _ => Or.inl (h_step_hyp_11942 h)) ?_ ?_ ?_
  · intro h0 h2
    exact hbound _ (artin_galois_le_lem_1900 hR D S.polynomial_rings_lt_lem_158 S.δ0 polynomial_rings_eq_of_mvpoly_poly_lem_560 S.matrix_linear_eq_lem_1908 c' heq coeff_ne_zero_of_val_lem h0 h2)
  · intro h0 h1 _
    have := artin_galois_le_lem_1900 hR D S.polynomial_rings_lt_lem_158 S.δ0 polynomial_rings_eq_of_mvpoly_poly_lem_560 S.matrix_linear_eq_lem_1908 ![c' 0, c' 2, c' 1, c' 3]
      (by simpa using heq') (fun j => by fin_cases j <;> simp [coeff_ne_zero_of_val_lem])
      (by simpa [h_step_hyp_63442] using h0) (by simpa [h_step_hyp_63442] using h1)
    rw [h_step_hyp_63442, sep, h_step_hyp_53062, h_step_hyp_59048] at this
    exact hbound _ this
  · intro h0 h1 h2 _
    exact hbound _ (artin_galois_le_lem_726 hR D S.polynomial_rings_lt_lem_158 S.δ0 polynomial_rings_eq_of_mvpoly_poly_lem_560 S.matrix_linear_eq_lem_1908 c' heq coeff_ne_zero_of_val_lem h0 h1 h2)

theorem abs_le_lem_2112 {x : Γ} (h : x ^ 8 = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hl | hl | hg
  · exact absurd h (pow_lt_one₀ zero_le hl (by norm_num)).ne
  · exact hl
  · exact absurd h (one_lt_pow₀ hg (by norm_num)).ne'

theorem artin_galois_le_lem_2524 {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hc
  exact (not_lt.mpr h) (pow_lt_pow_left₀ (not_le.mp hc) zero_le (by norm_num))

theorem artin_galois_exists_lem_606 {x y : Γ} (h : x ^ 2 < y ^ 2) : x < y := by
  by_contra hc
  exact (not_le.mpr h) (pow_le_pow_left₀ zero_le (not_lt.mp hc) 2)

theorem artin_galois_eq_lem_5090 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a b u : Fin 4 → F) (σ : Fin 4 → Fin 4) (hσ : ∀ i, ∃ j, σ j = i)
    (hu : ∀ i, w (u i) = 1) (hD : ∀ i, D (u i) = 0) (hb : ∀ i, b i = u i * a (σ i)) :
    tensor_liouville_eq_lem D w b = tensor_liouville_eq_lem D w a := by
  have matrix_linear_eq_lem_8968 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) = w (mvpoly_poly_coeff_ne_zero_lem D a (σ i) (σ j)) := by
    intro i j
    have e : mvpoly_poly_coeff_ne_zero_lem D b i j = u i * u j * mvpoly_poly_coeff_ne_zero_lem D a (σ i) (σ j) := by
      simp only [mvpoly_poly_coeff_ne_zero_lem, hb, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]
      ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have core_arithmetic_eq_lem_15176 : ∀ i, w (b i) = w (a (σ i)) := by
    intro i
    rw [hb, map_mul, hu, one_mul]
  have hn : norm_le_lem w b = norm_le_lem w a := by
    unfold norm_le_lem
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (core_arithmetic_eq_lem_15176 i).le.trans
        (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _))
    · refine Finset.sup_le fun i _ => ?_
      obtain ⟨j, rfl⟩ := hσ i
      exact (core_arithmetic_eq_lem_15176 j).symm.le.trans (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _))
  have hs : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) := by
    apply le_antisymm
    · exact Finset.sup_le fun q _ => (matrix_linear_eq_lem_8968 q.1 q.2).le.trans
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
          (Finset.mem_univ (σ q.1, σ q.2)))
    · refine Finset.sup_le fun q _ => ?_
      obtain ⟨i, hi⟩ := hσ q.1
      obtain ⟨j, hj⟩ := hσ q.2
      have := matrix_linear_eq_lem_8968 i j
      rw [hi, hj] at this
      exact this.symm.le.trans (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
        (Finset.mem_univ (i, j)))
  unfold tensor_liouville_eq_lem
  rw [hn, hs]

theorem artin_galois_eq_lem_1290 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hw : w ζ = 1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : tensor_liouville_eq_lem D w (complex_analytic_eq_lem_4 a ζ q) = tensor_liouville_eq_lem D w a := by
  have u1 : ∀ i : Fin 4, w ((fun _ : Fin 4 => (1 : F)) i) = 1 := fun _ => map_one w
  have d1 : ∀ i : Fin 4, D ((fun _ : Fin 4 => (1 : F)) i) = 0 :=
    fun _ => D.map_one_eq_zero
  have core_arithmetic_eq_lem_20322 : ∀ i, w (![1, ζ, 1, ζ] i) = 1 := by
    intro i; fin_cases i <;> simp [hw]
  have d2 : ∀ i, D (![1, ζ, 1, ζ] i) = 0 := by
    intro i; fin_cases i <;> simp [hD]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact artin_galois_eq_lem_5090 D w a _ _ ![0, 1, 2, 3] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem])
  · exact artin_galois_eq_lem_5090 D w a _ _ ![2, 3, 0, 1] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170])
  · exact artin_galois_eq_lem_5090 D w a _ _ ![0, 2, 1, 3] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem])
  · exact artin_galois_eq_lem_5090 D w a _ _ ![1, 3, 0, 2] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170])
  · exact artin_galois_eq_lem_5090 D w a _ _ ![0, 3, 2, 1] (by decide) core_arithmetic_eq_lem_20322 d2
      (by intro i; fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem])
  · exact artin_galois_eq_lem_5090 D w a _ _ ![2, 1, 0, 3] (by decide) core_arithmetic_eq_lem_20322 d2
      (by intro i; fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170])

theorem artin_galois_le_lem_1638 (t E m X e p : Γ) (ht : t ≤ 1) (h1 : t * E ^ 2 ≤ X)
    (h2 : t * (E * m) ≤ X) (he : e ≤ 1) (hp : e * p ≤ E) :
    t ^ 6 * E ^ 2 ≤ t * X ∧ t ^ 4 * E * m ≤ t * X ∧ t ^ 8 * E ^ 4 ≤ (t * X) ^ 2 ∧
      t ^ 8 * e ^ 7 * p * E ^ 3 ≤ (t * X) ^ 2 := by
  have mkPlacedTensor : ∀ n : ℕ, t ^ n ≤ 1 := fun n => pow_le_one₀ zero_le ht
  have en : e ^ 6 ≤ 1 := pow_le_one₀ zero_le he
  have coreArithmeticDef_2204 : t ^ 8 * E ^ 4 ≤ (t * X) ^ 2 := by
    calc t ^ 8 * E ^ 4 = t ^ 2 * (t ^ 4 * (t * E ^ 2) ^ 2) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ t ^ 2 * (1 * X ^ 2) :=
          mul_le_mul' le_rfl (mul_le_mul' (mkPlacedTensor 4) (pow_le_pow_left₀ zero_le h1 2))
      _ = (t * X) ^ 2 := by rw [one_mul, mul_pow]
  refine ⟨?_, ?_, coreArithmeticDef_2204, ?_⟩
  · calc t ^ 6 * E ^ 2 = t * (t ^ 4 * (t * E ^ 2)) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ t * (1 * X) := mul_le_mul' le_rfl (mul_le_mul' (mkPlacedTensor 4) h1)
      _ = t * X := by rw [one_mul]
  · calc t ^ 4 * E * m = t * (t ^ 2 * (t * (E * m))) := by
          simp only [pow_succ, pow_zero, mul_assoc, mul_comm, mul_left_comm]
      _ ≤ t * (1 * X) := mul_le_mul' le_rfl (mul_le_mul' (mkPlacedTensor 2) h2)
      _ = t * X := by rw [one_mul]
  · have h_eq_hyp_5750 : e ^ 7 * p ≤ E := by
      calc e ^ 7 * p = e ^ 6 * (e * p) := by rw [pow_succ, mul_assoc]
        _ ≤ 1 * E := mul_le_mul' en hp
        _ = E := one_mul E
    calc t ^ 8 * e ^ 7 * p * E ^ 3 = t ^ 8 * (e ^ 7 * p) * E ^ 3 := by rw [mul_assoc (t ^ 8)]
      _ ≤ t ^ 8 * E * E ^ 3 := mul_le_mul' (mul_le_mul' le_rfl h_eq_hyp_5750) le_rfl
      _ = t ^ 8 * E ^ 4 := by rw [mul_assoc, ← pow_succ']
      _ ≤ (t * X) ^ 2 := coreArithmeticDef_2204

theorem artin_galois_prop_lem_752 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (hX : IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) ≤ X ^ 2) (q : Fin 3 × Bool)
    (he : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (hq : (CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ∧
        IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) = IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ∧
        ¬ IsMatrixLinearPropPred40 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ∨
      ¬ ∃ q', CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q')) :
    S.polynomial_rings_lt_lem_158 64 * max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
        (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2 ≤
      S.polynomial_rings_lt_lem_158 2 * X ∧
    S.polynomial_rings_lt_lem_158 16 * max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
        (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) *
        mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) 2 ≤ S.polynomial_rings_lt_lem_158 2 * X ∧
    S.polynomial_rings_lt_lem_158 256 * max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
        (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 4 ≤
      (S.polynomial_rings_lt_lem_158 2 * X) ^ 2 ∧
    S.polynomial_rings_lt_lem_158 256 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ^ 7 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) *
        max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
          (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 3 ≤
      (S.polynomial_rings_lt_lem_158 2 * X) ^ 2 := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw1 : S.polynomial_rings_lt_lem_158 (algebraMap K F z) = 1 :=
    abs_le_lem_2112 (by rw [← map_pow, hζ, Valuation.map_neg, map_one])
  have hep := artin_galois_eq_lem_1290 D S.polynomial_rings_lt_lem_158 a (algebraMap K F z) hw1 (D.map_algebraMap z) q
  have ht : S.polynomial_rings_lt_lem_158 2 ≤ 1 := by
    have := S.small
    rw [Nat.cast_ofNat] at this
    exact this.le
  have h_le_hyp_118 : S.polynomial_rings_lt_lem_158 64 = S.polynomial_rings_lt_lem_158 2 ^ 6 := by rw [← map_pow]; norm_num
  have h_norm_lt_hyp_22 : S.polynomial_rings_lt_lem_158 16 = S.polynomial_rings_lt_lem_158 2 ^ 4 := by rw [← map_pow]; norm_num
  have h_mem_hyp_3970 : S.polynomial_rings_lt_lem_158 256 = S.polynomial_rings_lt_lem_158 2 ^ 8 := by rw [← map_pow]; norm_num
  set b := complex_analytic_eq_lem_4 a (algebraMap K F z) q with h_step_hyp_54758
  have hpe : suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 b ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b := by
    unfold suppCoeffSumDef_2 tensor_liouville_eq_lem
    simp only [div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
      (Finset.mem_univ (0, 1))) le_rfl
  have core : S.polynomial_rings_lt_lem_158 2 * max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 b) (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) ^ 2 ≤ X ∧
      S.polynomial_rings_lt_lem_158 2 * (max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 b) (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) * mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 b 2) ≤ X := by
    rcases hq with ⟨hr, hxi, hnd⟩ | hno
    · unfold CombinatoricsGraphNs72 at hr
      rw [if_pos he] at hr
      have hE : max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 b) (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b :=
        max_eq_right hr.1.le
      unfold IsMatrixLinearPropPred40 at hnd
      have hlt : S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) ^ 2 < X :=
        artin_galois_exists_lem_606 ((not_le.mp hnd).trans_le (by rw [← hxi]; exact hX))
      rw [hE]
      refine ⟨hlt.le, le_trans ?_ hlt.le⟩
      rw [sq]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hr.2.le)
    · have coeff_ne_zero_of_val_lem : ∃ q', IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q') < 1 := ⟨q, he⟩
      unfold IsCoreArithmeticExistsPred278 at hX
      rw [dif_neg hno, dif_pos coeff_ne_zero_of_val_lem] at hX
      have hc : coeff_ne_zero_of_val_lem.choose = q := artin_galois_eq_lem_1072 S.polynomial_rings_lt_lem_158 a _ hζ hs _ _ coeff_ne_zero_of_val_lem.choose_spec he
      rw [hc] at hX
      change max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 b 2 ^ 2) ^ 2 ≤ X ^ 2 at hX
      have hM := artin_galois_le_lem_2524 hX
      rw [← hep] at hM
      have hnr : ¬ CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 b := fun h => hno ⟨q, h⟩
      unfold CombinatoricsGraphNs72 at hnr
      rw [if_pos he] at hnr
      have hsq : max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 b) (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) ^ 2 ≤ X := by
        rcases le_or_gt (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 b) with h | h
        · rw [max_eq_left h, sq]
          exact (mul_le_mul' le_rfl hpe).trans ((le_max_left _ _).trans hM)
        · have hm : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b ≤ mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 b 2 :=
            not_lt.mp fun h' => hnr ⟨h, h'⟩
          rw [max_eq_right h.le]
          exact (pow_le_pow_left₀ zero_le hm 2).trans ((le_max_right _ _).trans hM)
      have hmn : mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 b 2 ^ 2 ≤ X := (le_max_right _ _).trans hM
      refine ⟨(mul_le_mul' ht le_rfl).trans ((one_mul _).le.trans hsq), ?_⟩
      refine (mul_le_mul' ht le_rfl).trans ((one_mul _).le.trans ?_)
      rcases le_total (max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 b) (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b)) (mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 b 2)
        with h | h
      · exact (mul_le_mul' h le_rfl).trans ((sq _).symm.le.trans hmn)
      · exact (mul_le_mul' le_rfl h).trans ((sq _).symm.le.trans hsq)
  rw [h_le_hyp_118, h_norm_lt_hyp_22, h_mem_hyp_3970]
  exact artin_galois_le_lem_1638 _ _ _ _ _ _ ht core.1 core.2 he.le (le_max_right _ _)

end ArtinGaloisNs754


theorem artin_galois_prop_lem_1588 (hR : MatrixLinearNs100) (hC : Choice) (hT : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (hB : ConvexMeasureNs48 S a (algebraMap K F z) X) (d : S.Dir) (q : Fin 3 × Bool)
    (hq : (∃ s, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s))) ∨
      ((¬ ∃ q', CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q')) ∧
        (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1 ∨
          (q = (0, false) ∧ ∀ q', ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q') < 1))))
    (hnd : ∀ q', CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q') →
      ¬ IsMatrixLinearPropPred40 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q')) :
    matrixLinearDef_900 (max (coreArithmeticDef_458 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) (S.polynomial_rings_lt_lem_158 2 * X)) =
      matrixLinearDef_900 (max (coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) (S.polynomial_rings_lt_lem_158 2 * X)) := by
  obtain ⟨i, t⟩ := q
  dsimp only at hq
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := S.small
  have val_fld_5594 := hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) h2 S.matrix_linear_eq_lem_1908 hζ hs
  have hx0 : S.polynomial_rings_lt_lem_158 2 * X ≠ 0 := mul_ne_zero ((S.polynomial_rings_lt_lem_158.ne_zero_iff).mpr two_ne_zero) hB.1
  have key : ∀ c : Fin 4 → F, (∀ k, matrixLinearDef_900 (max (derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 k c)) (S.polynomial_rings_lt_lem_158 2 * X)) =
      matrixLinearDef_900 (max (derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k c)) (S.polynomial_rings_lt_lem_158 2 * X))) →
      matrixLinearDef_900 (max (coreArithmeticDef_458 D (S.w d) (S.δ d) c) (S.polynomial_rings_lt_lem_158 2 * X)) =
        matrixLinearDef_900 (max (coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 c) (S.polynomial_rings_lt_lem_158 2 * X)) :=
    fun c h => artin_galois_eq_lem_6614 D _ _ _ _ c hx0 h
  have split : ∀ k : Fin 4, (k = 0 ∨ k = 2) ∨ (k = 1 ∨ k = 3) := by
    intro k; fin_cases k <;> simp
  have h_step_hyp_23656 : ∀ q' : Fin 3 × Bool, IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q') < 1 →
      ((CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q') ∧
        IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) = IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q') ∧
        ¬ IsMatrixLinearPropPred40 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q')) ∨
      ¬ ∃ q'', CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q'')) →
      matrixLinearDef_900 (max (coreArithmeticDef_458 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q')) (S.polynomial_rings_lt_lem_158 2 * X)) =
        matrixLinearDef_900 (max (coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q')) (S.polynomial_rings_lt_lem_158 2 * X)) := by
    intro q' he hc
    obtain ⟨l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090⟩ := ArtinGaloisNs754.artin_galois_prop_lem_752 S a z X hz hs hB.2.2.1 q' he hc
    have mvpoly_poly_supp_mem_lem_114 := (val_fld_5594 q').1
    refine key _ fun k => ?_
    rcases split k with hk | hk
    · exact ArtinGaloisNs754.artin_galois_prop_lem_2622 S d _ mvpoly_poly_supp_mem_lem_114 he _ l1 sqrtNormIntegralDef k hk
    · exact ArtinGaloisNs754.artin_galois_prop_lem_2840 S d _ mvpoly_poly_supp_mem_lem_114 he _ l1 core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090 k hk
  rcases hq with ⟨s, hr⟩ | ⟨hno, he | ⟨polynomial_rings_eq_lem_1442, h_val_hyp_210⟩⟩
  · have hG : ∀ (w : Valuation F Γ) (δ : F → F), coreArithmeticDef_458 D w δ (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, t)) =
        coreArithmeticDef_458 D w δ (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) := fun w δ => by
      rw [artin_galois_eq_lem_3968 D w δ a _ i t, artin_galois_eq_lem_3968 D w δ a _ i s]
    rw [hG, hG]
    have hxz := ((val_fld_5594 (i, s)).2 hr).1
    have h_step_hyp_410 := hnd (i, s) hr
    by_cases he : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) < 1
    · exact h_step_hyp_23656 (i, s) he (Or.inl ⟨hr, hxz, h_step_hyp_410⟩)
    · have hz2 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ X ^ 2 := by
        rw [← hxz]; exact hB.2.2.1
      exact key _ fun k => ArtinGaloisNs754.artin_galois_eq_lem_606 hR S d _ (val_fld_5594 (i, s)).1 hr he h_step_hyp_410 X hz2 k
  · exact h_step_hyp_23656 (i, t) he (Or.inr hno)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ polynomial_rings_eq_lem_1442
    rw [artin_galois_eq_lem_2600]
    have hx : IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) =
        max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ^ 4 := by
      unfold IsCoreArithmeticExistsPred278
      rw [dif_neg hno, dif_neg (fun ⟨q', h⟩ => h_val_hyp_210 q' h)]
    have h_eq_hyp_2772 : max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ^ 4 ≤ X ^ 2 := by
      rw [← hx]; exact hB.2.2.1
    exact key _ fun k => ArtinGaloisNs754.artin_galois_eq_lem_9396 hR S d a hs X h_eq_hyp_2772 k

theorem artin_galois_eq_lem_5998 {ι : Type*} [Fintype ι] (e : ι ≃ ι) (f : ι → Γ) :
    (Finset.univ.sup fun i => f (e i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun j => f (e j)) (Finset.mem_univ (e.symm i))
    simpa using h

def artinGaloisDef_964 : Equiv.Perm (Fin 4) := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

theorem artin_galois_eq_lem_4210 {F : Type} (b : Fin 4 → F) :
    core_arithmetic_prop_lem_170 b = fun i => b (artinGaloisDef_964 i) := by
  funext i; fin_cases i <;> rfl

theorem artin_galois_lt_lem_392 {F : Type} (b : Fin 4 → F) : core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 b) = b := by
  funext i; fin_cases i <;> rfl

theorem artin_galois_eq_lem_10194 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    norm_le_lem w (core_arithmetic_prop_lem_170 b) = norm_le_lem w b := by
  rw [artin_galois_eq_lem_4210]
  exact artin_galois_eq_lem_5998 artinGaloisDef_964 (fun i => w (b i))

theorem artin_galois_eq_lem_1530 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    tensor_liouville_eq_lem D w (core_arithmetic_prop_lem_170 b) = tensor_liouville_eq_lem D w b := by
  unfold tensor_liouville_eq_lem
  rw [artin_galois_eq_lem_10194, artin_galois_eq_lem_4210]
  congr 1
  exact artin_galois_eq_lem_5998 (Equiv.prodCongr artinGaloisDef_964 artinGaloisDef_964)
    (fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))

theorem artin_galois_eq_lem_10412 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (s : Bool) :
    tensor_liouville_eq_lem D w (fourCycleEndpoints s b) = tensor_liouville_eq_lem D w b := by
  cases s
  · simp [fourCycleEndpoints]
  · simpa [fourCycleEndpoints] using artin_galois_eq_lem_1530 D w b

theorem artin_galois_eq_lem_1120 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (i : Fin 3) (t t' : Bool) :
    tensor_liouville_eq_lem D w (complex_analytic_eq_lem_4 a ζ (i, t)) = tensor_liouville_eq_lem D w (complex_analytic_eq_lem_4 a ζ (i, t')) :=
  (artin_galois_eq_lem_10412 D w (lin_indep_exists_lem ζ i a) t).trans (artin_galois_eq_lem_10412 D w (lin_indep_exists_lem ζ i a) t').symm

theorem artin_galois_eq_lem_4480 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (t t' : Bool) (h : t ≠ t') : complex_analytic_eq_lem_4 a ζ (i, t') = core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a ζ (i, t)) := by
  cases t <;> cases t' <;> simp_all [complex_analytic_eq_lem_4, fourCycleEndpoints, artin_galois_lt_lem_392]

theorem artin_galois_le_lem_1244 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    IsCoreArithmeticEqPred w b ≤ 1 := by
  unfold IsCoreArithmeticEqPred
  refine div_le_one_of_le₀ (max_le ?_ ?_) zero_le
  · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)
  · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1)

theorem artin_galois_ne_zero_lem_680 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h : b 0 ≠ 0) : norm_le_lem w b ≠ 0 := by
  have h1 : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr h
  have h2 : w (b 0) ≤ norm_le_lem w b := Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)
  exact fun e => h1 (le_antisymm (e ▸ h2) zero_le)

theorem artin_galois_ne_zero_lem_868 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h : b 0 ≠ 0) : IsCoreArithmeticEqPred w b ≠ 0 := by
  unfold IsCoreArithmeticEqPred
  refine div_ne_zero ?_ (artin_galois_ne_zero_lem_680 w b h)
  have h1 : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr h
  exact fun e => h1 (le_antisymm (e ▸ le_max_left _ _) zero_le)

theorem artin_galois_ne_zero_lem_224 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (h : b 0 ≠ 0) (hp : mvpoly_poly_coeff_ne_zero_lem D b 0 1 ≠ 0) :
    tensor_liouville_eq_lem D w b ≠ 0 := by
  unfold tensor_liouville_eq_lem
  refine div_ne_zero ?_ (pow_ne_zero 2 (artin_galois_ne_zero_lem_680 w b h))
  have h1 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr hp
  have h2 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) (Finset.mem_univ (0, 1))
  exact fun e => h1 (le_antisymm (e ▸ h2) zero_le)

theorem artin_galois_ne_lem_56 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : matrixLinearDef_900 x = matrixLinearDef_900 y) : CoreArithmeticNs1194 x y :=
  ⟨iff_of_false hx hy, h⟩

theorem artin_galois_eq_lem_2764 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (i : Fin 3) (t t' : Bool) (h_ne_hyp_304 : t ≠ t') (h : CombinatoricsGraphNs72 D w δ (complex_analytic_eq_lem_4 a ζ (i, t)))
    (h' : CombinatoricsGraphNs72 D w δ (complex_analytic_eq_lem_4 a ζ (i, t'))) : IsCoreArithmeticEqPred w (complex_analytic_eq_lem_4 a ζ (i, t)) = 1 := by
  have fl : complex_analytic_eq_lem_4 a ζ (i, t') = core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a ζ (i, t)) := artin_galois_eq_lem_4480 a ζ i t t' h_ne_hyp_304
  by_cases hl : IsCoreArithmeticEqPred w (complex_analytic_eq_lem_4 a ζ (i, t)) < 1
  · exfalso
    by_cases hl' : IsCoreArithmeticEqPred w (complex_analytic_eq_lem_4 a ζ (i, t')) < 1
    · exact h_ne_hyp_304 (congrArg Prod.snd (artin_galois_eq_lem_1072 w a ζ hζ hs (i, t) (i, t') hl hl'))
    · rw [CombinatoricsGraphNs72, if_neg hl', fl, artin_galois_lt_lem_392] at h'
      rw [h'.1] at hl
      exact lt_irrefl 1 hl
  · rw [CombinatoricsGraphNs72, if_neg hl, ← fl] at h
    rw [CombinatoricsGraphNs72, if_neg (by rw [h.1]; exact lt_irrefl 1), fl, artin_galois_lt_lem_392] at h'
    exact h'.1

theorem artin_galois_iff_lem_462 (hC : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (w : Valuation F Γ) (δ : F → F)
    (a : Fin 4 → F) (ζ : F) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hζ : ζ ^ 8 = -1)
    (hs : CoreArithmeticOneNs D a) (i : Fin 3) (t : Bool) (h : CombinatoricsGraphNs72 D w δ (complex_analytic_eq_lem_4 a ζ (i, t))) :
    (∃ q, CombinatoricsGraphNs72 D w δ (complex_analytic_eq_lem_4 a ζ q) ∧ IsMatrixLinearPropPred40 D w δ (complex_analytic_eq_lem_4 a ζ q)) ↔ IsMatrixLinearPropPred40 D w δ (complex_analytic_eq_lem_4 a ζ (i, t)) := by
  have h_le_hyp_8244 := hC K F D w δ a ζ h2 hap hζ hs
  constructor
  · rintro ⟨⟨i', t'⟩, hr, hd⟩
    have hi : i' = i := ((h_le_hyp_8244 (i, t)).2 h).2.2 (i', t') hr
    rw [hi] at hr hd
    have hz : IsCoreArithmeticLtPred20 D w δ (complex_analytic_eq_lem_4 a ζ (i, t')) = IsCoreArithmeticLtPred20 D w δ (complex_analytic_eq_lem_4 a ζ (i, t)) :=
      ((h_le_hyp_8244 (i, t')).2 hr).1.symm.trans ((h_le_hyp_8244 (i, t)).2 h).1
    have hep : tensor_liouville_eq_lem D w (complex_analytic_eq_lem_4 a ζ (i, t')) = tensor_liouville_eq_lem D w (complex_analytic_eq_lem_4 a ζ (i, t)) := artin_galois_eq_lem_1120 D w a ζ i t' t
    have hem : IsCoreArithmeticEqPred w (complex_analytic_eq_lem_4 a ζ (i, t')) = IsCoreArithmeticEqPred w (complex_analytic_eq_lem_4 a ζ (i, t)) := by
      by_cases h_ne_hyp_304 : t' = t
      · rw [h_ne_hyp_304]
      · rw [artin_galois_eq_lem_2764 w δ a ζ hζ hs i t' t h_ne_hyp_304 hr h,
          artin_galois_eq_lem_2764 w δ a ζ hζ hs i t t' (Ne.symm h_ne_hyp_304) h hr]
    unfold IsMatrixLinearPropPred40 at hd ⊢
    rwa [hz, hep, hem] at hd
  · exact fun hd => ⟨(i, t), h, hd⟩

theorem artin_galois_eq_zero_lem_762 {x y : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (hy : IsPolynomialRingsIffPred48 y = 0) : IsPolynomialRingsIffPred48 (x * y) = 0 := by
  by_cases h1 : x = 0
  · rw [h1, zero_mul]; simp [IsPolynomialRingsIffPred48]
  by_cases h2 : y = 0
  · rw [h2, mul_zero]; simp [IsPolynomialRingsIffPred48]
  rw [artin_galois_ne_zero_lem_252 h1 h2, hx, hy, add_zero]

theorem artin_galois_eq_zero_lem_996 {x : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) : IsPolynomialRingsIffPred48 x⁻¹ = 0 := by
  by_cases h1 : x = 0
  · rw [h1, inv_zero]; simp [IsPolynomialRingsIffPred48]
  rw [polynomial_rings_eq_lem_1778 h1, hx, neg_zero]

theorem artin_galois_eq_zero_lem_678 {x y : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (hy : IsPolynomialRingsIffPred48 y = 0) : IsPolynomialRingsIffPred48 (x / y) = 0 := by
  rw [div_eq_mul_inv]; exact artin_galois_eq_zero_lem_762 hx (artin_galois_eq_zero_lem_996 hy)

theorem abs_ne_zero_lem_102 {x : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (n : ℕ) : IsPolynomialRingsIffPred48 (x ^ n) = 0 := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) ≠ 0 := one_ne_zero
    have := artin_galois_ne_zero_lem_252 h1 h1
    rw [mul_one] at this
    rw [pow_zero]; linarith
  | succ n ih => rw [pow_succ]; exact artin_galois_eq_zero_lem_762 ih hx

theorem abs_eq_zero_lem_372 {x y : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (hy : IsPolynomialRingsIffPred48 y = 0) : IsPolynomialRingsIffPred48 (max x y) = 0 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem artin_galois_eq_zero_lem_780 {ι : Type*} (s : Finset ι) {f : ι → Γ} (h : ∀ i ∈ s, IsPolynomialRingsIffPred48 (f i) = 0) :
    IsPolynomialRingsIffPred48 (s.sup f) = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp [IsPolynomialRingsIffPred48]
  | cons i s hi ih =>
    rw [Finset.sup_cons]
    exact abs_eq_zero_lem_372 (h i (Finset.mem_cons_self i s))
      (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem artin_galois_ne_zero_lem_772 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (h : b 0 ≠ 0) (hp : mvpoly_poly_coeff_ne_zero_lem D b 0 1 ≠ 0) :
    polynomial_rings_eq_lem_2 D w b ≠ 0 := by
  unfold polynomial_rings_eq_lem_2
  refine div_ne_zero ?_ (pow_ne_zero 2 (artin_galois_ne_zero_lem_680 w b h))
  have h1 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr hp
  exact fun e => h1 (le_antisymm (e ▸ le_max_left _ _) zero_le)

theorem artin_galois_eq_lem_4568 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (b : Fin 4 → F) (hb : CoreArithmeticOneNs D b)
    (h : matrixLinearDef_900 (IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 b) = matrixLinearDef_900 ((S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) ^ 2) ^ 2)) :
    IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 b = (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) ^ 2) ^ 2 := by
  have hw := S.prop_fld_810
  have hA : IsPolynomialRingsIffPred48 (norm_le_lem S.polynomial_rings_lt_lem_158 b) = 0 := artin_galois_eq_zero_lem_780 _ fun i _ => hw _
  have hnn : IsPolynomialRingsIffPred48 (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 b) = 0 :=
    artin_galois_eq_zero_lem_678 (abs_eq_zero_lem_372 (hw _) (hw _)) (abs_ne_zero_lem_102 hA 2)
  have hep : IsPolynomialRingsIffPred48 (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) = 0 :=
    artin_galois_eq_zero_lem_678 (artin_galois_eq_zero_lem_780 _ fun i _ => hw _) (abs_ne_zero_lem_102 hA 2)
  have hem : IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b) = 0 := artin_galois_eq_zero_lem_678 (abs_eq_zero_lem_372 (hw _) (hw _)) hA
  have hnb : IsPolynomialRingsIffPred48 (absDef S.polynomial_rings_lt_lem_158 b) = 0 := artin_galois_eq_zero_lem_678 (hw _) (abs_ne_zero_lem_102 hA 8)
  have hpos : IsPolynomialRingsIffPred48 (coreArithmeticDef D S.polynomial_rings_lt_lem_158 b) = 0 :=
    artin_galois_eq_zero_lem_678 (artin_galois_eq_zero_lem_762 (abs_ne_zero_lem_102 hep 4) (abs_ne_zero_lem_102 hnb 2))
      (artin_galois_eq_zero_lem_762 (abs_ne_zero_lem_102 hem 4)
        (abs_eq_zero_lem_372 hnb (artin_galois_eq_zero_lem_762 (hw _) (abs_ne_zero_lem_102 hem 8))))
  have hz : IsPolynomialRingsIffPred48 (IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 b) = 0 := by
    unfold IsCoreArithmeticLtPred20
    refine abs_eq_zero_lem_372 (abs_eq_zero_lem_372 (abs_ne_zero_lem_102
      (artin_galois_eq_zero_lem_762 hnn hep) 2) hpos) ?_
    split_ifs
    · exact abs_ne_zero_lem_102 (hw _) 2
    · simp [IsPolynomialRingsIffPred48]
  have hr : IsPolynomialRingsIffPred48 ((S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) ^ 2) ^ 2) = 0 :=
    abs_ne_zero_lem_102 (artin_galois_eq_zero_lem_762 (hw _) (abs_ne_zero_lem_102
      (artin_galois_eq_zero_lem_762 hem hep) 2)) 2
  have hp : mvpoly_poly_coeff_ne_zero_lem D b 0 1 ≠ 0 := hb.core_arithmetic_exists_lem_1016 0 1 (by decide)
  have nz : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 b ≠ 0 := by
    have h1 : (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) ^ 2 ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (artin_galois_ne_zero_lem_772 D _ b (hb.ne 0) hp)
        (artin_galois_ne_zero_lem_224 D _ b (hb.ne 0) hp))
    have h2 : (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) ^ 2 ≤ IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 b := by
      unfold IsCoreArithmeticLtPred20; exact le_max_of_le_left (le_max_left _ _)
    exact fun e => h1 (le_antisymm (e ▸ h2) zero_le)
  have norm_sum_eq_lem_28 : (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero ((Valuation.ne_zero_iff _).mpr two_ne_zero)
      (pow_ne_zero _ (mul_ne_zero (artin_galois_ne_zero_lem_868 _ b (hb.ne 0))
        (artin_galois_ne_zero_lem_224 D _ b (hb.ne 0) hp))))
  exact core_arithmetic_eq_lem_5866 nz norm_sum_eq_lem_28 h (hz.trans hr.symm)

def ArtinGaloisStruct288 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (d : S.Dir) (q : Fin 3 × Bool) (t0 : Bool), MatrixLinearNs100 → Choice → IsWittSubspaceEqPred → z ^ 8 = -1 →
    CoreArithmeticOneNs D a → ConvexMeasureNs48 S a (algebraMap K F z) X →
    CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, t0)) →
    IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, t0)) =
      (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, t0)) *
        tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, t0))) ^ 2) ^ 2 →
    CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) →
    ¬ IsMatrixLinearPropPred40 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) →
    matrixLinearDef_900 (IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) =
      matrixLinearDef_900 ((S.w d 2 * (IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) *
        tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2) ^ 2) →
    matrixLinearDef_900 (max (coreArithmeticDef_458 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) (S.polynomial_rings_lt_lem_158 2 * X)) =
      matrixLinearDef_900 (max (polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) *
        tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) (S.polynomial_rings_lt_lem_158 2 * X))

theorem artin_galois_prop_lem_1108 (h_norm_lt_hyp_26 : ArtinGaloisStruct288) (hR : MatrixLinearNs100) (hC : Choice) (hT : IsWittSubspaceEqPred)
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (hB : ConvexMeasureNs48 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_step_hyp_16344 : ¬ ((∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ∧
        IsMatrixLinearPropPred40 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ↔
      (∃ q, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ∧
        IsMatrixLinearPropPred40 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)))) :
    matrixLinearDef_900 (max (matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.polynomial_rings_lt_lem_158 2 * X)) =
      matrixLinearDef_900 (max (matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z)) (S.polynomial_rings_lt_lem_158 2 * X)) := by
  set ζ := algebraMap K F z with h_step_hyp_40152
  have hζ : ζ ^ 8 = -1 := by rw [h_step_hyp_40152, ← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_step_hyp_43548 : S.w d 2 < 1 := by rw [artin_galois_eq_lem_2840 S d]; exact S.small
  have val_fld_5594 := hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a ζ S.small S.matrix_linear_eq_lem_1908 hζ hs
  have h_eq_hyp_7304 := hC K F D (S.w d) (S.δ d) a ζ h_step_hyp_43548 (S.ap d) hζ hs
  have val_fld_2864 := hT K F D S a z X hz hs
  obtain ⟨⟨i0, t0⟩, polynomial_rings_eq_lem_1442⟩ := h0
  obtain ⟨s1, hs1⟩ := (val_fld_2864.2 d).2.2 i0 ⟨t0, polynomial_rings_eq_lem_1442⟩
  have e0 := ((val_fld_5594 (i0, t0)).2 polynomial_rings_eq_lem_1442).2.1
  have core_arithmetic_exists_lem_920 := ((h_eq_hyp_7304 (i0, s1)).2 hs1).2.1
  have x0 := ((val_fld_5594 (i0, t0)).2 polynomial_rings_eq_lem_1442).1
  have core_arithmetic_eq_zero_lem_944 := ((h_eq_hyp_7304 (i0, s1)).2 hs1).1
  rw [artin_galois_iff_lem_462 hC S.polynomial_rings_lt_lem_158 S.δ0 a ζ S.small S.matrix_linear_eq_lem_1908 hζ hs i0 t0 polynomial_rings_eq_lem_1442,
    artin_galois_iff_lem_462 hC (S.w d) (S.δ d) a ζ h_step_hyp_43548 (S.ap d) hζ hs i0 s1 hs1] at h_step_hyp_16344
  unfold IsMatrixLinearPropPred40 at h_step_hyp_16344
  have h_ne_zero_hyp_1824 : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a ζ (i0, t0)) := (val_fld_5594 (i0, t0)).1
  have h_step_hyp_23316 : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a ζ (i0, s1)) := (h_eq_hyp_7304 (i0, s1)).1
  have h_step_hyp_60890 : matrixLinearDef_900 (IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a ζ (i0, s1))) =
      matrixLinearDef_900 (IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a ζ (i0, t0))) := by
    rw [← x0, ← core_arithmetic_eq_zero_lem_944]; exact (val_fld_2864.2 d).2.1
  have h_step_hyp_14370 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a ζ (i0, t0)) ≠ 0 := x0 ▸ val_fld_2864.1
  have h_step_hyp_15412 : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a ζ (i0, s1)) ≠ 0 := core_arithmetic_eq_zero_lem_944 ▸ (val_fld_2864.2 d).1
  have sZ := artin_galois_ne_lem_56 h_step_hyp_15412 h_step_hyp_14370 h_step_hyp_60890
  have lem : matrixLinearDef_900 (IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a ζ (i0, s1))) = matrixLinearDef_900 (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i0, t0))) := by
    by_cases hst : s1 = t0
    · rw [hst]; exact (artin_galois_eq_lem_10002 (artin_galois_prop_lem_598 S d) _).2
    · have coreArithmeticDef_2308 : complex_analytic_eq_lem_4 a ζ (i0, s1) = core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a ζ (i0, t0)) :=
        artin_galois_eq_lem_4480 a ζ i0 t0 s1 (Ne.symm hst)
      have ArtinGaloisStruct264 : complex_analytic_eq_lem_4 a ζ (i0, t0) = core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a ζ (i0, s1)) :=
        artin_galois_eq_lem_4480 a ζ i0 s1 t0 hst
      have key : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i0, t0)) = 1 ∧ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i0, s1)) = 1 := by
        by_cases hl : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i0, t0)) < 1
        · exfalso
          have h_diff_hyp_84 := artin_galois_lt_lem_462 S d _ hl
          by_cases hl' : IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a ζ (i0, s1)) < 1
          · exact hst (congrArg Prod.snd (artin_galois_eq_lem_1072 (S.w d) a ζ hζ hs (i0, s1) (i0, t0) hl' h_diff_hyp_84))
          · have r := hs1
            rw [CombinatoricsGraphNs72, if_neg hl', ← ArtinGaloisStruct264] at r
            rw [r.1] at h_diff_hyp_84
            exact lt_irrefl 1 h_diff_hyp_84
        · have r := polynomial_rings_eq_lem_1442
          rw [CombinatoricsGraphNs72, if_neg hl, ← coreArithmeticDef_2308] at r
          exact ⟨le_antisymm (artin_galois_le_lem_1244 _ _) (not_lt.mp hl), r.1⟩
      rw [(artin_galois_eq_lem_10002 (artin_galois_prop_lem_598 S d) _).2, key.1, key.2]
  have matrix_linear_exists_lem_740 : matrixLinearDef_900 (tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a ζ (i0, s1))) = matrixLinearDef_900 (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i0, t0))) := by
    rw [(artin_galois_eq_lem_5508 D (artin_galois_prop_lem_598 S d) _).2, artin_galois_eq_lem_1120 D S.polynomial_rings_lt_lem_158 a ζ i0 s1 t0]
  have artin_galois_exists_lem_1028 := artin_galois_ne_zero_lem_868 S.polynomial_rings_lt_lem_158 _ (h_ne_zero_hyp_1824.ne 0)
  have h_step_hyp_49254 := artin_galois_ne_zero_lem_868 (S.w d) _ (h_step_hyp_23316.ne 0)
  have h_step_hyp_59374 := artin_galois_ne_zero_lem_224 D S.polynomial_rings_lt_lem_158 _ (h_ne_zero_hyp_1824.ne 0) (h_ne_zero_hyp_1824.core_arithmetic_exists_lem_1016 0 1 (by decide))
  have h_eq_hyp_2496 := artin_galois_ne_zero_lem_224 D (S.w d) _ (h_step_hyp_23316.ne 0) (h_step_hyp_23316.core_arithmetic_exists_lem_1016 0 1 (by decide))
  have h_step_hyp_60180 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have s2 : CoreArithmeticNs1194 (S.w d 2) (S.polynomial_rings_lt_lem_158 2) := by rw [artin_galois_eq_lem_2840 S d]; exact CoreArithmeticNs1194.core_arithmetic_eq_lem_114 _
  have zmodDef_400 := (s2.mul (((artin_galois_ne_lem_56 h_step_hyp_49254 artin_galois_exists_lem_1028 lem).mul
    (artin_galois_ne_lem_56 h_eq_hyp_2496 h_step_hyp_59374 matrix_linear_exists_lem_740)).pow 2)).pow 2
  have h_step_hyp_37872 : (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i0, t0)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i0, t0))) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero h_step_hyp_60180 (pow_ne_zero _ (mul_ne_zero artin_galois_exists_lem_1028 h_step_hyp_59374)))
  have polynomial_rings_prop_of_card_lem_26 : matrixLinearDef_900 (IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a ζ (i0, t0))) =
      matrixLinearDef_900 ((S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i0, t0)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i0, t0))) ^ 2) ^ 2) := by
    rcases lt_trichotomy (matrixLinearDef_900 (IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a ζ (i0, t0))))
      (matrixLinearDef_900 ((S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i0, t0)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i0, t0))) ^ 2) ^ 2)) with
      l | l | l
    · exact absurd (iff_of_true (abs_eq_zero_lem_464 h_step_hyp_37872 l).le (artin_galois_lt_lem_916 sZ.symm zmodDef_400.symm h_step_hyp_37872 l).le) h_step_hyp_16344
    · exact l
    · exact absurd (iff_of_false (not_le.mpr (abs_eq_zero_lem_464 h_step_hyp_14370 l))
        (not_le.mpr (artin_galois_lt_lem_916 zmodDef_400.symm sZ.symm h_step_hyp_14370 l))) h_step_hyp_16344
  have h_step_hyp_46184 : matrixLinearDef_900 (IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a ζ (i0, s1))) =
      matrixLinearDef_900 ((S.w d 2 * (IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a ζ (i0, s1)) * tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a ζ (i0, s1))) ^ 2) ^ 2) := by
    rw [h_step_hyp_60890, polynomial_rings_prop_of_card_lem_26, zmodDef_400.2]
  have linear_recurrence_eq_lem_96 : matrixLinearDef_900 (max (matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a ζ) (S.polynomial_rings_lt_lem_158 2 * X)) =
      matrixLinearDef_900 (max (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i0, t0)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i0, t0))) (S.polynomial_rings_lt_lem_158 2 * X)) := by
    rw [e0, artin_galois_eq_lem_648]
    split_ifs with hd
    · rfl
    · exact absurd (le_of_eq (artin_galois_eq_lem_4568 S _ h_ne_zero_hyp_1824 polynomial_rings_prop_of_card_lem_26)) hd
  have fd : matrixLinearDef_900 (max (matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a ζ) (S.polynomial_rings_lt_lem_158 2 * X)) =
      matrixLinearDef_900 (max (polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a ζ (i0, s1)) * tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a ζ (i0, s1))) (S.polynomial_rings_lt_lem_158 2 * X)) := by
    rw [core_arithmetic_exists_lem_920, artin_galois_eq_lem_648]
    split_ifs with hd
    · rfl
    · exact h_norm_lt_hyp_26 K F D S a z X d (i0, s1) t0 hR hC hT hz hs hB polynomial_rings_eq_lem_1442
        (artin_galois_eq_lem_4568 S _ h_ne_zero_hyp_1824 polynomial_rings_prop_of_card_lem_26) hs1 hd h_step_hyp_46184
  rw [fd, linear_recurrence_eq_lem_96]
  exact artin_galois_eq_lem_5390 (artin_galois_prop_lem_508 S a ζ d i0 s1 t0)

namespace ArtinGaloisNs898

def artinGaloisDef_280 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : Fin 3 → F :=
  ![coreArithmeticDef_394 D δ b, coreArithmeticDef_1270 D δ ![b 0, b 2, b 1, b 3], coreArithmeticDef_1270 D δ b]

def IsArtinGaloisPropPred30 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) : Prop :=
  CoreArithmeticOneNs D b ∧ (∀ i, w (b i) = norm_le_lem w b) ∧ absDef w b ≤ w 4 ∧ polynomial_rings_eq_lem_2 D w b ≤ w 2 * tensor_liouville_eq_lem D w b ∧
    matrix_linear_ne_zero_lem_760 D w δ b ≤ w 2 * tensor_liouville_eq_lem D w b

theorem artin_galois_le_lem_3566 {x y x' y' : Γ} (hx : CoreArithmeticNs1194 x x') (hy : CoreArithmeticNs1194 y y') (h0x : IsPolynomialRingsIffPred48 x' = 0)
    (h_step_hyp_18096 : IsPolynomialRingsIffPred48 y' = 0) (h : x ≤ y) : x' ≤ y' := by
  by_cases hx0 : x = 0
  · rw [hx.1.mp hx0]; exact zero_le
  have hy0 : y ≠ 0 := fun e => hx0 (le_antisymm (e ▸ h) zero_le)
  have h_ne_zero_hyp_2016 : x' ≠ 0 := mt hx.1.mpr hx0
  have h_ne_zero_hyp_98 : y' ≠ 0 := mt hy.1.mpr hy0
  have l : matrixLinearDef_900 x' ≤ matrixLinearDef_900 y' := by rw [← hx.2, ← hy.2]; exact log_sum_prod_ne_zero_lem hx0 h
  rcases lt_or_eq_of_le l with l | l
  · exact (abs_eq_zero_lem_464 h_ne_zero_hyp_98 l).le
  · exact (core_arithmetic_eq_lem_5866 h_ne_zero_hyp_2016 h_ne_zero_hyp_98 l (h0x.trans h_step_hyp_18096.symm)).le

theorem abs_ne_zero_lem_4 {x : Γ} (hx : x ≠ 0) (n : ℕ) : matrixLinearDef_900 (x ^ n) = n * matrixLinearDef_900 x := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) ≠ 0 := one_ne_zero
    have := artin_galois_le_lem_1172 h1 h1
    rw [mul_one] at this
    rw [pow_zero]; push_cast; linarith
  | succ n ih => rw [pow_succ, artin_galois_le_lem_1172 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem artin_galois_eq_lem_8010 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : matrixLinearDef_900 (x / y) = matrixLinearDef_900 x - matrixLinearDef_900 y := by
  rw [div_eq_mul_inv, artin_galois_le_lem_1172 hx (inv_ne_zero hy), log_le_lem_40 hy]; ring

theorem artin_galois_prop_lem_950 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (b : Fin 4 → F) (hs : CoreArithmeticOneNs D b)
    (h_exists_hyp_8 : matrixLinearDef_900 (IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) b) =
      matrixLinearDef_900 ((S.w d 2 * (IsCoreArithmeticEqPred (S.w d) b * tensor_liouville_eq_lem D (S.w d) b) ^ 2) ^ 2)) :
    ConvexMeasureNs14 2 S.polynomial_rings_lt_lem_158 (S.δ d) ∧ IsMatrixLinearPropPred40 D S.polynomial_rings_lt_lem_158 (S.δ d) b := by
  have hw := S.prop_fld_810
  have convex_measure_eq_lem_564 := artin_galois_prop_lem_598 S d
  have ap := S.ap d
  refine ⟨⟨fun g h => ?_, fun g h => ?_, ?_⟩, ?_⟩
  · exact artin_galois_le_lem_3566 (convex_measure_eq_lem_564 _) ((convex_measure_eq_lem_564 _).mul ((convex_measure_eq_lem_564 g).max (convex_measure_eq_lem_564 h))) (hw _)
      (artin_galois_eq_zero_lem_762 (hw _) (abs_eq_zero_lem_372 (hw _) (hw _))) (ap.add g h)
  · exact artin_galois_le_lem_3566 (convex_measure_eq_lem_564 _) ((convex_measure_eq_lem_564 _).mul ((convex_measure_eq_lem_564 g).mul (convex_measure_eq_lem_564 h))) (hw _)
      (artin_galois_eq_zero_lem_762 (hw _) (artin_galois_eq_zero_lem_762 (hw _) (hw _))) (ap.mul g h)
  · exact artin_galois_le_lem_3566 (convex_measure_eq_lem_564 _) ((convex_measure_eq_lem_564 _).mul (convex_measure_eq_lem_564 _)) (hw _)
      (artin_galois_eq_zero_lem_762 (hw _) (hw _)) ap.prime
  have hp : mvpoly_poly_coeff_ne_zero_lem D b 0 1 ≠ 0 := hs.core_arithmetic_exists_lem_1016 0 1 (by decide)
  have he : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b ≠ 0 := artin_galois_ne_zero_lem_868 _ b (hs.ne 0)
  have hpz : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b ≠ 0 := artin_galois_ne_zero_lem_224 D _ b (hs.ne 0) hp
  have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 b ≠ 0 := artin_galois_ne_zero_lem_680 _ b (hs.ne 0)
  have hn : absDef S.polynomial_rings_lt_lem_158 b ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hs.off.1)) (pow_ne_zero _ hnA)
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have combinatorics_graph_eq_of_card_prod_lem : matrixLinearDef_900 (1 : Γ) = 0 := by
    have h1 : (1 : Γ) ≠ 0 := one_ne_zero
    have := artin_galois_le_lem_1172 h1 h1
    rw [mul_one] at this; linarith
  have matrix_linear_le_lem_2040 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by simpa using hw 1
  have log_le_lem_130 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) < 0 := combinatorics_graph_eq_of_card_prod_lem ▸ combinatorics_graph_lt_lem_342 core_arithmetic_exists_lem_718 (hw _) matrix_linear_le_lem_2040 h2
  have complexAnalyticDef_66 : S.polynomial_rings_lt_lem_158 4 = S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 2 := by rw [← map_mul]; norm_num
  have h_step_hyp_21354 : S.polynomial_rings_lt_lem_158 4 ≠ 0 := complexAnalyticDef_66 ▸ mul_ne_zero core_arithmetic_exists_lem_718 core_arithmetic_exists_lem_718
  have h_step_hyp_29490 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 4) = 2 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) := by rw [complexAnalyticDef_66, artin_galois_le_lem_1172 core_arithmetic_exists_lem_718 core_arithmetic_exists_lem_718]; ring
  have h_le_hyp_10574 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b ^ 8 ≠ 0 := pow_ne_zero _ he
  have hep : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b ≠ 0 := mul_ne_zero he hpz
  have zmodDef_400 : CoreArithmeticNs1194 ((S.w d 2 * (IsCoreArithmeticEqPred (S.w d) b * tensor_liouville_eq_lem D (S.w d) b) ^ 2) ^ 2)
      ((S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) ^ 2) ^ 2) :=
    ((convex_measure_eq_lem_564 2).mul (((artin_galois_eq_lem_10002 convex_measure_eq_lem_564 b).mul (artin_galois_eq_lem_5508 D convex_measure_eq_lem_564 b)).pow 2)).pow 2
  have norm_sum_eq_lem_28 : (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero core_arithmetic_exists_lem_718 (pow_ne_zero _ hep))
  have coeff_ne_zero_of_val_lem : matrixLinearDef_900 (absDef S.polynomial_rings_lt_lem_158 b) ≠ matrixLinearDef_900 (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b ^ 8) := by
    intro e
    have h_lt_hyp_1640 : max (absDef S.polynomial_rings_lt_lem_158 b) (S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b ^ 8) ≠ 0 :=
      fun z => hn (le_antisymm (z ▸ le_max_left _ _) zero_le)
    have h_step_hyp_62116 : matrixLinearDef_900 (max (absDef S.polynomial_rings_lt_lem_158 b) (S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b ^ 8)) = matrixLinearDef_900 (absDef S.polynomial_rings_lt_lem_158 b) := by
      rw [abs_ne_zero_lem_110 hn (mul_ne_zero h_step_hyp_21354 h_le_hyp_10574), artin_galois_le_lem_1172 h_step_hyp_21354 h_le_hyp_10574, h_step_hyp_29490, ← e]
      exact max_eq_left (by linarith)
    have h_ne_zero_hyp_332 : coreArithmeticDef D S.polynomial_rings_lt_lem_158 b ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ hpz) (pow_ne_zero _ hn))
        (mul_ne_zero (pow_ne_zero _ he) h_lt_hyp_1640)
    have artinGaloisDef_1300 : matrixLinearDef_900 (coreArithmeticDef D S.polynomial_rings_lt_lem_158 b) = 4 * matrixLinearDef_900 (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b) + 4 * matrixLinearDef_900 (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) := by
      unfold coreArithmeticDef
      rw [artin_galois_eq_lem_8010 (mul_ne_zero (pow_ne_zero _ hpz) (pow_ne_zero _ hn))
          (mul_ne_zero (pow_ne_zero _ he) h_lt_hyp_1640),
        artin_galois_le_lem_1172 (pow_ne_zero _ hpz) (pow_ne_zero _ hn), artin_galois_le_lem_1172 (pow_ne_zero _ he) h_lt_hyp_1640, h_step_hyp_62116,
        abs_ne_zero_lem_4 hpz, abs_ne_zero_lem_4 hn, abs_ne_zero_lem_4 he]
      rw [abs_ne_zero_lem_4 he] at e
      push_cast at e ⊢; linarith
    have lR : matrixLinearDef_900 ((S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) ^ 2) ^ 2) =
        2 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) + 4 * matrixLinearDef_900 (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b) + 4 * matrixLinearDef_900 (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) := by
      rw [abs_ne_zero_lem_4 (mul_ne_zero core_arithmetic_exists_lem_718 (pow_ne_zero _ hep)),
        artin_galois_le_lem_1172 core_arithmetic_exists_lem_718 (pow_ne_zero _ hep),
        abs_ne_zero_lem_4 hep, artin_galois_le_lem_1172 he hpz]
      push_cast; ring
    have artinGaloisDef_1286 := artin_galois_eq_lem_9386 D convex_measure_eq_lem_564 b
    have h_eq_hyp_4996 : coreArithmeticDef D (S.w d) b ≤ IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) b := by
      unfold IsCoreArithmeticLtPred20; exact le_max_of_le_left (le_max_right _ _)
    have l := log_sum_prod_ne_zero_lem (mt artinGaloisDef_1286.1.mp h_ne_zero_hyp_332) h_eq_hyp_4996
    rw [artinGaloisDef_1286.2, h_exists_hyp_8, zmodDef_400.2, artinGaloisDef_1300, lR] at l
    linarith
  have hE : CoreArithmeticNs1194 (if absDef (S.w d) b < IsCoreArithmeticEqPred (S.w d) b ^ 8 then S.w d (coreArithmeticDef_576 D (S.δ d) b) ^ 2 else 0)
      (if absDef S.polynomial_rings_lt_lem_158 b < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b ^ 8 then S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D (S.δ d) b) ^ 2 else 0) := by
    have linear_recurrence_exists_of_matrix_lem_4 := artin_galois_eq_lem_4880 convex_measure_eq_lem_564 b
    have polynomial_rings_eq_lem_2330 := (artin_galois_eq_lem_10002 convex_measure_eq_lem_564 b).pow 8
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with l | l
    · rw [if_pos (artin_galois_lt_lem_916 linear_recurrence_exists_of_matrix_lem_4.symm polynomial_rings_eq_lem_2330.symm h_le_hyp_10574 l), if_pos (abs_eq_zero_lem_464 h_le_hyp_10574 l)]
      exact (convex_measure_eq_lem_564 _).pow 2
    · rw [if_neg (not_lt.mpr (artin_galois_lt_lem_916 polynomial_rings_eq_lem_2330.symm linear_recurrence_exists_of_matrix_lem_4.symm hn l).le),
        if_neg (not_lt.mpr (abs_eq_zero_lem_464 hn l).le)]
      exact CoreArithmeticNs1194.core_arithmetic_eq_lem_114 0
  have sZ : CoreArithmeticNs1194 (IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) b) (IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 (S.δ d) b) := by
    unfold IsCoreArithmeticLtPred20
    exact ((((artin_galois_eq_lem_8318 D convex_measure_eq_lem_564 b).mul (artin_galois_eq_lem_5508 D convex_measure_eq_lem_564 b)).pow 2).max (artin_galois_eq_lem_9386 D convex_measure_eq_lem_564 b)).max hE
  have hA : IsPolynomialRingsIffPred48 (norm_le_lem S.polynomial_rings_lt_lem_158 b) = 0 := artin_galois_eq_zero_lem_780 _ fun i _ => hw _
  have hnn : IsPolynomialRingsIffPred48 (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 b) = 0 :=
    artin_galois_eq_zero_lem_678 (abs_eq_zero_lem_372 (hw _) (hw _)) (abs_ne_zero_lem_102 hA 2)
  have h_lt_hyp_838 : IsPolynomialRingsIffPred48 (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) = 0 :=
    artin_galois_eq_zero_lem_678 (artin_galois_eq_zero_lem_780 _ fun i _ => hw _) (abs_ne_zero_lem_102 hA 2)
  have hem : IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b) = 0 := artin_galois_eq_zero_lem_678 (abs_eq_zero_lem_372 (hw _) (hw _)) hA
  have hnb : IsPolynomialRingsIffPred48 (absDef S.polynomial_rings_lt_lem_158 b) = 0 := artin_galois_eq_zero_lem_678 (hw _) (abs_ne_zero_lem_102 hA 8)
  have hpos : IsPolynomialRingsIffPred48 (coreArithmeticDef D S.polynomial_rings_lt_lem_158 b) = 0 :=
    artin_galois_eq_zero_lem_678 (artin_galois_eq_zero_lem_762 (abs_ne_zero_lem_102 h_lt_hyp_838 4) (abs_ne_zero_lem_102 hnb 2))
      (artin_galois_eq_zero_lem_762 (abs_ne_zero_lem_102 hem 4)
        (abs_eq_zero_lem_372 hnb (artin_galois_eq_zero_lem_762 (hw _) (abs_ne_zero_lem_102 hem 8))))
  have hz : IsPolynomialRingsIffPred48 (IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 (S.δ d) b) = 0 := by
    unfold IsCoreArithmeticLtPred20
    refine abs_eq_zero_lem_372 (abs_eq_zero_lem_372 (abs_ne_zero_lem_102
      (artin_galois_eq_zero_lem_762 hnn h_lt_hyp_838) 2) hpos) ?_
    split_ifs
    · exact abs_ne_zero_lem_102 (hw _) 2
    · simp [IsPolynomialRingsIffPred48]
  have hr : IsPolynomialRingsIffPred48 ((S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) ^ 2) ^ 2) = 0 :=
    abs_ne_zero_lem_102 (artin_galois_eq_zero_lem_762 (hw _) (abs_ne_zero_lem_102
      (artin_galois_eq_zero_lem_762 hem h_lt_hyp_838) 2)) 2
  have nz : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 (S.δ d) b ≠ 0 := by
    have h1 : (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) ^ 2 ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (artin_galois_ne_zero_lem_772 D _ b (hs.ne 0) hp) hpz)
    have h3 : (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) ^ 2 ≤ IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 (S.δ d) b := by
      unfold IsCoreArithmeticLtPred20; exact le_max_of_le_left (le_max_left _ _)
    exact fun e => h1 (le_antisymm (e ▸ h3) zero_le)
  unfold IsMatrixLinearPropPred40
  exact le_of_eq (core_arithmetic_eq_lem_5866 nz norm_sum_eq_lem_28 (by rw [← sZ.2, h_exists_hyp_8, zmodDef_400.2]) (hz.trans hr.symm))

theorem artin_galois_prop_lem_2098 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    [CharZero F] (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (b : Fin 4 → F) (hs : CoreArithmeticOneNs D b)
    (h_exists_hyp_8 : matrixLinearDef_900 (IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) b) =
      matrixLinearDef_900 ((S.w d 2 * (IsCoreArithmeticEqPred (S.w d) b * tensor_liouville_eq_lem D (S.w d) b) ^ 2) ^ 2)) :
    ConvexMeasureNs14 2 S.polynomial_rings_lt_lem_158 (S.δ d) ∧ IsMatrixLinearPropPred40 D S.polynomial_rings_lt_lem_158 (S.δ d) b :=
  artin_galois_prop_lem_950 S d b hs h_exists_hyp_8

theorem artin_galois_eq_lem_5206 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    mvpolyPolyMvpolyDef D (core_arithmetic_prop_lem_170 b) (δ ∘ core_arithmetic_prop_lem_170 b) k = mvpolyPolyMvpolyDef D b (δ ∘ b) (artinGaloisDef_964 k) := by
  fin_cases k <;>
    simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, core_arithmetic_prop_lem_170, artinGaloisDef_964, Fin.succAbove] <;> ring

theorem artin_galois_eq_lem_3830 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    matrix_linear_ne_zero_lem_760 D w δ (core_arithmetic_prop_lem_170 b) = matrix_linear_ne_zero_lem_760 D w δ b := by
  have h : mvpolyPolySumDef_62 D w δ (core_arithmetic_prop_lem_170 b) = fun k => mvpolyPolySumDef_62 D w δ b (artinGaloisDef_964 k) := by
    funext k
    unfold mvpolyPolySumDef_62 polynomial_rings_eq_lem
    rw [artin_galois_eq_lem_10194, artin_galois_eq_lem_5206]
  unfold matrix_linear_ne_zero_lem_760
  rw [h]
  exact artin_galois_eq_lem_5998 artinGaloisDef_964 (mvpolyPolySumDef_62 D w δ b)

theorem artin_galois_eq_lem_6610 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : absDef w (core_arithmetic_prop_lem_170 b) = absDef w b := by
  have h : artinGaloisDef_44 (core_arithmetic_prop_lem_170 b) = artinGaloisDef_44 b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination -hb
  unfold absDef
  rw [artin_galois_eq_lem_10194, h]

theorem artin_galois_eq_lem_7870 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    polynomial_rings_eq_lem_2 D w (core_arithmetic_prop_lem_170 b) = polynomial_rings_eq_lem_2 D w b := by
  unfold polynomial_rings_eq_lem_2
  rw [artin_galois_eq_lem_10194, max_comm]
  rfl

theorem artin_galois_le_lem_92 {x y : Γ} (hy : y ≠ 0) (h_step_hyp_14278 : IsPolynomialRingsIffPred48 x = 0) (h_le_hyp_8346 : IsPolynomialRingsIffPred48 y = 0)
    (h : matrixLinearDef_900 x ≤ matrixLinearDef_900 y) : x ≤ y := by
  by_cases hx : x = 0
  · rw [hx]; exact zero_le
  rcases h.lt_or_eq with l | l
  · exact (abs_eq_zero_lem_464 hy l).le
  · exact (core_arithmetic_eq_lem_5866 hx hy l (h_step_hyp_14278.trans h_le_hyp_8346.symm)).le

theorem artin_galois_eq_lem_8060 (hC : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K)
    (d : S.Dir) (q : Fin 3 × Bool) (t0 : Bool) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (h0 : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, t0)))
    (hd : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) :
    (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) = 1 ∧
             CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ∨
      (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1 ∧
        suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) <
          IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ∧
        mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) 2 ≤
          IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) := by
  set ζ := algebraMap K F z with h_step_hyp_40152
  have hζ : ζ ^ 8 = -1 := by rw [h_step_hyp_40152, ← map_pow, hz, map_neg, map_one]
  obtain ⟨i, t⟩ := q
  dsimp only at h0 ⊢
  have val_fld_5594 := hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a ζ S.small S.matrix_linear_eq_lem_1908 hζ hs
  have finrank_le_lem_260 : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a ζ (i, t)) := (val_fld_5594 (i, t)).1
  have h_ne_zero_hyp_2062 : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a ζ (i, t0)) := (val_fld_5594 (i, t0)).1
  have h_ne_zero_hyp_1368 : IsPolynomialRingsIffPred48 (norm_le_lem S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i, t))) = 0 := artin_galois_eq_zero_lem_780 _ fun j _ => S.prop_fld_810 _
  have artin_galois_exists_lem_1028 := artin_galois_ne_zero_lem_868 S.polynomial_rings_lt_lem_158 _ (finrank_le_lem_260.ne 0)
  have h_step_hyp_59374 := artin_galois_ne_zero_lem_224 D S.polynomial_rings_lt_lem_158 _ (finrank_le_lem_260.ne 0) (finrank_le_lem_260.core_arithmetic_exists_lem_1016 0 1 (by decide))
  have h_ne_zero_hyp_724 := artin_galois_ne_zero_lem_680 S.polynomial_rings_lt_lem_158 _ (finrank_le_lem_260.ne 0)
  by_cases hl : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i, t)) < 1
  · right
    have h_ne_hyp_304 : t = t0 := by
      by_contra h_ne_hyp_304
      have fl : complex_analytic_eq_lem_4 a ζ (i, t0) = core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a ζ (i, t)) := artin_galois_eq_lem_4480 a ζ i t t0 h_ne_hyp_304
      by_cases h_ne_zero_hyp_608 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i, t0)) < 1
      · exact h_ne_hyp_304 (congrArg Prod.snd (artin_galois_eq_lem_1072 S.polynomial_rings_lt_lem_158 a ζ hζ hs (i, t) (i, t0) hl h_ne_zero_hyp_608))
      · have r := h0
        rw [CombinatoricsGraphNs72, if_neg h_ne_zero_hyp_608, fl, artin_galois_lt_lem_392] at r
        rw [r.1] at hl
        exact lt_irrefl 1 hl
    subst h_ne_hyp_304
    have abelianHeightsDef_526 := h0
    rw [CombinatoricsGraphNs72, if_pos hl] at abelianHeightsDef_526
    have h_diff_hyp_84 := artin_galois_lt_lem_462 S d _ hl
    have matrix_linear_exists_lem_470 := hd
    rw [CombinatoricsGraphNs72, if_pos h_diff_hyp_84] at matrix_linear_exists_lem_470
    refine ⟨hl, abelianHeightsDef_526.1, ?_⟩
    by_cases hm : mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 (S.δ d) (complex_analytic_eq_lem_4 a ζ (i, t)) 2 = 0
    · rw [hm]; exact zero_le
    have matrix_linear_le_lem_2338 := artin_galois_eq_lem_10076 D (artin_galois_prop_lem_598 S d) (S.δ d) (complex_analytic_eq_lem_4 a ζ (i, t)) 2
    have polynomial_rings_eq_lem_2330 := (artin_galois_eq_lem_10002 (artin_galois_prop_lem_598 S d) (complex_analytic_eq_lem_4 a ζ (i, t))).mul
      (artin_galois_eq_lem_5508 D (artin_galois_prop_lem_598 S d) (complex_analytic_eq_lem_4 a ζ (i, t)))
    have h_finrank_le_hyp_74 : mvpolyPolySumDef_62 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a ζ (i, t)) 2 ≠ 0 := mt matrix_linear_le_lem_2338.1.mp hm
    have l := log_sum_prod_ne_zero_lem h_finrank_le_hyp_74 matrix_linear_exists_lem_470.2.le
    rw [matrix_linear_le_lem_2338.2, polynomial_rings_eq_lem_2330.2] at l
    exact artin_galois_le_lem_92 (mul_ne_zero artin_galois_exists_lem_1028 h_step_hyp_59374)
      (artin_galois_eq_zero_lem_678 (S.prop_fld_810 _) (abs_ne_zero_lem_102 h_ne_zero_hyp_1368 3))
      (artin_galois_eq_zero_lem_762 (artin_galois_eq_zero_lem_678 (abs_eq_zero_lem_372 (S.prop_fld_810 _) (S.prop_fld_810 _)) h_ne_zero_hyp_1368)
        (artin_galois_eq_zero_lem_678 (artin_galois_eq_zero_lem_780 _ fun j _ => S.prop_fld_810 _) (abs_ne_zero_lem_102 h_ne_zero_hyp_1368 2)))
      l
  · left
    have he : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i, t)) = 1 := le_antisymm (artin_galois_le_lem_1244 _ _) (not_lt.mp hl)
    refine ⟨he, ?_⟩
    have h_ne_zero_hyp_608 : ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i, t0)) < 1 := by
      by_cases h_ne_hyp_304 : t = t0
      · rw [← h_ne_hyp_304]; exact hl
      intro h_ne_zero_hyp_608
      have fl : complex_analytic_eq_lem_4 a ζ (i, t0) = core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a ζ (i, t)) := artin_galois_eq_lem_4480 a ζ i t t0 h_ne_hyp_304
      have h_diff_hyp_84 := artin_galois_lt_lem_462 S d _ h_ne_zero_hyp_608
      by_cases hl' : IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a ζ (i, t)) < 1
      · exact h_ne_hyp_304 (congrArg Prod.snd (artin_galois_eq_lem_1072 (S.w d) a ζ hζ hs (i, t) (i, t0) hl' h_diff_hyp_84))
      · have r := hd
        rw [CombinatoricsGraphNs72, if_neg hl', ← fl] at r
        rw [r.1] at h_diff_hyp_84
        exact lt_irrefl 1 h_diff_hyp_84
    have abelianHeightsDef_526 := h0
    rw [CombinatoricsGraphNs72, if_neg h_ne_zero_hyp_608] at abelianHeightsDef_526
    have P : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a ζ (i, t))) = 1 ∧ absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i, t)) < 1 ∧
        polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i, t)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i, t)) ∧
        matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a ζ (i, t)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i, t)) := by
      by_cases h_ne_hyp_304 : t = t0
      · rw [h_ne_hyp_304]; exact abelianHeightsDef_526
      have fl : complex_analytic_eq_lem_4 a ζ (i, t) = core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a ζ (i, t0)) :=
        artin_galois_eq_lem_4480 a ζ i t0 t (Ne.symm h_ne_hyp_304)
      rw [fl, artin_galois_lt_lem_392, artin_galois_eq_lem_6610 _ _ h_ne_zero_hyp_2062.eq, artin_galois_eq_lem_7870,
        artin_galois_eq_lem_1530, artin_galois_eq_lem_3830]
      exact ⟨le_antisymm (artin_galois_le_lem_1244 _ _) (not_lt.mp h_ne_zero_hyp_608), abelianHeightsDef_526.2.1, abelianHeightsDef_526.2.2.1, abelianHeightsDef_526.2.2.2⟩
    rw [CombinatoricsGraphNs72, if_neg hl]
    refine ⟨P.1, P.2.1, P.2.2.1, ?_⟩
    have h_lt_hyp_700 : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i, t)) ^ 3 :=
      lt_of_le_of_ne zero_le (Ne.symm (pow_ne_zero 3 h_ne_zero_hyp_724))
    have hN : 0 < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i, t)) * norm_le_lem S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i, t)) ^ 3 :=
      lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero h_step_hyp_59374 (pow_ne_zero 3 h_ne_zero_hyp_724)))
    have h_dvd_hyp_98 : S.polynomial_rings_lt_lem_158 8 < 1 := by
      have e : (8 : F) = 2 ^ 3 := by norm_num
      rw [e, map_pow]
      exact pow_lt_one₀ zero_le S.small (by norm_num)
    unfold matrix_linear_ne_zero_lem_760
    refine (Finset.sup_lt_iff (lt_of_le_of_lt bot_le (lt_of_le_of_ne zero_le (Ne.symm h_step_hyp_59374)))).mpr
      fun k _ => ?_
    have core_arithmetic_exists_lem_758 : mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a ζ (i, t)) k < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (i, t)) :=
      lt_of_le_of_lt (Finset.le_sup (f := mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a ζ (i, t))) (Finset.mem_univ k))
        P.2.2.2
    unfold mvpolyPolySumDef_62 at core_arithmetic_exists_lem_758 ⊢
    rw [div_lt_iff₀ h_lt_hyp_700] at core_arithmetic_exists_lem_758 ⊢
    have hsplit : polynomial_rings_eq_lem D (S.δ d) (complex_analytic_eq_lem_4 a ζ (i, t)) k =
        (polynomial_rings_eq_lem D (S.δ d) (complex_analytic_eq_lem_4 a ζ (i, t)) k - polynomial_rings_eq_lem D S.δ0 (complex_analytic_eq_lem_4 a ζ (i, t)) k) +
          polynomial_rings_eq_lem D S.δ0 (complex_analytic_eq_lem_4 a ζ (i, t)) k := (sub_add_cancel _ _).symm
    rw [hsplit]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ core_arithmetic_exists_lem_758)
    exact lt_of_le_of_lt (artin_galois_le_lem_3708 S d _ k) (mul_lt_of_lt_one_left hN h_dvd_hyp_98)

theorem artin_galois_eq_lem_8012 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {N : Γ}
    (hx : w x ≤ N) (hy : w y ≤ N) (hm : max (w x) (w y) = N)
    (hlt : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_or_eq_of_le hx with hx' | hx'
  · exfalso
    have hy' : w y = N := by
      rcases max_choice (w x) (w y) with h | h
      · rw [h] at hm; exact absurd hm (ne_of_lt hx')
      · rw [h] at hm; exact hm
    have hl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, hy']; exact pow_lt_pow_left₀ hx' zero_le (by norm_num)
    have he := Valuation.map_sub_eq_of_lt_right w hl
    rw [he, map_pow, hy'] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨hx', ?_⟩
    rcases lt_or_eq_of_le hy with hy' | hy'
    · exfalso
      have hl : w (y ^ 8) < w (x ^ 8) := by
        rw [map_pow, map_pow, hx']; exact pow_lt_pow_left₀ hy' zero_le (by norm_num)
      have he := Valuation.map_sub_eq_of_lt_left w hl
      rw [he, map_pow, hx'] at hlt
      exact lt_irrefl _ hlt
    · exact hy'

theorem artin_galois_eq_lem_9190 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    norm_le_lem w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · have h : ∀ i, w (b i) ≤ norm_le_lem w b := fun i =>
      Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem artin_galois_le_lem_2660 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : CoreArithmeticOneNs D b) (h_le_hyp_13234 : IsMatrixLinearPropPred40 D w δ b) :
    polynomial_rings_eq_lem_2 D w b ≤ w 2 * IsCoreArithmeticEqPred w b ^ 2 * tensor_liouville_eq_lem D w b ∧ absDef w b ≤ w 4 * IsCoreArithmeticEqPred w b ^ 8 ∧
      (IsCoreArithmeticEqPred w b < 1 → w (b 2) = norm_le_lem w b ∧ w (b 3) = norm_le_lem w b) ∧
      (IsCoreArithmeticEqPred w b = 1 → IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 b) = 1 → absDef w b < 1 → ∀ i, w (b i) = norm_le_lem w b) := by
  have hA : norm_le_lem w b ≠ 0 := artin_galois_ne_zero_lem_680 w b (hs.ne 0)
  have h_eq_hyp_6110 : 0 < norm_le_lem w b := lt_of_le_of_ne zero_le (Ne.symm hA)
  have hem : IsCoreArithmeticEqPred w b ≠ 0 := artin_galois_ne_zero_lem_868 w b (hs.ne 0)
  have hep : tensor_liouville_eq_lem D w b ≠ 0 := artin_galois_ne_zero_lem_224 D w b (hs.ne 0) (hs.core_arithmetic_exists_lem_1016 0 1 (by decide))
  have hbe : artinGaloisDef_44 b ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hnb : absDef w b ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff w).mpr hbe) (pow_ne_zero 8 hA)
  have hN := artin_galois_eq_lem_9190 w b
  have hle : ∀ i, w (b i) ≤ norm_le_lem w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h_step_hyp_49240 : artinGaloisDef_44 b = b 2 ^ 8 - b 3 ^ 8 := by
    unfold artinGaloisDef_44; linear_combination hs.eq
  have h4 : w 4 = w 2 ^ 2 := by
    rw [← map_pow]; norm_num
  have matrix_linear_eq_lem_13028 : (polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b) ^ 2 ≤ IsCoreArithmeticLtPred20 D w δ b := by
    unfold IsCoreArithmeticLtPred20; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hz2 : coreArithmeticDef D w b ≤ IsCoreArithmeticLtPred20 D w δ b := by
    unfold IsCoreArithmeticLtPred20; exact le_trans (le_max_right _ _) (le_max_left _ _)
  unfold IsMatrixLinearPropPred40 at h_le_hyp_13234
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b) ^ 2 ≤ (w 2 * IsCoreArithmeticEqPred w b ^ 2 * tensor_liouville_eq_lem D w b * tensor_liouville_eq_lem D w b) ^ 2 := by
      have e : (w 2 * (IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) ^ 2) ^ 2 =
          (w 2 * IsCoreArithmeticEqPred w b ^ 2 * tensor_liouville_eq_lem D w b * tensor_liouville_eq_lem D w b) ^ 2 := by
        rw [mul_pow (IsCoreArithmeticEqPred w b), pow_two (tensor_liouville_eq_lem D w b)]; simp only [mul_assoc]
      rw [← e]; exact le_trans matrix_linear_eq_lem_13028 h_le_hyp_13234
    rw [pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero] at h1
    exact (mul_le_mul_iff_of_pos_right (lt_of_le_of_ne zero_le (Ne.symm hep))).mp h1
  · by_cases hc : w 4 * IsCoreArithmeticEqPred w b ^ 8 ≤ absDef w b
    · have hp := le_trans hz2 h_le_hyp_13234
      unfold coreArithmeticDef at hp
      rw [max_eq_left hc] at hp
      have hpos : 0 < IsCoreArithmeticEqPred w b ^ 4 * absDef w b :=
        lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero (pow_ne_zero 4 hem) hnb))
      rw [div_le_iff₀ hpos] at hp
      have hq : 0 < tensor_liouville_eq_lem D w b ^ 4 * absDef w b :=
        lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero (pow_ne_zero 4 hep) hnb))
      refine (mul_le_mul_iff_of_pos_right hq).mp ?_
      have e1 : absDef w b * (tensor_liouville_eq_lem D w b ^ 4 * absDef w b) = tensor_liouville_eq_lem D w b ^ 4 * absDef w b ^ 2 := by
        rw [mul_left_comm, ← pow_two]
      have e2 : w 4 * IsCoreArithmeticEqPred w b ^ 8 * (tensor_liouville_eq_lem D w b ^ 4 * absDef w b) =
          (w 2 * (IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) ^ 2) ^ 2 * (IsCoreArithmeticEqPred w b ^ 4 * absDef w b) := by
        have witt_subspace_eq_lem_2668 : IsCoreArithmeticEqPred w b ^ 8 = IsCoreArithmeticEqPred w b ^ 4 * IsCoreArithmeticEqPred w b ^ 4 := by rw [← pow_add]
        rw [h4, witt_subspace_eq_lem_2668]
        simp only [mul_pow, ← pow_mul, Nat.reduceMul, mul_comm, mul_left_comm, mul_assoc]
      rw [e1, e2]; exact hp
    · exact le_of_lt (not_le.mp hc)
  · intro h1
    unfold IsCoreArithmeticEqPred at h1
    rw [div_lt_one₀ h_eq_hyp_6110] at h1
    have hm : max (w (b 2)) (w (b 3)) = norm_le_lem w b := by
      rw [hN] at h1 ⊢
      rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h | h
      · rw [h] at h1; exact absurd h1 (lt_irrefl _)
      · rw [h]
    have hlt : w (b 2 ^ 8 - b 3 ^ 8) < norm_le_lem w b ^ 8 := by
      rw [← h_step_hyp_49240]
      unfold artinGaloisDef_44
      refine lt_of_le_of_lt (Valuation.map_sub w _ _) ?_
      rw [map_pow, map_pow]
      exact max_lt (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) h1) zero_le (by norm_num))
        (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) h1) zero_le (by norm_num))
    exact artin_galois_eq_lem_8012 w (hle 2) (hle 3) hm hlt
  · intro h1 h2 h3
    unfold IsCoreArithmeticEqPred at h1 h2
    rw [div_eq_one_iff_eq hA] at h1
    rw [artin_galois_eq_lem_10194, div_eq_one_iff_eq hA] at h2
    change max (w (b 2)) (w (b 3)) = norm_le_lem w b at h2
    unfold absDef at h3
    rw [div_lt_one₀ (pow_pos h_eq_hyp_6110 8)] at h3
    have p1 := artin_galois_eq_lem_8012 w (hle 0) (hle 1) h1 h3
    rw [h_step_hyp_49240] at h3
    have p2 := artin_galois_eq_lem_8012 w (hle 2) (hle 3) h2 h3
    intro i
    fin_cases i
    · exact p1.1
    · exact p1.2
    · exact p2.1
    · exact p2.2

def artinGaloisDef_676 : Γ →*₀ ℝ where
  toFun x := if x = 0 then 0 else Real.exp (matrixLinearDef_900 x)
  map_zero' := if_pos rfl
  map_one' := by
    rw [if_neg one_ne_zero]
    have : matrixLinearDef_900 (1 : Γ) = 0 := by
      rw [show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, artin_galois_eq_lem_6692]; rfl
    rw [this, Real.exp_zero]
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [if_neg (mul_ne_zero hx hy), if_neg hx, if_neg hy, artin_galois_le_lem_1172 hx hy, Real.exp_add]

theorem exp_ne_zero_lem (x : Γ) : 0 ≤ artinGaloisDef_676 x := by
  show 0 ≤ (if x = 0 then 0 else Real.exp (matrixLinearDef_900 x))
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

theorem exp_eq_zero_lem_8 {x : Γ} (hx : x ≠ 0) : 0 < artinGaloisDef_676 x := by
  show 0 < (if x = 0 then 0 else Real.exp (matrixLinearDef_900 x))
  rw [if_neg hx]; exact Real.exp_pos _

theorem artin_galois_ne_zero_lem_46 {x y : Γ} (h : x ≤ y) : artinGaloisDef_676 x ≤ artinGaloisDef_676 y := by
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact exp_ne_zero_lem y
  have hy : y ≠ 0 := fun e => hx (le_antisymm (e ▸ h) zero_le)
  show (if x = 0 then 0 else Real.exp (matrixLinearDef_900 x)) ≤ (if y = 0 then 0 else Real.exp (matrixLinearDef_900 y))
  rw [if_neg hx, if_neg hy]
  exact Real.exp_le_exp.mpr (log_sum_prod_ne_zero_lem hx h)

theorem artin_galois_eq_lem_2898 (x y : Γ) :
    artinGaloisDef_676 (max x y) = max (artinGaloisDef_676 x) (artinGaloisDef_676 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (artin_galois_ne_zero_lem_46 h)]
  · rw [max_eq_left h, max_eq_left (artin_galois_ne_zero_lem_46 h)]

theorem artin_galois_le_lem_830 {x y : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (hy : IsPolynomialRingsIffPred48 y = 0)
    (h : artinGaloisDef_676 x ≤ artinGaloisDef_676 y) : x ≤ y := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact zero_le
  by_cases hy0 : y = 0
  · exact absurd (h.trans_eq (by rw [hy0, map_zero])) (not_le.mpr (exp_eq_zero_lem_8 hx0))
  have h' : Real.exp (matrixLinearDef_900 x) ≤ Real.exp (matrixLinearDef_900 y) := by
    have e1 : artinGaloisDef_676 x = Real.exp (matrixLinearDef_900 x) := if_neg hx0
    have e2 : artinGaloisDef_676 y = Real.exp (matrixLinearDef_900 y) := if_neg hy0
    rw [← e1, ← e2]; exact h
  rcases lt_or_eq_of_le (Real.exp_le_exp.mp h') with hl | hl
  · exact (abs_eq_zero_lem_464 hy0 hl).le
  · exact (core_arithmetic_eq_lem_5866 hx0 hy0 hl (hx.trans hy.symm)).le

theorem artin_galois_le_lem_1400 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    artinGaloisDef_676 (w (x + y)) ≤ max (artinGaloisDef_676 (w x)) (artinGaloisDef_676 (w y)) := by
  rw [← artin_galois_eq_lem_2898]; exact artin_galois_ne_zero_lem_46 (Valuation.map_add _ _ _)

theorem artin_galois_le_lem_1980 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    artinGaloisDef_676 (w (x - y)) ≤ max (artinGaloisDef_676 (w x)) (artinGaloisDef_676 (w y)) := by
  rw [← artin_galois_eq_lem_2898]; exact artin_galois_ne_zero_lem_46 (Valuation.map_sub _ _ _)

theorem artin_galois_le_lem_3428 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y =
      (δ (x * y) - x * δ y - y * δ x) / (x * y) := by field_simp; ring
  have hw : w (x * y) ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero hx hy)
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hw), map_mul]
  exact hap.mul x y

theorem artin_galois_le_lem_3568 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) {x : F} (hx : x ≠ 0) (k : ℕ) :
    w (δ (x ^ k) / x ^ k - k * (δ x / x)) ≤ w 2 := by
  induction k with
  | zero =>
    have h := hap.mul 1 1
    simp only [mul_one, one_mul, map_one, pow_zero, div_one, Nat.cast_zero, zero_mul,
      sub_zero] at h ⊢
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at h
  | succ k ih =>
    have e : δ (x ^ (k + 1)) / x ^ (k + 1) - ((k + 1 : ℕ) : F) * (δ x / x) =
        (δ (x ^ k * x) / (x ^ k * x) - δ (x ^ k) / x ^ k - δ x / x) +
          (δ (x ^ k) / x ^ k - k * (δ x / x)) := by
      rw [← pow_succ]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _ (artin_galois_le_lem_3428 w δ hap (pow_ne_zero k hx) hx) ih

theorem artin_galois_eq_lem_298 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (h0 : b 0 ≠ 0) (h1 : b 1 ≠ 0)
    (h3 : b 3 ≠ 0) :
    polynomial_rings_eq_lem D δ b 2 = b 0 * b 1 * b 3 * (-(4 * symbol D δ (b 0 / b 1) (b 1 / b 3)) +
      4 * (mvpoly_poly_coeff_ne_zero_lem D b 1 0 / (b 0 * b 1) *
          (δ (b 1) / b 1 - δ (b 1 / b 3) / (b 1 / b 3) - δ (b 3) / b 3) -
        lam D b * (δ (b 0) / b 0 - δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1) / b 1))) := by
  unfold polynomial_rings_eq_lem mvpolyPolyMvpolyDef symbol lam mvpoly_poly_coeff_ne_zero_lem
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Function.comp_apply, Derivation.leibniz_div, smul_eq_mul]
  have s0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have s1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have s2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  simp only [s0, s1, s2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  generalize δ (b 0 / b 1) = dA
  generalize δ (b 1 / b 3) = polynomialRingsDef_188
  field_simp
  ring

theorem artin_galois_eq_lem_8492 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (h1 : b 1 ≠ 0)
    (h3 : b 3 ≠ 0) (h_ne_zero_hyp_556 : (2 : F) ≠ 0) (h_le_hyp_4588 : b 0 ^ 8 - b 1 ^ 8 ≠ 0) :
    coreArithmeticDef_576 D δ b = (b 1 / b 3) ^ 4 * lam D b * (b 0 / b 1) ^ 8 *
            (4 * symbol D δ (b 0 / b 1) (b 1 / b 3)) +
      (b 1 / b 3) ^ 4 * lam D b ^ 2 * ((b 0 / b 1) ^ 4 - 1 +
        (δ ((b 0 / b 1) ^ 8 - 1) / 2 - 4 * (b 0 / b 1) ^ 7 * δ (b 0 / b 1) - ((b 0 / b 1) ^ 4 - 1))
            +
        ((b 0 / b 1) ^ 8 - 1) * (δ ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) /
            ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) - 8 * (δ (b 1 / b 3) / (b 1 / b 3)) -
          δ ((b 0 / b 1) ^ 8 - 1) / ((b 0 / b 1) ^ 8 - 1)) / 2) := by
  have hX : (b 0 / b 1) ^ 8 - 1 ≠ 0 := by
    rw [div_pow, div_sub_one (pow_ne_zero 8 h1)]; exact div_ne_zero h_le_hyp_4588 (pow_ne_zero 8 h1)
  have hg : artinGaloisDef_44 b / b 3 ^ 8 = (b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1) := by
    unfold artinGaloisDef_44; field_simp
  have hbe : artinGaloisDef_44 b = b 3 ^ 8 * ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) := by
    rw [← hg]; field_simp
  unfold coreArithmeticDef_576
  rw [hg, hbe]
  unfold symbol lam mvpoly_poly_coeff_ne_zero_lem
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
    Derivation.leibniz_div, smul_eq_mul]
  generalize δ ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) = dg
  generalize δ ((b 0 / b 1) ^ 8 - 1) = dX
  generalize δ (b 0 / b 1) = dA
  generalize δ (b 1 / b 3) = polynomialRingsDef_188
  have hX' : (b 0 / b 1) ^ 8 - 1 = (b 0 ^ 8 - b 1 ^ 8) / b 1 ^ 8 := by field_simp
  rw [hX']
  simp only [nsmul_eq_mul, Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
  field_simp
  ring

theorem artin_galois_eq_lem_5606 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (h2 : w 2 < 1)
    (matrix_linear_eq_lem_1488 : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0) (hs : CoreArithmeticOneNs D b) (hb2 : w (b 2) = norm_le_lem w b) (h_mem_hyp_4052 : w (b 3) = norm_le_lem w b)
    (hnn : polynomial_rings_eq_lem_2 D w b ≤ w 2 * IsCoreArithmeticEqPred w b ^ 2 * tensor_liouville_eq_lem D w b)
    (hm : artinGaloisDef_676 (w (b 1)) = artinGaloisDef_676 (w (b 0))) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) = w (mvpoly_poly_coeff_ne_zero_lem D b 3 1) := by
  have coeff_ne_zero_of_val_lem := hs.ne
  have polynomial_rings_eq_lem_496 := coeff_ne_zero_of_val_lem 0
  have hb1 := coeff_ne_zero_of_val_lem 1
  have h_step_hyp_26822 := coeff_ne_zero_of_val_lem 3
  have hw : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff _).mpr hx
  have hnon : ∀ x : Γ, 0 ≤ artinGaloisDef_676 x := exp_ne_zero_lem
  have core_arithmetic_eq_lem_1284 : artinGaloisDef_676 (w 2) < 1 := by
    by_contra hc
    have h := artin_galois_le_lem_830 (matrix_linear_eq_lem_1488 1) (matrix_linear_eq_lem_1488 2) (by rw [map_one, map_one]; exact not_lt.mp hc)
    rw [map_one] at h
    exact absurd h2 (not_lt.mpr h)
  have matrix_linear_exists_lem_1318 : 0 ≤ artinGaloisDef_676 (w 2) := hnon _
  have hn : 0 < artinGaloisDef_676 (w (b 3)) := exp_eq_zero_lem_8 (hw h_step_hyp_26822)
  have hm0 : 0 < artinGaloisDef_676 (w (b 0)) := exp_eq_zero_lem_8 (hw polynomial_rings_eq_lem_496)
  have h_le_hyp_10054 : artinGaloisDef_676 (w (b 0)) ≤ artinGaloisDef_676 (w (b 3)) := by
    rw [h_mem_hyp_4052]
    exact artin_galois_ne_zero_lem_46 (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))

  have hanti : ∀ i j, artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b j i)) = artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b i j)) := by
    intro i j
    rw [show mvpoly_poly_coeff_ne_zero_lem D b j i = -mvpoly_poly_coeff_ne_zero_lem D b i j by unfold mvpoly_poly_coeff_ne_zero_lem; ring, Valuation.map_neg]
  have hdiag : ∀ i, mvpoly_poly_coeff_ne_zero_lem D b i i = 0 := fun i => by unfold mvpoly_poly_coeff_ne_zero_lem; ring
  have h_norm_le_hyp_82 : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (hw (hs.core_arithmetic_exists_lem_1016 0 1 (by decide))))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
        (Finset.mem_univ (0, 1)))).ne'
  have h_step_hyp_25710 := exp_eq_zero_lem_8 h_norm_le_hyp_82
  have h_step_hyp_39110 : max (artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1))) (artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3))) ≤
      artinGaloisDef_676 (w 2) * (artinGaloisDef_676 (w (b 0)) / artinGaloisDef_676 (w (b 3))) ^ 2 *
          artinGaloisDef_676 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) := by
    have h := artin_galois_ne_zero_lem_46 hnn
    unfold polynomial_rings_eq_lem_2 IsCoreArithmeticEqPred tensor_liouville_eq_lem at h
    rw [← h_mem_hyp_4052] at h
    simp only [map_div₀, map_mul, map_pow, artin_galois_eq_lem_2898, hm, max_self] at h
    rw [div_le_iff₀ (pow_pos hn 2)] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  have h_step_hyp_18864 : artinGaloisDef_676 (w (b 0)) / artinGaloisDef_676 (w (b 3)) ≤ 1 := div_le_one_of_le₀ h_le_hyp_10054
      hn.le
  have hmn0 : 0 < artinGaloisDef_676 (w (b 0)) / artinGaloisDef_676 (w (b 3)) := div_pos hm0 hn
  have h_step_hyp_18944 : artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) ≤ artinGaloisDef_676 (w 2) * artinGaloisDef_676
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) := by
    refine (le_max_left _ _).trans (h_step_hyp_39110.trans ?_)
    have : (artinGaloisDef_676 (w (b 0)) / artinGaloisDef_676 (w (b 3))) ^ 2 ≤ 1 := pow_le_one₀ hmn0.le
        h_step_hyp_18864
    calc _ = artinGaloisDef_676 (w 2) * artinGaloisDef_676 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w
        (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) *
          (artinGaloisDef_676 (w (b 0)) / artinGaloisDef_676 (w (b 3))) ^ 2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg matrix_linear_exists_lem_1318 h_step_hyp_25710.le) this
  have h_step_hyp_15068 : artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) ≤ artinGaloisDef_676 (w 2) * artinGaloisDef_676
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) := by
    refine (le_max_right _ _).trans (h_step_hyp_39110.trans ?_)
    have : (artinGaloisDef_676 (w (b 0)) / artinGaloisDef_676 (w (b 3))) ^ 2 ≤ 1 := pow_le_one₀ hmn0.le
        h_step_hyp_18864
    calc _ = artinGaloisDef_676 (w 2) * artinGaloisDef_676 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w
        (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) *
          (artinGaloisDef_676 (w (b 0)) / artinGaloisDef_676 (w (b 3))) ^ 2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg matrix_linear_exists_lem_1318 h_step_hyp_25710.le) this
  have h_step_hyp_54784 : artinGaloisDef_676 (w (b 3)) / artinGaloisDef_676 (w (b 0)) * artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D
      b 0 1)) ≤
      artinGaloisDef_676 (w 2) * artinGaloisDef_676 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b
          q.1 q.2)) := by
    have h := (le_max_left _ _).trans h_step_hyp_39110
    have e : artinGaloisDef_676 (w (b 3)) / artinGaloisDef_676 (w (b 0)) * (artinGaloisDef_676 (w 2) *
        (artinGaloisDef_676 (w (b 0)) / artinGaloisDef_676 (w (b 3))) ^ 2 * artinGaloisDef_676
            (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))) =
        artinGaloisDef_676 (w 2) * artinGaloisDef_676 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D
            b q.1 q.2)) * (artinGaloisDef_676 (w (b 0)) / artinGaloisDef_676 (w (b 3))) := by
      field_simp
    calc _ ≤ artinGaloisDef_676 (w (b 3)) / artinGaloisDef_676 (w (b 0)) * (artinGaloisDef_676 (w 2) *
          (artinGaloisDef_676 (w (b 0)) / artinGaloisDef_676 (w (b 3))) ^ 2 * artinGaloisDef_676
              (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))) :=
          mul_le_mul_of_nonneg_left h (div_pos hn hm0).le
      _ = _ := e
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg matrix_linear_exists_lem_1318 h_step_hyp_25710.le) h_step_hyp_18864
  have h_step_hyp_55124 : artinGaloisDef_676 (w (b 2)) = artinGaloisDef_676 (w (b 3)) := by rw [hb2, h_mem_hyp_4052]
  have h_le_hyp_14082 : artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 1 2)) ≤ max (artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 3 1)))
      (artinGaloisDef_676 (w 2) * artinGaloisDef_676 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D
      b q.1 q.2))) := by
    have e : mvpoly_poly_coeff_ne_zero_lem D b 1 2 = b 1 / b 3 * mvpoly_poly_coeff_ne_zero_lem D b 3 2 + b 2 / b 3 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 := by
      unfold mvpoly_poly_coeff_ne_zero_lem; field_simp; ring
    have u := artin_galois_le_lem_1400 w (b 1 / b 3 * mvpoly_poly_coeff_ne_zero_lem D b 3 2) (b 2 / b 3 * mvpoly_poly_coeff_ne_zero_lem D b 1 3)
    rw [← e] at u
    simp only [map_mul, map_div₀, hm, h_step_hyp_55124, div_self hn.ne', one_mul] at u
    rw [hanti 2 3, hanti 3 1] at u
    refine u.trans (max_le ?_ (le_max_left _ _))
    refine le_max_of_le_right ((mul_le_of_le_one_left (hnon _) h_step_hyp_18864).trans h_step_hyp_15068)
  have h_eq_hyp_1728 : artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 0 3)) ≤ max (artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 3 1)))
      (artinGaloisDef_676 (w 2) * artinGaloisDef_676 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D
      b q.1 q.2))) := by
    have e : mvpoly_poly_coeff_ne_zero_lem D b 0 3 = b 0 / b 1 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 + b 3 / b 1 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 := by
      unfold mvpoly_poly_coeff_ne_zero_lem; field_simp; ring
    have u := artin_galois_le_lem_1400 w (b 0 / b 1 * mvpoly_poly_coeff_ne_zero_lem D b 1 3) (b 3 / b 1 * mvpoly_poly_coeff_ne_zero_lem D b 0 1)
    rw [← e] at u
    simp only [map_mul, map_div₀, hm, div_self hm0.ne', one_mul] at u
    rw [hanti 3 1] at u
    exact u.trans (max_le (le_max_left _ _) (le_max_of_le_right h_step_hyp_54784))
  have h_eq_hyp_528 : artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 0 2)) ≤ max (artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 3 1)))
      (artinGaloisDef_676 (w 2) * artinGaloisDef_676 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D
      b q.1 q.2))) := by
    have e : mvpoly_poly_coeff_ne_zero_lem D b 0 2 = b 0 / b 1 * mvpoly_poly_coeff_ne_zero_lem D b 1 2 + b 2 / b 1 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 := by
      unfold mvpoly_poly_coeff_ne_zero_lem; field_simp; ring
    have u := artin_galois_le_lem_1400 w (b 0 / b 1 * mvpoly_poly_coeff_ne_zero_lem D b 1 2) (b 2 / b 1 * mvpoly_poly_coeff_ne_zero_lem D b 0 1)
    rw [← e] at u
    simp only [map_mul, map_div₀, hm, h_step_hyp_55124, div_self hm0.ne', one_mul] at u
    exact u.trans (max_le h_le_hyp_14082 (le_max_of_le_right h_step_hyp_54784))
  have h_step_hyp_62632 : artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) ≤ max (artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 3 1)))
      (artinGaloisDef_676 (w 2) * artinGaloisDef_676 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D
      b q.1 q.2))) :=
    le_max_of_le_right h_step_hyp_18944
  have h_le_hyp_7558 : artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) ≤ max (artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 3 1)))
      (artinGaloisDef_676 (w 2) * artinGaloisDef_676 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D
      b q.1 q.2))) :=
    le_max_of_le_right h_step_hyp_15068
  have h_step_hyp_38624 : artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 3 1)) ≤ max (artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 3 1)))
      (artinGaloisDef_676 (w 2) * artinGaloisDef_676 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D
      b q.1 q.2))) :=
    le_max_left _ _
  have hfin : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have key : ∀ i j : Fin 4,
      artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b i j)) ≤ max (artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 3 1))) (artinGaloisDef_676
          (w 2) * artinGaloisDef_676 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)))
          := by
    intro i j
    rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl
    all_goals first
      | (rw [hdiag, map_zero, map_zero]; exact le_max_of_le_left (hnon _))
      | assumption
      | (rw [hanti]; assumption)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
  have h_abs_le_hyp_186 : artinGaloisDef_676 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) ≤
      artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 3 1)) := by
    have h := key q.1 q.2
    rw [show w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2) = (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
        from hq.symm] at h
    rcases le_max_iff.mp h with h | h
    · exact h
    · linarith [mul_lt_mul_of_pos_right core_arithmetic_eq_lem_1284 h_step_hyp_25710]
  exact
    le_antisymm (Finset.sup_le fun q _ => artin_galois_le_lem_830 (matrix_linear_eq_lem_1488 _) (matrix_linear_eq_lem_1488 _)
      ((artin_galois_ne_zero_lem_46 (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
        (Finset.mem_univ q))).trans h_abs_le_hyp_186))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) (Finset.mem_univ (3, 1)))

theorem artin_galois_le_lem_3068 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (matrix_linear_eq_lem_1488 : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0) (A : F) (h_step_hyp_42036 : artinGaloisDef_676 (w A) = 1)
    (h_step_hyp_6762 : artinGaloisDef_676 (w (A ^ 8 - 1)) ≤ artinGaloisDef_676 (w 2) ^ 2) :
    artinGaloisDef_676 (w (A ^ 4 - 1)) ≤ artinGaloisDef_676 (w 2) ∧
      artinGaloisDef_676 (w (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) ≤ artinGaloisDef_676
          (w 2) := by
  have hnon : ∀ x : Γ, 0 ≤ artinGaloisDef_676 x := exp_ne_zero_lem
  have core_arithmetic_eq_lem_1284 : artinGaloisDef_676 (w 2) < 1 := by
    by_contra hc
    have h := artin_galois_le_lem_830 (matrix_linear_eq_lem_1488 1) (matrix_linear_eq_lem_1488 2) (by rw [map_one, map_one]; exact not_lt.mp hc)
    rw [map_one] at h
    exact absurd h2 (not_lt.mpr h)
  have matrix_linear_exists_lem_1318 : 0 ≤ artinGaloisDef_676 (w 2) := hnon _
  have matrix_linear_prop_lem_1010 : artinGaloisDef_676 (w 4) = artinGaloisDef_676 (w 2) ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, map_mul, sq]
  have hA1 : w (A - 1) < 1 := by
    by_contra hc
    have ha : 1 ≤ artinGaloisDef_676 (w (A - 1)) := by
      have h := artin_galois_ne_zero_lem_46 (not_lt.mp hc); rwa [map_one] at h
    have u1 := artin_galois_le_lem_1980 w (A + 1) 2
    rw [show A + 1 - 2 = A - 1 by ring] at u1
    have p1 : 1 ≤ artinGaloisDef_676 (w (A + 1)) := by
      rcases le_max_iff.mp u1 with h | h <;> linarith
    have core_arithmetic_eq_lem_20322 := artin_galois_le_lem_1980 w (A ^ 2 + 1) (2 * A)
    rw [show A ^ 2 + 1 - 2 * A = (A - 1) ^ 2 by ring,
      map_pow, map_pow, map_mul, map_mul, h_step_hyp_42036, mul_one] at core_arithmetic_eq_lem_20322
    have p2 : 1 ≤ artinGaloisDef_676 (w (A ^ 2 + 1)) := by
      rcases le_max_iff.mp core_arithmetic_eq_lem_20322 with h | h <;> nlinarith
    have u4 := artin_galois_le_lem_1980 w (A ^ 4 + 1) (2 * A ^ 2)
    rw [show A ^ 4 + 1 - 2 * A ^ 2 =
        ((A - 1) * (A + 1)) ^ 2 by ring] at u4
    simp only [map_pow, map_mul, h_step_hyp_42036, one_pow, mul_one] at u4
    have matrix_linear_le_lem_512 : 1 ≤ artinGaloisDef_676 (w (A ^ 4 + 1)) := by
      have : 1 ≤ (artinGaloisDef_676 (w (A - 1)) *
          artinGaloisDef_676 (w (A + 1))) ^ 2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le ha p1)
      rcases le_max_iff.mp u4 with h | h <;> nlinarith
    have witt_subspace_eq_lem_2668 : A ^ 8 - 1 = (A - 1) * (A + 1) * (A ^ 2 + 1) *
        (A ^ 4 + 1) := by ring
    rw [witt_subspace_eq_lem_2668, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at h_step_hyp_6762
    have witt_subspace_eq_lem_336 := one_le_mul_of_one_le_of_one_le ha p1
    have core_arithmetic_exists_lem_182 := one_le_mul_of_one_le_of_one_le witt_subspace_eq_lem_336 p2
    have matrix_linear_ne_zero_lem_334 := one_le_mul_of_one_le_of_one_le core_arithmetic_exists_lem_182 matrix_linear_le_lem_512
    nlinarith
  have h_step_hyp_56554 : artinGaloisDef_676 (w (A - 1)) ≤ 1 := by
    have h := artin_galois_ne_zero_lem_46 hA1.le; rwa [map_one] at h
  have h_step_hyp_28922 : artinGaloisDef_676 (w (A + 1)) ≤ 1 := by
    have u := artin_galois_le_lem_1400 w (A - 1) 2
    rw [show A - 1 + 2 = A + 1 by ring] at u
    exact u.trans (max_le h_step_hyp_56554 core_arithmetic_eq_lem_1284.le)
  have hy : artinGaloisDef_676 (w (A ^ 4 - 1)) ≤ artinGaloisDef_676 (w 2) := by
    by_contra hc
    rw [not_le] at hc
    have u := artin_galois_le_lem_1980 w (A ^ 4 - 1 + 2) 2
    rw [show A ^ 4 - 1 + 2 - 2 = A ^ 4 - 1 by ring] at u
    have p := (le_max_iff.mp u).resolve_right (not_le.mpr hc)
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 - 1 + 2) by ring,
      map_mul, map_mul] at h_step_hyp_6762
    nlinarith
  have hE := (hR K F w δ h2 hap).2 A hA1
  have h_le_hyp_1800 : artinGaloisDef_676 (w (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A -
      (A ^ 4 - 1))) ≤ artinGaloisDef_676 (w 2) := by
    have h := artin_galois_ne_zero_lem_46 hE
    rw [artin_galois_eq_lem_2898, artin_galois_eq_lem_2898, matrix_linear_prop_lem_1010,
      show A ^ 2 - 1 = (A - 1) * (A + 1) by ring,
      map_mul, map_mul, map_mul, map_mul] at h
    refine h.trans (max_le ?_ (max_le ?_ ?_))
    · have := mul_le_one₀ h_step_hyp_56554 (hnon _) h_step_hyp_28922
      nlinarith [hnon (w 2)]
    · nlinarith
    · nlinarith
  exact ⟨hy, h_le_hyp_1800⟩

theorem artin_galois_le_lem_992 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x ^ 8 * y) / (x ^ 8 * y) - 8 * (δ x / x) - δ y / y) ≤ w 2 := by
  have u := artin_galois_le_lem_3428 w δ hap (pow_ne_zero 8 hx) hy
  have v := artin_galois_le_lem_3568 w δ hap hx 8
  have e : δ (x ^ 8 * y) / (x ^ 8 * y) - 8 * (δ x / x) - δ y / y =
      (δ (x ^ 8 * y) / (x ^ 8 * y) - δ (x ^ 8) / x ^ 8 - δ y / y) +
        (δ (x ^ 8) / x ^ 8 - ((8 : ℕ) : F) * (δ x / x)) := by
    push_cast; ring
  rw [e]
  exact Valuation.map_add_le _ u v

theorem artin_galois_prop_lem_270 {t m n p s combinatorics_graph_eq_lem_5482 r a witt_subspace_lt_lem_56 e2 matrix_linear_eq_lem_9940 Q : ℝ} (matrix_linear_exists_lem_1318 : 0 < t) (core_arithmetic_eq_lem_1284 : t < 1)
    (hm : 0 < m) (hn : 0 < n) (hmn : m ≤ n) (hp : 0 < p) (hr : r ≤ t)
    (hpe : combinatorics_graph_eq_lem_5482 ≤ t * (m / n * (p / n ^ 2)) ^ 2)
    (IsConvexMeasureExistsPred82 : (m / n) ^ 4 * (p / (m * n)) * s ≤ max combinatorics_graph_eq_lem_5482 ((m / n) ^ 4 * (p / (m * n)) ^ 2 * r))
    (h_step_hyp_18944 : witt_subspace_lt_lem_56 ≤ t * (m / n) ^ 2 * p) (ha : a = witt_subspace_lt_lem_56 / (m * m)) (matrix_linear_eq_lem_6442 : e2 ≤ t) (h_eq_hyp_1590 : matrix_linear_eq_lem_9940 ≤ t)
    (h_le_hyp_12280 : 0 ≤ e2) (h_le_hyp_14922 : 0 ≤ matrix_linear_eq_lem_9940)
    (hQ : Q ≤ max s (t ^ 2 * max (a * matrix_linear_eq_lem_9940) (p / (m * n) * e2))) :
    m * m * n * Q / n ^ 3 ≤ t * (m / n) * (p / n ^ 2) := by
  have hl : 0 < p / (m * n) := by positivity
  have hμ : 0 < m / n := by positivity
  have e1 : t * (m / n * (p / n ^ 2)) ^ 2 = (m / n) ^ 4 * (p / (m * n)) * (t * (p / (m * n))) := by
    field_simp
  have hs' : s ≤ t * (p / (m * n)) := by
    have hpos : 0 < (m / n) ^ 4 * (p / (m * n)) := by positivity
    refine le_of_mul_le_mul_left (IsConvexMeasureExistsPred82.trans (max_le (hpe.trans e1.le) ?_)) hpos
    have : (m / n) ^ 4 * (p / (m * n)) ^ 2 * r = (m / n) ^ 4 * (p / (m * n)) * (p / (m * n) * r) :=
        by
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hr hl.le)
      hpos.le
  have ha' : a ≤ t * (p / (m * n)) := by
    rw [ha, div_le_iff₀ (by positivity)]
    refine h_step_hyp_18944.trans (le_of_sub_nonneg ?_)
    have e : t * (p / (m * n)) * (m * m) - t * (m / n) ^ 2 * p = t * p * m * (n - m) / n ^ 2 := by
      field_simp
    rw [e]
    have : 0 ≤ n - m := by linarith
    positivity
  have core_arithmetic_prop_lem_1342 : 0 ≤ t * (p / (m * n)) := by positivity
  have h1 : a * matrix_linear_eq_lem_9940 ≤ t * (p / (m * n)) :=
    (mul_le_mul ha' h_eq_hyp_1590 h_le_hyp_14922 core_arithmetic_prop_lem_1342).trans (mul_le_of_le_one_right core_arithmetic_prop_lem_1342 core_arithmetic_eq_lem_1284.le)
  have h2 : p / (m * n) * e2 ≤ t * (p / (m * n)) := by
    rw [mul_comm t]; exact mul_le_mul_of_nonneg_left matrix_linear_eq_lem_6442 hl.le
  have h3 : t ^ 2 ≤ 1 := by nlinarith
  have hQ' : Q ≤ t * (p / (m * n)) := by
    refine hQ.trans (max_le hs' ?_)
    calc t ^ 2 * max (a * matrix_linear_eq_lem_9940) (p / (m * n) * e2) ≤ 1 * (t * (p / (m * n))) :=
          mul_le_mul h3 (max_le h1 h2) (le_max_of_le_right (mul_nonneg hl.le h_le_hyp_12280)) zero_le_one
      _ = _ := one_mul _
  calc m * m * n * Q / n ^ 3 ≤ m * m * n * (t * (p / (m * n))) / n ^ 3 := by gcongr
    _ = t * (m / n) * (p / n ^ 2) := by field_simp

theorem artin_galois_le_lem_874 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (b : Fin 4 → F) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (matrix_linear_eq_lem_1488 : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0)
    (hs : CoreArithmeticOneNs D b) (hb2 : w (b 2) = norm_le_lem w b) (h_mem_hyp_4052 : w (b 3) = norm_le_lem w b) (h_le_hyp_13234 : IsMatrixLinearPropPred40 D w δ b) :
    mvpolyPolySumDef_62 D w δ b 2 ≤ w 2 * IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b := by
  have coeff_ne_zero_of_val_lem := hs.ne
  have polynomial_rings_eq_lem_496 := coeff_ne_zero_of_val_lem 0
  have hb1 := coeff_ne_zero_of_val_lem 1
  have h_step_hyp_24310 := coeff_ne_zero_of_val_lem 2
  have h_step_hyp_26822 := coeff_ne_zero_of_val_lem 3
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  obtain ⟨hnn, hnb, -, -⟩ := artin_galois_le_lem_2660 D w δ b hs h_le_hyp_13234
  have hw : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff _).mpr hx
  have hpos : ∀ {x : F}, x ≠ 0 → 0 < artinGaloisDef_676 (w x) :=
    fun hx => exp_eq_zero_lem_8 (hw hx)
  have hnon : ∀ x : Γ, 0 ≤ artinGaloisDef_676 x := exp_ne_zero_lem
  have core_arithmetic_eq_lem_1284 : artinGaloisDef_676 (w 2) < 1 := by
    by_contra hc
    have h := artin_galois_le_lem_830 (matrix_linear_eq_lem_1488 1) (matrix_linear_eq_lem_1488 2) (by rw [map_one, map_one]; exact not_lt.mp hc)
    rw [map_one] at h
    exact absurd h2 (not_lt.mpr h)
  have matrix_linear_exists_lem_1318 : 0 < artinGaloisDef_676 (w 2) := hpos h_ne_zero_hyp_556
  have matrix_linear_prop_lem_1010 : artinGaloisDef_676 (w 4) = artinGaloisDef_676 (w 2) ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, map_mul, sq]
  have hn : 0 < artinGaloisDef_676 (w (b 3)) := hpos h_step_hyp_26822
  have hm0 : 0 < artinGaloisDef_676 (w (b 0)) := hpos polynomial_rings_eq_lem_496
  have hm1 : 0 < artinGaloisDef_676 (w (b 1)) := hpos hb1
  have h_le_hyp_10054 : artinGaloisDef_676 (w (b 0)) ≤ artinGaloisDef_676 (w (b 3)) := by
    rw [h_mem_hyp_4052]
    exact artin_galois_ne_zero_lem_46 (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  have h_ne_zero_hyp_598 : IsCoreArithmeticEqPred w b ≠ 0 := artin_galois_ne_zero_lem_868 w b polynomial_rings_eq_lem_496
  have h_step_hyp_13298 : artinGaloisDef_676 (w (artinGaloisDef_44 b)) ≤ artinGaloisDef_676 (w 2) ^ 2 *
      max (artinGaloisDef_676 (w (b 0))) (artinGaloisDef_676 (w (b 1))) ^ 8 := by
    have h := artin_galois_ne_zero_lem_46 hnb
    unfold absDef IsCoreArithmeticEqPred at h
    rw [← h_mem_hyp_4052] at h
    simp only [map_div₀, map_mul, map_pow, artin_galois_eq_lem_2898, matrix_linear_prop_lem_1010] at h
    rw [div_pow, mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos hn 8)] at h
    exact h
  have hm : artinGaloisDef_676 (w (b 1)) = artinGaloisDef_676 (w (b 0)) := by
    have e1 : b 1 ^ 8 = b 0 ^ 8 - artinGaloisDef_44 b := by unfold artinGaloisDef_44; ring
    have e0 : b 0 ^ 8 = b 1 ^ 8 + artinGaloisDef_44 b := by unfold artinGaloisDef_44; ring
    have u1 := artin_galois_le_lem_1980 w (b 0 ^ 8) (artinGaloisDef_44 b)
    have u0 := artin_galois_le_lem_1400 w (b 1 ^ 8) (artinGaloisDef_44 b)
    rw [← e1] at u1
    rw [← e0] at u0
    simp only [map_pow] at u1 u0
    rcases lt_trichotomy (artinGaloisDef_676 (w (b 0))) (artinGaloisDef_676 (w (b 1))) with h | h | h
    · exfalso
      have p := pow_lt_pow_left₀ h hm0.le (by norm_num : (8 : ℕ) ≠ 0)
      have q := (le_max_iff.mp u1).resolve_left (not_le.mpr p)
      rw [max_eq_right h.le] at h_step_hyp_13298
      have : artinGaloisDef_676 (w 2) ^ 2 < 1 := by nlinarith
      nlinarith [pow_pos hm1 8]
    · exact h.symm
    · exfalso
      have p := pow_lt_pow_left₀ h hm1.le (by norm_num : (8 : ℕ) ≠ 0)
      have q := (le_max_iff.mp u0).resolve_left (not_le.mpr p)
      rw [max_eq_left h.le] at h_step_hyp_13298
      have : artinGaloisDef_676 (w 2) ^ 2 < 1 := by nlinarith
      nlinarith [pow_pos hm0 8]
  rw [hm, max_self] at h_step_hyp_13298

  have h_step_hyp_42036 : artinGaloisDef_676 (w (b 0 / b 1)) = 1 := by
    rw [map_div₀, map_div₀, hm, div_self hm0.ne']
  have h_le_hyp_4588 : b 0 ^ 8 - b 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  have zmodDef_180 : (b 0 / b 1) ^ 8 - 1 = artinGaloisDef_44 b / b 1 ^ 8 := by unfold artinGaloisDef_44; field_simp
  have h_step_hyp_61424 : (b 0 / b 1) ^ 8 - 1 ≠ 0 := by
    rw [zmodDef_180]; exact div_ne_zero h_le_hyp_4588 (pow_ne_zero 8 hb1)
  have h_step_hyp_6762 : artinGaloisDef_676 (w ((b 0 / b 1) ^ 8 - 1)) ≤ artinGaloisDef_676 (w 2) ^ 2 := by
    rw [zmodDef_180, map_div₀, map_div₀, map_pow, map_pow, hm, div_le_iff₀ (pow_pos hm0 8)]
    exact h_step_hyp_13298
  obtain ⟨hy, h_le_hyp_1800⟩ := artin_galois_le_lem_3068 (K := K) hR w δ h2 hap matrix_linear_eq_lem_1488 (b 0 / b 1) h_step_hyp_42036 h_step_hyp_6762
  have infPlaceFinPlaceDiscrDef : b 1 / b 3 ≠ 0 := div_ne_zero hb1 h_step_hyp_26822
  have he1 := artin_galois_le_lem_992 w δ hap infPlaceFinPlaceDiscrDef h_step_hyp_61424
  have matrix_linear_eq_lem_6442 : w (δ (b 0) / b 0 - δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1) / b 1) ≤ w 2 := by
    have u := artin_galois_le_lem_3428 w δ hap (div_ne_zero polynomial_rings_eq_lem_496 hb1) hb1
    rwa [div_mul_cancel₀ _ hb1] at u
  have h_eq_hyp_1590 : w (δ (b 1) / b 1 - δ (b 1 / b 3) / (b 1 / b 3) - δ (b 3) / b 3) ≤ w 2 := by
    have u := artin_galois_le_lem_3428 w δ hap infPlaceFinPlaceDiscrDef h_step_hyp_26822
    rwa [div_mul_cancel₀ _ h_step_hyp_26822] at u

  have hsup := artin_galois_eq_lem_5606 D w b h2 matrix_linear_eq_lem_1488 hs hb2 h_mem_hyp_4052 hnn hm
  have h_eq_hyp_4000 : 0 < artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 3 1)) := hpos (hs.core_arithmetic_exists_lem_1016 3 1 (by decide))
  have hlt : absDef w b < IsCoreArithmeticEqPred w b ^ 8 := by
    by_contra hc
    have h := artin_galois_ne_zero_lem_46 ((not_lt.mp hc).trans hnb)
    rw [map_mul, map_pow, matrix_linear_prop_lem_1010] at h
    have hp := pow_pos (exp_eq_zero_lem_8 h_ne_zero_hyp_598) 8
    have : artinGaloisDef_676 (w 2) ^ 2 < 1 := by nlinarith
    linarith [mul_lt_mul_of_pos_right this hp]
  unfold IsMatrixLinearPropPred40 at h_le_hyp_13234
  have hz : w (coreArithmeticDef_576 D δ b) ^ 2 ≤ (w 2 * (IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) ^ 2) ^ 2 :=
    le_trans (by unfold IsCoreArithmeticLtPred20; rw [if_pos hlt]; exact le_max_right _ _) h_le_hyp_13234
  have hem : artinGaloisDef_676 (IsCoreArithmeticEqPred w b) = artinGaloisDef_676 (w (b 0)) / artinGaloisDef_676 (w (b 3)) :=
      by
    unfold IsCoreArithmeticEqPred; rw [← h_mem_hyp_4052, map_div₀, artin_galois_eq_lem_2898, hm, max_self]
  have hep : artinGaloisDef_676 (tensor_liouville_eq_lem D w b) = artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 3 1)) / artinGaloisDef_676 (w
      (b 3)) ^ 2 := by
    unfold tensor_liouville_eq_lem; rw [hsup, ← h_mem_hyp_4052, map_div₀, map_pow]
  have h_step_hyp_56692 : artinGaloisDef_676 (w (coreArithmeticDef_576 D δ b)) ≤ artinGaloisDef_676 (w 2) * (artinGaloisDef_676 (w (b
      0)) / artinGaloisDef_676 (w (b 3)) *
      (artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 3 1)) / artinGaloisDef_676 (w (b 3)) ^ 2)) ^ 2 := by
    have h := artin_galois_ne_zero_lem_46 hz
    simp only [map_pow, map_mul, hem, hep] at h
    exact (pow_le_pow_iff_left₀ (hnon _) (mul_nonneg matrix_linear_exists_lem_1318.le (sq_nonneg _)) two_ne_zero).mp h
  have h_step_hyp_39110 : artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) ≤ artinGaloisDef_676 (w 2) * (artinGaloisDef_676 (w (b
      0)) / artinGaloisDef_676 (w (b 3))) ^ 2 *
      artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 3 1)) := by
    have h := artin_galois_ne_zero_lem_46 hnn
    unfold polynomial_rings_eq_lem_2 IsCoreArithmeticEqPred tensor_liouville_eq_lem at h
    rw [hsup, ← h_mem_hyp_4052] at h
    simp only [map_div₀, map_mul, map_pow, artin_galois_eq_lem_2898, hm, max_self] at h
    rw [div_le_iff₀ (pow_pos hn 2)] at h
    refine (le_max_left _ _).trans (h.trans (le_of_eq ?_))
    field_simp
  have hL : artinGaloisDef_676 (w (lam D b)) = artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 3 1)) / (artinGaloisDef_676
      (w (b 0)) * artinGaloisDef_676 (w (b 3))) := by
    unfold lam; simp only [map_div₀, map_mul, hm]
  have hα : artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 1 0 / (b 0 * b 1))) =
      artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) / (artinGaloisDef_676 (w (b 0)) * artinGaloisDef_676 (w (b 0)))
          := by
    rw [show mvpoly_poly_coeff_ne_zero_lem D b 1 0 = -mvpoly_poly_coeff_ne_zero_lem D b 0 1 by unfold mvpoly_poly_coeff_ne_zero_lem; ring]
    simp only [map_div₀, Valuation.map_neg, map_mul, hm]
  have h_eq_hyp_5412 := artin_galois_ne_zero_lem_46 he1
  have h_eq_hyp_6990 := artin_galois_ne_zero_lem_46 matrix_linear_eq_lem_6442
  have h_eq_hyp_4770 := artin_galois_ne_zero_lem_46 h_eq_hyp_1590
  have hI2 := artin_galois_eq_lem_8492 D δ b hb1 h_step_hyp_26822 h_ne_zero_hyp_556 h_le_hyp_4588
  have hI1 := artin_galois_eq_lem_298 D δ b polynomial_rings_eq_lem_496 hb1 h_step_hyp_26822
  generalize 4 * symbol D δ (b 0 / b 1) (b 1 / b 3) = PolynomialRingsNs136 at hI1 hI2
  generalize δ ((b 0 / b 1) ^ 8 - 1) / 2 - 4 * (b 0 / b 1) ^ 7 * δ (b 0 / b 1) -
      ((b 0 / b 1) ^ 4 - 1) = E at hI2 h_le_hyp_1800
  generalize δ ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) /
      ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) - 8 * (δ (b 1 / b 3) / (b 1 / b 3)) -
      δ ((b 0 / b 1) ^ 8 - 1) / ((b 0 / b 1) ^ 8 - 1) = e1 at hI2 h_eq_hyp_5412
  generalize δ (b 0) / b 0 - δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1) / b 1 = e2 at hI1 h_eq_hyp_6990
  generalize δ (b 1) / b 1 - δ (b 1 / b 3) / (b 1 / b 3) - δ (b 3) / b 3 = matrix_linear_eq_lem_9940 at hI1 h_eq_hyp_4770
  have IsConvexMeasureExistsPred82 : artinGaloisDef_676 (w ((b 1 / b 3) ^ 4 * lam D b * (b 0 / b 1) ^ 8 * PolynomialRingsNs136)) ≤
      max (artinGaloisDef_676 (w (coreArithmeticDef_576 D δ b))) (artinGaloisDef_676 (w ((b 1 / b 3) ^ 4 * lam D b ^ 2 *
        ((b 0 / b 1) ^ 4 - 1 + E + ((b 0 / b 1) ^ 8 - 1) * e1 / 2)))) := by
    have u := artin_galois_le_lem_1980 w (coreArithmeticDef_576 D δ b) ((b 1 / b 3) ^ 4 * lam D b ^ 2 *
        ((b 0 / b 1) ^ 4 - 1 + E + ((b 0 / b 1) ^ 8 - 1) * e1 / 2))
    rw [hI2, add_sub_cancel_right] at u
    rwa [← hI2] at u
  have hRb : artinGaloisDef_676 (w ((b 0 / b 1) ^ 4 - 1 + E + ((b 0 / b 1) ^ 8 - 1) * e1 / 2)) ≤
      artinGaloisDef_676 (w 2) := by
    have u := artin_galois_le_lem_1400 w ((b 0 / b 1) ^ 4 - 1 + E) (((b 0 / b 1) ^ 8 - 1) * e1 / 2)
    have v := artin_galois_le_lem_1400 w ((b 0 / b 1) ^ 4 - 1) E
    have x : artinGaloisDef_676 (w (((b 0 / b 1) ^ 8 - 1) * e1 / 2)) ≤ artinGaloisDef_676 (w 2) := by
      rw [map_div₀, map_mul, map_div₀, map_mul, div_le_iff₀ matrix_linear_exists_lem_1318]
      have := mul_le_mul h_step_hyp_6762 h_eq_hyp_5412 (hnon _) (sq_nonneg _)
      nlinarith
    exact u.trans (max_le (v.trans (max_le hy h_le_hyp_1800)) x)
  simp only [map_mul, map_pow, map_div₀, hm, hL, div_self hm0.ne', one_pow, mul_one] at IsConvexMeasureExistsPred82

  have hM : artinGaloisDef_676 (w (-PolynomialRingsNs136 + 4 * (mvpoly_poly_coeff_ne_zero_lem D b 1 0 / (b 0 * b 1) * matrix_linear_eq_lem_9940 - lam D b * e2))) ≤
      max (artinGaloisDef_676 (w PolynomialRingsNs136)) (artinGaloisDef_676 (w 2) ^ 2 * max (artinGaloisDef_676 (w (mvpoly_poly_coeff_ne_zero_lem D b
          1 0 / (b 0 * b 1))) *
        artinGaloisDef_676 (w matrix_linear_eq_lem_9940)) (artinGaloisDef_676 (w (lam D b)) * artinGaloisDef_676 (w e2))) := by
    have u := artin_galois_le_lem_1400 w (-PolynomialRingsNs136) (4 * (mvpoly_poly_coeff_ne_zero_lem D b 1 0 / (b 0 * b 1) * matrix_linear_eq_lem_9940 - lam D b * e2))
    have v := artin_galois_le_lem_1980 w (mvpoly_poly_coeff_ne_zero_lem D b 1 0 / (b 0 * b 1) * matrix_linear_eq_lem_9940) (lam D b * e2)
    simp only [Valuation.map_neg, map_mul, matrix_linear_prop_lem_1010] at u
    simp only [map_mul] at v
    exact u.trans (max_le_max le_rfl (mul_le_mul_of_nonneg_left v (sq_nonneg _)))
  rw [hα, hL] at hM
  unfold mvpolyPolySumDef_62 IsCoreArithmeticEqPred tensor_liouville_eq_lem
  rw [hsup, ← h_mem_hyp_4052]
  refine artin_galois_le_lem_830 (artin_galois_eq_zero_lem_678 (matrix_linear_eq_lem_1488 _) (abs_ne_zero_lem_102 (matrix_linear_eq_lem_1488 _) 3))
    (artin_galois_eq_zero_lem_762 (artin_galois_eq_zero_lem_762 (matrix_linear_eq_lem_1488 2) (artin_galois_eq_zero_lem_678
      (abs_eq_zero_lem_372 (matrix_linear_eq_lem_1488 _) (matrix_linear_eq_lem_1488 _)) (matrix_linear_eq_lem_1488 _))) (artin_galois_eq_zero_lem_678 (matrix_linear_eq_lem_1488 _)
        (abs_ne_zero_lem_102 (matrix_linear_eq_lem_1488 _) 2))) ?_
  rw [hI1]
  simp only [map_div₀, map_mul, map_pow, artin_galois_eq_lem_2898, hm, max_self]
  exact artin_galois_prop_lem_270 matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284 hm0 hn h_le_hyp_10054 h_eq_hyp_4000 hRb h_step_hyp_56692 IsConvexMeasureExistsPred82 h_step_hyp_39110 rfl h_eq_hyp_6990 h_eq_hyp_4770
    (hnon _) (hnon _) hM

theorem artin_galois_le_lem_3020 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (matrix_linear_eq_lem_1488 : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0) (hs : CoreArithmeticOneNs D b)
    (hb2 : w (b 2) = norm_le_lem w b) (h_mem_hyp_4052 : w (b 3) = norm_le_lem w b) (h_le_hyp_13234 : IsMatrixLinearPropPred40 D w δ b) :
    mvpolyPolySumDef_62 D w δ b 2 ≤ w 2 * IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b := by
  exact artin_galois_le_lem_874 hR D w δ b h2 hap matrix_linear_eq_lem_1488 hs hb2 h_mem_hyp_4052 h_le_hyp_13234

theorem artin_galois_le_lem_3298 {F : Type} [Field F] (w : Valuation F Γ) {s t r x y z : F} {c : Γ}
    (hc : c ≠ 0) (h : s * x = t * y + r * z) (hs : w s = c) (ht : w t = c) (hr : w r = c) :
    w x ≤ max (w y) (w z) := by
  have h1 := w.map_add (t * y) (r * z)
  rw [← h, w.map_mul, w.map_mul, w.map_mul, hs, ht, hr, ← mul_max] at h1
  exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr hc)).mp h1

theorem artin_galois_eq_lem_8994 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (hs : CoreArithmeticOneNs D b)
    (hu : ∀ i, w (b i) = norm_le_lem w b) (h2 : w 2 < 1) (hnn : polynomial_rings_eq_lem_2 D w b ≤ w 2 * tensor_liouville_eq_lem D w b) :
    w (mvpoly_poly_coeff_ne_zero_lem D b 3 1) = tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 2 := by
  have core_arithmetic_le_lem_1142 : norm_le_lem w b ≠ 0 := artin_galois_ne_zero_lem_680 w b (hs.ne 0)
  have hn2 : norm_le_lem w b ^ 2 ≠ 0 := pow_ne_zero 2 core_arithmetic_le_lem_1142
  obtain ⟨M, hM⟩ : ∃ M, M = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2) :=
    ⟨_, rfl⟩
  have hE : tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 2 = M := by rw [tensor_liouville_eq_lem, div_mul_cancel₀ _ hn2, hM]
  rw [hE]
  have prop_fld_1538 : M ≠ 0 := by
    rw [← hE]
    exact mul_ne_zero (artin_galois_ne_zero_lem_224 D w b (hs.ne 0) (hs.core_arithmetic_exists_lem_1016 0 1 (by decide))) hn2
  have hle : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ M := fun i j => by
    rw [hM]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) (Finset.mem_univ (i, j))
  refine le_antisymm (hle 3 1) ?_
  by_contra h_eq_hyp_2556
  have hlt := not_le.mp h_eq_hyp_2556
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : max (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) ≤ w 2 * M := by
    have h := hnn
    rw [polynomial_rings_eq_lem_2, div_le_iff₀ (zero_lt_iff.mpr hn2), mul_assoc, hE] at h
    exact h
  have h_ne_hyp_404 : w 2 * M < M := mul_lt_of_lt_one_left (zero_lt_iff.mpr prop_fld_1538) h2
  have matrix_linear_le_lem_662 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) < M := lt_of_le_of_lt (le_trans (le_max_left _ _) polynomial_rings_eq_of_mvpoly_poly_lem_560) h_ne_hyp_404
  have h23 : w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) < M := lt_of_le_of_lt (le_trans (le_max_right _ _) polynomial_rings_eq_of_mvpoly_poly_lem_560) h_ne_hyp_404
  have h_step_hyp_14074 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b j i) = w (mvpoly_poly_coeff_ne_zero_lem D b i j) := fun i j => by
    rw [show mvpoly_poly_coeff_ne_zero_lem D b j i = -mvpoly_poly_coeff_ne_zero_lem D b i j by unfold mvpoly_poly_coeff_ne_zero_lem; ring, w.map_neg]
  have hQ : b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8 = 0 := by linear_combination hs.eq
  have hS : b 0 ^ 7 * D (b 0) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) + b 3 ^ 7 * D (b 3) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h
    norm_num at h
    have h_dvd_hyp_98 : (8 : F) ≠ 0 := by norm_num
    have h' : (8 : F) * (b 0 ^ 7 * D (b 0) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) +
        b 3 ^ 7 * D (b 3)) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left h_dvd_hyp_98
  have hc : ∀ i, w (b i ^ 7) = norm_le_lem w b ^ 7 := fun i => by rw [w.map_pow, hu i]
  have core_arithmetic_mem_lem_832 : ∀ i, w (-(b i ^ 7)) = norm_le_lem w b ^ 7 := fun i => by rw [w.map_neg, hc i]
  have h_le_hyp_9664 : norm_le_lem w b ^ 7 ≠ 0 := pow_ne_zero 7 core_arithmetic_le_lem_1142
  have h_le_hyp_10858 : w (mvpoly_poly_coeff_ne_zero_lem D b 3 0) < M := by
    have e : b 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 3 0 = b 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 3 1 + b 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 3 2 := by
      unfold mvpoly_poly_coeff_ne_zero_lem; linear_combination b 3 * hS - D (b 3) * hQ
    refine lt_of_le_of_lt (artin_galois_le_lem_3298 w h_le_hyp_9664 e (hc 0) (hc 1) (hc 2)) (max_lt hlt ?_)
    rw [h_step_hyp_14074]; exact h23
  have h_ne_hyp_266 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 2) < M := by
    have e : b 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 2 = b 3 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 3 + -(b 1 ^ 7) * mvpoly_poly_coeff_ne_zero_lem D b 0 1 := by
      unfold mvpoly_poly_coeff_ne_zero_lem; linear_combination -(b 0) * hS + D (b 0) * hQ
    refine lt_of_le_of_lt (artin_galois_le_lem_3298 w h_le_hyp_9664 e (hc 2) (hc 3) (core_arithmetic_mem_lem_832 1)) (max_lt ?_ matrix_linear_le_lem_662)
    rw [h_step_hyp_14074]; exact h_le_hyp_10858
  have h12 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 2) < M := by
    have e : b 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 1 2 = b 3 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 + b 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 1 0 := by
      unfold mvpoly_poly_coeff_ne_zero_lem; linear_combination -(b 1) * hS + D (b 1) * hQ
    refine lt_of_le_of_lt (artin_galois_le_lem_3298 w h_le_hyp_9664 e (hc 2) (hc 3) (hc 0)) (max_lt ?_ ?_)
    · rw [h_step_hyp_14074]; exact hlt
    · rw [h_step_hyp_14074]; exact matrix_linear_le_lem_662
  have hdiag : ∀ i, w (mvpoly_poly_coeff_ne_zero_lem D b i i) < M := fun i => by
    rw [show mvpoly_poly_coeff_ne_zero_lem D b i i = 0 by unfold mvpoly_poly_coeff_ne_zero_lem; ring, w.map_zero]; exact zero_lt_iff.mpr prop_fld_1538
  have core_arithmetic_eq_lem_7230 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) < M := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _ | exact matrix_linear_le_lem_662 | exact h_ne_hyp_266 | exact h12 | exact h23 | exact h_le_hyp_10858 | exact hlt
      | (rw [h_step_hyp_14074]; exact matrix_linear_le_lem_662) | (rw [h_step_hyp_14074]; exact h_ne_hyp_266) | (rw [h_step_hyp_14074]; exact h12)
      | (rw [h_step_hyp_14074]; exact h23) | (rw [h_step_hyp_14074]; exact h_le_hyp_10858) | (rw [h_step_hyp_14074]; exact hlt)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
  have := core_arithmetic_eq_lem_7230 q.1 q.2
  rw [← hq, ← hM] at this
  exact lt_irrefl _ this


theorem artin_galois_le_lem_1644 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (matrix_linear_eq_lem_1488 : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0) (hs : CoreArithmeticOneNs D b)
    (hu : ∀ i, w (b i) = norm_le_lem w b) (h_le_hyp_13234 : IsMatrixLinearPropPred40 D w δ b) :
    mvpolyPolySumDef_62 D w δ b 0 ≤ w 2 * tensor_liouville_eq_lem D w b := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨h_step_hyp_33416, h_step_hyp_23742, -, -⟩ := artin_galois_le_lem_2660 D w δ b hs h_le_hyp_13234
  have core_arithmetic_le_lem_1142 : norm_le_lem w b ≠ 0 := artin_galois_ne_zero_lem_680 w b (hs.ne 0)
  have hem : IsCoreArithmeticEqPred w b = 1 := by rw [IsCoreArithmeticEqPred, hu 0, hu 1, max_self, div_self core_arithmetic_le_lem_1142]
  simp only [hem, one_pow, mul_one] at h_step_hyp_33416 h_step_hyp_23742
  have hP := artin_galois_eq_lem_8994 D w b hs hu h2 h_step_hyp_33416
  have h_step_hyp_4904 : tensor_liouville_eq_lem D w b ≠ 0 := artin_galois_ne_zero_lem_224 D w b (hs.ne 0) (hs.core_arithmetic_exists_lem_1016 0 1 (by decide))
  obtain ⟨n, hn⟩ : ∃ n, norm_le_lem w b = n := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, tensor_liouville_eq_lem D w b = E := ⟨_, rfl⟩
  have hw : ∀ i, w (b i) = n := fun i => (hu i).trans hn
  rw [hn] at core_arithmetic_le_lem_1142
  rw [hE] at h_step_hyp_4904 h_step_hyp_33416 hP
  rw [hn] at hP
  have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 core_arithmetic_le_lem_1142
  have h_le_hyp_11598 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have h21 : w 2 ≤ 1 := h2.le
  have h4 : w 4 = w 2 ^ 2 := by rw [← w.map_pow]; norm_num
  have h_dvd_hyp_98 : w 8 = w 2 ^ 3 := by rw [← w.map_pow]; norm_num
  have h42 : w 4 ≤ w 2 := by rw [h4, sq]; exact mul_le_of_le_one_left zero_le h21
  have h_lt_hyp_1026 : w 4 < 1 := lt_of_le_of_lt h42 h2
  have h_step_hyp_56236 : w (mvpoly_poly_coeff_ne_zero_lem D b 3 2) ≤ w 2 * E * n ^ 2 := by
    have h := h_step_hyp_33416
    rw [polynomial_rings_eq_lem_2, hn, div_le_iff₀ (zero_lt_iff.mpr hn2)] at h
    rw [show mvpoly_poly_coeff_ne_zero_lem D b 3 2 = -mvpoly_poly_coeff_ne_zero_lem D b 2 3 by unfold mvpoly_poly_coeff_ne_zero_lem; ring, w.map_neg]
    exact le_trans (le_max_right _ _) h
  obtain ⟨u, hu'⟩ : ∃ u, u = b 1 / b 3 := ⟨_, rfl⟩
  obtain ⟨v, hv'⟩ : ∃ v, v = b 2 / b 3 := ⟨_, rfl⟩
  have h_mem_hyp_4052 : b 3 ≠ 0 := hs.ne 3
  have hwu : w u = 1 := by rw [hu', w.map_div, hw 1, hw 3, div_self core_arithmetic_le_lem_1142]
  have hwv : w v = 1 := by rw [hv', w.map_div, hw 2, hw 3, div_self core_arithmetic_le_lem_1142]
  have h_step_hyp_36800 : D u = mvpoly_poly_coeff_ne_zero_lem D b 3 1 / b 3 ^ 2 := by
    rw [hu', Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, mvpoly_poly_coeff_ne_zero_lem]
    field_simp
  have h_step_hyp_43102 : D v = mvpoly_poly_coeff_ne_zero_lem D b 3 2 / b 3 ^ 2 := by
    rw [hv', Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, mvpoly_poly_coeff_ne_zero_lem]
    field_simp
  have h_step_hyp_20670 : w (D u) = E := by
    rw [h_step_hyp_36800, w.map_div, w.map_pow, hP, hw 3, mul_div_cancel_right₀ _ hn2]
  have h_step_hyp_12514 : w (D v) ≤ w 2 * E := by
    rw [h_step_hyp_43102, w.map_div, w.map_pow, hw 3, div_le_iff₀ (zero_lt_iff.mpr hn2)]
    exact h_step_hyp_56236
  obtain ⟨W, hW'⟩ : ∃ W, W = v ^ 8 - 1 := ⟨_, rfl⟩
  have hbe : artinGaloisDef_44 b = W * b 3 ^ 8 := by
    rw [artinGaloisDef_44, hW', hv', div_pow, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 8 h_mem_hyp_4052), one_mul]
    linear_combination hs.eq
  have h_prod_ne_zero_hyp_6 : W ≠ 0 := by
    have h : artinGaloisDef_44 b ≠ 0 := sub_ne_zero.mpr hs.off.1
    rw [hbe] at h
    exact left_ne_zero_of_mul h
  have h_le_hyp_4532 : w W ≤ w 4 := by
    have h := h_step_hyp_23742
    rw [absDef, hbe, w.map_mul, w.map_pow, hw 3, hn, mul_div_cancel_right₀ _ (pow_ne_zero 8 core_arithmetic_le_lem_1142)] at h
    exact h
  have h_step_hyp_31904 : w (coreArithmeticDef_576 D δ b) ≤ w 2 * E ^ 2 := by
    have hd := h_le_hyp_13234
    unfold IsMatrixLinearPropPred40 IsCoreArithmeticLtPred20 at hd
    have h_le_hyp_10344 : absDef w b < IsCoreArithmeticEqPred w b ^ 8 := by rw [hem, one_pow]; exact lt_of_le_of_lt h_step_hyp_23742 h_lt_hyp_1026
    rw [if_pos h_le_hyp_10344, hem, one_mul, hE] at hd
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans (le_max_right _ _) hd)
  obtain ⟨Y, hY'⟩ : ∃ Y, Y = δ W * D u - δ u * D W := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [← (Valuation.ne_zero_iff w), hwu]; exact one_ne_zero
  have combinatoricsGraphDef_132 : b 1 = u * b 3 := by rw [hu', div_mul_cancel₀ _ h_mem_hyp_4052]
  have h_step_hyp_16960 : coreArithmeticDef_576 D δ b = mvpoly_poly_coeff_ne_zero_lem D b 3 1 * Y / (2 * u ^ 6 * b 3 ^ 2) := by
    have hg : artinGaloisDef_44 b / b 3 ^ 8 = W := by rw [hbe, mul_div_cancel_right₀ _ (pow_ne_zero 8 h_mem_hyp_4052)]
    rw [coreArithmeticDef_576, hg, ← hu', symbol, lam, hbe, hY', combinatoricsGraphDef_132]
    field_simp
  have h_step_hyp_24250 : w Y ≤ w 2 ^ 2 * E := by
    have h := h_step_hyp_31904
    rw [h_step_hyp_16960, w.map_div, w.map_mul, w.map_mul, w.map_mul, w.map_pow, w.map_pow, hwu, hP, hw 3,
      one_pow, mul_one, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero h_le_hyp_11598 hn2))] at h
    have key : (E * n ^ 2) * w Y ≤ (E * n ^ 2) * (w 2 ^ 2 * E) := by
      calc (E * n ^ 2) * w Y = E * n ^ 2 * w Y := rfl
        _ ≤ w 2 * E ^ 2 * (w 2 * n ^ 2) := h
        _ = (E * n ^ 2) * (w 2 ^ 2 * E) := by simp only [sq]; ac_rfl
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (mul_ne_zero h_step_hyp_4904 hn2))).mp key
  have hv1 : w (v - 1) < 1 := by
    by_contra hc0
    have hc := not_lt.mp hc0
    have h1 : w (v - 1) = 1 := by
      refine le_antisymm ?_ hc
      have := w.map_sub v 1
      rwa [hwv, w.map_one, max_self] at this
    have ha : w (v + 1) = 1 := by
      rw [show v + 1 = (v - 1) + 2 by ring, w.map_add_eq_of_lt_left (by rw [h1]; exact h2), h1]
    have hb : w (v ^ 2 + 1) = 1 := by
      rw [show v ^ 2 + 1 = (v - 1) * (v + 1) + 2 by ring,
        w.map_add_eq_of_lt_left (by rw [w.map_mul, h1, ha, one_mul]; exact h2), w.map_mul, h1, ha,
        one_mul]
    have h_eq_hyp_1426 : w (v ^ 4 + 1) = 1 := by
      rw [show v ^ 4 + 1 = (v - 1) * (v + 1) * (v ^ 2 + 1) + 2 by ring,
        w.map_add_eq_of_lt_left
          (by rw [w.map_mul, w.map_mul, h1, ha, hb, one_mul, one_mul]; exact h2),
        w.map_mul, w.map_mul, h1, ha, hb, one_mul, one_mul]
    have h' : w W = 1 := by
      rw [hW', show v ^ 8 - 1 = (v - 1) * (v + 1) * (v ^ 2 + 1) * (v ^ 4 + 1) by ring, w.map_mul,
        w.map_mul, w.map_mul, h1, ha, hb, h_eq_hyp_1426, one_mul, one_mul, one_mul]
    rw [h'] at h_le_hyp_4532
    exact absurd h_le_hyp_4532 (not_le.mpr h_lt_hyp_1026)
  have h_val_hyp_28 : w (v ^ 4 - 1) ≤ w 2 := by
    by_contra hc0
    have hc := not_le.mp hc0
    have hp : w (v ^ 4 + 1) = w (v ^ 4 - 1) := by
      rw [show v ^ 4 + 1 = (v ^ 4 - 1) + 2 by ring]
      exact w.map_add_eq_of_lt_left hc
    have h' : w W = w (v ^ 4 - 1) ^ 2 := by
      rw [hW', show v ^ 8 - 1 = (v ^ 4 - 1) * (v ^ 4 + 1) by ring, w.map_mul, hp, sq]
    have hlt : w 2 ^ 2 < w (v ^ 4 - 1) ^ 2 := pow_lt_pow_left₀ hc zero_le two_ne_zero
    rw [← h', ← h4] at hlt
    exact absurd h_le_hyp_4532 (not_le.mpr hlt)
  obtain ⟨-, h_le_hyp_8554⟩ := hR K F w δ h2 hap
  have hr := h_le_hyp_8554 v hv1
  rw [← hW'] at hr
  obtain ⟨r, hr'⟩ : ∃ r, r = δ W / 2 - 4 * v ^ 7 * δ v - (v ^ 4 - 1) := ⟨_, rfl⟩
  rw [← hr'] at hr
  have hwr : w r ≤ w 2 := by
    refine le_trans hr (max_le ?_ (max_le h42 (le_trans h_le_hyp_4532 h42)))
    rw [w.map_mul]
    refine mul_le_of_le_one_right zero_le ?_
    have := w.map_sub (v ^ 2) 1
    rwa [w.map_pow, hwv, one_pow, w.map_one, max_self] at this
  have hsum : w (v ^ 4 - 1 + r) ≤ w 2 := w.map_add_le h_val_hyp_28 hwr
  obtain ⟨X, hX'⟩ : ∃ X, X = D u * δ v - D v * δ u := ⟨_, rfl⟩
  have h_lt_hyp_1472 : δ W = 2 * (r + 4 * v ^ 7 * δ v + (v ^ 4 - 1)) := by
    rw [hr']; field_simp; ring
  have h_step_hyp_6494 : D W = 8 * v ^ 7 * D v := by
    rw [hW', map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    norm_num
    ring
  have coreArithmeticDef_2274 : 8 * v ^ 7 * X = Y - 2 * (v ^ 4 - 1 + r) * D u := by
    rw [hX', hY', h_lt_hyp_1472, h_step_hyp_6494]; ring
  have h_ideal_mem_hyp_12 : w 2 * w X ≤ E := by
    have h := w.map_sub Y (2 * (v ^ 4 - 1 + r) * D u)
    rw [← coreArithmeticDef_2274, w.map_mul, w.map_mul, w.map_pow, hwv, one_pow, mul_one, h_dvd_hyp_98, w.map_mul, w.map_mul,
      h_step_hyp_20670] at h
    have h' : w 2 ^ 2 * (w 2 * w X) ≤ w 2 ^ 2 * E := by
      calc w 2 ^ 2 * (w 2 * w X) = w 2 ^ 3 * w X := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ max (w Y) (w 2 * w (v ^ 4 - 1 + r) * E) := h
        _ ≤ w 2 ^ 2 * E := by
          refine max_le h_step_hyp_24250 ?_
          rw [sq]
          exact mul_le_mul' (mul_le_mul' le_rfl hsum) le_rfl
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 h_le_hyp_11598))).mp h'
  obtain ⟨e1, h_lt_hyp_1600⟩ : ∃ e, e = δ (b 1) - u * δ (b 3) - b 3 * δ u := ⟨_, rfl⟩
  obtain ⟨e2, h_step_hyp_54484⟩ : ∃ e, e = δ (b 2) - v * δ (b 3) - b 3 * δ v := ⟨_, rfl⟩
  have h_le_hyp_11910 : w e1 ≤ w 2 * n := by
    have h := hap.mul u (b 3)
    rw [← combinatoricsGraphDef_132, ← h_lt_hyp_1600, hwu, hw 3, one_mul] at h
    exact h
  have hvb : b 2 = v * b 3 := by rw [hv', div_mul_cancel₀ _ h_mem_hyp_4052]
  have h_le_hyp_8500 : w e2 ≤ w 2 * n := by
    have h := hap.mul v (b 3)
    rw [← hvb, ← h_step_hyp_54484, hwv, hw 3, one_mul] at h
    exact h
  have artin_galois_exists_of_submodule_matrix_lem : mvpolyPolyMvpolyDef D b (δ ∘ b) 0 = b 3 ^ 3 * X + b 3 ^ 2 * (D u * e2 - D v * e1) := by
    rw [hX', h_lt_hyp_1600, h_step_hyp_54484, h_step_hyp_36800, h_step_hyp_43102]
    subst hu' hv'
    unfold mvpolyPolyMvpolyDef mvpoly_poly_coeff_ne_zero_lem
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.succAbove_zero, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl]
    field_simp
    ring
  have val_fld_1674 : w 2 * E * (w 2 * n) ≤ E * (w 2 * n) := by
    rw [mul_assoc]
    exact mul_le_of_le_one_left zero_le h21
  have val_fld_6406 : w (D u * e2 - D v * e1) ≤ E * (w 2 * n) := by
    refine w.map_sub_le ?_ ?_
    · rw [w.map_mul, h_step_hyp_20670]; exact mul_le_mul' le_rfl h_le_hyp_8500
    · rw [w.map_mul]
      exact le_trans (mul_le_mul' h_step_hyp_12514 h_le_hyp_11910) val_fld_1674
  rw [hE]
  unfold mvpolyPolySumDef_62 polynomial_rings_eq_lem
  rw [hn, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 core_arithmetic_le_lem_1142)), artin_galois_exists_of_submodule_matrix_lem, w.map_mul]
  have hmax := w.map_add (b 3 ^ 3 * X) (b 3 ^ 2 * (D u * e2 - D v * e1))
  refine le_trans (mul_le_mul' le_rfl hmax) ?_
  rw [mul_max]
  refine max_le ?_ ?_
  · rw [w.map_mul, w.map_pow, hw 3, h4]
    calc w 2 ^ 2 * (n ^ 3 * w X) = w 2 * n ^ 3 * (w 2 * w X) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * n ^ 3 * E := mul_le_mul' le_rfl h_ideal_mem_hyp_12
      _ = w 2 * E * n ^ 3 := by ac_rfl
  · rw [w.map_mul, w.map_pow, hw 3, h4]
    calc w 2 ^ 2 * (n ^ 2 * w (D u * e2 - D v * e1)) ≤ w 2 ^ 2 * (n ^ 2 * (E * (w 2 * n))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl val_fld_6406)
      _ = w 2 ^ 2 * (w 2 * E * n ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * E * n ^ 3 := mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le h21)

theorem artin_galois_le_lem_2602 {F : Type} [Field F] (w : Valuation F Γ) {p q r X Y Z : F}
    (hp : w p ≠ 0) (hq : w q ≤ w p) (hr : w r ≤ w p) (h : p * X = q * Y + r * Z) :
    w X ≤ max (w Y) (w Z) := by
  have h1 : w p * w X ≤ w p * max (w Y) (w Z) := by
    rw [← map_mul, h]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_mul' hq (le_max_left _ _)
    · rw [map_mul]; exact mul_le_mul' hr (le_max_right _ _)
  have h2 := mul_le_mul' (le_refl (w p)⁻¹) h1
  rwa [inv_mul_cancel_left₀ hp, inv_mul_cancel_left₀ hp] at h2

theorem artin_galois_eq_lem_6538 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (mvpoly_poly_coeff_ne_zero_lem D b j i) = w (mvpoly_poly_coeff_ne_zero_lem D b i j) := by
  have e : mvpoly_poly_coeff_ne_zero_lem D b j i = -mvpoly_poly_coeff_ne_zero_lem D b i j := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
  rw [e, Valuation.map_neg]

theorem artin_galois_eq_lem_1918 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b c : Fin 4 → F) :
    mvpoly_poly_coeff_ne_zero_lem D b 3 1 * mvpolyPolyMvpolyDef D b c 1 = mvpoly_poly_coeff_ne_zero_lem D b 3 0 * mvpolyPolyMvpolyDef D b c 0 + mvpoly_poly_coeff_ne_zero_lem D b 3 2 * mvpolyPolyMvpolyDef D b c 2 ∧
      mvpoly_poly_coeff_ne_zero_lem D b 1 3 * mvpolyPolyMvpolyDef D b c 3 = mvpoly_poly_coeff_ne_zero_lem D b 1 0 * mvpolyPolyMvpolyDef D b c 0 + mvpoly_poly_coeff_ne_zero_lem D b 1 2 * mvpolyPolyMvpolyDef D b c 2 := by
  simp only [mvpoly_poly_coeff_ne_zero_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Matrix.of_apply]
  simp [Fin.succAbove]
  constructor <;> ring

theorem artin_galois_le_lem_1274 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (i j k : Fin 4)
    (h : w (mvpolyPolyMvpolyDef D b (δ ∘ b) k) ≤
      max (w (mvpolyPolyMvpolyDef D b (δ ∘ b) i)) (w (mvpolyPolyMvpolyDef D b (δ ∘ b) j))) :
    mvpolyPolySumDef_62 D w δ b k ≤ max (mvpolyPolySumDef_62 D w δ b i) (mvpolyPolySumDef_62 D w δ b j) := by
  have key : ∀ l, mvpolyPolySumDef_62 D w δ b l = w 4 * w (mvpolyPolyMvpolyDef D b (δ ∘ b) l) * (norm_le_lem w b ^ 3)⁻¹ := fun l => by
    simp only [mvpolyPolySumDef_62, polynomial_rings_eq_lem, map_mul, div_eq_mul_inv]
  rw [key, key, key]
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (mul_le_mul' (mul_le_mul' (le_refl _) h) (le_refl _))
  · exact le_max_of_le_right (mul_le_mul' (mul_le_mul' (le_refl _) h) (le_refl _))

theorem artin_galois_le_lem_1984 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : CoreArithmeticOneNs D b)
    (hu : ∀ i, w (b i) = norm_le_lem w b) (hnn : polynomial_rings_eq_lem_2 D w b < tensor_liouville_eq_lem D w b) :
    mvpolyPolySumDef_62 D w δ b 1 ≤ max (mvpolyPolySumDef_62 D w δ b 0) (mvpolyPolySumDef_62 D w δ b 2) ∧
      mvpolyPolySumDef_62 D w δ b 3 ≤ max (mvpolyPolySumDef_62 D w δ b 0) (mvpolyPolySumDef_62 D w δ b 2) := by
  have hu0 : norm_le_lem w b ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hbu : ∀ i j, w (b i) ≤ w (b j) := fun i j => by rw [hu i, hu j]
  have core_arithmetic_prop_lem_3428 : ∀ i, w (b i) ≠ 0 := fun i => by rw [hu i]; exact hu0
  have matrix_linear_eq_lem_2540 := artin_galois_eq_lem_6538 D w b
  set s := max (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) with h_step_hyp_21154
  set S := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2) with h_step_hyp_29150
  have hsS : s < S := by
    by_contra c
    rw [not_lt] at c
    have : tensor_liouville_eq_lem D w b ≤ polynomial_rings_eq_lem_2 D w b := by
      simp only [tensor_liouville_eq_lem, polynomial_rings_eq_lem_2, div_eq_mul_inv]
      exact mul_le_mul' c (le_refl _)
    exact absurd hnn (not_lt.mpr this)
  have h_ne_zero_hyp_410 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 3) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) s := by
    refine (artin_galois_le_lem_2602 w (core_arithmetic_prop_lem_3428 1) (hbu 0 1) (hbu 3 1) (q := b 0) (r := b 3)
      (Y := mvpoly_poly_coeff_ne_zero_lem D b 1 3) (Z := mvpoly_poly_coeff_ne_zero_lem D b 0 1) (by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring)).trans ?_
    exact max_le_max (le_refl _) (le_max_left _ _)
  have h12 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 2) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) s := by
    refine (artin_galois_le_lem_2602 w (core_arithmetic_prop_lem_3428 3) (hbu 2 3) (hbu 1 3) (q := b 2) (r := b 1)
      (Y := mvpoly_poly_coeff_ne_zero_lem D b 1 3) (Z := mvpoly_poly_coeff_ne_zero_lem D b 3 2) (by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring)).trans ?_
    rw [matrix_linear_eq_lem_2540 2 3]
    exact max_le_max (le_refl _) (le_max_right _ _)
  have h_ne_hyp_266 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 2) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) s := by
    refine (artin_galois_le_lem_2602 w (core_arithmetic_prop_lem_3428 3) (hbu 2 3) (hbu 0 3) (q := b 2) (r := b 0)
      (Y := mvpoly_poly_coeff_ne_zero_lem D b 0 3) (Z := mvpoly_poly_coeff_ne_zero_lem D b 3 2) (by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring)).trans ?_
    rw [matrix_linear_eq_lem_2540 2 3]
    exact max_le h_ne_zero_hyp_410 (le_max_of_le_right (le_max_right _ _))
  have matrix_linear_le_lem_662 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) s :=
    le_max_of_le_right (le_max_left _ _)
  have h23 : w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) s :=
    le_max_of_le_right (le_max_right _ _)
  have h13 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) s := le_max_left _ _
  have hdiag : ∀ i, w (mvpoly_poly_coeff_ne_zero_lem D b i i) = 0 := fun i => by simp [mvpoly_poly_coeff_ne_zero_lem]
  have core_arithmetic_eq_lem_7230 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) s := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
      first
      | exact matrix_linear_le_lem_662 | exact h23 | exact h13 | exact h_ne_zero_hyp_410 | exact h12 | exact h_ne_hyp_266
      | (rw [matrix_linear_eq_lem_2540]; first | exact matrix_linear_le_lem_662 | exact h23 | exact h13 | exact h_ne_zero_hyp_410 | exact h12 | exact h_ne_hyp_266)
      | (rw [hdiag]; exact zero_le)
  have h_le_hyp_13786 : S ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) s := Finset.sup_le fun q _ => core_arithmetic_eq_lem_7230 q.1 q.2
  have h_le_hyp_9102 : S ≤ w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) := by
    rcases le_max_iff.mp h_le_hyp_13786 with h | h
    · exact h
    · exact absurd (hsS.trans_le h) (lt_irrefl _)
  have hle : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) := fun i j =>
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
      (Finset.mem_univ (i, j))).trans h_le_hyp_9102
  have hP0 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) ≠ 0 := ((zero_le.trans_lt hsS).trans_le h_le_hyp_9102).ne'
  obtain ⟨e1, matrix_linear_eq_lem_9940⟩ := artin_galois_eq_lem_1918 D b (δ ∘ b)
  have m1 := artin_galois_le_lem_2602 w (by rw [matrix_linear_eq_lem_2540]; exact hP0) (by rw [matrix_linear_eq_lem_2540 1 3]; exact hle 3 0)
    (by rw [matrix_linear_eq_lem_2540 1 3]; exact hle 3 2) e1
  have abelian_heights_eq_lem_2914 := artin_galois_le_lem_2602 w hP0 (hle 1 0) (hle 1 2) matrix_linear_eq_lem_9940
  exact ⟨artin_galois_le_lem_1274 D w δ b 0 2 1 m1, artin_galois_le_lem_1274 D w δ b 0 2 3 abelian_heights_eq_lem_2914⟩

theorem artin_galois_eq_lem_7008 {F : Type} [Field F] (w : Valuation F Γ) {x y u v : F} {P N : Γ}
    (hx : w x ≤ P) (hy : w y = P) (hu : w u = N) (core_arithmetic_eq_lem_15176 : w v = N) (hN : N ≠ 0)
    (hz : w (u * x - v * y) < N * P) : w x = P := by
  by_contra coeff_ne_zero_of_val_lem
  have hlt : w x < P := lt_of_le_of_ne hx coeff_ne_zero_of_val_lem
  have h1 : w (u * x) < w (v * y) := by
    rw [map_mul, map_mul, hu, core_arithmetic_eq_lem_15176, hy]
    exact mul_lt_mul_of_pos_left hlt (zero_lt_iff.mpr hN)
  rw [w.map_sub_eq_of_lt_right h1, map_mul, core_arithmetic_eq_lem_15176, hy] at hz
  exact lt_irrefl _ hz

theorem artin_galois_eq_lem_9504 {F : Type} [Field F] (w : Valuation F Γ) {z y : F} {E : Γ}
    (hz : w z ≤ E) : max (w (z + y)) E = max (w y) E := by
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    exact (w.map_add z y).trans (max_le (hz.trans (le_max_right _ _)) (le_max_left _ _))
  · refine max_le ?_ (le_max_right _ _)
    have : w y = w ((z + y) - z) := by rw [add_sub_cancel_left]
    rw [this]
    exact (w.map_sub _ _).trans (max_le (le_max_left _ _) (hz.trans (le_max_right _ _)))

theorem artin_galois_eq_lem_9858 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hs : CoreArithmeticOneNs D b) (h2 : (2 : F) ≠ 0) :
    b 1 * b 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 - b 0 ^ 7 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 = artinGaloisDef_44 b * mvpoly_poly_coeff_ne_zero_lem D b 1 3 := by
  have hd := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hd
  norm_num at hd
  have h_dvd_hyp_98 : (8 : F) ≠ 0 := by
    have e : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [e]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hQ : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) :=
    mul_left_cancel₀ h_dvd_hyp_98 (by linear_combination hd)
  unfold mvpoly_poly_coeff_ne_zero_lem artinGaloisDef_44
  linear_combination (b 1 * b 3) * hQ - (b 1 * D (b 3)) * hs.eq

theorem mono_eq_lem_6 (a b c : Γ) : max a b * c = max (a * c) (b * c) :=
  Monotone.map_max (f := fun x => x * c) fun _ _ h => mul_le_mul_left h c

theorem artin_galois_eq_lem_2498 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h2 : w 2 < 1)
    (hg : IsArtinGaloisPropPred30 D w δ b) :
    max (norm_le_lem w b * w (coreArithmeticDef_394 D δ b)) (w 4 * tensor_liouville_eq_lem D w b ^ 2) =
      max (polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b) (w 4 * tensor_liouville_eq_lem D w b ^ 2) := by
  obtain ⟨hs, hu, hnb, hnn, hjm⟩ := hg
  have hN : norm_le_lem w b ≠ 0 := artin_galois_ne_zero_lem_680 w b (hs.ne 0)
  have val_fld_4070 : 0 < norm_le_lem w b := zero_lt_iff.mpr hN
  have h_step_hyp_55770 : ∀ i j,
      w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2) :=
    fun i j => Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
      (Finset.mem_univ (i, j))
  set N := norm_le_lem w b with h_step_hyp_57466
  set P := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2) with h_step_hyp_50862
  have hep : tensor_liouville_eq_lem D w b = P / N ^ 2 := rfl
  have h_step_hyp_43476 : tensor_liouville_eq_lem D w b * N ^ 2 = P := by rw [hep]; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have h_lt_hyp_920 : 0 < w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.core_arithmetic_exists_lem_1016 0 1 (by decide)))
  have hP0 : 0 < P := lt_of_lt_of_le h_lt_hyp_920 (h_step_hyp_55770 0 1)
  have hM : max (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) ≤ w 2 * P := by
    have h := hnn
    unfold polynomial_rings_eq_lem_2 at h
    rw [div_le_iff₀ (pow_pos val_fld_4070 2), mul_assoc, h_step_hyp_43476] at h
    exact h
  have h_ne_zero_hyp_740 : (2 : F) ≠ 0 := by
    intro e
    have : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ 0 := by
      have := (le_max_left _ _).trans hM
      rwa [e, map_zero, zero_mul] at this
    exact absurd h_lt_hyp_920 (not_lt.mpr this)
  have h_lt_hyp_830 : w 2 * P < P := mul_lt_of_lt_one_left hP0 h2
  have matrix_linear_le_lem_662 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) < P := ((le_max_left _ _).trans hM).trans_lt h_lt_hyp_830
  have h23 : w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) < P := ((le_max_right _ _).trans hM).trans_lt h_lt_hyp_830
  have hsym : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b j i) = w (mvpoly_poly_coeff_ne_zero_lem D b i j) := by
    intro i j
    rw [show mvpoly_poly_coeff_ne_zero_lem D b j i = -mvpoly_poly_coeff_ne_zero_lem D b i j by unfold mvpoly_poly_coeff_ne_zero_lem; ring, Valuation.map_neg]
  have matrixLinearDef_1242 : ∀ i j k, b i * mvpoly_poly_coeff_ne_zero_lem D b j k - b j * mvpoly_poly_coeff_ne_zero_lem D b i k = -(b k * mvpoly_poly_coeff_ne_zero_lem D b i j) := by
    intro i j k; unfold mvpoly_poly_coeff_ne_zero_lem; ring
  have h_step_hyp_47216 : ∀ i j k, w (mvpoly_poly_coeff_ne_zero_lem D b i j) < P → w (-(b k * mvpoly_poly_coeff_ne_zero_lem D b i j)) < N * P := by
    intro i j k h
    rw [Valuation.map_neg, map_mul, hu k]
    exact mul_lt_mul_of_pos_left h val_fld_4070
  have h13 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) = P := by
    by_contra coeff_ne_zero_of_val_lem
    have h_log_lt_hyp_46 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) < P := lt_of_le_of_ne (h_step_hyp_55770 1 3) coeff_ne_zero_of_val_lem
    have h_step_hyp_20854 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 3) < P := by
      refine lt_of_le_of_ne (h_step_hyp_55770 0 3) fun e => coeff_ne_zero_of_val_lem ?_
      refine artin_galois_eq_lem_7008 w (h_step_hyp_55770 1 3) e (hu 0) (hu 1) hN ?_
      rw [matrixLinearDef_1242 0 1 3]; exact h_step_hyp_47216 0 1 3 matrix_linear_le_lem_662
    have h_step_hyp_14210 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 2) < P := by
      refine lt_of_le_of_ne (h_step_hyp_55770 0 2) fun e => ?_
      have e' : w (mvpoly_poly_coeff_ne_zero_lem D b 2 0) = P := by rwa [hsym]
      have := artin_galois_eq_lem_7008 w (h_step_hyp_55770 3 0) e' (hu 2) (hu 3) hN
        (by rw [matrixLinearDef_1242 2 3 0]; exact h_step_hyp_47216 2 3 0 h23)
      rw [hsym] at this
      exact absurd this (ne_of_lt h_step_hyp_20854)
    have h_log_le_hyp_244 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 2) < P := by
      refine lt_of_le_of_ne (h_step_hyp_55770 1 2) fun e => ?_
      have e' : w (mvpoly_poly_coeff_ne_zero_lem D b 2 1) = P := by rwa [hsym]
      have := artin_galois_eq_lem_7008 w (h_step_hyp_55770 3 1) e' (hu 2) (hu 3) hN
        (by rw [matrixLinearDef_1242 2 3 1]; exact h_step_hyp_47216 2 3 1 h23)
      rw [hsym] at this
      exact coeff_ne_zero_of_val_lem this
    have core_arithmetic_eq_lem_7230 : ∀ q : Fin 4 × Fin 4, w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2) < P := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp only
      all_goals first
        | assumption
        | (rwa [hsym])
        | (simp only [mvpoly_poly_coeff_ne_zero_lem, sub_self, map_zero]; exact hP0)
    exact lt_irrefl P ((Finset.sup_lt_iff hP0).mpr fun q _ => core_arithmetic_eq_lem_7230 q)
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hmi : w (polynomial_rings_eq_lem D δ b 0) ≤ w 2 * tensor_liouville_eq_lem D w b * N ^ 3 := by
    have h := (Finset.le_sup (f := mvpolyPolySumDef_62 D w δ b) (Finset.mem_univ 0)).trans hjm
    unfold mvpolyPolySumDef_62 at h
    rwa [div_le_iff₀ (pow_pos val_fld_4070 3)] at h
  have hbe : w (artinGaloisDef_44 b) ≤ w 4 * N ^ 8 := by
    have h := hnb
    unfold absDef at h
    rwa [div_le_iff₀ (pow_pos val_fld_4070 8)] at h
  have h_eq_hyp_322 : w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) < w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) → w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ w 4 * P := by
    intro hlt
    by_contra hc'
    have hc := not_le.mp hc'
    have g1 : w (b 1 * b 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 2 3) < N ^ 8 * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) := by
      rw [map_mul, map_mul, map_pow, hu 1, hu 2, ← pow_succ' N 7]
      exact mul_lt_mul_of_pos_left hlt (pow_pos val_fld_4070 8)
    have g2 : w (artinGaloisDef_44 b * mvpoly_poly_coeff_ne_zero_lem D b 1 3) < N ^ 8 * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) := by
      rw [map_mul, h13]
      calc w (artinGaloisDef_44 b) * P ≤ w 4 * N ^ 8 * P := mul_le_mul_left hbe P
        _ = N ^ 8 * (w 4 * P) := by rw [mul_assoc, mul_left_comm]
        _ < N ^ 8 * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) := mul_lt_mul_of_pos_left hc (pow_pos val_fld_4070 8)
    have coreArithmeticDef_2204 := Valuation.map_sub_lt w g1 g2
    have e : b 1 * b 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 - artinGaloisDef_44 b * mvpoly_poly_coeff_ne_zero_lem D b 1 3 = b 0 ^ 7 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 := by
      rw [← artin_galois_eq_lem_9858 D b hs h_ne_zero_hyp_740]; ring
    rw [e, map_mul, map_mul, map_pow, hu 0, hu 3, ← pow_succ N 7] at coreArithmeticDef_2204
    exact lt_irrefl _ coreArithmeticDef_2204
  apply mul_right_cancel₀ (pow_ne_zero 6 hN)
  rw [mono_eq_lem_6, mono_eq_lem_6]
  have eA : N * w (coreArithmeticDef_394 D δ b) * N ^ 6 =
      w (polynomial_rings_eq_lem D δ b 0 ^ 2 + b 1 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 * mvpoly_poly_coeff_ne_zero_lem D b 2 3) := by
    unfold coreArithmeticDef_394
    rw [map_div₀, map_pow, hu 0, mul_comm N, mul_assoc, ← pow_succ' N 6]
    exact div_mul_cancel₀ _ (pow_ne_zero 7 hN)
  have coreArithmeticDef_222 : w 4 * tensor_liouville_eq_lem D w b ^ 2 * N ^ 6 = (w 4 * tensor_liouville_eq_lem D w b * N ^ 2) * (tensor_liouville_eq_lem D w b * N ^ 4) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
  have eB : polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b * N ^ 6 =
      max (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) * (tensor_liouville_eq_lem D w b * N ^ 4) := by
    unfold polynomial_rings_eq_lem_2
    calc max (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) / N ^ 2 * tensor_liouville_eq_lem D w b * N ^ 6
        = max (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) / N ^ 2 * N ^ 2 * (tensor_liouville_eq_lem D w b * N ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
      _ = max (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) * (tensor_liouville_eq_lem D w b * N ^ 4) := by
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
  rw [eA, coreArithmeticDef_222, eB]
  have hz : w (polynomial_rings_eq_lem D δ b 0 ^ 2) ≤ w 4 * tensor_liouville_eq_lem D w b * N ^ 2 * (tensor_liouville_eq_lem D w b * N ^ 4) := by
    rw [map_pow]
    calc w (polynomial_rings_eq_lem D δ b 0) ^ 2 ≤ (w 2 * tensor_liouville_eq_lem D w b * N ^ 3) ^ 2 := pow_le_pow_left₀ zero_le hmi 2
      _ = w 4 * tensor_liouville_eq_lem D w b * N ^ 2 * (tensor_liouville_eq_lem D w b * N ^ 4) := by
          rw [h4]; simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
  rw [artin_galois_eq_lem_9504 w hz]
  have hY : w (b 1 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 * mvpoly_poly_coeff_ne_zero_lem D b 2 3) = w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) * (tensor_liouville_eq_lem D w b * N ^ 4) := by
    rw [map_mul, map_mul, map_mul, hu 1, hu 2, h13, ← h_step_hyp_43476]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
  rw [hY]
  rcases le_or_gt (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) with hle | hlt
  · rw [max_eq_right hle]
  · have hA : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) * (tensor_liouville_eq_lem D w b * N ^ 4) ≤
        w 4 * tensor_liouville_eq_lem D w b * N ^ 2 * (tensor_liouville_eq_lem D w b * N ^ 4) := by
      calc w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) * (tensor_liouville_eq_lem D w b * N ^ 4) ≤ w 4 * P * (tensor_liouville_eq_lem D w b * N ^ 4) :=
            mul_le_mul_left (h_eq_hyp_322 hlt) _
        _ = w 4 * tensor_liouville_eq_lem D w b * N ^ 2 * (tensor_liouville_eq_lem D w b * N ^ 4) := by
          rw [← h_step_hyp_43476]; simp only [mul_assoc]
    rw [max_eq_left hlt.le, max_eq_right hA,
      max_eq_right ((mul_le_mul_left hlt.le _).trans hA)]

theorem artin_galois_eq_lem_2384 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h_dvd_hyp_98 : (8 : F) ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  norm_num at h
  apply mul_left_cancel₀ h_dvd_hyp_98
  linear_combination h

theorem artin_galois_eq_zero_lem_744 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h0 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (h1 : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 + b 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 1 2 - b 3 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 = 0 ∧
      b 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 2 - b 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 1 2 - b 3 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 = 0 ∧
      b 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 + b 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 2 - b 3 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 3 = 0 ∧
      b 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 3 - b 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 - b 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 = 0 ∧
      b 1 * b 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 - b 0 ^ 7 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 = artinGaloisDef_44 b * mvpoly_poly_coeff_ne_zero_lem D b 1 3 := by
  simp only [mvpoly_poly_coeff_ne_zero_lem, artinGaloisDef_44]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination D (b 1) * h0 - b 1 * h1
  · linear_combination D (b 2) * h0 - b 2 * h1
  · linear_combination D (b 0) * h0 - b 0 * h1
  · linear_combination D (b 3) * h0 - b 3 * h1
  · linear_combination b 1 * b 3 * h1 - b 1 * D (b 3) * h0

theorem artin_galois_le_lem_2922 (f : Fin 4 → Fin 4 → Γ) {m : Γ} (hs : ∀ i j, f j i = f i j)
    (hd : ∀ i, f i i ≤ m) (matrix_linear_le_lem_662 : f 0 1 ≤ m) (h_ne_hyp_266 : f 0 2 ≤ m) (h_ne_zero_hyp_410 : f 0 3 ≤ m)
    (h12 : f 1 2 ≤ m) (h13 : f 1 3 ≤ m) (h23 : f 2 3 ≤ m) : ∀ i j, f i j ≤ m := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact hd _ | assumption | rwa [hs]

theorem artin_galois_eq_lem_2768 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {C : Γ}
    (hy : w y ≤ C) : max (w (x + y)) C = max (w x) C := by
  apply le_antisymm
  · exact max_le ((w.map_add x y).trans (max_le_max le_rfl hy)) (le_max_right _ _)
  · have h := w.map_add (x + y) (-y)
    rw [add_neg_cancel_right, Valuation.map_neg] at h
    exact max_le (h.trans (max_le_max le_rfl hy)) (le_max_right _ _)

theorem artin_galois_ne_zero_lem_186 {x y c : Γ} (hc : c ≠ 0) (h : x ≤ y) : x / c ≤ y / c := by
  rw [div_le_iff₀ (zero_lt_iff.mpr hc), div_mul_cancel₀ _ hc]
  exact h

theorem artin_galois_eq_lem_498 {a a' E N c : Γ} (hN : N ≠ 0) (h : a' ≤ max a (c * E)) :
    max (E / N ^ 2 * (a / N ^ 2)) (c * (E / N ^ 2) ^ 2) =
      max (max a a' / N ^ 2 * (E / N ^ 2)) (c * (E / N ^ 2) ^ 2) := by
  have key : ∀ x, x ≤ c * E → x / N ^ 2 * (E / N ^ 2) ≤ c * (E / N ^ 2) ^ 2 := by
    intro x hx
    calc x / N ^ 2 * (E / N ^ 2) ≤ c * E / N ^ 2 * (E / N ^ 2) :=
          mul_le_mul_left (artin_galois_ne_zero_lem_186 (pow_ne_zero 2 hN) hx) _
      _ = c * (E / N ^ 2) ^ 2 := by rw [mul_div_assoc, mul_assoc, ← sq]
  rcases le_total a' a with h' | h'
  · rw [max_eq_left h', mul_comm]
  · rcases le_max_iff.mp h with h1 | h1
    · rw [max_eq_left h1, mul_comm]
    · have ha : a ≤ c * E := h'.trans h1
      rw [max_eq_right (by rw [mul_comm]; exact key a ha),
        max_eq_right (key _ (max_le ha h1))]

theorem artin_galois_eq_lem_5738 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h2 : w 2 < 1)
    (hg : IsArtinGaloisPropPred30 D w δ b) :
    max (norm_le_lem w b * w (coreArithmeticDef_1270 D δ b)) (w 4 * tensor_liouville_eq_lem D w b ^ 2) =
        max (polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b) (w 4 * tensor_liouville_eq_lem D w b ^ 2) ∧
      max (norm_le_lem w b * w (coreArithmeticDef_1270 D δ ![b 0, b 2, b 1, b 3])) (w 4 * tensor_liouville_eq_lem D w b ^ 2) =
        max (polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b) (w 4 * tensor_liouville_eq_lem D w b ^ 2) := by
  obtain ⟨hs, hu, hnb, hnn, hjm⟩ := hg
  have hb : ∀ i, b i ≠ 0 := hs.ne
  have hN : norm_le_lem w b ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hb 0)
  have h_lt_hyp_628 : 0 < norm_le_lem w b := zero_lt_iff.mpr hN
  have hr : ∀ i j, w (b i / b j) = 1 := fun i j => by rw [map_div₀, hu, hu, div_self hN]
  have h_step_hyp_21354 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  obtain ⟨E, hE⟩ : ∃ E, E = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2) :=
    ⟨_, rfl⟩
  have hep : tensor_liouville_eq_lem D w b = E / norm_le_lem w b ^ 2 := by rw [hE]; rfl
  have h_step_hyp_38446 : polynomial_rings_eq_lem_2 D w b = max (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) / norm_le_lem w b ^ 2 := rfl
  have hle : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ E := fun i j => hE ▸
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) (Finset.mem_univ (i, j))
  have h_step_hyp_4904 : E ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.core_arithmetic_exists_lem_1016 0 1 (by decide)))) (hle 0 1))
  have hlt : w 2 * E < E := mul_lt_of_lt_one_left (zero_lt_iff.mpr h_step_hyp_4904) h2
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : max (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) ≤ w 2 * E := by
    have h := hnn
    rw [h_step_hyp_38446, hep, div_le_iff₀ (pow_pos h_lt_hyp_628 2), ← mul_div_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at h
    exact h
  have matrix_linear_le_lem_662 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ w 2 * E := (le_max_left _ _).trans polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h23 : w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) ≤ w 2 * E := (le_max_right _ _).trans polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h_le_hyp_4588 : artinGaloisDef_44 b ≠ 0 := sub_ne_zero.mpr hs.off.1
  have h_step_hyp_7454 : w (artinGaloisDef_44 b) / norm_le_lem w b ^ 8 ≤ w 4 := hnb
  have h_ne_zero_hyp_740 : (2 : F) ≠ 0 := by
    intro h
    apply h_le_hyp_4588
    rw [← Valuation.zero_iff w]
    have h' : w (artinGaloisDef_44 b) ≤ w 4 * norm_le_lem w b ^ 8 := (div_le_iff₀ (pow_pos h_lt_hyp_628 8)).mp h_step_hyp_7454
    rw [h_step_hyp_21354, h, map_zero, zero_pow two_ne_zero, zero_mul] at h'
    exact le_antisymm h' zero_le
  have h_dvd_hyp_98 : (8 : F) ≠ 0 := by
    have h_eq_hyp_8048 : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [h_eq_hyp_8048]; exact mul_ne_zero (mul_ne_zero h_ne_zero_hyp_740 h_ne_zero_hyp_740) h_ne_zero_hyp_740
  obtain ⟨submoduleDef_132, polynomialRingsDef_984, matrix_linear_eq_lem_5424, prod_eq_lem_196, h_val_hyp_42⟩ :=
    artin_galois_eq_zero_lem_744 D b hs.eq (artin_galois_eq_lem_2384 D b h_dvd_hyp_98 hs.eq)
  have matrix_linear_le_lem_250 : ∀ (i j k l : Fin 4) (x y : F),
      w ((b i / b j) ^ 7 * x + (b k / b l) ^ 7 * y) ≤ max (w x) (w y) := by
    intro i j k l x y
    refine (Valuation.map_add _ _ _).trans (le_of_eq ?_)
    rw [map_mul, map_mul, map_pow, map_pow, hr, hr, one_pow, one_mul, one_mul]
  have hanti : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b j i) = w (mvpoly_poly_coeff_ne_zero_lem D b i j) := by
    intro i j
    rw [show mvpoly_poly_coeff_ne_zero_lem D b j i = -mvpoly_poly_coeff_ne_zero_lem D b i j by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring, Valuation.map_neg]
  have hdiag : ∀ i, w (mvpoly_poly_coeff_ne_zero_lem D b i i) = 0 := by
    intro i; rw [show mvpoly_poly_coeff_ne_zero_lem D b i i = 0 by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring, map_zero]
  have matrix_linear_eq_lem_4104 := hb 0
  have mvpoly_poly_eq_lem_1986 := hb 1
  have polynomial_rings_eq_lem_4406 := hb 2
  have polynomial_rings_eq_lem_3516 := hb 3
  have eA : mvpoly_poly_coeff_ne_zero_lem D b 1 3 = (b 0 / b 3) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 + (b 2 / b 3) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 1 2 := by
    field_simp
    linear_combination -submoduleDef_132
  have matrix_linear_le_lem_188 : mvpoly_poly_coeff_ne_zero_lem D b 1 2 = (b 3 / b 2) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 + (b 0 / b 2) ^ 7 * -mvpoly_poly_coeff_ne_zero_lem D b 0 1 := by
    field_simp
    linear_combination submoduleDef_132
  have eB : mvpoly_poly_coeff_ne_zero_lem D b 0 2 = (b 1 / b 0) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 1 2 + (b 3 / b 0) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 := by
    field_simp
    linear_combination polynomialRingsDef_984
  have h_step_hyp_48464 : mvpoly_poly_coeff_ne_zero_lem D b 1 2 = (b 0 / b 1) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 2 + (b 3 / b 1) ^ 7 * -mvpoly_poly_coeff_ne_zero_lem D b 2 3 := by
    field_simp
    linear_combination -polynomialRingsDef_984
  have polynomialRingsDef_244 : mvpoly_poly_coeff_ne_zero_lem D b 0 3 = (b 1 / b 3) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 + (b 2 / b 3) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 2 := by
    field_simp
    linear_combination -matrix_linear_eq_lem_5424
  have coreArithmeticDef_430 : mvpoly_poly_coeff_ne_zero_lem D b 0 3 = (b 1 / b 0) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 + (b 2 / b 0) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 := by
    field_simp
    linear_combination prod_eq_lem_196
  have polynomial_rings_eq_lem_1446 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D b 1 2)) := eA ▸ matrix_linear_le_lem_250 _ _ _ _ _ _
  have h_step_hyp_15860 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 2) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) := by
    have h := matrix_linear_le_lem_250 3 2 0 2 (mvpoly_poly_coeff_ne_zero_lem D b 1 3) (-mvpoly_poly_coeff_ne_zero_lem D b 0 1)
    rwa [Valuation.map_neg, ← matrix_linear_le_lem_188] at h
  have pB : w (mvpoly_poly_coeff_ne_zero_lem D b 0 2) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 2)) (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) := eB ▸ matrix_linear_le_lem_250 _ _ _ _ _ _
  have h_step_hyp_62728 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 2) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 0 2)) (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) := by
    have h := matrix_linear_le_lem_250 0 1 3 1 (mvpoly_poly_coeff_ne_zero_lem D b 0 2) (-mvpoly_poly_coeff_ne_zero_lem D b 2 3)
    rwa [Valuation.map_neg, ← h_step_hyp_48464] at h
  have abelianHeightsDef_792 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 3) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D b 0 2)) := polynomialRingsDef_244 ▸ matrix_linear_le_lem_250 _ _ _ _ _ _
  have coeffDef_22 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 3) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) := coreArithmeticDef_430 ▸ matrix_linear_le_lem_250 _ _ _ _ _ _
  have top : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b i j)) (w 2 * E) ∧ (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤
      max (w (mvpoly_poly_coeff_ne_zero_lem D b i j)) (w 2 * E)) ∧ w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b i j)) (w 2 * E) :=
    fun i j => ⟨le_max_left _ _, matrix_linear_le_lem_662.trans (le_max_right _ _), h23.trans (le_max_right _ _)⟩
  have h_le_hyp_9974 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) = E := by
    obtain ⟨t1, h_step_hyp_33304, h_step_hyp_38412⟩ := top 1 3
    have h_step_hyp_5238 := h_step_hyp_15860.trans (max_le t1 h_step_hyp_33304)
    have h_step_hyp_36766 := pB.trans (max_le h_step_hyp_5238 h_step_hyp_38412)
    have h_step_hyp_60774 := coeffDef_22.trans (max_le t1 h_step_hyp_38412)
    have h_le_hyp_2016 : E ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) (w 2 * E) := by
      have h : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) ≤
          max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) (w 2 * E) := Finset.sup_le fun q _ =>
        artin_galois_le_lem_2922 (fun i j => w (mvpoly_poly_coeff_ne_zero_lem D b i j)) hanti
          (fun i => (hdiag i).symm ▸ zero_le) h_step_hyp_33304 h_step_hyp_36766 h_step_hyp_60774 h_step_hyp_5238 t1 h_step_hyp_38412 q.1 q.2
      rwa [← hE] at h
    rcases le_max_iff.mp h_le_hyp_2016 with h | h
    · exact le_antisymm (hle 1 3) h
    · exact absurd h (not_le.mpr hlt)
  have h_eq_hyp_1004 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 2) = E := by
    obtain ⟨t2, h_step_hyp_33304, h_step_hyp_38412⟩ := top 0 2
    have h_step_hyp_5238 := h_step_hyp_62728.trans (max_le t2 h_step_hyp_38412)
    have h_step_hyp_7428 := polynomial_rings_eq_lem_1446.trans (max_le h_step_hyp_33304 h_step_hyp_5238)
    have h_step_hyp_60774 := abelianHeightsDef_792.trans (max_le h_step_hyp_33304 t2)
    have h_le_hyp_2016 : E ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 0 2)) (w 2 * E) := by
      have h : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) ≤
          max (w (mvpoly_poly_coeff_ne_zero_lem D b 0 2)) (w 2 * E) := Finset.sup_le fun q _ =>
        artin_galois_le_lem_2922 (fun i j => w (mvpoly_poly_coeff_ne_zero_lem D b i j)) hanti
          (fun i => (hdiag i).symm ▸ zero_le) h_step_hyp_33304 t2 h_step_hyp_60774 h_step_hyp_5238 h_step_hyp_7428 h_step_hyp_38412 q.1 q.2
      rwa [← hE] at h
    rcases le_max_iff.mp h_le_hyp_2016 with h | h
    · exact le_antisymm (hle 0 2) h
    · exact absurd h (not_le.mpr hlt)

  have h_step_hyp_10764 : w (artinGaloisDef_44 b / b 1 ^ 8) ≤ w 4 := by rw [map_div₀, map_pow, hu]; exact h_step_hyp_7454
  have h_step_hyp_25020 : w (artinGaloisDef_44 b / b 0 ^ 8) ≤ w 4 := by rw [map_div₀, map_pow, hu]; exact h_step_hyp_7454
  have combinatoricsGraphDef_556 : mvpoly_poly_coeff_ne_zero_lem D b 2 3 = (b 0 / b 2) ^ 7 * (b 3 / b 1) * mvpoly_poly_coeff_ne_zero_lem D b 0 1 +
      artinGaloisDef_44 b / b 1 ^ 8 * (b 1 / b 2) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 := by
    field_simp
    linear_combination h_val_hyp_42
  have h_step_hyp_53522 : mvpoly_poly_coeff_ne_zero_lem D b 0 1 = (b 2 / b 0) ^ 7 * (b 1 / b 3) * mvpoly_poly_coeff_ne_zero_lem D b 2 3 +
      -(artinGaloisDef_44 b / b 0 ^ 8 * (b 0 / b 3)) * mvpoly_poly_coeff_ne_zero_lem D b 1 3 := by
    field_simp
    linear_combination -h_val_hyp_42
  have h_step_hyp_60640 : w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) (w 4 * E) := by
    rw [combinatoricsGraphDef_556]
    refine (Valuation.map_add _ _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [map_mul, map_mul, map_pow, hr, hr, one_pow, one_mul, one_mul]
    · rw [map_mul, map_mul, map_pow, hr, one_pow, mul_one, h_le_hyp_9974]
      exact mul_le_mul_left h_step_hyp_10764 _
  have h_step_hyp_30978 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) (w 4 * E) := by
    rw [h_step_hyp_53522]
    refine (Valuation.map_add _ _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [map_mul, map_mul, map_pow, hr, hr, one_pow, one_mul, one_mul]
    · rw [map_mul, Valuation.map_neg, map_mul, hr, mul_one, h_le_hyp_9974]
      exact mul_le_mul_left h_step_hyp_25020 _
  have hq : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j / b 0 ^ 2) = w (mvpoly_poly_coeff_ne_zero_lem D b i j) / norm_le_lem w b ^ 2 := by
    intro i j; rw [map_div₀, map_pow, hu]
  have hmn : ∀ k, w (polynomial_rings_eq_lem D δ b k / b 0 ^ 3) ≤ w 2 * tensor_liouville_eq_lem D w b := by
    intro k
    rw [map_div₀, map_pow, hu]
    exact (Finset.le_sup (f := mvpolyPolySumDef_62 D w δ b) (Finset.mem_univ k)).trans hjm
  have hsq : ∀ x : Γ, x ≤ w 2 * tensor_liouville_eq_lem D w b → x ^ 2 ≤ w 4 * tensor_liouville_eq_lem D w b ^ 2 := by
    intro x hx
    rw [h_step_hyp_21354, ← mul_pow]
    exact pow_le_pow_left₀ (zero_le) hx 2
  have h_step_hyp_3488 : w (mvpoly_poly_coeff_ne_zero_lem D b 2 3 / b 0 ^ 2) ≤ w 2 * tensor_liouville_eq_lem D w b := by
    rw [hq, hep, ← mul_div_assoc]
    exact artin_galois_ne_zero_lem_186 (pow_ne_zero 2 hN) h23
  have h_step_hyp_42276 : ∀ i j, w ((b i / b j) ^ 14) = 1 := fun i j => by rw [map_pow, hr, one_pow]
  have h_eq_hyp_7020 : ∀ i j k, w ((b i / b j) ^ 5 * (b k / b j)) = 1 := fun i j k => by
    rw [map_mul, map_pow, hr, hr, one_pow, one_mul]
  constructor
  · have h_exists_hyp_268 : b 0 * coreArithmeticDef_1270 D δ b = mvpoly_poly_coeff_ne_zero_lem D b 1 3 / b 0 ^ 2 * (mvpoly_poly_coeff_ne_zero_lem D b 0 1 / b 0 ^ 2) *
        ((b 0 / b 2) ^ 5 * (b 3 / b 2)) + ((polynomial_rings_eq_lem D δ b 2 / b 0 ^ 3) ^ 2 * (b 0 / b 2) ^ 14 +
        (mvpoly_poly_coeff_ne_zero_lem D b 1 3 / b 0 ^ 2) ^ 2 * (artinGaloisDef_44 b / b 0 ^ 8) * (b 0 / b 2) ^ 14) := by
      unfold coreArithmeticDef_1270
      field_simp
      ring
    have h_step_hyp_47216 : w ((polynomial_rings_eq_lem D δ b 2 / b 0 ^ 3) ^ 2 * (b 0 / b 2) ^ 14 +
        (mvpoly_poly_coeff_ne_zero_lem D b 1 3 / b 0 ^ 2) ^ 2 * (artinGaloisDef_44 b / b 0 ^ 8) * (b 0 / b 2) ^ 14) ≤
        w 4 * tensor_liouville_eq_lem D w b ^ 2 := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul, h_step_hyp_42276, mul_one, map_pow]
        exact hsq _ (hmn 2)
      · rw [map_mul, h_step_hyp_42276, mul_one, map_mul, map_pow, hq, h_le_hyp_9974, ← hep, mul_comm]
        exact mul_le_mul_left (by rwa [map_div₀, map_pow, hu]) _
    rw [show norm_le_lem w b * w (coreArithmeticDef_1270 D δ b) = w (b 0 * coreArithmeticDef_1270 D δ b) by rw [map_mul, hu], h_exists_hyp_268,
      artin_galois_eq_lem_2768 w h_step_hyp_47216, map_mul, map_mul, h_eq_hyp_7020, mul_one, hq, hq, h_le_hyp_9974, h_step_hyp_38446, hep]
    exact artin_galois_eq_lem_498 hN h_step_hyp_60640
  · have hmi : polynomial_rings_eq_lem D δ ![b 0, b 2, b 1, b 3] 2 = polynomial_rings_eq_lem D δ b 1 := by
      have key : ∀ i : Fin 3,
          ![b 0, b 2, b 1, b 3] ((2 : Fin 4).succAbove i) = b ((1 : Fin 4).succAbove i) := by
        intro i; fin_cases i <;> rfl
      simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Function.comp_def, key]
    have det_eq_lem_132 : coreArithmeticDef_1270 D δ ![b 0, b 2, b 1, b 3] = (b 0 ^ 7 * polynomial_rings_eq_lem D δ ![b 0, b 2, b 1, b 3] 2 ^ 2 +
        mvpoly_poly_coeff_ne_zero_lem D b 2 3 * (b 1 ^ 8 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 2 + (b 0 ^ 8 - b 2 ^ 8) * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 2 3)) /
        b 1 ^ 14 := rfl
    have h_exists_hyp_268 : b 0 * coreArithmeticDef_1270 D δ ![b 0, b 2, b 1, b 3] = mvpoly_poly_coeff_ne_zero_lem D b 0 2 / b 0 ^ 2 *
        (mvpoly_poly_coeff_ne_zero_lem D b 2 3 / b 0 ^ 2) * ((b 0 / b 1) ^ 5 * (b 3 / b 1)) +
        ((polynomial_rings_eq_lem D δ b 1 / b 0 ^ 3) ^ 2 * (b 0 / b 1) ^ 14 +
        (mvpoly_poly_coeff_ne_zero_lem D b 2 3 / b 0 ^ 2) ^ 2 * ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8)) := by
      rw [det_eq_lem_132, hmi]
      field_simp
      ring
    have h_step_hyp_47216 : w ((polynomial_rings_eq_lem D δ b 1 / b 0 ^ 3) ^ 2 * (b 0 / b 1) ^ 14 +
        (mvpoly_poly_coeff_ne_zero_lem D b 2 3 / b 0 ^ 2) ^ 2 * ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8)) ≤
        w 4 * tensor_liouville_eq_lem D w b ^ 2 := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul, h_step_hyp_42276, mul_one, map_pow]
        exact hsq _ (hmn 1)
      · have matrix_linear_le_lem_796 : w ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8) ≤ 1 := by
          refine Valuation.map_sub_le _ (le_of_eq (h_step_hyp_42276 0 1)) (le_of_eq ?_)
          rw [map_mul, map_pow, map_pow, hr, hr, one_pow, one_pow, one_mul]
        rw [map_mul, map_pow]
        calc w (mvpoly_poly_coeff_ne_zero_lem D b 2 3 / b 0 ^ 2) ^ 2 *
              w ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8) ≤
              w (mvpoly_poly_coeff_ne_zero_lem D b 2 3 / b 0 ^ 2) ^ 2 * 1 := mul_le_mul_right matrix_linear_le_lem_796 _
          _ ≤ w 4 * tensor_liouville_eq_lem D w b ^ 2 := by rw [mul_one]; exact hsq _ h_step_hyp_3488
    rw [show norm_le_lem w b * w (coreArithmeticDef_1270 D δ ![b 0, b 2, b 1, b 3]) =
        w (b 0 * coreArithmeticDef_1270 D δ ![b 0, b 2, b 1, b 3]) by rw [map_mul, hu], h_exists_hyp_268,
      artin_galois_eq_lem_2768 w h_step_hyp_47216, map_mul, map_mul, h_eq_hyp_7020, mul_one, hq, hq, h_eq_hyp_1004, h_step_hyp_38446, hep,
      max_comm (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1))]
    exact artin_galois_eq_lem_498 hN h_step_hyp_30978

def artinGaloisDef_998 (k : Fin 4) : Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] k

theorem artin_galois_lt_lem_196 (k i : Fin 4) : artinGaloisDef_998 k (artinGaloisDef_998 k i) = i := by
  fin_cases k <;> fin_cases i <;> rfl

def artinGaloisDef_1092 (k : Fin 4) : Equiv.Perm (Fin 4) :=
  ⟨artinGaloisDef_998 k, artinGaloisDef_998 k, artin_galois_lt_lem_196 k, artin_galois_lt_lem_196 k⟩

theorem artin_galois_eq_lem_2162 {F : Type} (k : Fin 4) (b : Fin 4 → F) :
    coreArithmeticDef_182 k b = fun i => b (artinGaloisDef_998 k i) := by
  funext i; fin_cases k <;> fin_cases i <;> rfl

theorem artin_galois_eq_zero_lem_458 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide

theorem artin_galois_eq_lem_2326 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) :
    norm_le_lem w (coreArithmeticDef_182 k b) = norm_le_lem w b := by
  rw [artin_galois_eq_lem_2162]
  exact artin_galois_eq_lem_5998 (artinGaloisDef_1092 k) (fun i => w (b i))

theorem artin_galois_eq_lem_9876 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) : tensor_liouville_eq_lem D w (coreArithmeticDef_182 k b) = tensor_liouville_eq_lem D w b := by
  unfold tensor_liouville_eq_lem
  rw [artin_galois_eq_lem_2326, artin_galois_eq_lem_2162]
  congr 1
  exact artin_galois_eq_lem_5998 (Equiv.prodCongr (artinGaloisDef_1092 k) (artinGaloisDef_1092 k))
    (fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))

theorem artin_galois_eq_lem_6008 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (mvpoly_poly_coeff_ne_zero_lem D b i j) = w (mvpoly_poly_coeff_ne_zero_lem D b j i) := by
  rw [← Valuation.map_neg]
  refine congrArg w ?_
  unfold mvpoly_poly_coeff_ne_zero_lem
  ring

theorem artin_galois_eq_lem_5560 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) : polynomial_rings_eq_lem_2 D w (coreArithmeticDef_182 k b) = polynomial_rings_eq_lem_2 D w b := by
  unfold polynomial_rings_eq_lem_2
  rw [artin_galois_eq_lem_2326]
  rcases artin_galois_eq_zero_lem_458 k with rfl | rfl | rfl | rfl
  · rfl
  · show max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 0)) (w (mvpoly_poly_coeff_ne_zero_lem D b 3 2)) / norm_le_lem w b ^ 2 = _
    rw [artin_galois_eq_lem_6008 D w b 1 0, artin_galois_eq_lem_6008 D w b 3 2]
  · show max (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) / norm_le_lem w b ^ 2 = _
    rw [max_comm]
  · show max (w (mvpoly_poly_coeff_ne_zero_lem D b 3 2)) (w (mvpoly_poly_coeff_ne_zero_lem D b 1 0)) / norm_le_lem w b ^ 2 = _
    rw [artin_galois_eq_lem_6008 D w b 3 2, artin_galois_eq_lem_6008 D w b 1 0, max_comm]

theorem artin_galois_eq_lem_5420 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (k : Fin 4) :
    w (artinGaloisDef_44 (coreArithmeticDef_182 k b)) = w (artinGaloisDef_44 b) := by
  rcases artin_galois_eq_zero_lem_458 k with rfl | rfl | rfl | rfl
  · rfl
  · show w (b 1 ^ 8 - b 0 ^ 8) = w (b 0 ^ 8 - b 1 ^ 8)
    rw [← Valuation.map_neg]
    refine congrArg w ?_
    ring
  · show w (b 2 ^ 8 - b 3 ^ 8) = w (b 0 ^ 8 - b 1 ^ 8)
    refine congrArg w ?_
    linear_combination (-1 : F) * heq
  · show w (b 3 ^ 8 - b 2 ^ 8) = w (b 0 ^ 8 - b 1 ^ 8)
    rw [← Valuation.map_neg]
    refine congrArg w ?_
    linear_combination (-1 : F) * heq

theorem artin_galois_eq_lem_7632 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (k : Fin 4) :
    absDef w (coreArithmeticDef_182 k b) = absDef w b := by
  unfold absDef
  rw [artin_galois_eq_lem_5420 w b heq, artin_galois_eq_lem_2326]

def artinGaloisDef_1568 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) (i j l : Fin 4) : F :=
  a i * D (a j) * c l - a i * c j * D (a l) - D (a i) * a j * c l + D (a i) * c j * a l +
    c i * a j * D (a l) - c i * D (a j) * a l

theorem artin_galois_eq_lem_5902 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : mvpolyPolyMvpolyDef D a c 0 = artinGaloisDef_1568 D a c 1 2 3 := by
  rw [mvpolyPolyMvpolyDef, Matrix.det_fin_three]; rfl

theorem artin_galois_eq_lem_4676 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : mvpolyPolyMvpolyDef D a c 1 = artinGaloisDef_1568 D a c 0 2 3 := by
  rw [mvpolyPolyMvpolyDef, Matrix.det_fin_three]; rfl

theorem artin_galois_eq_lem_2392 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : mvpolyPolyMvpolyDef D a c 2 = artinGaloisDef_1568 D a c 0 1 3 := by
  rw [mvpolyPolyMvpolyDef, Matrix.det_fin_three]; rfl

theorem artin_galois_eq_lem_3586 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : mvpolyPolyMvpolyDef D a c 3 = artinGaloisDef_1568 D a c 0 1 2 := by
  rw [mvpolyPolyMvpolyDef, Matrix.det_fin_three]; rfl

theorem artin_galois_eq_lem_2654 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (k j : Fin 4) :
    w (polynomial_rings_eq_lem D δ (coreArithmeticDef_182 k b) j) = w (polynomial_rings_eq_lem D δ b (artinGaloisDef_998 k j)) := by
  rcases artin_galois_eq_zero_lem_458 k with rfl | rfl | rfl | rfl <;>
  rcases artin_galois_eq_zero_lem_458 j with rfl | rfl | rfl | rfl <;>
  simp only [artinGaloisDef_998, Matrix.cons_val] <;>
  simp only [polynomial_rings_eq_lem, artin_galois_eq_lem_5902, artin_galois_eq_lem_4676, artin_galois_eq_lem_2392, artin_galois_eq_lem_3586] <;>
  simp only [artinGaloisDef_1568, coreArithmeticDef_182, core_arithmetic_prop_lem_170, Function.comp_apply, Matrix.cons_val] <;>
  first
  | (refine congrArg w ?_; ring1)
  | (rw [← Valuation.map_neg]; refine congrArg w ?_; ring1)

theorem artin_galois_eq_lem_4250 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    matrix_linear_ne_zero_lem_760 D w δ (coreArithmeticDef_182 k b) = matrix_linear_ne_zero_lem_760 D w δ b := by
  have e : mvpolyPolySumDef_62 D w δ (coreArithmeticDef_182 k b) = fun j => mvpolyPolySumDef_62 D w δ b (artinGaloisDef_998 k j) := by
    funext j
    unfold mvpolyPolySumDef_62
    rw [artin_galois_eq_lem_2654, artin_galois_eq_lem_2326]
  unfold matrix_linear_ne_zero_lem_760
  rw [e]
  exact artin_galois_eq_lem_5998 (artinGaloisDef_1092 k) (mvpolyPolySumDef_62 D w δ b)

theorem artin_galois_prop_lem_1958 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hs : CoreArithmeticOneNs D b) (k : Fin 4) : CoreArithmeticOneNs D (coreArithmeticDef_182 k b) := by
  obtain ⟨heq, coeff_ne_zero_of_val_lem, ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩, h_cont_hyp_126⟩ := hs
  refine ⟨?_, fun i => ?_, ?_, fun i j hij => ?_⟩
  · rcases artin_galois_eq_zero_lem_458 k with rfl | rfl | rfl | rfl
    · exact heq
    · show b 1 ^ 8 + b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8
      linear_combination (-1 : F) * heq
    · show b 2 ^ 8 + b 1 ^ 8 = b 3 ^ 8 + b 0 ^ 8
      linear_combination (-1 : F) * heq
    · show b 3 ^ 8 + b 0 ^ 8 = b 2 ^ 8 + b 1 ^ 8
      linear_combination heq
  · rw [artin_galois_eq_lem_2162]
    exact coeff_ne_zero_of_val_lem _
  · rcases artin_galois_eq_zero_lem_458 k with rfl | rfl | rfl | rfl
    · exact ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩
    · show b 1 ^ 8 ≠ b 0 ^ 8 ∧ b 1 ^ 8 ≠ b 3 ^ 8 ∧ b 1 ^ 8 + b 2 ^ 8 ≠ 0
      exact ⟨Ne.symm matrix_linear_le_lem_2040, fun h => polynomial_rings_le_lem_1078 (by linear_combination heq + h),
        fun h => core_arithmetic_le_lem_1400 (by linear_combination heq + h)⟩
    · show b 2 ^ 8 ≠ b 3 ^ 8 ∧ b 2 ^ 8 ≠ b 0 ^ 8 ∧ b 2 ^ 8 + b 1 ^ 8 ≠ 0
      exact ⟨fun h => matrix_linear_le_lem_2040 (by linear_combination heq + h), Ne.symm polynomial_rings_le_lem_1078,
        fun h => core_arithmetic_le_lem_1400 (by linear_combination heq + h)⟩
    · show b 3 ^ 8 ≠ b 2 ^ 8 ∧ b 3 ^ 8 ≠ b 1 ^ 8 ∧ b 3 ^ 8 + b 0 ^ 8 ≠ 0
      exact ⟨fun h => matrix_linear_le_lem_2040 (by linear_combination heq - h),
        fun h => polynomial_rings_le_lem_1078 (by linear_combination heq - h), fun h => core_arithmetic_le_lem_1400 (by linear_combination h)⟩
  · rw [artin_galois_eq_lem_2162]
    exact h_cont_hyp_126 _ _ fun h => hij ((artinGaloisDef_1092 k).injective h)

theorem artin_galois_eq_lem_2164 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hg : IsArtinGaloisPropPred30 D w δ b) (k : Fin 4) :
    IsArtinGaloisPropPred30 D w δ (coreArithmeticDef_182 k b) ∧ norm_le_lem w (coreArithmeticDef_182 k b) = norm_le_lem w b ∧
      tensor_liouville_eq_lem D w (coreArithmeticDef_182 k b) = tensor_liouville_eq_lem D w b ∧ polynomial_rings_eq_lem_2 D w (coreArithmeticDef_182 k b) = polynomial_rings_eq_lem_2 D w b := by
  obtain ⟨hs, hu, hnb, hnn, hjm⟩ := hg
  have hA := artin_galois_eq_lem_2326 w b k
  have hep := artin_galois_eq_lem_9876 D w b k
  have hN := artin_galois_eq_lem_5560 D w b k
  refine ⟨⟨artin_galois_prop_lem_1958 D b hs k, fun i => ?_, ?_, ?_, ?_⟩, hA, hep, hN⟩
  · rw [hA, artin_galois_eq_lem_2162]
    exact hu _
  · rw [artin_galois_eq_lem_7632 w b hs.eq k]
    exact hnb
  · rw [hN, hep]
    exact hnn
  · rw [artin_galois_eq_lem_4250, hep]
    exact hjm

theorem artin_galois_eq_lem_9756 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hc : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))
    (E : F)
    (hE : E = b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) :
    (-b 2 ^ 7) * polynomial_rings_eq_lem D δ b 0 = b 0 ^ 7 * polynomial_rings_eq_lem D δ b 2 - 4 * E * mvpoly_poly_coeff_ne_zero_lem D b 1 3 ∧
      -((-b 2 ^ 7) * polynomial_rings_eq_lem D δ b 1) = (-b 1 ^ 7) * polynomial_rings_eq_lem D δ b 2 + 4 * E * mvpoly_poly_coeff_ne_zero_lem D b 0 3 ∧
      -((-b 2 ^ 7) * polynomial_rings_eq_lem D δ b 3) = b 3 ^ 7 * polynomial_rings_eq_lem D δ b 2 - 4 * E * mvpoly_poly_coeff_ne_zero_lem D b 0 1 := by
  subst hE
  simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Matrix.of_apply, Function.comp]
  simp [Fin.succAbove, Fin.lt_def]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-4 * (D (b 1) * δ (b 3) - D (b 3) * δ (b 1))) * hb +
      (4 * (b 1 * δ (b 3) - b 3 * δ (b 1))) * hc
  · linear_combination (4 * (D (b 0) * δ (b 3) - D (b 3) * δ (b 0))) * hb +
      (-4 * (b 0 * δ (b 3) - b 3 * δ (b 0))) * hc
  · linear_combination (-4 * (D (b 0) * δ (b 1) - D (b 1) * δ (b 0))) * hb +
      (4 * (b 0 * δ (b 1) - b 1 * δ (b 0))) * hc

theorem artin_galois_le_lem_1920 {F : Type} [Field F] (w : Valuation F Γ) (x c : F) (R : Γ)
    (hc : w c ≤ w 2 * R) (he : w (x * (x + c)) ≤ w 4 * R ^ 2) : w x ≤ w 2 * R := by
  by_contra h
  replace h := lt_of_not_ge h
  have h1 : w (x + c) = w x := Valuation.map_add_eq_of_lt_left w (lt_of_le_of_lt hc h)
  have h4 : w (4 : F) * R ^ 2 = (w 2 * R) ^ 2 := by
    rw [mul_pow, ← map_pow]; norm_num
  rw [map_mul, h1, h4, ← pow_two] at he
  exact absurd he (not_le.mpr (pow_lt_pow_left₀ h zero_le two_ne_zero))

theorem artin_galois_eq_lem_1992 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (hs : CoreArithmeticOneNs D b) (hem : IsCoreArithmeticEqPred w b < 1) :
    w (b 2) = norm_le_lem w b := by
  have val_fld_4070 : norm_le_lem w b ≠ 0 := artin_galois_ne_zero_lem_680 w b (hs.ne 0)
  have hle : ∀ i, w (b i) ≤ norm_le_lem w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have matrix_linear_le_lem_662 : max (w (b 0)) (w (b 1)) < norm_le_lem w b := by
    unfold IsCoreArithmeticEqPred at hem
    rwa [div_lt_one₀ (zero_lt_iff.mpr val_fld_4070)] at hem
  by_contra h2
  have h2' : w (b 2) < norm_le_lem w b := lt_of_le_of_ne (hle 2) h2
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun i => w (b i)
  have hi' : norm_le_lem w b = w (b i) := hi
  have h3 : w (b 3) = norm_le_lem w b := by
    fin_cases i
    · exact absurd (hi' ▸ le_max_left _ _ : norm_le_lem w b ≤ _) (not_le.mpr matrix_linear_le_lem_662)
    · exact absurd (hi' ▸ le_max_right _ _ : norm_le_lem w b ≤ _) (not_le.mpr matrix_linear_le_lem_662)
    · exact absurd hi'.symm (ne_of_lt h2')
    · exact hi'.symm
  have heq : b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8 := by linear_combination hs.eq
  have hlt : ∀ j, w (b j) < norm_le_lem w b → w (b j ^ 8) < norm_le_lem w b ^ 8 := fun j hj => by
    rw [map_pow]; exact pow_lt_pow_left₀ hj zero_le (by norm_num)
  have hA : w (b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8) < norm_le_lem w b ^ 8 :=
    lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add w _ _)
      (max_lt (hlt 1 (lt_of_le_of_lt (le_max_right _ _) matrix_linear_le_lem_662)) (hlt 2 h2')))
      (hlt 0 (lt_of_le_of_lt (le_max_left _ _) matrix_linear_le_lem_662)))
  rw [← heq, map_pow, h3] at hA
  exact lt_irrefl _ hA

theorem artin_galois_le_lem_3762 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : CoreArithmeticOneNs D b) (h_le_hyp_13234 : IsMatrixLinearPropPred40 D w δ b) :
    w (artinGaloisDef_44 b) ≤ w 4 * norm_le_lem w b ^ 8 := by
  have hp : mvpoly_poly_coeff_ne_zero_lem D b 0 1 ≠ 0 := hs.core_arithmetic_exists_lem_1016 0 1 (by decide)
  have val_fld_4070 : norm_le_lem w b ≠ 0 := artin_galois_ne_zero_lem_680 w b (hs.ne 0)
  have prop_fld_1538 : IsCoreArithmeticEqPred w b ≠ 0 := artin_galois_ne_zero_lem_868 w b (hs.ne 0)
  have val_fld_2864 : tensor_liouville_eq_lem D w b ≠ 0 := artin_galois_ne_zero_lem_224 D w b (hs.ne 0) hp
  have hM1 : IsCoreArithmeticEqPred w b ≤ 1 := artin_galois_le_lem_1244 w b
  have hpos : coreArithmeticDef D w b ≤ (w 2 * (IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) ^ 2) ^ 2 :=
    le_trans (le_max_of_le_left (le_max_right _ _)) h_le_hyp_13234
  have hnb : absDef w b ≤ w 4 * IsCoreArithmeticEqPred w b ^ 8 := by
    by_contra hc
    replace hc := lt_of_not_ge hc
    have h_ne_zero_hyp_1982 : absDef w b ≠ 0 := ne_zero_of_lt hc
    unfold coreArithmeticDef at hpos
    rw [max_eq_left (le_of_lt hc)] at hpos
    have hd : 0 < IsCoreArithmeticEqPred w b ^ 4 * absDef w b :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ prop_fld_1538) h_ne_zero_hyp_1982)
    rw [div_le_iff₀ hd] at hpos
    have e1 : tensor_liouville_eq_lem D w b ^ 4 * absDef w b ^ 2 = absDef w b * (tensor_liouville_eq_lem D w b ^ 4 * absDef w b) := by
      rw [pow_two]; ac_rfl
    have e2 : (w 2 * (IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) ^ 2) ^ 2 * (IsCoreArithmeticEqPred w b ^ 4 * absDef w b) =
        (w 4 * IsCoreArithmeticEqPred w b ^ 8) * (tensor_liouville_eq_lem D w b ^ 4 * absDef w b) := by
      have : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
      rw [this]
      simp only [mul_pow, ← pow_mul]
      rw [show IsCoreArithmeticEqPred w b ^ 8 = IsCoreArithmeticEqPred w b ^ 4 * IsCoreArithmeticEqPred w b ^ 4 by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [e1, e2] at hpos
    have hq : 0 < tensor_liouville_eq_lem D w b ^ 4 * absDef w b :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ val_fld_2864) h_ne_zero_hyp_1982)
    exact absurd ((mul_le_mul_iff_left₀ hq).mp hpos) (not_le.mpr hc)
  have h_lt_hyp_2200 : absDef w b ≤ w 4 :=
    le_trans hnb (mul_le_of_le_one_right' (pow_le_one₀ zero_le hM1))
  unfold absDef at h_lt_hyp_2200
  rwa [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ val_fld_4070))] at h_lt_hyp_2200

theorem artin_galois_le_lem_912 {F : Type} [Field F] (w : Valuation F Γ) (N T : Γ) (m log_sum_prod_exists_lem u v e p : F)
    (hN : N ≠ 0) (h2 : w 2 < 1) (hu : w u = N ^ 7) (core_arithmetic_eq_lem_15176 : w v ≤ N ^ 7) (matrix_linear_eq_zero_lem_508 : w log_sum_prod_exists_lem ≤ T * N ^ 3)
    (he : w e ≤ w 2 * N ^ 8) (hp : w p ≤ T * N ^ 2)
    (h : w (u * m) ≤ max (w (v * log_sum_prod_exists_lem)) (w (e * p))) : w m ≤ T * N ^ 3 := by
  rw [map_mul, map_mul, map_mul, hu] at h
  have h1 : w v * w log_sum_prod_exists_lem ≤ N ^ 7 * (T * N ^ 3) := mul_le_mul' core_arithmetic_eq_lem_15176 matrix_linear_eq_zero_lem_508
  have h3 : w e * w p ≤ N ^ 7 * (T * N ^ 3) :=
    calc w e * w p ≤ (w 2 * N ^ 8) * (T * N ^ 2) := mul_le_mul' he hp
      _ ≤ N ^ 8 * (T * N ^ 2) := mul_le_mul' (mul_le_of_le_one_left' h2.le) le_rfl
      _ = N ^ 7 * (T * N ^ 3) := by
        rw [show N ^ 8 = N ^ 7 * N by rw [pow_succ], show N ^ 3 = N ^ 2 * N by rw [pow_succ]]
        ac_rfl
  exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 7 hN))).mp
    (le_trans h (max_le h1 h3))

theorem artin_galois_le_lem_3706 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (matrix_linear_eq_lem_1488 : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0) (hs : CoreArithmeticOneNs D b)
    (hem : IsCoreArithmeticEqPred w b < 1) (hpn : suppCoeffSumDef_2 D w b < IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b)
    (hmn : mvpolyPolySumDef_62 D w δ b 2 ≤ IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) (h_le_hyp_13234 : IsMatrixLinearPropPred40 D w δ b) :
    matrix_linear_ne_zero_lem_760 D w δ b ≤ tensor_liouville_eq_lem D w b := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have val_fld_4070 : norm_le_lem w b ≠ 0 := artin_galois_ne_zero_lem_680 w b (hs.ne 0)
  have prop_fld_854 : 0 < norm_le_lem w b ^ 3 := zero_lt_iff.mpr (pow_ne_zero 3 val_fld_4070)
  have hle : ∀ i, w (b i) ≤ norm_le_lem w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hb2 : w (b 2) = norm_le_lem w b := artin_galois_eq_lem_1992 w b hs hem
  have hbe := artin_galois_le_lem_3762 w δ b hs h_le_hyp_13234
  have hsq : ∀ i, w (2 * b i ^ 4) ≤ w 2 * norm_le_lem w b ^ 4 := fun i => by
    rw [map_mul, map_pow]; exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (hle i) 4)
  have h_dvd_hyp_98 : w 4 * (norm_le_lem w b ^ 4) ^ 2 = w 4 * norm_le_lem w b ^ 8 := by rw [← pow_mul]
  have hy : w (b 0 ^ 4 - b 1 ^ 4) ≤ w 2 * norm_le_lem w b ^ 4 :=
    artin_galois_le_lem_1920 w _ (2 * b 1 ^ 4) _ (hsq 1) (by
      rw [h_dvd_hyp_98, show (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 1 ^ 4 + 2 * b 1 ^ 4) = artinGaloisDef_44 b by
        unfold artinGaloisDef_44; ring]
      exact hbe)
  have hz : w (b 2 ^ 4 - b 3 ^ 4) ≤ w 2 * norm_le_lem w b ^ 4 :=
    artin_galois_le_lem_1920 w _ (2 * b 3 ^ 4) _ (hsq 3) (by
      rw [h_dvd_hyp_98, show (b 2 ^ 4 - b 3 ^ 4) * (b 2 ^ 4 - b 3 ^ 4 + 2 * b 3 ^ 4) = artinGaloisDef_44 b by
        unfold artinGaloisDef_44; linear_combination (-1 : F) * hs.eq]
      exact hbe)
  have hQ : w (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ≤ w 2 * norm_le_lem w b ^ 4 := by
    rw [show b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 = (b 0 ^ 4 - b 1 ^ 4) - (b 2 ^ 4 - b 3 ^ 4) by
      ring]
    exact le_trans (Valuation.map_sub w _ _) (max_le hy hz)
  have core_arithmetic_exists_lem_718 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have h_le_hyp_5894 : w ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ w 2 * norm_le_lem w b ^ 8 := by
    rw [map_div₀, map_pow, div_le_iff₀ (zero_lt_iff.mpr core_arithmetic_exists_lem_718)]
    calc _ ≤ (w 2 * norm_le_lem w b ^ 4) ^ 2 := pow_le_pow_left₀ zero_le hQ 2
      _ = w 2 * norm_le_lem w b ^ 8 * w 2 := by
        rw [show norm_le_lem w b ^ 8 = (norm_le_lem w b ^ 4) ^ 2 by rw [← pow_mul], mul_pow, pow_two, pow_two]
        ac_rfl
  have core_arithmetic_eq_lem_21646 := (hR K F w δ h2 hap).1 b hs.eq
  have h_lt_hyp_714 : w (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2))) ≤ w 2 * norm_le_lem w b ^ 8 := by
    rw [← add_sub_cancel_right (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2))) ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2)]
    exact le_trans (Valuation.map_sub w _ _) (max_le core_arithmetic_eq_lem_21646 h_le_hyp_5894)
  have hc : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have hd := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub] at hd
    linear_combination (1 / 8 : F) * hd
  obtain ⟨c0, c1, matrix_linear_eq_lem_12938⟩ := artin_galois_eq_lem_9756 D δ b hs.eq hc _ rfl
  have hP : ∀ k l, w (mvpoly_poly_coeff_ne_zero_lem D b k l) ≤ tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 2 := fun k l => by
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
      (Finset.mem_univ (k, l))
    unfold tensor_liouville_eq_lem; rw [div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070)]; exact this
  have matrix_linear_eq_zero_lem_508 : w (polynomial_rings_eq_lem D δ b 2) ≤ tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 3 := by
    have := le_trans hmn (mul_le_of_le_one_left' (artin_galois_le_lem_1244 w b))
    unfold mvpolyPolySumDef_62 at this; rwa [div_le_iff₀ prop_fld_854] at this
  have hu : w (-b 2 ^ 7) = norm_le_lem w b ^ 7 := by rw [Valuation.map_neg, map_pow, hb2]
  have core_arithmetic_eq_lem_15176 : ∀ i, w (b i ^ 7) ≤ norm_le_lem w b ^ 7 := fun i => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle i) 7
  have linear_recurrence_eq_lem_96 : w (polynomial_rings_eq_lem D δ b 0) ≤ tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 3 :=
    artin_galois_le_lem_912 w _ _ _ _ _ _ _ _ val_fld_4070 h2 hu (core_arithmetic_eq_lem_15176 0) matrix_linear_eq_zero_lem_508 h_lt_hyp_714 (hP 1 3)
      (by rw [c0]; exact Valuation.map_sub w _ _)
  have f1 : w (polynomial_rings_eq_lem D δ b 1) ≤ tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 3 :=
    artin_galois_le_lem_912 w _ _ _ _ _ _ _ _ val_fld_4070 h2 hu (by rw [Valuation.map_neg]; exact core_arithmetic_eq_lem_15176 1) matrix_linear_eq_zero_lem_508
      h_lt_hyp_714 (hP 0 3) (by rw [← Valuation.map_neg w (-b 2 ^ 7 * polynomial_rings_eq_lem D δ b 1), c1]
                                exact Valuation.map_add w _ _)
  have linear_recurrence_eq_lem_228 : w (polynomial_rings_eq_lem D δ b 3) ≤ tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 3 :=
    artin_galois_le_lem_912 w _ _ _ _ _ _ _ _ val_fld_4070 h2 hu (core_arithmetic_eq_lem_15176 3) matrix_linear_eq_zero_lem_508 h_lt_hyp_714 (hP 0 1)
      (by rw [← Valuation.map_neg w (-b 2 ^ 7 * polynomial_rings_eq_lem D δ b 3), matrix_linear_eq_lem_12938]; exact Valuation.map_sub w _ _)
  have h_le_hyp_3750 : ∀ j, mvpolyPolySumDef_62 D w δ b j ≤ tensor_liouville_eq_lem D w b := by
    intro j
    have hj : w (polynomial_rings_eq_lem D δ b j) ≤ tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 3 := by
      fin_cases j
      · exact linear_recurrence_eq_lem_96
      · exact f1
      · exact matrix_linear_eq_zero_lem_508
      · exact linear_recurrence_eq_lem_228
    unfold mvpolyPolySumDef_62; rw [div_le_iff₀ prop_fld_854]; exact hj
  exact Finset.sup_le fun j _ => h_le_hyp_3750 j

theorem artin_galois_eq_lem_5288 {F : Type} [Field F] (w : Valuation F Γ) (y e : F) {c : Γ}
    (he : w e ≤ c) : max (w (y + e)) c = max (w y) c := by
  apply le_antisymm
  · exact max_le ((w.map_add y e).trans (max_le_max le_rfl he)) (le_max_right _ _)
  · refine max_le ?_ (le_max_right _ _)
    have h := w.map_sub (y + e) e
    rw [add_sub_cancel_right] at h
    exact h.trans (max_le_max le_rfl he)

theorem mono_eq_lem_16 (x y k : Γ) : max x y * k = max (x * k) (y * k) :=
  Monotone.map_max (f := fun z : Γ => z * k) fun _ _ h => mul_le_mul_left h k

theorem artin_galois_lt_lem_688 {x c : Γ} (hx : x < 1) (hc : c ≠ 0) : x * c < c := by
  by_contra h
  rw [not_lt] at h
  have h2 := mul_le_mul_left h c⁻¹
  rw [mul_inv_cancel_right₀ hc, mul_inv_cancel₀ hc] at h2
  exact absurd hx (not_lt.mpr h2)

theorem artin_galois_le_lem_690 {a x y : Γ} (ha : a ≠ 0) (h : a * x ≤ a * y) : x ≤ y := by
  have h2 := mul_le_mul_right h a⁻¹
  rwa [inv_mul_cancel_left₀ ha, inv_mul_cancel_left₀ ha] at h2

theorem artin_galois_le_lem_348 {F : Type} [Field F] (w : Valuation F Γ) {p q r X Y Z : F}
    {A B : Γ} (hp : w p ≠ 0) (h : p * X = q * Y + r * Z) (hq : w q * w Y ≤ w p * A)
    (hr : w r * w Z ≤ w p * B) : w X ≤ max A B := by
  refine artin_galois_le_lem_690 hp ?_
  rw [← map_mul, h, show w p * max A B = max (w p * A) (w p * B) from
    Monotone.map_max (f := fun z : Γ => w p * z) fun _ _ hz => mul_le_mul_right hz _]
  refine (w.map_add _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul]; exact hq
  · rw [map_mul]; exact hr

theorem artin_galois_eq_lem_1034 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (mvpoly_poly_coeff_ne_zero_lem D b j i) = w (mvpoly_poly_coeff_ne_zero_lem D b i j) := by
  have e : mvpoly_poly_coeff_ne_zero_lem D b j i = -mvpoly_poly_coeff_ne_zero_lem D b i j := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
  rw [e, Valuation.map_neg]

theorem artin_galois_eq_lem_3032 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) {E P N : Γ}
    (hN : N ≠ 0) (hE : E ≤ 1) (h2 : w (a 2) = N) (h3 : w (a 3) = N) (h0 : w (a 0) ≤ E * N)
    (hmi : w (polynomial_rings_eq_lem D δ a 2) ≤ w 2 * E * P * N ^ 3) (hbe : w (artinGaloisDef_44 a) ≤ w 2 * w 2 * E ^ 8 * N ^ 8)
    (h13 : w (mvpoly_poly_coeff_ne_zero_lem D a 1 3) = P * N ^ 2) :
    max (w (coreArithmeticDef_1270 D δ a) * N ^ 14) (w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13) =
      max (w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) * P * N ^ 11) (w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13) := by
  have hnum : w (coreArithmeticDef_1270 D δ a) * N ^ 14 = w (a 0 ^ 7 * polynomial_rings_eq_lem D δ a 2 ^ 2 +
      mvpoly_poly_coeff_ne_zero_lem D a 1 3 * (a 2 ^ 8 * a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 1 + artinGaloisDef_44 a * a 0 * mvpoly_poly_coeff_ne_zero_lem D a 1 3)) := by
    rw [coreArithmeticDef_1270, map_div₀, map_pow, h2, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have hsplit : a 0 ^ 7 * polynomial_rings_eq_lem D δ a 2 ^ 2 +
      mvpoly_poly_coeff_ne_zero_lem D a 1 3 * (a 2 ^ 8 * a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 1 + artinGaloisDef_44 a * a 0 * mvpoly_poly_coeff_ne_zero_lem D a 1 3) =
      mvpoly_poly_coeff_ne_zero_lem D a 1 3 * (a 2 ^ 8 * a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 1) +
        (a 0 ^ 7 * polynomial_rings_eq_lem D δ a 2 ^ 2 + artinGaloisDef_44 a * a 0 * mvpoly_poly_coeff_ne_zero_lem D a 1 3 ^ 2) := by ring
  have h_eq_hyp_1326 : w (mvpoly_poly_coeff_ne_zero_lem D a 1 3 * (a 2 ^ 8 * a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 1)) =
      w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) * P * N ^ 11 := by
    simp only [map_mul, map_pow, h13, h2, h3]
    simp only [mul_pow, pow_succ, pow_zero, one_mul]
    ac_rfl
  have h_eq_hyp_9408 : E ^ 9 ≤ E ^ 2 := pow_le_pow_right_of_le_one' hE (by norm_num)
  have h_step_hyp_2420 : w (a 0 ^ 7 * polynomial_rings_eq_lem D δ a 2 ^ 2) ≤ w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13 := by
    rw [map_mul, map_pow, map_pow]
    calc w (a 0) ^ 7 * w (polynomial_rings_eq_lem D δ a 2) ^ 2 ≤ (E * N) ^ 7 * (w 2 * E * P * N ^ 3) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' h0 7) (pow_le_pow_left' hmi 2)
      _ = w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 9 := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 2 := mul_le_mul_right h_eq_hyp_9408 _
      _ = _ := by simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
  have h_lt_hyp_302 : w (artinGaloisDef_44 a * a 0 * mvpoly_poly_coeff_ne_zero_lem D a 1 3 ^ 2) ≤ w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13 := by
    rw [map_mul, map_mul, map_pow, h13]
    calc w (artinGaloisDef_44 a) * w (a 0) * (P * N ^ 2) ^ 2 ≤
          w 2 * w 2 * E ^ 8 * N ^ 8 * (E * N) * (P * N ^ 2) ^ 2 :=
          mul_le_mul_left (mul_le_mul' hbe h0) _
      _ = w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 9 := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 2 := mul_le_mul_right h_eq_hyp_9408 _
      _ = _ := by simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
  rw [hnum, hsplit, artin_galois_eq_lem_5288 w _ _ ((w.map_add _ _).trans (max_le h_step_hyp_2420 h_lt_hyp_302)),
    h_eq_hyp_1326]

theorem artin_galois_prop_lem_1280 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (matrix_linear_eq_lem_1488 : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0) (hs : CoreArithmeticOneNs D b)
    (hem : IsCoreArithmeticEqPred w b < 1) (hpn : suppCoeffSumDef_2 D w b < IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b)
    (hmn : mvpolyPolySumDef_62 D w δ b 2 ≤ w 2 * IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) (hjm : matrix_linear_ne_zero_lem_760 D w δ b ≤ tensor_liouville_eq_lem D w b)
    (hnn : polynomial_rings_eq_lem_2 D w b ≤ w 2 * IsCoreArithmeticEqPred w b ^ 2 * tensor_liouville_eq_lem D w b) (hnb : absDef w b ≤ w 4 * IsCoreArithmeticEqPred w b ^ 8)
    (hb2 : w (b 2) = norm_le_lem w b) (h_mem_hyp_4052 : w (b 3) = norm_le_lem w b) (h_le_hyp_13234 : IsMatrixLinearPropPred40 D w δ b) :
    max (max (norm_le_lem w b * w (coreArithmeticDef_1270 D δ b)) (norm_le_lem w b * w (coreArithmeticDef_1270 D δ (coreArithmeticDef_182 1 b))))
        (w 4 * (IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) ^ 2) =
      max (polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b) (w 4 * (IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) ^ 2) := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have polynomial_rings_eq_lem_496 : b 0 ≠ 0 := hs.ne 0
  have hN : norm_le_lem w b ≠ 0 := artin_galois_ne_zero_lem_680 w b polynomial_rings_eq_lem_496
  have h_step_hyp_4904 : IsCoreArithmeticEqPred w b ≠ 0 := artin_galois_ne_zero_lem_868 w b polynomial_rings_eq_lem_496
  have h_step_hyp_21354 : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have hm : max (w (b 0)) (w (b 1)) = IsCoreArithmeticEqPred w b * norm_le_lem w b := by
    rw [IsCoreArithmeticEqPred, div_mul_cancel₀ _ hN]
  have ht : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) =
      tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 2 := by
    rw [tensor_liouville_eq_lem, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have h_step_hyp_26216 : max (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) = polynomial_rings_eq_lem_2 D w b * norm_le_lem w b ^ 2 := by
    rw [polynomial_rings_eq_lem_2, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have h_step_hyp_56372 : ∀ k, w (polynomial_rings_eq_lem D δ b k) = mvpolyPolySumDef_62 D w δ b k * norm_le_lem w b ^ 3 := fun k => by
    rw [mvpolyPolySumDef_62, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have h_step_hyp_7454 : w (artinGaloisDef_44 b) = absDef w b * norm_le_lem w b ^ 8 := by
    rw [absDef, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have h_le_hyp_3192 : ∀ k, mvpolyPolySumDef_62 D w δ b k ≤ tensor_liouville_eq_lem D w b := fun k =>
    (Finset.le_sup (f := mvpolyPolySumDef_62 D w δ b) (Finset.mem_univ k)).trans hjm
  refine mul_right_cancel₀ (pow_ne_zero 13 hN) ?_
  have h_le_hyp_2366 : ∀ x, norm_le_lem w b * x * norm_le_lem w b ^ 13 = x * norm_le_lem w b ^ 14 := fun x => by
    rw [show norm_le_lem w b ^ 14 = norm_le_lem w b ^ 13 * norm_le_lem w b from pow_succ _ _]; ac_rfl
  have mvpoly_poly_eq_lem_1066 : w 4 * (IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) ^ 2 * norm_le_lem w b ^ 13 =
      w 2 * w 2 * IsCoreArithmeticEqPred w b ^ 2 * tensor_liouville_eq_lem D w b ^ 2 * norm_le_lem w b ^ 13 := by
    rw [h_step_hyp_21354, mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
  have coreArithmeticDef_576 : polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 13 =
      max (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) * tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 11) (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) * tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 11) := by
    rw [show norm_le_lem w b ^ 13 = norm_le_lem w b ^ 2 * norm_le_lem w b ^ 11 by rw [← pow_add],
      show polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b * (norm_le_lem w b ^ 2 * norm_le_lem w b ^ 11) =
        polynomial_rings_eq_lem_2 D w b * norm_le_lem w b ^ 2 * tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 11 by ac_rfl,
      ← h_step_hyp_26216, mono_eq_lem_16, mono_eq_lem_16]
  rw [mono_eq_lem_16, mono_eq_lem_16, mono_eq_lem_16, h_le_hyp_2366, h_le_hyp_2366, mvpoly_poly_eq_lem_1066, coreArithmeticDef_576]
  clear h_le_hyp_2366 mvpoly_poly_eq_lem_1066 coreArithmeticDef_576 h_le_hyp_13234 hpn
  generalize norm_le_lem w b = N at *
  generalize IsCoreArithmeticEqPred w b = E at *
  generalize tensor_liouville_eq_lem D w b = P at *
  have hE : E ≤ 1 := hem.le
  have h_le_hyp_8370 : E * N ≠ 0 := mul_ne_zero h_step_hyp_4904 hN
  have matrix_linear_eq_lem_2540 := artin_galois_eq_lem_1034 D w b
  have matrix_linear_eq_lem_8968 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ P * N ^ 2 := fun i j =>
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
      (Finset.mem_univ (i, j))).trans ht.le
  have h_le_hyp_3482 : w (polynomial_rings_eq_lem D δ b 2) ≤ w 2 * E * P * N ^ 3 := by
    rw [h_step_hyp_56372]; exact mul_le_mul_left hmn _
  have h_step_hyp_61550 : ∀ k, w (polynomial_rings_eq_lem D δ b k) ≤ P * N ^ 3 := fun k => by
    rw [h_step_hyp_56372]; exact mul_le_mul_left (h_le_hyp_3192 k) _
  have h_step_hyp_18944 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ w 2 * E ^ 2 * P * N ^ 2 :=
    (le_max_left _ _).trans (h_step_hyp_26216.le.trans (mul_le_mul_left hnn _))
  have h_step_hyp_15068 : w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) ≤ w 2 * E ^ 2 * P * N ^ 2 :=
    (le_max_right _ _).trans (h_step_hyp_26216.le.trans (mul_le_mul_left hnn _))
  have hbe : w (artinGaloisDef_44 b) ≤ w 2 * w 2 * E ^ 8 * N ^ 8 := by
    rw [h_step_hyp_7454, ← h_step_hyp_21354]; exact mul_le_mul_left hnb _
  have hlt : w (artinGaloisDef_44 b) < (E * N) ^ 8 := by
    refine hbe.trans_lt ?_
    rw [show w 2 * w 2 * E ^ 8 * N ^ 8 = w 2 * w 2 * (E * N) ^ 8 by rw [mul_pow]; ac_rfl]
    exact artin_galois_lt_lem_688 (mul_lt_one' h2 h2) (pow_ne_zero 8 h_le_hyp_8370)
  have h_ne_zero_hyp_1932 : w (b 0) = w (b 1) := by
    by_contra coeff_ne_zero_of_val_lem
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with l | l
    · have e : w (artinGaloisDef_44 b) = w (b 1) ^ 8 := by
        rw [artinGaloisDef_44, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ l zero_le (by norm_num)
      rw [e, ← hm, max_eq_right l.le] at hlt
      exact lt_irrefl _ hlt
    · have e : w (artinGaloisDef_44 b) = w (b 0) ^ 8 := by
        rw [artinGaloisDef_44, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ l zero_le (by norm_num)
      rw [e, ← hm, max_eq_left l.le] at hlt
      exact lt_irrefl _ hlt
  have h_val_hyp_124 : w (b 0) = E * N := by rw [← hm, ← h_ne_zero_hyp_1932, max_self]
  have h_step_hyp_59598 : w (b 1) = E * N := by rw [← h_ne_zero_hyp_1932, h_val_hyp_124]
  have val_fld_2864 : P * N ^ 2 ≠ 0 := fun h0 =>
    ((Valuation.ne_zero_iff w).mpr (hs.core_arithmetic_exists_lem_1016 0 1 (by decide)))
      (le_antisymm ((matrix_linear_eq_lem_8968 0 1).trans h0.le) zero_le)
  have h_step_hyp_59844 : w 2 * E * P * N ^ 2 < P * N ^ 2 := by
    have := artin_galois_lt_lem_688 (mul_lt_one_of_lt_of_le h2 hE) val_fld_2864
    simpa only [mul_assoc] using this
  have val_fld_1674 : w 2 * E ^ 2 * P * N ^ 2 ≤ w 2 * E * P * N ^ 2 := by
    calc w 2 * E ^ 2 * P * N ^ 2 = w 2 * E * P * N ^ 2 * E := by rw [pow_two]; ac_rfl
      _ ≤ w 2 * E * P * N ^ 2 * 1 := mul_le_mul_right hE _
      _ = _ := mul_one _
  have h_step_hyp_35230 : N * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ E * N * (w 2 * E * P * N ^ 2) :=
    (mul_le_mul_right h_step_hyp_18944 N).trans (le_of_eq (by rw [pow_two]; ac_rfl))
  have h_le_hyp_7932 : E * N * w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) ≤ N * (w 2 * E * P * N ^ 2) := by
    calc E * N * w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) ≤ E * (N * (w 2 * E * P * N ^ 2)) := by
          rw [mul_assoc]; exact mul_le_mul_right (mul_le_mul_right (h_step_hyp_15068.trans val_fld_1674) _) _
      _ ≤ 1 * (N * (w 2 * E * P * N ^ 2)) := mul_le_mul_left hE _
      _ = _ := one_mul _
  have h_step_hyp_24310 : w (b 2) ≠ 0 := by rw [hb2]; exact hN
  have h_step_hyp_26822 : w (b 3) ≠ 0 := by rw [h_mem_hyp_4052]; exact hN
  have h_step_hyp_44518 : w (b 1) ≠ 0 := by rw [h_step_hyp_59598]; exact h_le_hyp_8370
  have h_step_hyp_9038 : w (b 0) ≠ 0 := by rw [h_val_hyp_124]; exact h_le_hyp_8370
  have h12 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 2) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) (w 2 * E * P * N ^ 2) :=
    artin_galois_le_lem_348 w h_step_hyp_26822 (q := b 2) (r := b 1) (Y := mvpoly_poly_coeff_ne_zero_lem D b 1 3) (Z := mvpoly_poly_coeff_ne_zero_lem D b 3 2)
      (by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring) (by rw [hb2, h_mem_hyp_4052]) (by rw [h_step_hyp_59598, h_mem_hyp_4052, matrix_linear_eq_lem_2540]; exact h_le_hyp_7932)
  have h_ne_hyp_266 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 2) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) (w 2 * E * P * N ^ 2) := by
    refine (artin_galois_le_lem_348 w h_step_hyp_44518 (q := b 2) (r := b 0) (Y := mvpoly_poly_coeff_ne_zero_lem D b 0 1)
      (Z := mvpoly_poly_coeff_ne_zero_lem D b 1 2) (A := w 2 * E * P * N ^ 2)
      (B := max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) (w 2 * E * P * N ^ 2)) (by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring)
      (by rw [hb2, h_step_hyp_59598]; exact h_step_hyp_35230)
      (by rw [h_val_hyp_124, h_step_hyp_59598]; exact mul_le_mul_right h12 _)).trans ?_
    exact max_le (le_max_right _ _) le_rfl
  have h_ne_zero_hyp_410 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 3) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) (w 2 * E * P * N ^ 2) := by
    refine (artin_galois_le_lem_348 w h_step_hyp_44518 (q := b 3) (r := b 0) (Y := mvpoly_poly_coeff_ne_zero_lem D b 0 1)
      (Z := mvpoly_poly_coeff_ne_zero_lem D b 1 3) (A := w 2 * E * P * N ^ 2) (B := w (mvpoly_poly_coeff_ne_zero_lem D b 1 3))
      (by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring) (by rw [h_mem_hyp_4052, h_step_hyp_59598]; exact h_step_hyp_35230)
      (by rw [h_val_hyp_124, h_step_hyp_59598])).trans ?_
    exact max_le (le_max_right _ _) (le_max_left _ _)
  have matrix_linear_le_lem_662 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) (w 2 * E * P * N ^ 2) :=
    le_max_of_le_right (h_step_hyp_18944.trans val_fld_1674)
  have h23 : w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) (w 2 * E * P * N ^ 2) :=
    le_max_of_le_right (h_step_hyp_15068.trans val_fld_1674)
  have h13 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) (w 2 * E * P * N ^ 2) := le_max_left _ _
  have hdiag : ∀ i, w (mvpoly_poly_coeff_ne_zero_lem D b i i) = 0 := fun i => by simp [mvpoly_poly_coeff_ne_zero_lem]
  have core_arithmetic_eq_lem_7230 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) (w 2 * E * P * N ^ 2) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
      first
      | exact matrix_linear_le_lem_662 | exact h23 | exact h13 | exact h_ne_zero_hyp_410 | exact h12 | exact h_ne_hyp_266
      | (rw [matrix_linear_eq_lem_2540]; first | exact matrix_linear_le_lem_662 | exact h23 | exact h13 | exact h_ne_zero_hyp_410 | exact h12 | exact h_ne_hyp_266)
      | (rw [hdiag]; exact zero_le)
  have h_le_hyp_6890 : P * N ^ 2 ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) (w 2 * E * P * N ^ 2) := by
    rw [← ht]; exact Finset.sup_le fun q _ => core_arithmetic_eq_lem_7230 q.1 q.2
  have h_step_hyp_18868 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) = P * N ^ 2 := by
    refine le_antisymm (matrix_linear_eq_lem_8968 1 3) ?_
    rcases le_max_iff.mp h_le_hyp_6890 with h | h
    · exact h
    · exact absurd (h_step_hyp_59844.trans_le h) (lt_irrefl _)
  have val_fld_5336 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 2) ≤ max (w 2 * E * P * N ^ 2) (w (mvpoly_poly_coeff_ne_zero_lem D b 0 2)) :=
    artin_galois_le_lem_348 w h_step_hyp_9038 (q := b 2) (r := b 1) (Y := mvpoly_poly_coeff_ne_zero_lem D b 1 0) (Z := mvpoly_poly_coeff_ne_zero_lem D b 0 2)
      (by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring) (by rw [hb2, h_val_hyp_124, matrix_linear_eq_lem_2540]; exact h_step_hyp_35230) (by rw [h_step_hyp_59598, h_val_hyp_124])
  have artin_galois_exists_lem_954 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) ≤ max (max (w 2 * E * P * N ^ 2) (w (mvpoly_poly_coeff_ne_zero_lem D b 0 2)))
      (w 2 * E * P * N ^ 2) :=
    artin_galois_le_lem_348 w h_step_hyp_24310 (q := b 3) (r := b 1) (Y := mvpoly_poly_coeff_ne_zero_lem D b 1 2) (Z := mvpoly_poly_coeff_ne_zero_lem D b 2 3)
      (by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring) (by rw [h_mem_hyp_4052, hb2]; exact mul_le_mul_right val_fld_5336 _)
      (by rw [h_step_hyp_59598, hb2]; exact h_le_hyp_7932)
  have h_step_hyp_47658 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 2) = P * N ^ 2 := by
    refine le_antisymm (matrix_linear_eq_lem_8968 0 2) ?_
    have hT : P * N ^ 2 ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 0 2)) (w 2 * E * P * N ^ 2) := by
      rw [← h_step_hyp_18868]
      exact artin_galois_exists_lem_954.trans (max_le (max_le (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
    rcases le_max_iff.mp hT with h | h
    · exact h
    · exact absurd (h_step_hyp_59844.trans_le h) (lt_irrefl _)
  have hmid : mvpoly_poly_coeff_ne_zero_lem D b 1 3 * polynomial_rings_eq_lem D δ b 3 = mvpoly_poly_coeff_ne_zero_lem D b 1 0 * polynomial_rings_eq_lem D δ b 0 + mvpoly_poly_coeff_ne_zero_lem D b 1 2 * polynomial_rings_eq_lem D δ b 2 := by
    simp only [mvpoly_poly_coeff_ne_zero_lem, polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  have h_step_hyp_46162 : w (polynomial_rings_eq_lem D δ b 3) ≤ w 2 * E * P * N ^ 3 := by
    have hq : w (mvpoly_poly_coeff_ne_zero_lem D b 1 0) * w (polynomial_rings_eq_lem D δ b 0) ≤ w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) * (w 2 * E * P * N ^ 3) := by
      rw [matrix_linear_eq_lem_2540, h_step_hyp_18868]
      calc w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) * w (polynomial_rings_eq_lem D δ b 0) ≤ w 2 * E ^ 2 * P * N ^ 2 * (P * N ^ 3) :=
            mul_le_mul' h_step_hyp_18944 (h_step_hyp_61550 0)
        _ = P * N ^ 2 * (w 2 * E * P * N ^ 3) * E := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ P * N ^ 2 * (w 2 * E * P * N ^ 3) * 1 := mul_le_mul_right hE _
        _ = _ := mul_one _
    have hr : w (mvpoly_poly_coeff_ne_zero_lem D b 1 2) * w (polynomial_rings_eq_lem D δ b 2) ≤ w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) * (w 2 * E * P * N ^ 3) := by
      rw [h_step_hyp_18868]; exact mul_le_mul' (matrix_linear_eq_lem_8968 1 2) h_le_hyp_3482
    have := artin_galois_le_lem_348 w (by rw [h_step_hyp_18868]; exact val_fld_2864) hmid hq hr
    rwa [max_self] at this
  have hkmi : polynomial_rings_eq_lem D δ (coreArithmeticDef_182 1 b) 2 = -polynomial_rings_eq_lem D δ b 3 := by
    simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, coreArithmeticDef_182, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  have h_step_hyp_60270 : artinGaloisDef_44 (coreArithmeticDef_182 1 b) = -artinGaloisDef_44 b := by
    simp only [artinGaloisDef_44]
    show b 1 ^ 8 - b 0 ^ 8 = -(b 0 ^ 8 - b 1 ^ 8)
    ring
  have h_step_hyp_22094 : mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 1 b) 1 3 = mvpoly_poly_coeff_ne_zero_lem D b 0 2 := by simp only [mvpoly_poly_coeff_ne_zero_lem]; rfl
  have h_step_hyp_47894 : mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 1 b) 0 1 = mvpoly_poly_coeff_ne_zero_lem D b 1 0 := by simp only [mvpoly_poly_coeff_ne_zero_lem]; rfl
  have hA := artin_galois_eq_lem_3032 D w δ b hN hE hb2 h_mem_hyp_4052 h_val_hyp_124.le h_le_hyp_3482 hbe h_step_hyp_18868
  have hB := artin_galois_eq_lem_3032 D w δ (coreArithmeticDef_182 1 b) hN hE (h_mem_hyp_4052 : w (coreArithmeticDef_182 1 b 2) = N)
    (hb2 : w (coreArithmeticDef_182 1 b 3) = N) (h_step_hyp_59598.le : w (coreArithmeticDef_182 1 b 0) ≤ E * N)
    (by rw [hkmi, Valuation.map_neg]; exact h_step_hyp_46162) (by rw [h_step_hyp_60270, Valuation.map_neg]; exact hbe)
    (by rw [h_step_hyp_22094]; exact h_step_hyp_47658)
  rw [h_step_hyp_47894, matrix_linear_eq_lem_2540] at hB
  have hd : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h_dvd_hyp_98 := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      show (8 - 1 : ℕ) = 7 from rfl] at h_dvd_hyp_98
    have h_ne_zero_hyp_1418 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_ne_zero_hyp_1418
    linear_combination h_dvd_hyp_98
  have coreArithmeticDef_2274 : b 2 ^ 8 * b 0 * b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 =
      b 0 ^ 8 * b 2 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 + artinGaloisDef_44 b * b 0 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 := by
    simp only [artinGaloisDef_44, mvpoly_poly_coeff_ne_zero_lem]
    linear_combination (b 0 * b 1 * b 2 * b 3) * hd - (b 0 * b 1 * b 2 * D (b 3)) * hs.eq
  have hz : w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) (w 2 * w 2 * E ^ 2 * P * N ^ 2) := by
    have hpz : w (b 2 ^ 8 * b 0 * b 1) ≠ 0 := by
      simp only [map_mul, map_pow]
      rw [hb2, h_val_hyp_124, h_step_hyp_59598]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hN) h_le_hyp_8370) h_le_hyp_8370
    refine artin_galois_le_lem_348 w hpz coreArithmeticDef_2274 ?_ ?_
    · simp only [map_mul, map_pow]
      rw [h_val_hyp_124, h_step_hyp_59598, hb2, h_mem_hyp_4052]
      refine mul_le_mul_left ?_ _
      calc (E * N) ^ 8 * N * N = N ^ 8 * (E * N) * (E * N) * E ^ 6 := by
            simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 8 * (E * N) * (E * N) * 1 := mul_le_mul_right (pow_le_one' hE 6) _
        _ = _ := mul_one _
    · simp only [map_mul, map_pow]
      rw [h_val_hyp_124, hb2, h_step_hyp_59598, h_step_hyp_18868]
      calc w (artinGaloisDef_44 b) * (E * N) * N * (P * N ^ 2) ≤
            w 2 * w 2 * E ^ 8 * N ^ 8 * (E * N) * N * (P * N ^ 2) :=
            mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hbe _) _) _
        _ = N ^ 8 * (E * N) * (E * N) * (w 2 * w 2 * E ^ 2 * P * N ^ 2) * E ^ 5 := by
            simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 8 * (E * N) * (E * N) * (w 2 * w 2 * E ^ 2 * P * N ^ 2) * 1 :=
            mul_le_mul_right (pow_le_one' hE 5) _
        _ = _ := mul_one _
  have IsConvexMeasureExistsPred82 : w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) * P * N ^ 11 ≤
      max (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) * P * N ^ 11) (w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13) := by
    refine (mul_le_mul_left (mul_le_mul_left hz _) _).trans (le_of_eq ?_)
    rw [mono_eq_lem_16, mono_eq_lem_16]
    congr 1
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hdist : ∀ x y z : Γ, max (max x y) z = max (max x z) (max y z) := fun x y z =>
    le_antisymm
      (max_le (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _)))
        (le_max_of_le_left (le_max_right _ _)))
      (max_le (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_right _ _))
        (max_le (le_max_of_le_left (le_max_right _ _)) (le_max_right _ _)))
  rw [hdist, hA, hB, max_self]
  apply le_antisymm
  · exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_right _ _)
  · exact max_le (max_le (le_max_left _ _) IsConvexMeasureExistsPred82) (le_max_right _ _)

theorem artin_galois_le_lem_3662 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {Z : Γ}
    (hx : w x ≤ Z) (hy : w y ≤ Z) : w (x + y) ≤ Z :=
  (Valuation.map_add w x y).trans (max_le hx hy)

theorem artin_galois_le_lem_1110 {F : Type} [Field F] (w : Valuation F Γ) {x c : F} {B : Γ}
    (hc : w c ≤ B) (he : w (x * (x + 2 * c)) ≤ w 4 * B ^ 2) : w x ≤ w 2 * B := by
  by_contra h
  rw [not_le] at h
  have h_step_hyp_60864 : w (2 * c) < w x := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul' le_rfl hc) h
  have hy : w (x + 2 * c) = w x := Valuation.map_add_eq_of_lt_left w h_step_hyp_60864
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  rw [map_mul, hy, h4, ← mul_pow, ← sq] at he
  exact absurd he (not_le.mpr (pow_lt_pow_left₀ h zero_le (by norm_num)))

theorem artin_galois_le_lem_3022 {A N Y : Γ} (n : ℕ) (hA : A ≠ 0) (h : N ≤ Y * A ^ n) :
    A * (N / A ^ (n + 1)) ≤ Y := by
  have hp : (0 : Γ) < A ^ (n + 1) := pow_pos (zero_lt_iff.mpr hA) _
  rw [← mul_div_assoc, div_le_iff₀ hp, pow_succ, mul_comm A N, ← mul_assoc]
  exact mul_le_mul' h le_rfl

theorem artin_galois_le_lem_2272 {x y c : Γ} (hc : c ≠ 0) (h : c * x ≤ c * y) : x ≤ y := by
  have := mul_le_mul' (le_refl c⁻¹) h
  rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, one_mul] at this

theorem artin_galois_lt_lem_32 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (polynomial_rings_eq_lem_496 : b 0 ≠ 0) (h : IsCoreArithmeticEqPred w b < 1) : w (b 0) < norm_le_lem w b ∧ w (b 1) < norm_le_lem w b := by
  have hle : ∀ i, w (b i) ≤ norm_le_lem w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hn : norm_le_lem w b ≠ 0 := artin_galois_ne_zero_lem_680 w b polynomial_rings_eq_lem_496
  constructor
  · refine lt_of_le_of_ne (hle 0) fun e => ?_
    have : IsCoreArithmeticEqPred w b = 1 := by
      unfold IsCoreArithmeticEqPred; rw [max_eq_left ((hle 1).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)
  · refine lt_of_le_of_ne (hle 1) fun e => ?_
    have : IsCoreArithmeticEqPred w b = 1 := by
      unfold IsCoreArithmeticEqPred; rw [max_eq_right ((hle 0).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)

theorem artin_galois_le_lem_3402 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (b : Fin 4 → F) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hs : CoreArithmeticOneNs D b)
    (hpn : suppCoeffSumDef_2 D w b < IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) (hmn : mvpolyPolySumDef_62 D w δ b 2 ≤ w 2 * IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b)
    (hnb : absDef w b ≤ w 4 * IsCoreArithmeticEqPred w b ^ 8) (hb2 : w (b 2) = norm_le_lem w b) (h_mem_hyp_4052 : w (b 3) = norm_le_lem w b) :
    w (polynomial_rings_eq_lem D δ b 3) ≤ w 2 * IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 3 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hA : norm_le_lem w b ≠ 0 := artin_galois_ne_zero_lem_680 w b (hs.ne 0)
  have hp : ∀ n : ℕ, (0 : Γ) < norm_le_lem w b ^ n := fun n => pow_pos (zero_lt_iff.mpr hA) n
  have hle : ∀ i, w (b i) ≤ norm_le_lem w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h_step_hyp_18046 := artin_galois_le_lem_1244 w b
  have h_le_hyp_11598 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have hbe : w (artinGaloisDef_44 b) ≤ w 4 * norm_le_lem w b ^ 8 := by
    have h := hnb
    unfold absDef at h
    refine ((div_le_iff₀ (hp 8)).mp h).trans (mul_le_mul' ?_ le_rfl)
    exact mul_le_of_le_one_right' (pow_le_one' h_step_hyp_18046 8)
  have matrix_linear_eq_lem_8968 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 2 := by
    have h := hpn.le
    unfold suppCoeffSumDef_2 at h
    exact (div_le_iff₀ (hp 2)).mp h
  have matrix_linear_eq_zero_lem_508 : w (polynomial_rings_eq_lem D δ b 2) ≤ w 2 * IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 3 := by
    have h := hmn
    unfold mvpolyPolySumDef_62 at h
    exact (div_le_iff₀ (hp 3)).mp h
  have hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    norm_num at h
    linear_combination h / 8
  have coreArithmeticDef_2274 : b 2 ^ 7 * polynomial_rings_eq_lem D δ b 3 = b 3 ^ 7 * polynomial_rings_eq_lem D δ b 2 -
      4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) *
        mvpoly_poly_coeff_ne_zero_lem D b 0 1 := by
    simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, mvpoly_poly_coeff_ne_zero_lem, Fin.succAbove, Matrix.of_apply,
      Function.comp_apply]
    simp
    linear_combination (4 * (δ (b 0) * D (b 1) - δ (b 1) * D (b 0))) * hs.eq +
      (4 * (b 0 * δ (b 1) - b 1 * δ (b 0))) * hD
  have hI := (hR K F w δ h2 hap).1 b hs.eq
  have hB : ∀ i, w (b i ^ 4) ≤ norm_le_lem w b ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 4
  have h_step_hyp_10574 : w 4 * norm_le_lem w b ^ 8 = w 4 * (norm_le_lem w b ^ 4) ^ 2 := by rw [← pow_mul]
  have e1 : w (b 0 ^ 4 - b 1 ^ 4) ≤ w 2 * norm_le_lem w b ^ 4 := by
    refine artin_galois_le_lem_1110 w (hB 1) ?_
    have e : (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 1 ^ 4 + 2 * b 1 ^ 4) = artinGaloisDef_44 b := by
      unfold artinGaloisDef_44; ring
    rw [e, ← h_step_hyp_10574]; exact hbe
  have e2 : w (b 3 ^ 4 - b 2 ^ 4) ≤ w 2 * norm_le_lem w b ^ 4 := by
    refine artin_galois_le_lem_1110 w (hB 2) ?_
    have e : (b 3 ^ 4 - b 2 ^ 4) * (b 3 ^ 4 - b 2 ^ 4 + 2 * b 2 ^ 4) = -artinGaloisDef_44 b := by
      unfold artinGaloisDef_44; linear_combination hs.eq
    rw [e, Valuation.map_neg, ← h_step_hyp_10574]; exact hbe
  have h_le_hyp_1842 : w (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ≤ w 2 * norm_le_lem w b ^ 4 := by
    have e : b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 =
        (b 0 ^ 4 - b 1 ^ 4) + (b 3 ^ 4 - b 2 ^ 4) := by ring
    rw [e]; exact artin_galois_le_lem_3662 w e1 e2
  have hsq : w ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ w 2 * norm_le_lem w b ^ 8 := by
    rw [map_div₀, map_pow, div_le_iff₀ (zero_lt_iff.mpr h_le_hyp_11598)]
    calc _ ≤ (w 2 * norm_le_lem w b ^ 4) ^ 2 := pow_le_pow_left' h_le_hyp_1842 2
      _ = w 2 * norm_le_lem w b ^ 8 * w 2 := by
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have h_le_hyp_3848 : w (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2))) ≤ w 2 * norm_le_lem w b ^ 8 := by
    rw [← add_sub_cancel_right (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) -
      b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2))) ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2)]
    exact (Valuation.map_sub w _ _).trans (max_le hI hsq)
  have h_step_hyp_30816 : w (b 2 ^ 7) = norm_le_lem w b ^ 7 := by rw [map_pow, hb2]
  apply artin_galois_le_lem_2272 (pow_ne_zero 7 hA)
  rw [← h_step_hyp_30816, ← map_mul, coreArithmeticDef_2274]
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_pow, h_mem_hyp_4052, h_step_hyp_30816]
    exact mul_le_mul' le_rfl matrix_linear_eq_zero_lem_508
  · rw [map_mul, h_step_hyp_30816]
    calc _ ≤ w 2 * norm_le_lem w b ^ 8 * (IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 2) := mul_le_mul' h_le_hyp_3848 matrix_linear_eq_lem_8968
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem artin_galois_prop_lem_712 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (matrix_linear_eq_lem_1488 : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0) (hs : CoreArithmeticOneNs D b)
    (hem : IsCoreArithmeticEqPred w b < 1) (hpn : suppCoeffSumDef_2 D w b < IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b)
    (hmn : mvpolyPolySumDef_62 D w δ b 2 ≤ w 2 * IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) (hjm : matrix_linear_ne_zero_lem_760 D w δ b ≤ tensor_liouville_eq_lem D w b)
    (hnn : polynomial_rings_eq_lem_2 D w b ≤ w 2 * IsCoreArithmeticEqPred w b ^ 2 * tensor_liouville_eq_lem D w b) (hnb : absDef w b ≤ w 4 * IsCoreArithmeticEqPred w b ^ 8)
    (hb2 : w (b 2) = norm_le_lem w b) (h_mem_hyp_4052 : w (b 3) = norm_le_lem w b) (h_le_hyp_13234 : IsMatrixLinearPropPred40 D w δ b)
    (k : Fin 4) (hk : k = 2 ∨ k = 3) (c : Fin 3) (hc : w (coreArithmeticDef_182 k b (Fin.castSucc c)) = norm_le_lem w b) :
    norm_le_lem w b * w (artinGaloisDef_280 D δ (coreArithmeticDef_182 k b) c) ≤
      max (polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b) (w 4 * (IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) ^ 2) := by
  have hA : norm_le_lem w b ≠ 0 := artin_galois_ne_zero_lem_680 w b (hs.ne 0)
  have hp : ∀ n : ℕ, (0 : Γ) < norm_le_lem w b ^ n := fun n => pow_pos (zero_lt_iff.mpr hA) n
  have hle : ∀ i, w (b i) ≤ norm_le_lem w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have prop_fld_212 := artin_galois_le_lem_3402 hR D w δ b h2 hap hs hpn hmn hnb hb2 h_mem_hyp_4052
  have matrix_linear_eq_zero_lem_508 : w (polynomial_rings_eq_lem D δ b 2) ≤ w 2 * IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 3 := by
    have h := hmn
    unfold mvpolyPolySumDef_62 at h
    exact (div_le_iff₀ (hp 3)).mp h
  have hpe : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 2 := fun i j => by
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
      (Finset.mem_univ (i, j))
    refine h.trans (le_of_eq ?_)
    unfold tensor_liouville_eq_lem
    exact (div_mul_cancel₀ _ (pow_ne_zero 2 hA)).symm
  have h_le_hyp_306 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ polynomial_rings_eq_lem_2 D w b * norm_le_lem w b ^ 2 := by
    unfold polynomial_rings_eq_lem_2
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hA)]
    exact le_max_left _ _
  have h_step_hyp_10124 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 0) ≤ polynomial_rings_eq_lem_2 D w b * norm_le_lem w b ^ 2 := by
    have e : mvpoly_poly_coeff_ne_zero_lem D b 1 0 = -mvpoly_poly_coeff_ne_zero_lem D b 0 1 := by unfold mvpoly_poly_coeff_ne_zero_lem; ring
    rw [e, Valuation.map_neg]; exact h_le_hyp_306
  have val_fld_5822 : ∀ x : F, w x ≤ w 2 * IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 3 →
      w (x ^ 2) ≤ max (polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b) (w 4 * (IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) ^ 2) * norm_le_lem w b ^ 6 := by
    intro x hx
    rw [map_pow]
    calc w x ^ 2 ≤ (w 2 * IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 3) ^ 2 := pow_le_pow_left' hx 2
      _ = w 4 * (IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) ^ 2 * norm_le_lem w b ^ 6 := by
        rw [h4]; simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := mul_le_mul' (le_max_right _ _) le_rfl
  have val_fld_6406 : ∀ u v p q : F, w u ≤ norm_le_lem w b → w v ≤ norm_le_lem w b → w p ≤ tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 2 →
      w q ≤ polynomial_rings_eq_lem_2 D w b * norm_le_lem w b ^ 2 → w (u * v * p * q) ≤
        max (polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b) (w 4 * (IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) ^ 2) * norm_le_lem w b ^ 6 := by
    intro u v p q hu core_arithmetic_eq_lem_15176 hp' hq
    rw [map_mul, map_mul, map_mul]
    calc _ ≤ norm_le_lem w b * norm_le_lem w b * (tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 2) * (polynomial_rings_eq_lem_2 D w b * norm_le_lem w b ^ 2) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' hu core_arithmetic_eq_lem_15176) hp') hq
      _ = polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 6 := by
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  have val_fld_5644 : ∀ s u p : F, w s ≤ norm_le_lem w b ^ 8 → w u ≤ norm_le_lem w b → w p ≤ tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 2 →
      w (s * u * p) ≤ tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 11 := by
    intro s u p hs' hu hp'
    rw [map_mul, map_mul]
    calc _ ≤ norm_le_lem w b ^ 8 * norm_le_lem w b * (tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 2) :=
          mul_le_mul' (mul_le_mul' hs' hu) hp'
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have h_le_hyp_5168 : ∀ i, w (b i ^ 8) ≤ norm_le_lem w b ^ 8 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 8
  have h_le_hyp_11256 : ∀ i j, w (b i ^ 8 - b j ^ 8) ≤ norm_le_lem w b ^ 8 := fun i j =>
    (Valuation.map_sub w _ _).trans (max_le (h_le_hyp_5168 i) (h_le_hyp_5168 j))
  have hB : ∀ (x q t : F) (i : Fin 4), w (b i) = norm_le_lem w b → w (x ^ 2) ≤
      max (polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b) (w 4 * (IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) ^ 2) * norm_le_lem w b ^ 6 →
      w q ≤ polynomial_rings_eq_lem_2 D w b * norm_le_lem w b ^ 2 → w t ≤ tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 11 →
      w (b i ^ 7 * x ^ 2 + q * t) ≤
        max (polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b) (w 4 * (IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) ^ 2) * norm_le_lem w b ^ 13 := by
    intro x q t i hi hx hq ht
    refine artin_galois_le_lem_3662 w ?_ ?_
    · rw [map_mul, map_pow, hi]
      calc _ ≤ norm_le_lem w b ^ 7 * (max (polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b) (w 4 * (IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) ^ 2) *
            norm_le_lem w b ^ 6) := mul_le_mul' le_rfl hx
        _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul]
      calc _ ≤ polynomial_rings_eq_lem_2 D w b * norm_le_lem w b ^ 2 * (tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 11) := mul_le_mul' hq ht
        _ = polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 13 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
        _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  obtain ⟨convexMeasureDef_642, l1⟩ := artin_galois_lt_lem_32 w b (hs.ne 0) hem
  have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) c
  rcases hk with rfl | rfl <;> rcases hc3 with rfl | rfl | rfl
  · have e : artinGaloisDef_280 D δ (coreArithmeticDef_182 2 b) 0 =
        (polynomial_rings_eq_lem D δ b 2 ^ 2 + b 3 * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 3 1 * mvpoly_poly_coeff_ne_zero_lem D b 0 1) / b 2 ^ 7 := by
      simp only [artinGaloisDef_280, coreArithmeticDef_182, core_arithmetic_prop_lem_170, coreArithmeticDef_394, polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, hb2]
    exact artin_galois_le_lem_3022 6 hA (artin_galois_le_lem_3662 w (val_fld_5822 _ matrix_linear_eq_zero_lem_508)
      (val_fld_6406 _ _ _ _ (hle 3) (hle 0) (hpe 3 1) h_le_hyp_306))
  · have e : artinGaloisDef_280 D δ (coreArithmeticDef_182 2 b) 1 =
        (b 2 ^ 7 * polynomial_rings_eq_lem D δ b 3 ^ 2 + mvpoly_poly_coeff_ne_zero_lem D b 0 1 * (b 3 ^ 8 * b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 0 +
          (b 2 ^ 8 - b 0 ^ 8) * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 0 1)) / b 3 ^ 14 := by
      simp only [artinGaloisDef_280, coreArithmeticDef_182, core_arithmetic_prop_lem_170, coreArithmeticDef_1270, artinGaloisDef_44, polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, h_mem_hyp_4052]
    exact artin_galois_le_lem_3022 13 hA (hB _ _ _ 2 hb2 (val_fld_5822 _ prop_fld_212) h_le_hyp_306
      (artin_galois_le_lem_3662 w (val_fld_5644 _ _ _ (h_le_hyp_5168 3) (hle 1) (hpe 2 0))
        (val_fld_5644 _ _ _ (h_le_hyp_11256 2 0) (hle 2) (hpe 0 1))))
  · exfalso
    have h := hc
    simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170] at h
    exact absurd h (ne_of_lt convexMeasureDef_642)
  · have e : artinGaloisDef_280 D δ (coreArithmeticDef_182 3 b) 0 =
        (polynomial_rings_eq_lem D δ b 3 ^ 2 + b 2 * b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 0) / b 3 ^ 7 := by
      simp only [artinGaloisDef_280, coreArithmeticDef_182, coreArithmeticDef_394, polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, h_mem_hyp_4052]
    exact artin_galois_le_lem_3022 6 hA (artin_galois_le_lem_3662 w (val_fld_5822 _ prop_fld_212)
      (val_fld_6406 _ _ _ _ (hle 2) (hle 1) (hpe 2 0) h_step_hyp_10124))
  · have e : artinGaloisDef_280 D δ (coreArithmeticDef_182 3 b) 1 =
        (b 3 ^ 7 * polynomial_rings_eq_lem D δ b 2 ^ 2 + mvpoly_poly_coeff_ne_zero_lem D b 1 0 * (b 2 ^ 8 * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 3 1 +
          (b 3 ^ 8 - b 1 ^ 8) * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 1 0)) / b 2 ^ 14 := by
      simp only [artinGaloisDef_280, coreArithmeticDef_182, coreArithmeticDef_1270, artinGaloisDef_44, polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, hb2]
    exact artin_galois_le_lem_3022 13 hA (hB _ _ _ 3 h_mem_hyp_4052 (val_fld_5822 _ matrix_linear_eq_zero_lem_508) h_step_hyp_10124
      (artin_galois_le_lem_3662 w (val_fld_5644 _ _ _ (h_le_hyp_5168 2) (hle 0) (hpe 3 1))
        (val_fld_5644 _ _ _ (h_le_hyp_11256 3 1) (hle 3) (hpe 1 0))))
  · exfalso
    have h := hc
    simp [coreArithmeticDef_182] at h
    exact absurd h (ne_of_lt l1)

def artinGaloisDef_1352 : Equiv.Perm (Fin 4) := ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩

def artinGaloisDef_624 : Equiv.Perm (Fin 4) := ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩

theorem artin_galois_eq_lem_4284 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (k : Fin 4) : norm_le_lem w (coreArithmeticDef_182 k b) = norm_le_lem w b := by
  fin_cases k
  · rfl
  · show norm_le_lem w (coreArithmeticDef_182 1 b) = norm_le_lem w b
    have e : coreArithmeticDef_182 1 b = fun i => b (artinGaloisDef_1352 i) := by funext i; fin_cases i <;> rfl
    rw [e]; exact artin_galois_eq_lem_5998 artinGaloisDef_1352 (fun i => w (b i))
  · show norm_le_lem w (core_arithmetic_prop_lem_170 b) = norm_le_lem w b
    exact artin_galois_eq_lem_10194 w b
  · show norm_le_lem w (coreArithmeticDef_182 3 b) = norm_le_lem w b
    have e : coreArithmeticDef_182 3 b = fun i => b (artinGaloisDef_624 i) := by funext i; fin_cases i <;> rfl
    rw [e]; exact artin_galois_eq_lem_5998 artinGaloisDef_624 (fun i => w (b i))

theorem artin_galois_eq_lem_2296 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) : artinGaloisDef_280 D δ b 0 = coreArithmeticDef_394 D δ b :=
  rfl

theorem artin_galois_eq_lem_6982 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    artinGaloisDef_280 D δ b 1 = coreArithmeticDef_1270 D δ ![b 0, b 2, b 1, b 3] :=
  rfl

theorem artin_galois_eq_lem_5552 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) : artinGaloisDef_280 D δ b 2 = coreArithmeticDef_1270 D δ b :=
  rfl

theorem artin_galois_eq_zero_lem_16 : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide

theorem artin_galois_exists_lem_978 {x y : Γ} (h : x < y) : x ^ 8 < y ^ 8 := by
  exact pow_lt_pow_left₀ h zero_le (by norm_num)

theorem artin_galois_eq_lem_7896 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    ∃ c : Fin 3, w (b (Fin.castSucc c)) = norm_le_lem w b ∧
      derivDef_100 D w δ b = norm_le_lem w b * w (artinGaloisDef_280 D δ b c) := by
  have hle : ∀ i, w (b i) ≤ norm_le_lem w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  by_cases h0 : w (b 0) = norm_le_lem w b
  · exact ⟨0, h0, by rw [derivDef_100, if_pos h0]; rfl⟩
  by_cases h2 : w (b 2) = norm_le_lem w b
  · exact ⟨2, h2, by rw [derivDef_100, if_neg h0, if_pos h2]; rfl⟩
  refine ⟨1, ?_, by rw [derivDef_100, if_neg h0, if_neg h2]; rfl⟩
  show w (b 1) = norm_le_lem w b
  by_contra h1
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (b i))
  have convexMeasureDef_642 := lt_of_le_of_ne (hle 0) h0
  have l1 := lt_of_le_of_ne (hle 1) h1
  have sqrtNormIntegralDef := lt_of_le_of_ne (hle 2) h2
  have h3 : w (b 3) = norm_le_lem w b := by
    fin_cases i
    · exact absurd hi.symm h0
    · exact absurd hi.symm h1
    · exact absurd hi.symm h2
    · exact hi.symm
  have e : b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8 := by rw [← hb]; ring
  have hlt : ∀ j, w (b j) < norm_le_lem w b → w (b j ^ 8) < norm_le_lem w b ^ 8 := fun j hj => by
    rw [map_pow]; exact artin_galois_exists_lem_978 hj
  have : w (b 3 ^ 8) < norm_le_lem w b ^ 8 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt
      (Valuation.map_add _ _ _) (max_lt (hlt 1 l1) (hlt 2 sqrtNormIntegralDef))) (hlt 0 convexMeasureDef_642))
  rw [map_pow, h3] at this
  exact lt_irrefl _ this

theorem artin_galois_eq_lem_8272 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (b : Fin 4 → F) (i : Fin 4)
    (hb : ∀ j, b j ≠ 0) (h : S.w d (b i) = norm_le_lem (S.w d) b) : S.polynomial_rings_lt_lem_158 (b i) = norm_le_lem S.polynomial_rings_lt_lem_158 b := by
  have hA : IsPolynomialRingsIffPred48 (norm_le_lem S.polynomial_rings_lt_lem_158 b) = 0 := artin_galois_eq_zero_lem_780 _ fun j _ => S.prop_fld_810 _
  have n1 : S.polynomial_rings_lt_lem_158 (b i) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hb i)
  have polynomial_rings_not_lem_24 : norm_le_lem S.polynomial_rings_lt_lem_158 b ≠ 0 := artin_galois_ne_zero_lem_680 S.polynomial_rings_lt_lem_158 b (hb 0)
  refine core_arithmetic_eq_lem_5866 n1 polynomial_rings_not_lem_24 ?_ (by rw [S.prop_fld_810, hA])
  rw [← S.size d, h]; exact (artin_galois_eq_lem_462 (artin_galois_prop_lem_598 S d) b).2

theorem artin_galois_lt_lem_492 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (polynomial_rings_eq_lem_496 : b 0 ≠ 0) (h : IsCoreArithmeticEqPred w b < 1) : w (b 0) < norm_le_lem w b ∧ w (b 1) < norm_le_lem w b := by
  have hle : ∀ i, w (b i) ≤ norm_le_lem w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hn : norm_le_lem w b ≠ 0 := artin_galois_ne_zero_lem_680 w b polynomial_rings_eq_lem_496
  constructor
  · refine lt_of_le_of_ne (hle 0) fun e => ?_
    have : IsCoreArithmeticEqPred w b = 1 := by
      unfold IsCoreArithmeticEqPred; rw [max_eq_left ((hle 1).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)
  · refine lt_of_le_of_ne (hle 1) fun e => ?_
    have : IsCoreArithmeticEqPred w b = 1 := by
      unfold IsCoreArithmeticEqPred; rw [max_eq_right ((hle 0).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)

theorem artin_galois_le_lem_1962 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h0x : IsPolynomialRingsIffPred48 x = 0) (h_step_hyp_18096 : IsPolynomialRingsIffPred48 y = 0)
    (h : matrixLinearDef_900 x ≤ matrixLinearDef_900 y) : x ≤ y := by
  rcases lt_or_eq_of_le h with h | h
  · exact (abs_eq_zero_lem_464 hy h).le
  · exact (core_arithmetic_eq_lem_5866 hx hy h (h0x.trans h_step_hyp_18096.symm)).le

theorem artin_galois_eq_lem_2074 {A B E C : Γ} (h : max A E = max B E) (hc : E ≤ C) :
    max A C = max B C :=
  calc max A C = max (max A E) C := by rw [max_assoc, max_eq_right hc]
    _ = max (max B E) C := by rw [h]
    _ = max B C := by rw [max_assoc, max_eq_right hc]

theorem artin_galois_eq_lem_4334 (f : Fin 4 → Γ) {Y E : Γ} (h : ∀ k, max (f k) E = max Y E) :
    max (Finset.univ.sup f) E = max Y E := by
  apply le_antisymm
  · refine max_le (Finset.sup_le fun k _ => ?_) (le_max_right _ _)
    rw [← h k]; exact le_max_left _ _
  · rw [← h 0]; exact max_le_max (Finset.le_sup (Finset.mem_univ 0)) le_rfl

theorem artin_galois_eq_lem_3300 (f : Fin 4 → Γ) {Y E : Γ} (h : max (max (f 0) (f 1)) E = max Y E)
    (h2 : f 2 ≤ max Y E) (h3 : f 3 ≤ max Y E) : max (Finset.univ.sup f) E = max Y E := by
  apply le_antisymm
  · refine max_le (Finset.sup_le fun k _ => ?_) (le_max_right _ _)
    fin_cases k
    · rw [← h]; exact le_max_of_le_left (le_max_left _ _)
    · rw [← h]; exact le_max_of_le_left (le_max_right _ _)
    · exact h2
    · exact h3
  · rw [← h]
    exact max_le_max (max_le (Finset.le_sup (Finset.mem_univ 0))
      (Finset.le_sup (Finset.mem_univ 1))) le_rfl

theorem artin_galois_prop_lem_1372 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir)
    (b : Fin 4 → F) (X : Γ) (finrank_le_lem_260 : CoreArithmeticOneNs D b) (hX : IsPolynomialRingsIffPred48 X = 0) (h_step_hyp_61424 : X ≠ 0)
    (h_eq_hyp_6500 : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) b ≤ X ^ 2) (h_step_hyp_21172 : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) b ≠ 0)
    (h_exists_hyp_8 : matrixLinearDef_900 (IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) b) =
      matrixLinearDef_900 ((S.w d 2 * (IsCoreArithmeticEqPred (S.w d) b * tensor_liouville_eq_lem D (S.w d) b) ^ 2) ^ 2))
    (h_mem_hyp_3830 : (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b = 1 ∧ CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 (S.δ d) b) ∨
      (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b < 1 ∧ suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 b < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b ∧
        mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 (S.δ d) b 2 ≤ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b)) :
    matrixLinearDef_900 (max (coreArithmeticDef_458 D (S.w d) (S.δ d) b) (S.polynomial_rings_lt_lem_158 2 * X)) =
      matrixLinearDef_900 (max (polynomial_rings_eq_lem_2 D (S.w d) b * tensor_liouville_eq_lem D (S.w d) b) (S.polynomial_rings_lt_lem_158 2 * X)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨h_le_hyp_2822, h_le_hyp_11208⟩ := artin_galois_prop_lem_2098 S d b finrank_le_lem_260 h_exists_hyp_8
  have h_step_hyp_9222 : ∀ k : Fin 4,
      coreArithmeticDef_182 k b 0 ^ 8 + coreArithmeticDef_182 k b 3 ^ 8 = coreArithmeticDef_182 k b 1 ^ 8 + coreArithmeticDef_182 k b 2 ^ 8 := by
    intro k; have e := finrank_le_lem_260.eq
    fin_cases k
    · exact e
    · show b 1 ^ 8 + b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8; exact e.symm
    · show b 2 ^ 8 + b 1 ^ 8 = b 3 ^ 8 + b 0 ^ 8; linear_combination (-1 : F) * e
    · show b 3 ^ 8 + b 0 ^ 8 = b 2 ^ 8 + b 1 ^ 8; linear_combination e
  have h_ne_hyp_406 : ∀ k j, coreArithmeticDef_182 k b j ≠ 0 := by
    intro k j
    fin_cases k <;> fin_cases j <;>
      first | exact finrank_le_lem_260.ne 0 | exact finrank_le_lem_260.ne 1 | exact finrank_le_lem_260.ne 2 | exact finrank_le_lem_260.ne 3
  choose c h_exp_le_hyp_16 hcf using fun k => artin_galois_eq_lem_7896 D (S.w d) (S.δ d) (coreArithmeticDef_182 k b) (h_step_hyp_9222 k)
  have h_val_hyp_330 : ∀ k, S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k b (Fin.castSucc (c k))) = norm_le_lem S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k b) := fun k =>
    artin_galois_eq_lem_8272 S d (coreArithmeticDef_182 k b) _ (h_ne_hyp_406 k) (h_exp_le_hyp_16 k)
  have sV : CoreArithmeticNs1194 (coreArithmeticDef_458 D (S.w d) (S.δ d) b) (Finset.univ.sup fun k =>
      norm_le_lem S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k b) * S.polynomial_rings_lt_lem_158 (artinGaloisDef_280 D (S.δ d) (coreArithmeticDef_182 k b) (c k))) := by
    unfold coreArithmeticDef_458
    refine CoreArithmeticNs1194.abs_eq_lem_14 _ fun k _ => ?_
    rw [hcf k]
    exact (artin_galois_eq_lem_462 (artin_galois_prop_lem_598 S d) _).mul (artin_galois_prop_lem_598 S d _)
  have hp : mvpoly_poly_coeff_ne_zero_lem D b 0 1 ≠ 0 := finrank_le_lem_260.core_arithmetic_exists_lem_1016 0 1 (by decide)
  have h_ne_zero_hyp_864 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have artin_galois_exists_lem_1028 := artin_galois_ne_zero_lem_868 S.polynomial_rings_lt_lem_158 b (finrank_le_lem_260.ne 0)
  have h_step_hyp_59374 := artin_galois_ne_zero_lem_224 D S.polynomial_rings_lt_lem_158 b (finrank_le_lem_260.ne 0) hp
  obtain ⟨MatrixLinearNs1918, h_step_hyp_14068⟩ : ∃ MatrixLinearNs1918, MatrixLinearNs1918 = S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) ^ 2 := ⟨_, rfl⟩
  have h_ne_zero_hyp_1966 : MatrixLinearNs1918 ≠ 0 := h_step_hyp_14068 ▸ mul_ne_zero h_ne_zero_hyp_864 (pow_ne_zero _ (mul_ne_zero artin_galois_exists_lem_1028 h_step_hyp_59374))
  have hA : IsPolynomialRingsIffPred48 (norm_le_lem S.polynomial_rings_lt_lem_158 b) = 0 := artin_galois_eq_zero_lem_780 _ fun i _ => S.prop_fld_810 _
  have h_step_hyp_23246 : IsPolynomialRingsIffPred48 (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) = 0 :=
    artin_galois_eq_zero_lem_678 (artin_galois_eq_zero_lem_780 _ fun i _ => S.prop_fld_810 _) (abs_ne_zero_lem_102 hA 2)
  have h_step_hyp_63216 : IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b) = 0 := artin_galois_eq_zero_lem_678 (abs_eq_zero_lem_372 (S.prop_fld_810 _) (S.prop_fld_810 _)) hA
  have h_step_hyp_52870 : IsPolynomialRingsIffPred48 MatrixLinearNs1918 = 0 := h_step_hyp_14068 ▸ artin_galois_eq_zero_lem_762 (S.prop_fld_810 _)
    (abs_ne_zero_lem_102 (artin_galois_eq_zero_lem_762 h_step_hyp_63216 h_step_hyp_23246) 2)
  have zmodDef_400 : CoreArithmeticNs1194 (S.w d 2 * (IsCoreArithmeticEqPred (S.w d) b * tensor_liouville_eq_lem D (S.w d) b) ^ 2) MatrixLinearNs1918 := by
    rw [h_step_hyp_14068, artin_galois_eq_lem_2840 S d]
    exact (CoreArithmeticNs1194.core_arithmetic_eq_lem_114 _).mul (((artin_galois_eq_lem_10002 (artin_galois_prop_lem_598 S d) b).mul (artin_galois_eq_lem_5508 D (artin_galois_prop_lem_598 S d) b)).pow 2)
  have l1 : matrixLinearDef_900 (MatrixLinearNs1918 ^ 2) ≤ matrixLinearDef_900 (X ^ 2) := by
    rw [← (zmodDef_400.pow 2).2, ← h_exists_hyp_8]; exact log_sum_prod_ne_zero_lem h_step_hyp_21172 h_eq_hyp_6500
  have sqrtNormIntegralDef : matrixLinearDef_900 MatrixLinearNs1918 ≤ matrixLinearDef_900 X := by
    rw [sq, sq, artin_galois_le_lem_1172 h_ne_zero_hyp_1966 h_ne_zero_hyp_1966, artin_galois_le_lem_1172 h_step_hyp_61424 h_step_hyp_61424] at l1; linarith
  have h_le_hyp_5738 : MatrixLinearNs1918 ≤ X := artin_galois_le_lem_1962 h_ne_zero_hyp_1966 h_step_hyp_61424 h_step_hyp_52870 hX sqrtNormIntegralDef
  have h_step_hyp_42726 : S.polynomial_rings_lt_lem_158 4 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) ^ 2 ≤ S.polynomial_rings_lt_lem_158 2 * X := by
    have matrix_linear_eq_lem_662 : S.polynomial_rings_lt_lem_158 4 = S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 2 := by rw [← map_mul]; norm_num
    rw [matrix_linear_eq_lem_662, mul_assoc, ← h_step_hyp_14068]
    exact mul_le_mul' le_rfl h_le_hyp_5738
  have hV : max (Finset.univ.sup fun k =>
      norm_le_lem S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k b) * S.polynomial_rings_lt_lem_158 (artinGaloisDef_280 D (S.δ d) (coreArithmeticDef_182 k b) (c k)))
        (S.polynomial_rings_lt_lem_158 4 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) ^ 2) =
      max (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) (S.polynomial_rings_lt_lem_158 4 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) ^ 2) := by
    rcases h_mem_hyp_3830 with ⟨h_step_hyp_18046, h_integral_hyp_2⟩ | ⟨hem, hpn, hmn⟩
    ·
      have hr := h_integral_hyp_2
      rw [CombinatoricsGraphNs72, if_neg (by rw [h_step_hyp_18046]; exact lt_irrefl 1)] at hr
      obtain ⟨h_step_hyp_55314, hnb, hnn, -⟩ := hr
      obtain ⟨h_step_hyp_33416, h_step_hyp_23742, -, hunit⟩ := artin_galois_le_lem_2660 D S.polynomial_rings_lt_lem_158 (S.δ d) b finrank_le_lem_260 h_le_hyp_11208
      have hu := hunit h_step_hyp_18046 h_step_hyp_55314 hnb
      rw [h_step_hyp_18046, one_pow, mul_one] at h_step_hyp_33416 h_step_hyp_23742
      have hD := artin_galois_le_lem_3020 hR D S.polynomial_rings_lt_lem_158 (S.δ d) b S.small h_le_hyp_2822 S.prop_fld_810 finrank_le_lem_260 (hu 2) (hu 3) h_le_hyp_11208
      rw [h_step_hyp_18046, mul_one] at hD
      have hE := artin_galois_le_lem_1644 hR D S.polynomial_rings_lt_lem_158 (S.δ d) b S.small h_le_hyp_2822 S.prop_fld_810 finrank_le_lem_260 hu h_le_hyp_11208
      have hF := artin_galois_le_lem_1984 D S.polynomial_rings_lt_lem_158 (S.δ d) b finrank_le_lem_260 hu hnn
      have hm : max (mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 (S.δ d) b 0) (mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 (S.δ d) b 2) ≤
          S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b := max_le hE hD
      have hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 (S.δ d) b ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b := by
        unfold matrix_linear_ne_zero_lem_760
        refine Finset.sup_le fun k _ => ?_
        fin_cases k
        · exact hE
        · exact hF.1.trans hm
        · exact hD
        · exact hF.2.trans hm
      have hg : IsArtinGaloisPropPred30 D S.polynomial_rings_lt_lem_158 (S.δ d) b := ⟨finrank_le_lem_260, hu, h_step_hyp_23742, h_step_hyp_33416, hjm⟩
      rw [h_step_hyp_18046, one_mul]
      refine artin_galois_eq_lem_4334 _ fun k => ?_
      obtain ⟨hg', -, h_val_hyp_120, hnn'⟩ := artin_galois_eq_lem_2164 D S.polynomial_rings_lt_lem_158 (S.δ d) b hg k
      have hG := artin_galois_eq_lem_2498 D S.polynomial_rings_lt_lem_158 (S.δ d) (coreArithmeticDef_182 k b) S.small hg'
      have hH := artin_galois_eq_lem_5738 D S.polynomial_rings_lt_lem_158 (S.δ d) (coreArithmeticDef_182 k b) S.small hg'
      rw [h_val_hyp_120, hnn'] at hG hH
      rcases artin_galois_eq_zero_lem_16 (c k) with h | h | h <;> rw [h]
      · rw [artin_galois_eq_lem_2296]; exact hG
      · rw [artin_galois_eq_lem_6982]; exact hH.2
      · rw [artin_galois_eq_lem_5552]; exact hH.1
    ·
      obtain ⟨h_step_hyp_33416, h_step_hyp_23742, h23, -⟩ := artin_galois_le_lem_2660 D S.polynomial_rings_lt_lem_158 (S.δ d) b finrank_le_lem_260 h_le_hyp_11208
      obtain ⟨hb2, h_mem_hyp_4052⟩ := h23 hem
      have h_le_hyp_12844 := artin_galois_le_lem_3020 hR D S.polynomial_rings_lt_lem_158 (S.δ d) b S.small h_le_hyp_2822 S.prop_fld_810 finrank_le_lem_260 hb2 h_mem_hyp_4052 h_le_hyp_11208
      have hjm := artin_galois_le_lem_3706 hR D S.polynomial_rings_lt_lem_158 (S.δ d) b S.small h_le_hyp_2822 S.prop_fld_810 finrank_le_lem_260 hem hpn hmn h_le_hyp_11208
      have hK := artin_galois_prop_lem_1280 hR D S.polynomial_rings_lt_lem_158 (S.δ d) b S.small h_le_hyp_2822 S.prop_fld_810 finrank_le_lem_260 hem hpn h_le_hyp_12844 hjm
        h_step_hyp_33416 h_step_hyp_23742 hb2 h_mem_hyp_4052 h_le_hyp_11208
      obtain ⟨convexMeasureDef_642, l1⟩ := artin_galois_lt_lem_492 S.polynomial_rings_lt_lem_158 b (finrank_le_lem_260.ne 0) hem
      have hc0 : c 0 = 2 := by
        have v := h_val_hyp_330 0
        rcases artin_galois_eq_zero_lem_16 (c 0) with h | h | h
        · rw [h] at v; exact absurd v (ne_of_lt convexMeasureDef_642)
        · rw [h] at v; exact absurd v (ne_of_lt l1)
        · exact h
      have hc1 : c 1 = 2 := by
        have v := h_val_hyp_330 1
        rw [artin_galois_eq_lem_4284] at v
        rcases artin_galois_eq_zero_lem_16 (c 1) with h | h | h
        · rw [h] at v; exact absurd v (ne_of_lt l1)
        · rw [h] at v; exact absurd v (ne_of_lt convexMeasureDef_642)
        · exact h
      have hL : ∀ k, k = 2 ∨ k = 3 →
          norm_le_lem S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k b) * S.polynomial_rings_lt_lem_158 (artinGaloisDef_280 D (S.δ d) (coreArithmeticDef_182 k b) (c k)) ≤
            max (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) (S.polynomial_rings_lt_lem_158 4 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) ^ 2) := by
        intro k hk
        have v := h_val_hyp_330 k
        rw [artin_galois_eq_lem_4284] at v ⊢
        exact artin_galois_prop_lem_712 hR D S.polynomial_rings_lt_lem_158 (S.δ d) b S.small h_le_hyp_2822 S.prop_fld_810 finrank_le_lem_260 hem hpn h_le_hyp_12844 hjm h_step_hyp_33416
          h_step_hyp_23742 hb2 h_mem_hyp_4052 h_le_hyp_11208 k hk (c k) v
      refine artin_galois_eq_lem_3300 _ ?_ (hL 2 (Or.inl rfl)) (hL 3 (Or.inr rfl))
      show max (max (norm_le_lem S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 0 b) * S.polynomial_rings_lt_lem_158 (artinGaloisDef_280 D (S.δ d) (coreArithmeticDef_182 0 b) (c 0)))
        (norm_le_lem S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 1 b) * S.polynomial_rings_lt_lem_158 (artinGaloisDef_280 D (S.δ d) (coreArithmeticDef_182 1 b) (c 1)))) _ = _
      rw [hc0, hc1, artin_galois_eq_lem_5552, artin_galois_eq_lem_5552, artin_galois_eq_lem_4284,
        artin_galois_eq_lem_4284]
      exact hK
  rw [artin_galois_eq_lem_5390 sV,
    artin_galois_eq_lem_5390 ((artin_galois_eq_lem_8318 D (artin_galois_prop_lem_598 S d) b).mul (artin_galois_eq_lem_5508 D (artin_galois_prop_lem_598 S d) b)),
    artin_galois_eq_lem_2074 hV h_step_hyp_42726]

theorem artin_galois_eq_lem_798 : ArtinGaloisStruct288 := by
  intro K F _ _ _ _ _ D S a z X d q t0 hR hC hT hz hs hB h0 _ hd _ h_exists_hyp_8
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_hyp_43548 : S.w d 2 < 1 := by rw [artin_galois_eq_lem_2840 S d]; exact S.small
  have h_eq_hyp_7304 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h_step_hyp_43548 (S.ap d) hζ hs
  have val_fld_2864 := hT K F D S a z X hz hs
  have hx := ((h_eq_hyp_7304 q).2 hd).1
  refine artin_galois_prop_lem_1372 hR S d _ X (h_eq_hyp_7304 q).1 hB.2.1 hB.1 ?_ ?_ h_exists_hyp_8
    (artin_galois_eq_lem_8060 hC S a z d q t0 hz hs h0 hd)
  · rw [← hx]; exact hB.2.2.2 d
  · rw [← hx]; exact (val_fld_2864.2 d).1

end ArtinGaloisNs898


theorem artin_galois_prop_lem_2088 (hR : MatrixLinearNs100) (hC : Choice) (hT : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (hB : ConvexMeasureNs48 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_step_hyp_16344 : ¬ ((∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ∧
        IsMatrixLinearPropPred40 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ↔
      (∃ q, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ∧
        IsMatrixLinearPropPred40 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)))) :
    matrixLinearDef_900 (max (matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.polynomial_rings_lt_lem_158 2 * X)) =
      matrixLinearDef_900 (max (matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z)) (S.polynomial_rings_lt_lem_158 2 * X)) := by
  exact artin_galois_prop_lem_1108 ArtinGaloisNs898.artin_galois_eq_lem_798 hR hC hT S a z X hz hs hB d h0 h_step_hyp_16344

def artinGaloisDef_960 (q : Fin 3 × Bool) : Fin 4 → Fin 4 :=
  if q.1 = 0 then (if q.2 then ![2, 3, 0, 1] else ![0, 1, 2, 3])
  else if q.1 = 1 then (if q.2 then ![1, 3, 0, 2] else ![0, 2, 1, 3])
  else (if q.2 then ![2, 1, 0, 3] else ![0, 3, 2, 1])

def artinGaloisDef_968 {F : Type} [Field F] (ζ : F) (q : Fin 3 × Bool) (j : Fin 4) : F :=
  if q.1 = 2 ∧ (j = 1 ∨ j = 3) then ζ else 1

theorem artin_galois_eq_lem_9082 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (j : Fin 4) : complex_analytic_eq_lem_4 a ζ q j = artinGaloisDef_968 ζ q j * a (artinGaloisDef_960 q j) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases j <;>
    simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, artinGaloisDef_968, artinGaloisDef_960]

theorem artin_galois_exists_lem_950 : ∀ (q : Fin 3 × Bool) (i : Fin 4), ∃ j, artinGaloisDef_960 q j = i := by
  decide

theorem artin_galois_eq_lem_198 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← w.map_pow, hζ, w.map_neg, w.map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · exact absurd h (pow_lt_one₀ zero_le h1 (by norm_num)).ne
  · exact h1
  · exact absurd h (one_lt_pow₀ h1 (by norm_num)).ne'

theorem artin_galois_eq_lem_7356 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) (j : Fin 4) :
    w (complex_analytic_eq_lem_4 a ζ q j) = w (a (artinGaloisDef_960 q j)) := by
  have hc : w (artinGaloisDef_968 ζ q j) = 1 := by
    unfold artinGaloisDef_968; split_ifs
    · exact artin_galois_eq_lem_198 w hζ
    · exact w.map_one
  rw [artin_galois_eq_lem_9082, w.map_mul, hc, one_mul]

theorem artin_galois_eq_lem_7660 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) : norm_le_lem w (complex_analytic_eq_lem_4 a ζ q) = norm_le_lem w a := by
  unfold norm_le_lem
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    rw [artin_galois_eq_lem_7356 w a hζ]
    exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, rfl⟩ := artin_galois_exists_lem_950 q i
    rw [← artin_galois_eq_lem_7356 w a hζ]
    exact Finset.le_sup (f := fun j => w (complex_analytic_eq_lem_4 a ζ q j)) (Finset.mem_univ j)

theorem artin_galois_eq_lem_8436 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) {ζ : F} (hD : D ζ = 0) (q : Fin 3 × Bool) (i j : Fin 4) :
    mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a ζ q) i j =
      artinGaloisDef_968 ζ q i * artinGaloisDef_968 ζ q j * mvpoly_poly_coeff_ne_zero_lem D a (artinGaloisDef_960 q i) (artinGaloisDef_960 q j) := by
  have hc : ∀ k, D (artinGaloisDef_968 ζ q k) = 0 := by
    intro k; unfold artinGaloisDef_968; split_ifs
    · exact hD
    · exact D.map_one_eq_zero
  simp only [mvpoly_poly_coeff_ne_zero_lem, artin_galois_eq_lem_9082, D.leibniz, hc, smul_eq_mul]
  ring

theorem artin_galois_eq_lem_3822 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : tensor_liouville_eq_lem D w (complex_analytic_eq_lem_4 a ζ q) = tensor_liouville_eq_lem D w a := by
  have h1 : ∀ k, w (artinGaloisDef_968 ζ q k) = 1 := by
    intro k; unfold artinGaloisDef_968; split_ifs
    · exact artin_galois_eq_lem_198 w hζ
    · exact w.map_one
  have core_arithmetic_eq_lem_15176 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a ζ q) i j) =
      w (mvpoly_poly_coeff_ne_zero_lem D a (artinGaloisDef_960 q i) (artinGaloisDef_960 q j)) := by
    intro i j
    rw [artin_galois_eq_lem_8436 D a hD, w.map_mul, w.map_mul, h1, h1, one_mul, one_mul]
  unfold tensor_liouville_eq_lem
  rw [artin_galois_eq_lem_7660 w a hζ]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun p _ => ?_
    rw [core_arithmetic_eq_lem_15176]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a p.1 p.2))
      (Finset.mem_univ (artinGaloisDef_960 q p.1, artinGaloisDef_960 q p.2))
  · refine Finset.sup_le fun p _ => ?_
    obtain ⟨i, hi⟩ := artin_galois_exists_lem_950 q p.1
    obtain ⟨j, hj⟩ := artin_galois_exists_lem_950 q p.2
    have : w (mvpoly_poly_coeff_ne_zero_lem D a p.1 p.2) = w (mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a ζ q) i j) := by rw [core_arithmetic_eq_lem_15176, hi, hj]
    rw [this]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a ζ q) p.1 p.2))
      (Finset.mem_univ (i, j))

theorem artin_galois_ne_zero_lem_84 {F : Type} [Field F] (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1)
    (ha : ∀ i, a i ≠ 0) (q : Fin 3 × Bool) (j : Fin 4) : complex_analytic_eq_lem_4 a ζ q j ≠ 0 := by
  rw [artin_galois_eq_lem_9082]
  refine mul_ne_zero ?_ (ha _)
  unfold artinGaloisDef_968; split_ifs
  · rintro rfl; norm_num at hζ
  · exact one_ne_zero

theorem artin_galois_lt_lem_636 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) : 0 < norm_le_lem w b :=
  lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))

theorem artin_galois_le_lem_410 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) : IsCoreArithmeticEqPred w b ≤ 1 := by
  unfold IsCoreArithmeticEqPred
  rw [div_le_one₀ (artin_galois_lt_lem_636 w b hb)]
  exact max_le (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))

theorem artin_galois_ne_zero_lem_58 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) : IsCoreArithmeticEqPred w b ≠ 0 := by
  unfold IsCoreArithmeticEqPred
  refine div_ne_zero ?_ (artin_galois_lt_lem_636 w b hb).ne'
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb)) (le_max_left _ _))

theorem artin_galois_ne_zero_lem_342 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (hs : CoreArithmeticOneNs D a) : tensor_liouville_eq_lem D w a ≠ 0 := by
  unfold tensor_liouville_eq_lem
  refine div_ne_zero ?_ (pow_ne_zero 2 (artin_galois_lt_lem_636 w a (hs.ne 0)).ne')
  refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr
    (hs.core_arithmetic_exists_lem_1016 0 1 (by decide)))) ?_)
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) (Finset.mem_univ (0, 1))

theorem artin_galois_eq_lem_1568 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) (hm : max (w (b 0)) (w (b 1)) = norm_le_lem w b)
    (hl : w (b 0) < norm_le_lem w b ∨ w (b 1) < norm_le_lem w b) : absDef w b = 1 := by
  have hn := (artin_galois_lt_lem_636 w b hb).ne'
  unfold absDef artinGaloisDef_44
  rw [div_eq_one_iff_eq (pow_ne_zero 8 hn)]
  rcases hl with hl | hl
  · have h1 : w (b 1) = norm_le_lem w b := by
      rcases le_total (w (b 0)) (w (b 1)) with h | h
      · rwa [max_eq_right h] at hm
      · rw [max_eq_left h] at hm; exact absurd hm hl.ne
    rw [w.map_sub_eq_of_lt_right, w.map_pow, h1]
    rw [w.map_pow, w.map_pow, h1]
    exact pow_lt_pow_left₀ hl zero_le (by norm_num)
  · have h0 : w (b 0) = norm_le_lem w b := by
      rcases le_total (w (b 0)) (w (b 1)) with h | h
      · rw [max_eq_right h] at hm; exact absurd hm hl.ne
      · rwa [max_eq_left h] at hm
    rw [w.map_sub_eq_of_lt_left, w.map_pow, h0]
    rw [w.map_pow, w.map_pow, h0]
    exact pow_lt_pow_left₀ hl zero_le (by norm_num)

theorem artin_galois_eq_lem_6334 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (s : Bool) : core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a ζ (i, !s)) = complex_analytic_eq_lem_4 a ζ (i, s) := by
  funext j
  cases s <;> fin_cases j <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, core_arithmetic_prop_lem_170]

theorem artin_galois_eq_zero_lem_950 : ∀ q c : Fin 3 × Bool, q ≠ c → q ≠ (c.1, !c.2) →
    ∃ j j' : Fin 4, (j = 0 ∨ j = 1) ∧ (j' = 0 ∨ j' = 1) ∧
      artinGaloisDef_960 q j = artinGaloisDef_960 c j' := by
  decide

theorem artin_galois_eq_zero_lem_880 : matrixLinearDef_900 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, artin_galois_eq_lem_6692]; rfl

theorem artin_galois_eq_lem_9832 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (d : S.Dir)
    (c q : Fin 3 × Bool) (hc : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ c) < 1)
    (hq : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a ζ q)) : q = c := by
  have hcd : IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a ζ c) < 1 := artin_galois_lt_lem_462 S d _ hc
  by_cases h : IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a ζ q) < 1
  · exact artin_galois_eq_lem_1072 (S.w d) a ζ hζ hs q c h hcd
  exfalso
  unfold CombinatoricsGraphNs72 at hq
  rw [if_neg h] at hq
  obtain ⟨hx, hnb, -, -⟩ := hq
  by_cases e : q = (c.1, !c.2)
  · rw [e, artin_galois_eq_lem_6334] at hx
    exact absurd hx hcd.ne
  by_cases e' : q = c
  · exact h (e' ▸ hcd)
  obtain ⟨j, j', hj0, hj'0, hj⟩ := artin_galois_eq_zero_lem_950 q c e' e
  have polynomial_rings_eq_lem_496 : complex_analytic_eq_lem_4 a ζ q 0 ≠ 0 := artin_galois_ne_zero_lem_84 a hζ hs.ne q 0
  have hc0 : complex_analytic_eq_lem_4 a ζ c 0 ≠ 0 := artin_galois_ne_zero_lem_84 a hζ hs.ne c 0
  have h_step_hyp_18046 : IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a ζ q) = 1 :=
    le_antisymm (artin_galois_le_lem_410 _ _ polynomial_rings_eq_lem_496) (not_lt.mp h)
  have hnd := (artin_galois_lt_lem_636 (S.w d) _ polynomial_rings_eq_lem_496).ne'
  have hm : max (S.w d (complex_analytic_eq_lem_4 a ζ q 0)) (S.w d (complex_analytic_eq_lem_4 a ζ q 1)) = norm_le_lem (S.w d) (complex_analytic_eq_lem_4 a ζ q) :=
    (div_eq_one_iff_eq hnd).mp h_step_hyp_18046
  have h_step_hyp_47216 : S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ c j') < norm_le_lem S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ c) := by
    have hcc := hc
    unfold IsCoreArithmeticEqPred at hcc
    rw [div_lt_one₀ (artin_galois_lt_lem_636 _ _ hc0)] at hcc
    rcases hj'0 with rfl | rfl
    · exact lt_of_le_of_lt (le_max_left _ _) hcc
    · exact lt_of_le_of_lt (le_max_right _ _) hcc
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.polynomial_rings_lt_lem_158 (a i))
  have hk' : norm_le_lem S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 (a k) := hk
  rw [artin_galois_eq_lem_7660 S.polynomial_rings_lt_lem_158 a hζ, hk'] at h_step_hyp_47216
  have e1 : matrixLinearDef_900 (norm_le_lem (S.w d) a) = matrixLinearDef_900 (norm_le_lem S.polynomial_rings_lt_lem_158 a) := (artin_galois_eq_lem_462 (fun g => artin_galois_prop_lem_598 S d g) a).2
  have hlt : matrixLinearDef_900 (S.w d (complex_analytic_eq_lem_4 a ζ q j)) < matrixLinearDef_900 (norm_le_lem (S.w d) (complex_analytic_eq_lem_4 a ζ q)) := by
    rw [S.size d, artin_galois_eq_lem_7356 S.polynomial_rings_lt_lem_158 a hζ q j, hj, ← artin_galois_eq_lem_7356 S.polynomial_rings_lt_lem_158 a hζ c j',
      artin_galois_eq_lem_7660 (S.w d) a hζ q, e1, hk']
    exact combinatorics_graph_lt_lem_342 ((S.polynomial_rings_lt_lem_158.ne_zero_iff).mpr (artin_galois_ne_zero_lem_84 a hζ hs.ne c j')) (S.prop_fld_810 _)
      (S.prop_fld_810 _) h_step_hyp_47216
  have hlt' : S.w d (complex_analytic_eq_lem_4 a ζ q j) < norm_le_lem (S.w d) (complex_analytic_eq_lem_4 a ζ q) := abs_eq_zero_lem_464 hnd hlt
  have h1 := artin_galois_eq_lem_1568 (S.w d) _ polynomial_rings_eq_lem_496 hm
    (by rcases hj0 with rfl | rfl; exacts [Or.inl hlt', Or.inr hlt'])
  exact absurd h1 hnb.ne

theorem artin_galois_not_lem_66 (hC : Choice) (hT : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (d : S.Dir)
    (q : Fin 3 × Bool) (hq : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ^ 4 ≤
      IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z)) :
    ¬ IsMatrixLinearPropPred40 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := by
  intro h_le_hyp_13234
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_step_hyp_43548 : S.w d 2 < 1 := by rw [artin_galois_eq_lem_2840 S d]; exact S.small
  have h_eq_hyp_7304 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h_step_hyp_43548 (S.ap d) hζ hs
  have core_arithmetic_eq_zero_lem_944 := ((h_eq_hyp_7304 q).2 hq).1
  obtain ⟨-, h_step_hyp_26526⟩ := hT K F D S a z X hz hs
  obtain ⟨hxd, hlg, -⟩ := h_step_hyp_26526 d
  have hw : ∀ g, CoreArithmeticNs1194 (S.w d g) (S.polynomial_rings_lt_lem_158 g) := fun g => artin_galois_prop_lem_598 S d g
  have polynomial_rings_eq_lem_496 := artin_galois_ne_zero_lem_84 a hζ hs.ne q 0
  have hR := ((hw 2).mul (((artin_galois_eq_lem_10002 hw (complex_analytic_eq_lem_4 a (algebraMap K F z) q)).mul
    (artin_galois_eq_lem_5508 D hw (complex_analytic_eq_lem_4 a (algebraMap K F z) q))).pow 2)).pow 2
  rw [artin_galois_eq_lem_3822 D S.polynomial_rings_lt_lem_158 a hζ hD q] at hR
  have h2 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := (S.polynomial_rings_lt_lem_158.ne_zero_iff).mpr two_ne_zero
  have hL : (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (mul_ne_zero (artin_galois_ne_zero_lem_58 S.polynomial_rings_lt_lem_158 _ polynomial_rings_eq_lem_496) (artin_galois_ne_zero_lem_342 S.polynomial_rings_lt_lem_158 a hs))
  have coreArithmeticDef_1016 : (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ^ 2) ^ 2 =
      (S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 2) * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have l1 : matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z)) ≤
      matrixLinearDef_900 ((S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ^ 2) ^ 2) := by
    rw [← hlg, core_arithmetic_eq_zero_lem_944, ← hR.2]
    exact log_sum_prod_ne_zero_lem (by rw [← core_arithmetic_eq_zero_lem_944]; exact hxd) h_le_hyp_13234
  have sqrtNormIntegralDef := log_sum_prod_ne_zero_lem hL polynomial_rings_le_of_mvpoly_poly_lem_152
  rw [coreArithmeticDef_1016, artin_galois_le_lem_1172 (mul_ne_zero h2 h2) hL, artin_galois_le_lem_1172 h2 h2] at l1
  have core_arithmetic_le_lem_1308 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) < 0 := by
    have := combinatorics_graph_lt_lem_342 h2 (S.prop_fld_810 2) (S.prop_fld_810 1) (by rw [S.polynomial_rings_lt_lem_158.map_one]; exact S.small)
    rwa [S.polynomial_rings_lt_lem_158.map_one, artin_galois_eq_zero_lem_880] at this
  linarith

theorem artin_galois_eq_lem_8630 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : coreArithmeticDef_394 D δ ![c 0, c 2, c 1, c 3] = coreArithmeticDef_394 D δ c := by
  simp [coreArithmeticDef_394, polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, mvpoly_poly_coeff_ne_zero_lem, Fin.succAbove]
  ring

theorem artin_galois_prop_lem_580 {F : Type} [Field F] (x0 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 m1 log_sum_prod_exists_lem H witt_subspace_lt_lem_56 h_le_hyp_4778 core_arithmetic_eq_lem_1894 h_step_hyp_13354 h_le_hyp_14884 : F)
    (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : core_arithmetic_le_lem_5742 ≠ 0) (h3 : core_arithmetic_le_lem_5916 ≠ 0)
    (h_step_hyp_14068 : x0 ^ 7 * core_arithmetic_eq_lem_1894 = x1 ^ 7 * h_step_hyp_13354 + core_arithmetic_le_lem_5742 ^ 7 * h_le_hyp_14884)
    (h_step_hyp_9322 : x0 ^ 7 * core_arithmetic_le_lem_5916 * witt_subspace_lt_lem_56 = x1 * core_arithmetic_le_lem_5742 ^ 7 * h_le_hyp_14884 - (x0 ^ 8 - x1 ^ 8) * h_step_hyp_13354)
    (h_le_hyp_5894 : x0 ^ 7 * core_arithmetic_le_lem_5916 * h_le_hyp_4778 = core_arithmetic_le_lem_5742 * x1 ^ 7 * h_step_hyp_13354 - (x0 ^ 8 - core_arithmetic_le_lem_5742 ^ 8) * h_le_hyp_14884)
    (hM : x1 ^ 7 * log_sum_prod_exists_lem + core_arithmetic_le_lem_5742 ^ 7 * m1 = H * core_arithmetic_eq_lem_1894) :
    (x0 ^ 7 * log_sum_prod_exists_lem ^ 2 + h_step_hyp_13354 * (core_arithmetic_le_lem_5742 ^ 8 * core_arithmetic_le_lem_5916 * witt_subspace_lt_lem_56 + (x0 ^ 8 - x1 ^ 8) * x0 * h_step_hyp_13354)) / core_arithmetic_le_lem_5742 ^ 14 -
      (x0 ^ 7 * m1 ^ 2 + h_le_hyp_14884 * (x1 ^ 8 * core_arithmetic_le_lem_5916 * h_le_hyp_4778 + (x0 ^ 8 - core_arithmetic_le_lem_5742 ^ 8) * x0 * h_le_hyp_14884)) / x1 ^ 14 =
      ((H ^ 2 - (x0 ^ 8 - x1 ^ 8) * (x0 ^ 8 - core_arithmetic_le_lem_5742 ^ 8)) * core_arithmetic_eq_lem_1894 * (core_arithmetic_le_lem_5742 ^ 7 * h_le_hyp_14884 - x1 ^ 7 * h_step_hyp_13354) +
        2 * H * (log_sum_prod_exists_lem * h_step_hyp_13354 * x1 ^ 14 - m1 * h_le_hyp_14884 * core_arithmetic_le_lem_5742 ^ 14)) / (x1 ^ 14 * core_arithmetic_le_lem_5742 ^ 14) := by
  have e1 : m1 = (H * core_arithmetic_eq_lem_1894 - x1 ^ 7 * log_sum_prod_exists_lem) / core_arithmetic_le_lem_5742 ^ 7 := by
    field_simp
    linear_combination hM
  have h_step_hyp_61866 : core_arithmetic_eq_lem_1894 = (x1 ^ 7 * h_step_hyp_13354 + core_arithmetic_le_lem_5742 ^ 7 * h_le_hyp_14884) / x0 ^ 7 := by
    field_simp
    linear_combination h_step_hyp_14068
  have h_eq_hyp_6922 : witt_subspace_lt_lem_56 = (x1 * core_arithmetic_le_lem_5742 ^ 7 * h_le_hyp_14884 - (x0 ^ 8 - x1 ^ 8) * h_step_hyp_13354) / (x0 ^ 7 * core_arithmetic_le_lem_5916) := by
    field_simp
    linear_combination h_step_hyp_9322
  have h_step_hyp_17738 : h_le_hyp_4778 = (core_arithmetic_le_lem_5742 * x1 ^ 7 * h_step_hyp_13354 - (x0 ^ 8 - core_arithmetic_le_lem_5742 ^ 8) * h_le_hyp_14884) / (x0 ^ 7 * core_arithmetic_le_lem_5916) := by
    field_simp
    linear_combination h_le_hyp_5894
  subst e1
  subst h_step_hyp_61866
  subst h_eq_hyp_6922
  subst h_step_hyp_17738
  field_simp
  ring

theorem artin_galois_le_lem_522 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {a b : Γ}
    (hx : w x ≤ a) (hy : w y ≤ b) : w (x * y) ≤ a * b := by
  rw [map_mul]
  exact mul_le_mul' hx hy

theorem artin_galois_le_lem_764 {F : Type} [Field F] (w : Valuation F Γ) {x : F} {a : Γ}
    (hx : w x ≤ a) (n : ℕ) : w (x ^ n) ≤ a ^ n := by
  rw [map_pow]
  exact pow_le_pow_left' hx n

theorem artin_galois_le_lem_708 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (coeff_ne_zero_of_val_lem : ∀ j, c j ≠ 0) (h0 : w (c 0) < norm_le_lem w c) (h1 : w (c 1) = norm_le_lem w c)
    (h2' : w (c 2) = norm_le_lem w c) :
    norm_le_lem w c * w (coreArithmeticDef_1270 D δ c - coreArithmeticDef_1270 D δ ![c 0, c 2, c 1, c 3]) ≤
      w 2 * max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) ^ 2 := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hN : norm_le_lem w c ≠ 0 := by rw [← h1]; exact (map_ne_zero w).mpr (coeff_ne_zero_of_val_lem 1)
  have h_val_le_hyp_16 : w 2 ≤ 1 := h2.le
  have hci : ∀ i, w (c i) ≤ norm_le_lem w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have h_eq_hyp_1426 : ∀ i, w (c i ^ 4) ≤ norm_le_lem w c ^ 4 := fun i => artin_galois_le_lem_764 w (hci i) 4
  have matrix_linear_eq_lem_8968 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) * norm_le_lem w c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
      (Finset.mem_univ (i, j))
    have e : tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 =
        Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2) := by
      simp only [tensor_liouville_eq_lem]
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
    calc w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by rw [e]; exact h
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  have hmi : ∀ k, w (polynomial_rings_eq_lem D δ c k) ≤ max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) * norm_le_lem w c ^ 3 := by
    intro k
    have h : mvpolyPolySumDef_62 D w δ c k ≤ matrix_linear_ne_zero_lem_760 D w δ c := Finset.le_sup (f := mvpolyPolySumDef_62 D w δ c) (Finset.mem_univ k)
    have e : mvpolyPolySumDef_62 D w δ c k * norm_le_lem w c ^ 3 = w (polynomial_rings_eq_lem D δ c k) := by
      simp only [mvpolyPolySumDef_62]
      exact div_mul_cancel₀ _ (pow_ne_zero 3 hN)
    rw [← e]
    exact mul_le_mul' (h.trans (le_max_right _ _)) le_rfl
  have h_le_hyp_13712 : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have h := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h_dvd_hyp_98 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_dvd_hyp_98
    norm_num at h
    linear_combination h
  have h_step_hyp_14068 : c 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 0 3 = c 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 + c 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 := by
    simp only [mvpoly_poly_coeff_ne_zero_lem]
    linear_combination D (c 3) * heq - c 3 * h_le_hyp_13712
  have h_step_hyp_9322 : c 0 ^ 7 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 =
      c 1 * c 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 - (c 0 ^ 8 - c 1 ^ 8) * mvpoly_poly_coeff_ne_zero_lem D c 1 3 := by
    simp only [mvpoly_poly_coeff_ne_zero_lem]
    linear_combination (c 1 * D (c 3)) * heq - (c 1 * c 3) * h_le_hyp_13712
  have h_le_hyp_5894 : c 0 ^ 7 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 2 =
      c 2 * c 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 - (c 0 ^ 8 - c 2 ^ 8) * mvpoly_poly_coeff_ne_zero_lem D c 2 3 := by
    simp only [mvpoly_poly_coeff_ne_zero_lem]
    linear_combination (c 2 * D (c 3)) * heq - (c 2 * c 3) * h_le_hyp_13712
  have hM : c 1 ^ 7 * polynomial_rings_eq_lem D δ c 2 + c 2 ^ 7 * polynomial_rings_eq_lem D δ c 1 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        mvpoly_poly_coeff_ne_zero_lem D c 0 3 := by
    simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    linear_combination (4 * (D (c 0) * δ (c 3) - D (c 3) * δ (c 0))) * heq -
      (4 * (c 0 * δ (c 3) - c 3 * δ (c 0))) * h_le_hyp_13712
  obtain ⟨H, hH⟩ : ∃ H : F, H =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) :=
    ⟨_, rfl⟩
  rw [← hH] at hM
  have core_arithmetic_eq_lem_21646 := (hR K F w δ h2 hap).1 c heq
  rw [← hH] at core_arithmetic_eq_lem_21646
  have key : coreArithmeticDef_1270 D δ c - coreArithmeticDef_1270 D δ ![c 0, c 2, c 1, c 3] =
      ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * mvpoly_poly_coeff_ne_zero_lem D c 0 3 *
          (c 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 - c 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 1 3) +
        2 * H * (polynomial_rings_eq_lem D δ c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 * c 1 ^ 14 - polynomial_rings_eq_lem D δ c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 * c 2 ^ 14)) /
        (c 1 ^ 14 * c 2 ^ 14) := by
    have e1 : coreArithmeticDef_1270 D δ ![c 0, c 2, c 1, c 3] = (c 0 ^ 7 * polynomial_rings_eq_lem D δ c 1 ^ 2 + mvpoly_poly_coeff_ne_zero_lem D c 2 3 *
        (c 1 ^ 8 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 2 + (c 0 ^ 8 - c 2 ^ 8) * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 2 3)) / c 1 ^ 14 := rfl
    have e2 : coreArithmeticDef_1270 D δ c = (c 0 ^ 7 * polynomial_rings_eq_lem D δ c 2 ^ 2 + mvpoly_poly_coeff_ne_zero_lem D c 1 3 *
        (c 2 ^ 8 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 + (c 0 ^ 8 - c 1 ^ 8) * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 3)) / c 2 ^ 14 := rfl
    rw [e1, e2]
    exact artin_galois_prop_lem_580 (c 0) (c 1) (c 2) (c 3) (polynomial_rings_eq_lem D δ c 1) (polynomial_rings_eq_lem D δ c 2) H (mvpoly_poly_coeff_ne_zero_lem D c 0 1)
      (mvpoly_poly_coeff_ne_zero_lem D c 0 2) (mvpoly_poly_coeff_ne_zero_lem D c 0 3) (mvpoly_poly_coeff_ne_zero_lem D c 1 3) (mvpoly_poly_coeff_ne_zero_lem D c 2 3) (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)
      h_step_hyp_14068 h_step_hyp_9322 h_le_hyp_5894 hM
  rw [key, map_div₀, map_mul, map_pow, map_pow, h1, h2']
  have hY : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := by
    rw [div_eq_iff two_ne_zero]
    linear_combination (-1 : F) * heq
  rw [hY] at core_arithmetic_eq_lem_21646
  have het : H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) =
      (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) ^ 2 -
      2 * (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) *
        ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) +
      2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) *
          c 3 ^ 4 + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) * (c 3 ^ 4) ^ 2 -
        (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) *
          (c 1 ^ 4 * (c 0 ^ 4 - c 2 ^ 4) + c 2 ^ 4 * (c 0 ^ 4 - c 1 ^ 4)) -
        2 * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * c 1 ^ 4 * c 2 ^ 4) := by
    linear_combination (-(c 3 ^ 4) ^ 2) * heq
  generalize h_tot_deg_le_hyp_6 : norm_le_lem w c = N at *
  generalize h_step_hyp_26526 : max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) = T at *
  generalize h_eq_hyp_4996 : c 0 ^ 4 - c 1 ^ 4 = P at *
  generalize h_step_hyp_19510 : c 0 ^ 4 - c 2 ^ 4 = Q at *
  generalize h_eq_hyp_7670 : c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4 = G at *
  have hP : w P ≤ N ^ 4 := h_eq_hyp_4996 ▸ w.map_sub_le (h_eq_hyp_1426 0) (h_eq_hyp_1426 1)
  have hQ : w Q ≤ N ^ 4 := h_step_hyp_19510 ▸ w.map_sub_le (h_eq_hyp_1426 0) (h_eq_hyp_1426 2)
  have hG : w G ≤ N ^ 4 :=
    h_eq_hyp_7670 ▸ w.map_sub_le (w.map_sub_le (w.map_add_le (h_eq_hyp_1426 0) (h_eq_hyp_1426 3)) (h_eq_hyp_1426 1)) (h_eq_hyp_1426 2)
  have h_le_hyp_1480 : w (P * Q + G * c 3 ^ 4) ≤ N ^ 8 :=
    w.map_add_le ((artin_galois_le_lem_522 w hP hQ).trans_eq (by rw [← pow_add]))
      ((artin_galois_le_lem_522 w hG (h_eq_hyp_1426 3)).trans_eq (by rw [← pow_add]))
  generalize h_tot_deg_le_hyp_96 : P * Q + G * c 3 ^ 4 = Y at *
  have hr : w (H + Y) ≤ w 2 * N ^ 8 := core_arithmetic_eq_lem_21646
  have h_step_hyp_60686 : w H ≤ N ^ 8 := by
    have e : H = (H + Y) - Y := by ring
    rw [e]
    exact w.map_sub_le (hr.trans (mul_le_of_le_one_left' h_val_le_hyp_16)) h_le_hyp_1480
  have IsConvexMeasureExistsPred82 : w (P * Q * G * c 3 ^ 4 + Y * (c 3 ^ 4) ^ 2 - P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P) -
      2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 := by
    have a1 : w (P * Q * G * c 3 ^ 4) ≤ N ^ 16 :=
      (artin_galois_le_lem_522 w (artin_galois_le_lem_522 w (artin_galois_le_lem_522 w hP hQ) hG) (h_eq_hyp_1426 3)).trans_eq
        (by simp only [← pow_add])
    have a2 : w (Y * (c 3 ^ 4) ^ 2) ≤ N ^ 16 :=
      (artin_galois_le_lem_522 w h_le_hyp_1480 (artin_galois_le_lem_764 w (h_eq_hyp_1426 3) 2)).trans_eq
        (by simp only [← pow_add, ← pow_mul])
    have a3 : w (P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P)) ≤ N ^ 16 :=
      (artin_galois_le_lem_522 w (artin_galois_le_lem_522 w hP hQ)
        (w.map_add_le (artin_galois_le_lem_522 w (h_eq_hyp_1426 1) hQ) (artin_galois_le_lem_522 w (h_eq_hyp_1426 2) hP))).trans_eq
        (by simp only [← pow_add])
    have polynomial_rings_le_lem_1128 : w (2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 :=
      (artin_galois_le_lem_522 w (artin_galois_le_lem_522 w (artin_galois_le_lem_522 w
        (artin_galois_le_lem_522 w h_val_le_hyp_16 hP) hQ) (h_eq_hyp_1426 1)) (h_eq_hyp_1426 2)).trans_eq
        (by simp only [one_mul, ← pow_add])
    exact w.map_sub_le (w.map_sub_le (w.map_add_le a1 a2) a3) polynomial_rings_le_lem_1128
  have h_step_hyp_61384 : w (H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) ≤ w 2 * N ^ 16 := by
    rw [het]
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_
    · calc w ((H + Y) ^ 2) ≤ (w 2 * N ^ 8) ^ 2 := artin_galois_le_lem_764 w hr 2
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_pow, pow_two (w 2), ← pow_mul, mul_assoc]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h_val_le_hyp_16)
    · calc w (2 * (H + Y) * Y) ≤ w 2 * (w 2 * N ^ 8) * N ^ 8 :=
            artin_galois_le_lem_522 w (artin_galois_le_lem_522 w le_rfl hr) h_le_hyp_1480
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_assoc, mul_assoc, ← pow_add]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h_val_le_hyp_16)
    · exact artin_galois_le_lem_522 w le_rfl IsConvexMeasureExistsPred82
  have hD : w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * mvpoly_poly_coeff_ne_zero_lem D c 0 3 *
          (c 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 - c 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 1 3) +
        2 * H * (polynomial_rings_eq_lem D δ c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 * c 1 ^ 14 - polynomial_rings_eq_lem D δ c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 * c 2 ^ 14)) ≤
      w 2 * T ^ 2 * N ^ 27 := by
    refine w.map_add_le ?_ ?_
    · refine (artin_galois_le_lem_522 w (artin_galois_le_lem_522 w h_step_hyp_61384 (matrix_linear_eq_lem_8968 0 3))
        (w.map_sub_le (artin_galois_le_lem_522 w (artin_galois_le_lem_764 w (hci 2) 7) (matrix_linear_eq_lem_8968 2 3))
          (artin_galois_le_lem_522 w (artin_galois_le_lem_764 w (hci 1) 7) (matrix_linear_eq_lem_8968 1 3)))).trans_eq ?_
      rw [show (27 : ℕ) = 16 + 2 + 7 + 2 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    · refine (artin_galois_le_lem_522 w (artin_galois_le_lem_522 w le_rfl h_step_hyp_60686)
        (w.map_sub_le
          (artin_galois_le_lem_522 w (artin_galois_le_lem_522 w (hmi 2) (matrix_linear_eq_lem_8968 1 3))
            (artin_galois_le_lem_764 w (hci 1) 14))
          (artin_galois_le_lem_522 w (artin_galois_le_lem_522 w (hmi 1) (matrix_linear_eq_lem_8968 2 3))
            (artin_galois_le_lem_764 w (hci 2) 14)))).trans_eq ?_
      rw [show (27 : ℕ) = 8 + 3 + 2 + 14 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
  calc N * (w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * mvpoly_poly_coeff_ne_zero_lem D c 0 3 *
          (c 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 - c 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 1 3) +
        2 * H * (polynomial_rings_eq_lem D δ c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 * c 1 ^ 14 - polynomial_rings_eq_lem D δ c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 * c 2 ^ 14)) /
        (N ^ 14 * N ^ 14)) ≤ N * (w 2 * T ^ 2 * N ^ 27 / (N ^ 14 * N ^ 14)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' le_rfl (mul_le_mul' hD le_rfl)
    _ = w 2 * T ^ 2 * (N ^ 27 * (N ^ 27)⁻¹) * (N * N⁻¹) := by
        rw [← pow_add, show 14 + 14 = 27 + 1 from rfl, pow_succ N 27, div_eq_mul_inv, mul_inv]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = w 2 * T ^ 2 := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hN), mul_inv_cancel₀ hN, mul_one, mul_one]

theorem artin_galois_eq_lem_4002 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : w (c 0) ≠ norm_le_lem w c)
    (h1 : w (c 1) ≠ norm_le_lem w c) : w (c 2) = norm_le_lem w c := by
  by_contra h2
  have hle : ∀ j, w (c j) ≤ norm_le_lem w c := fun j =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => w (c i))
  have hi' : norm_le_lem w c = w (c i) := hi
  have h3 : w (c 3) = norm_le_lem w c := by
    fin_cases i
    · exact absurd hi'.symm h0
    · exact absurd hi'.symm h1
    · exact absurd hi'.symm h2
    · exact hi'.symm
  have hlt : ∀ j, w (c j) ≠ norm_le_lem w c → w (c j) ^ 8 < norm_le_lem w c ^ 8 := fun j hj =>
    pow_lt_pow_left₀ (lt_of_le_of_ne (hle j) hj) zero_le (by norm_num)
  have hL : w (c 0 ^ 8 + c 3 ^ 8) = norm_le_lem w c ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, h3]
    rw [map_pow, map_pow, h3]
    exact hlt 0 h0
  have hR : w (c 1 ^ 8 + c 2 ^ 8) < norm_le_lem w c ^ 8 := by
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]; exact hlt 1 h1
    · rw [map_pow]; exact hlt 2 h2
  rw [heq] at hL
  exact absurd hL (ne_of_lt hR)

theorem artin_galois_eq_lem_746 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) :
    polynomial_rings_eq_lem D δ a 0 = 4 * (a 1 * D (a 2) * δ (a 3) - a 1 * δ (a 2) * D (a 3) - D (a 1) * a 2 * δ (a 3)
      + D (a 1) * δ (a 2) * a 3 + δ (a 1) * a 2 * D (a 3) - δ (a 1) * D (a 2) * a 3) := by
  simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Matrix.of_apply, Function.comp]
  simp [Fin.succAbove]

theorem artin_galois_eq_zero_lem_438 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have h := hap.mul 0 0
    simpa using h
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simpa using h
  have hm := hap.add 1 (-1)
  simp only [Nat.cast_ofNat, add_neg_cancel, h0, w.map_one, w.map_neg, max_self, mul_one] at hm
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  refine ⟨h0, h1, ?_⟩
  rw [e]
  exact w.map_sub_le (by rwa [w.map_neg]) h1

theorem artin_galois_lt_lem_868 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have hw := artin_galois_eq_lem_198 w hζ
  have sq : ∀ y : F, w (y ^ 2) < 1 → w y < 1 := by
    intro y hy
    rw [w.map_pow] at hy
    by_contra hc
    exact absurd hy (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))
  have h_step_hyp_16294 : ∀ n : ℕ, w (2 * ζ ^ n) < 1 := by
    intro n
    rw [w.map_mul, w.map_pow, hw, one_pow, mul_one]
    exact h2
  have polynomial_rings_le_lem_1128 : w (ζ ^ 4 + 1) < 1 := by
    apply sq
    have : (ζ ^ 4 + 1) ^ 2 = 2 * ζ ^ 4 := by linear_combination hζ
    rw [this]
    exact h_step_hyp_16294 4
  have a2 : w (ζ ^ 2 + 1) < 1 := by
    apply sq
    have : (ζ ^ 2 + 1) ^ 2 = (ζ ^ 4 + 1) + 2 * ζ ^ 2 := by ring
    rw [this]
    exact w.map_add_lt polynomial_rings_le_lem_1128 (h_step_hyp_16294 2)
  have a1 : w (ζ + 1) < 1 := by
    apply sq
    have : (ζ + 1) ^ 2 = (ζ ^ 2 + 1) + 2 * ζ ^ 1 := by ring
    rw [this]
    exact w.map_add_lt a2 (h_step_hyp_16294 1)
  have : ζ - 1 = (ζ + 1) + -(2 * ζ ^ 0) := by ring
  rw [this]
  exact w.map_add_lt a1 (by rw [w.map_neg]; exact h_step_hyp_16294 0)

theorem artin_galois_le_lem_1356 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) {ζ : F} (hζ : ζ ^ 8 = -1) : w (4 * ζ * δ ζ - ζ ^ 6) ≤ w 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hw := artin_galois_eq_lem_198 w hζ
  have h_ne_zero_hyp_740 : (2 : F) ≠ 0 := two_ne_zero
  have core_arithmetic_exists_lem_718 : w 2 ≠ 0 := (w.ne_zero_iff).mpr h_ne_zero_hyp_740
  have h_val_le_hyp_16 : w 2 ≤ 1 := h2.le
  obtain ⟨-, -, hm1⟩ := artin_galois_eq_zero_lem_438 w δ hap
  have hB := (hR K F w δ h2 hap).2 ζ (artin_galois_lt_lem_868 w h2 hζ)
  have witt_subspace_eq_lem_2668 : ζ ^ 8 - 1 = -2 := by rw [hζ]; norm_num
  rw [witt_subspace_eq_lem_2668] at hB
  have hmax : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [w.map_mul]
      have : w (ζ ^ 2 - 1) ≤ 1 :=
        w.map_sub_le (by rw [w.map_pow, hw, one_pow]) (by rw [w.map_one])
      calc w 2 * w (ζ ^ 2 - 1) ≤ w 2 * 1 := mul_le_mul' le_rfl this
        _ = w 2 := mul_one _
    · have : (4 : F) = 2 * 2 := by norm_num
      rw [this, w.map_mul]
      calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul' le_rfl h_val_le_hyp_16
        _ = w 2 := mul_one _
    · rw [w.map_neg]
  have hA := le_trans hB hmax
  have hmul := hap.mul (-1) 2
  have hpr := hap.prime
  simp only [Nat.cast_ofNat] at hmul hpr
  rw [w.map_neg, w.map_one, one_mul] at hmul
  have hsum : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have e : δ (-2) + 2 = (δ (-1 * 2) - -1 * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) := by
      rw [show (-1 : F) * 2 = -2 by norm_num]
      ring
    rw [e]
    refine w.map_add_le (w.map_sub_le hmul hpr) ?_
    rw [w.map_mul]
    exact mul_le_mul' le_rfl hm1
  have h_le_hyp_1738 : w ((δ (-2) + 2) / 2) ≤ w 2 := by
    rw [w.map_div, div_le_iff₀ (zero_lt_iff.mpr core_arithmetic_exists_lem_718)]
    exact hsum
  have key : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) ≤ w 2 := by
    have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
        (δ (-2) + 2) / 2 - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by
      rw [add_div, div_self h_ne_zero_hyp_740]
      ring
    rw [e]
    exact w.map_sub_le h_le_hyp_1738 hA
  have core_arithmetic_eq_lem_18972 : ζ ^ 6 * (4 * ζ * δ ζ - ζ ^ 6) = 4 * ζ ^ 7 * δ ζ + ζ ^ 4 := by
    linear_combination (-ζ ^ 4) * hζ
  rw [← core_arithmetic_eq_lem_18972, w.map_mul, w.map_pow, hw, one_pow, one_mul] at key
  exact key

theorem artin_galois_prop_lem_202 {F : Type} [Field F] (w : Valuation F Γ) (N Q : Γ) (h2 : w 2 < 1)
    (z t M c1 c2 h_step_hyp_13354 h_le_hyp_14884 h_step_hyp_39240 h_step_hyp_27934 e1 matrix_linear_eq_lem_9940 : F) (hz : w z = 1) (ht : w (t - z ^ 6) ≤ w 2)
    (hc1 : w c1 ≤ N) (norm_le_lem_26 : w c2 ≤ N) (h13 : w h_step_hyp_13354 ≤ Q * N ^ 2) (h23 : w h_le_hyp_14884 ≤ Q * N ^ 2)
    (h21 : w h_step_hyp_39240 ≤ Q * N ^ 2) (h32 : w h_step_hyp_27934 ≤ Q * N ^ 2) (hM : w M ≤ Q * N ^ 3)
    (he1 : w e1 ≤ w 2 * N) (h_eq_hyp_1590 : w matrix_linear_eq_lem_9940 ≤ w 2 * N) :
    w ((4 * z * (matrix_linear_eq_lem_9940 * h_step_hyp_39240 + e1 * h_step_hyp_27934)) *
        (2 * (-(z ^ 2 * M) - t * (c2 * h_step_hyp_13354)) + 4 * z * (matrix_linear_eq_lem_9940 * h_step_hyp_39240 + e1 * h_step_hyp_27934)) +
      2 * z ^ 2 * t * M * (c2 * h_step_hyp_13354) + (t - z ^ 6) * (t - z ^ 6 + 2 * z ^ 6) * (c2 * h_step_hyp_13354) ^ 2 -
      2 * z ^ 4 * c1 * c2 * h_step_hyp_13354 * h_le_hyp_14884) ≤ w 2 * (Q ^ 2 * N ^ 6) := by
  have h_val_le_hyp_16 : w 2 ≤ 1 := h2.le
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]
    exact mul_le_one' h_val_le_hyp_16 h_val_le_hyp_16
  have h_riemann_zeta_ne_zero_hyp : w (z ^ 6) = 1 := by rw [w.map_pow, hz, one_pow]
  have h_norm_le_hyp_118 : w t ≤ 1 := by
    have : t = (t - z ^ 6) + z ^ 6 := by ring
    rw [this]
    exact w.map_add_le (ht.trans h_val_le_hyp_16) h_riemann_zeta_ne_zero_hyp.le
  have val_fld_1674 : w (t - z ^ 6 + 2 * z ^ 6) ≤ 1 :=
    w.map_add_le (ht.trans h_val_le_hyp_16) (by rw [w.map_mul, h_riemann_zeta_ne_zero_hyp, mul_one]; exact h_val_le_hyp_16)
  have hP : w (c2 * h_step_hyp_13354) ≤ Q * N ^ 3 := by
    rw [w.map_mul]
    calc w c2 * w h_step_hyp_13354 ≤ N * (Q * N ^ 2) := mul_le_mul' norm_le_lem_26 h13
      _ = Q * N ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hR : w (4 * z * (matrix_linear_eq_lem_9940 * h_step_hyp_39240 + e1 * h_step_hyp_27934)) ≤ w 2 * (Q * N ^ 3) := by
    have hs : w (matrix_linear_eq_lem_9940 * h_step_hyp_39240 + e1 * h_step_hyp_27934) ≤ w 2 * (Q * N ^ 3) := by
      apply w.map_add_le
      · rw [w.map_mul]
        calc w matrix_linear_eq_lem_9940 * w h_step_hyp_39240 ≤ (w 2 * N) * (Q * N ^ 2) := mul_le_mul' h_eq_hyp_1590 h21
          _ = w 2 * (Q * N ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · rw [w.map_mul]
        calc w e1 * w h_step_hyp_27934 ≤ (w 2 * N) * (Q * N ^ 2) := mul_le_mul' he1 h32
          _ = w 2 * (Q * N ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [w.map_mul, w.map_mul, hz, mul_one]
    calc w 4 * w (matrix_linear_eq_lem_9940 * h_step_hyp_39240 + e1 * h_step_hyp_27934) ≤ 1 * (w 2 * (Q * N ^ 3)) := mul_le_mul' h4 hs
      _ = w 2 * (Q * N ^ 3) := one_mul _
  have hY : w (2 * (-(z ^ 2 * M) - t * (c2 * h_step_hyp_13354)) + 4 * z * (matrix_linear_eq_lem_9940 * h_step_hyp_39240 + e1 * h_step_hyp_27934)) ≤
      Q * N ^ 3 := by
    apply w.map_add_le
    · have core_arithmetic_prop_lem_2620 : w (-(z ^ 2 * M) - t * (c2 * h_step_hyp_13354)) ≤ Q * N ^ 3 := by
        apply w.map_sub_le
        · rw [w.map_neg, w.map_mul, w.map_pow, hz, one_pow, one_mul]
          exact hM
        · rw [w.map_mul]
          calc w t * w (c2 * h_step_hyp_13354) ≤ 1 * (Q * N ^ 3) := mul_le_mul' h_norm_le_hyp_118 hP
            _ = Q * N ^ 3 := one_mul _
      rw [w.map_mul]
      calc w 2 * w (-(z ^ 2 * M) - t * (c2 * h_step_hyp_13354)) ≤ 1 * (Q * N ^ 3) := mul_le_mul' h_val_le_hyp_16 core_arithmetic_prop_lem_2620
        _ = Q * N ^ 3 := one_mul _
    · calc w (4 * z * (matrix_linear_eq_lem_9940 * h_step_hyp_39240 + e1 * h_step_hyp_27934)) ≤ w 2 * (Q * N ^ 3) := hR
        _ ≤ 1 * (Q * N ^ 3) := mul_le_mul' h_val_le_hyp_16 le_rfl
        _ = Q * N ^ 3 := one_mul _
  have t1 : w ((4 * z * (matrix_linear_eq_lem_9940 * h_step_hyp_39240 + e1 * h_step_hyp_27934)) *
      (2 * (-(z ^ 2 * M) - t * (c2 * h_step_hyp_13354)) + 4 * z * (matrix_linear_eq_lem_9940 * h_step_hyp_39240 + e1 * h_step_hyp_27934))) ≤
      w 2 * (Q ^ 2 * N ^ 6) := by
    rw [w.map_mul]
    calc _ ≤ (w 2 * (Q * N ^ 3)) * (Q * N ^ 3) := mul_le_mul' hR hY
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have t2 : w (2 * z ^ 2 * t * M * (c2 * h_step_hyp_13354)) ≤ w 2 * (Q ^ 2 * N ^ 6) := by
    have e : w (2 * z ^ 2 * t * M * (c2 * h_step_hyp_13354)) = w 2 * w t * w M * w (c2 * h_step_hyp_13354) := by
      rw [w.map_mul (2 * z ^ 2 * t * M), w.map_mul (2 * z ^ 2 * t), w.map_mul (2 * z ^ 2),
        w.map_mul 2, w.map_pow, hz, one_pow, mul_one]
    rw [e]
    calc _ ≤ w 2 * 1 * (Q * N ^ 3) * (Q * N ^ 3) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl h_norm_le_hyp_118) hM) hP
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl
  have matrix_linear_le_lem_2088 : w ((t - z ^ 6) * (t - z ^ 6 + 2 * z ^ 6) * (c2 * h_step_hyp_13354) ^ 2) ≤
      w 2 * (Q ^ 2 * N ^ 6) := by
    rw [w.map_mul, w.map_mul, w.map_pow]
    calc _ ≤ w 2 * 1 * (Q * N ^ 3) ^ 2 :=
          mul_le_mul' (mul_le_mul' ht val_fld_1674) (pow_le_pow_left' hP 2)
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have matrix_linear_lt_lem_352 : w (2 * z ^ 4 * c1 * c2 * h_step_hyp_13354 * h_le_hyp_14884) ≤ w 2 * (Q ^ 2 * N ^ 6) := by
    have e : w (2 * z ^ 4 * c1 * c2 * h_step_hyp_13354 * h_le_hyp_14884) = w 2 * w c1 * w c2 * w h_step_hyp_13354 * w h_le_hyp_14884 := by
      simp only [w.map_mul, w.map_pow, hz, one_pow, mul_one]
    rw [e]
    calc _ ≤ w 2 * N * N * (Q * N ^ 2) * (Q * N ^ 2) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hc1) norm_le_lem_26) h13) h23
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl
  exact w.map_sub_le (w.map_add_le (w.map_add_le t1 t2) matrix_linear_le_lem_2088) matrix_linear_lt_lem_352

theorem artin_galois_le_lem_1250 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (coeff_ne_zero_of_val_lem : ∀ j, c j ≠ 0) (y : K) (hy : y ^ 8 = -1) (h0 : w (c 0) = norm_le_lem w c) :
    ∃ u : F, w u = 1 ∧ norm_le_lem w c * w (coreArithmeticDef_394 D δ (lin_indep_exists_lem (algebraMap K F y) 2 c) - u * coreArithmeticDef_394 D δ c) ≤
      w 2 * max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) ^ 2 := by
  have hζ : (algebraMap K F y) ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have h_step_hyp_21540 : D (algebraMap K F y) = 0 := D.map_algebraMap y
  have ht := artin_galois_le_lem_1356 (K := K) hR w δ h2 hap hζ
  generalize algebraMap K F y = ζ at hζ h_step_hyp_21540 ht ⊢
  have hw := artin_galois_eq_lem_198 w hζ
  have h_eq_hyp_8532 : ∀ x, D (ζ * x) = ζ * D x := by
    intro x
    rw [D.leibniz, h_step_hyp_21540, smul_zero, add_zero, smul_eq_mul]
  refine ⟨ζ ^ 4, by rw [w.map_pow, hw, one_pow], ?_⟩
  have hc0 : c 0 ≠ 0 := coeff_ne_zero_of_val_lem 0
  have val_fld_4070 : norm_le_lem w c ≠ 0 := by rw [← h0]; exact (w.ne_zero_iff).mpr hc0
  have hci : ∀ i, w (c i) ≤ norm_le_lem w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have matrix_linear_eq_lem_8968 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) * norm_le_lem w c ^ 2 := by
    intro i j
    have h1 : w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
      unfold tensor_liouville_eq_lem
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hmi : w (polynomial_rings_eq_lem D δ c 0) ≤ max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) * norm_le_lem w c ^ 3 := by
    have h1 : mvpolyPolySumDef_62 D w δ c 0 ≤ matrix_linear_ne_zero_lem_760 D w δ c := Finset.le_sup (f := mvpolyPolySumDef_62 D w δ c) (Finset.mem_univ 0)
    have h3 : w (polynomial_rings_eq_lem D δ c 0) = mvpolyPolySumDef_62 D w δ c 0 * norm_le_lem w c ^ 3 := by
      unfold mvpolyPolySumDef_62
      rw [div_mul_cancel₀ _ (pow_ne_zero 3 val_fld_4070)]
    rw [h3]
    exact mul_le_mul' (h1.trans (le_max_right _ _)) le_rfl
  rw [artin_galois_eq_lem_746] at hmi
  have he : ∀ i, w (δ (ζ * c i) - ζ * δ (c i) - c i * δ ζ) ≤ w 2 * norm_le_lem w c := by
    intro i
    have h := hap.mul ζ (c i)
    simp only [Nat.cast_ofNat] at h
    rw [hw, one_mul] at h
    exact h.trans (mul_le_mul' le_rfl (hci i))
  have linear_recurrence_eq_lem_96 : lin_indep_exists_lem ζ 2 c 0 = c 0 := rfl
  have f1 : lin_indep_exists_lem ζ 2 c 1 = ζ * c 3 := rfl
  have f2 : lin_indep_exists_lem ζ 2 c 2 = c 2 := rfl
  have linear_recurrence_eq_lem_228 : lin_indep_exists_lem ζ 2 c 3 = ζ * c 1 := rfl
  have h7 : c 0 ^ 7 ≠ 0 := pow_ne_zero 7 hc0
  have coreArithmeticDef_2274 : coreArithmeticDef_394 D δ (lin_indep_exists_lem ζ 2 c) * c 0 ^ 7 - ζ ^ 4 * (coreArithmeticDef_394 D δ c * c 0 ^ 7) =
      (4 * ζ * ((δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * (c 2 * D (c 1) - c 1 * D (c 2)) +
          (δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * (c 3 * D (c 2) - c 2 * D (c 3)))) *
        (2 * (-(ζ ^ 2 * (4 * (c 1 * D (c 2) * δ (c 3) - c 1 * δ (c 2) * D (c 3) -
            D (c 1) * c 2 * δ (c 3) + D (c 1) * δ (c 2) * c 3 + δ (c 1) * c 2 * D (c 3) -
            δ (c 1) * D (c 2) * c 3))) - 4 * ζ * δ ζ * (c 2 * (c 1 * D (c 3) - c 3 * D (c 1)))) +
          4 * ζ * ((δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * (c 2 * D (c 1) - c 1 * D (c 2)) +
            (δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * (c 3 * D (c 2) - c 2 * D (c 3)))) +
      2 * ζ ^ 2 * (4 * ζ * δ ζ) * (4 * (c 1 * D (c 2) * δ (c 3) - c 1 * δ (c 2) * D (c 3) -
          D (c 1) * c 2 * δ (c 3) + D (c 1) * δ (c 2) * c 3 + δ (c 1) * c 2 * D (c 3) -
          δ (c 1) * D (c 2) * c 3)) * (c 2 * (c 1 * D (c 3) - c 3 * D (c 1))) +
      (4 * ζ * δ ζ - ζ ^ 6) * (4 * ζ * δ ζ - ζ ^ 6 + 2 * ζ ^ 6) *
        (c 2 * (c 1 * D (c 3) - c 3 * D (c 1))) ^ 2 -
      2 * ζ ^ 4 * c 1 * c 2 * (c 1 * D (c 3) - c 3 * D (c 1)) *
        (c 2 * D (c 3) - c 3 * D (c 2)) := by
    simp only [coreArithmeticDef_394, artin_galois_eq_lem_746, linear_recurrence_eq_lem_96, f1, f2, linear_recurrence_eq_lem_228, mvpoly_poly_coeff_ne_zero_lem, h_eq_hyp_8532]
    rw [div_mul_cancel₀ _ h7, div_mul_cancel₀ _ h7]
    linear_combination (ζ ^ 4 * (c 2 * (c 1 * D (c 3) - c 3 * D (c 1))) ^ 2) * hζ
  have hT := artin_galois_prop_lem_202 w (norm_le_lem w c) (max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c)) h2 ζ (4 * ζ * δ ζ)
    (4 * (c 1 * D (c 2) * δ (c 3) - c 1 * δ (c 2) * D (c 3) - D (c 1) * c 2 * δ (c 3) +
      D (c 1) * δ (c 2) * c 3 + δ (c 1) * c 2 * D (c 3) - δ (c 1) * D (c 2) * c 3))
    (c 1) (c 2) (c 1 * D (c 3) - c 3 * D (c 1)) (c 2 * D (c 3) - c 3 * D (c 2))
    (c 2 * D (c 1) - c 1 * D (c 2)) (c 3 * D (c 2) - c 2 * D (c 3))
    (δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ)
    hw ht (hci 1) (hci 2) (matrix_linear_eq_lem_8968 1 3) (matrix_linear_eq_lem_8968 2 3) (matrix_linear_eq_lem_8968 2 1) (matrix_linear_eq_lem_8968 3 2) hmi (he 1) (he 3)
  rw [← coreArithmeticDef_2274] at hT
  have e : coreArithmeticDef_394 D δ (lin_indep_exists_lem ζ 2 c) * c 0 ^ 7 - ζ ^ 4 * (coreArithmeticDef_394 D δ c * c 0 ^ 7) =
      (coreArithmeticDef_394 D δ (lin_indep_exists_lem ζ 2 c) - ζ ^ 4 * coreArithmeticDef_394 D δ c) * c 0 ^ 7 := by ring
  rw [e, w.map_mul, w.map_pow, h0] at hT
  have core_arithmetic_eq_lem_23628 : (0 : Γ) < norm_le_lem w c ^ 6 := zero_lt_iff.mpr (pow_ne_zero 6 val_fld_4070)
  have e2 : norm_le_lem w c * w (coreArithmeticDef_394 D δ (lin_indep_exists_lem ζ 2 c) - ζ ^ 4 * coreArithmeticDef_394 D δ c) =
      w (coreArithmeticDef_394 D δ (lin_indep_exists_lem ζ 2 c) - ζ ^ 4 * coreArithmeticDef_394 D δ c) * norm_le_lem w c ^ 7 / norm_le_lem w c ^ 6 := by
    rw [eq_div_iff (pow_ne_zero 6 val_fld_4070)]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  rw [e2, div_le_iff₀ core_arithmetic_eq_lem_23628]
  calc _ ≤ w 2 * (max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) ^ 2 * norm_le_lem w c ^ 6) := hT
    _ = w 2 * max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) ^ 2 * norm_le_lem w c ^ 6 := (mul_assoc _ _ _).symm

theorem artin_galois_le_lem_2898 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (h2 : w 2 < 1) (h_le_hyp_11598 : (2 : F) ≠ 0) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) ≤ w 2 := by
  have hz := artin_galois_eq_lem_198 w hζ
  have hii : ζ ^ 4 * ζ ^ 4 = -1 := by linear_combination hζ
  have hwi : w (ζ ^ 4) = 1 := by rw [w.map_pow, hz, one_pow]
  have core_arithmetic_exists_lem_718 : w 2 ≠ 0 := (w.ne_zero_iff).mpr h_le_hyp_11598
  have h_ne_zero_hyp_236 : w 2 ≤ 1 := h2.le
  have matrix_linear_le_lem_250 := hap.add
  have hmul := hap.mul
  have hpr := hap.prime
  simp only [Nat.cast_ofNat] at matrix_linear_le_lem_250 hmul hpr
  have d0 : δ 0 = 0 := by
    have := hmul 0 0
    simp only [mul_zero, zero_mul, sub_zero, w.map_zero] at this
    exact (w.zero_iff).mp (le_antisymm this zero_le)
  have d1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simp only [mul_one, one_mul, w.map_one] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, w.map_neg] at this
  have matrix_eq_lem_2814 : w (δ (-1)) ≤ w 2 := by
    have := matrix_linear_le_lem_250 1 (-1)
    rw [add_neg_cancel, d0, w.map_one, w.map_neg, w.map_one, max_self, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rwa [w.map_neg]) d1
  have matrixDetMatrixDef_20 : w (δ (ζ ^ 4)) ≤ 1 := by
    have := hmul (ζ ^ 4) (ζ ^ 4)
    rw [hii, hwi, mul_one, mul_one] at this
    have e : 2 * ζ ^ 4 * δ (ζ ^ 4) =
        δ (-1) - (δ (-1) - ζ ^ 4 * δ (ζ ^ 4) - ζ ^ 4 * δ (ζ ^ 4)) := by ring
    have h : w (2 * ζ ^ 4 * δ (ζ ^ 4)) ≤ w 2 := by rw [e]; exact w.map_sub_le matrix_eq_lem_2814 this
    rw [w.map_mul, w.map_mul, hwi, mul_one] at h
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr core_arithmetic_exists_lem_718)).mp (by rwa [mul_one])
  have core_arithmetic_eq_lem_15176 : (1 + ζ ^ 4) * (1 + ζ ^ 4) = 2 * ζ ^ 4 := by linear_combination hii
  have hwv : w (1 + ζ ^ 4) ≤ 1 := by
    have := w.map_add 1 (ζ ^ 4)
    rwa [w.map_one, hwi, max_self] at this
  have PolynomialRingsNs1846 := hmul (1 + ζ ^ 4) (1 + ζ ^ 4)
  rw [← w.map_mul, core_arithmetic_eq_lem_15176, w.map_mul, hwi, mul_one] at PolynomialRingsNs1846
  have PolynomialRingsNs1210 := matrix_linear_le_lem_250 1 (ζ ^ 4)
  rw [w.map_one, hwi, max_self, mul_one] at PolynomialRingsNs1210
  have PolynomialRingsNs1130 := hmul 2 (ζ ^ 4)
  rw [hwi, mul_one] at PolynomialRingsNs1130
  have matrix_linear_eq_lem_662 : 2 * ζ ^ 4 * (1 - δ (ζ ^ 4)) =
      (δ (2 * ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4)) +
      2 * (1 + ζ ^ 4) * (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4)) + 2 * (1 + ζ ^ 4) * δ 1 -
      (δ (2 * ζ ^ 4) - 2 * δ (ζ ^ 4) - ζ ^ 4 * δ 2) - ζ ^ 4 * (δ 2 - 2) := by ring
  have polynomial_rings_eq_lem_4406 : ∀ x : F, w x ≤ w 2 → w (2 * (1 + ζ ^ 4) * x) ≤ w 2 * w 2 := by
    intro x hx
    rw [w.map_mul, w.map_mul]
    calc w 2 * w (1 + ζ ^ 4) * w x ≤ w 2 * 1 * w 2 := by gcongr
      _ = w 2 * w 2 := by rw [mul_one]
  have h4 : w (2 * ζ ^ 4 * (1 - δ (ζ ^ 4))) ≤ w 2 * w 2 := by
    rw [matrix_linear_eq_lem_662]
    refine w.map_sub_le (w.map_sub_le (w.map_add_le (w.map_add_le PolynomialRingsNs1846 (polynomial_rings_eq_lem_4406 _ PolynomialRingsNs1210))
      (polynomial_rings_eq_lem_4406 _ (d1.trans (le_of_eq rfl)))) PolynomialRingsNs1130) ?_
    rw [w.map_mul, hwi, one_mul]; exact hpr
  have hi1 : w (1 - δ (ζ ^ 4)) ≤ w 2 := by
    rw [w.map_mul, w.map_mul, hwi, mul_one] at h4
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr core_arithmetic_exists_lem_718)).mp h4
  have MatrixLinearNs1718 := hmul ζ ζ
  rw [hz, mul_one, mul_one] at MatrixLinearNs1718
  have WittSubspaceNs1126 := hmul (ζ * ζ) (ζ * ζ)
  rw [w.map_mul, hz, mul_one, mul_one, mul_one] at WittSubspaceNs1126
  have h_step_hyp_11988 : ζ * ζ * (ζ * ζ) = ζ ^ 4 := by ring
  rw [h_step_hyp_11988] at WittSubspaceNs1126
  have h5 : w (δ (ζ ^ 4) - 4 * ζ ^ 3 * δ ζ) ≤ w 2 := by
    have e : δ (ζ ^ 4) - 4 * ζ ^ 3 * δ ζ =
        (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) +
        2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) := by ring
    rw [e]
    refine w.map_add_le WittSubspaceNs1126 ?_
    rw [w.map_mul, w.map_mul, w.map_mul, hz, mul_one, mul_one]
    calc w 2 * w (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) ≤ 1 * w 2 := by gcongr
      _ = w 2 := one_mul _
  have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
      ζ ^ 4 * (-(δ (ζ ^ 4) - 4 * ζ ^ 3 * δ ζ) - (1 - δ (ζ ^ 4)) + 2) := by ring
  rw [e, w.map_mul, hwi, one_mul]
  exact w.map_add_le (w.map_sub_le (by rwa [w.map_neg]) hi1) le_rfl

theorem artin_galois_eq_lem_9030 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) :
    mvpolyPolyMvpolyDef D a b 2 = a 0 * D (a 1) * b 3 - a 0 * b 1 * D (a 3) - D (a 0) * a 1 * b 3 +
      D (a 0) * b 1 * a 3 + b 0 * a 1 * D (a 3) - b 0 * D (a 1) * a 3 := by
  rw [mvpolyPolyMvpolyDef, Matrix.det_fin_three]
  rfl

theorem artin_galois_le_lem_2496 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (coeff_ne_zero_of_val_lem : ∀ j, c j ≠ 0) (y : K) (hy : y ^ 8 = -1) (h0 : w (c 0) < norm_le_lem w c)
    (h2' : w (c 2) = norm_le_lem w c) :
    ∃ u : F, w u = 1 ∧ norm_le_lem w c * w (coreArithmeticDef_1270 D δ (lin_indep_exists_lem (algebraMap K F y) 2 c) - u * coreArithmeticDef_1270 D δ c) ≤
      w 2 * max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) ^ 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_le_hyp_11598 : (2 : F) ≠ 0 := two_ne_zero
  have hζ : (algebraMap K F y) ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have h_step_hyp_21540 : D (algebraMap K F y) = 0 := D.map_algebraMap y
  generalize algebraMap K F y = ζ at hζ h_step_hyp_21540 ⊢
  have h_lt_hyp_498 := artin_galois_eq_lem_198 w hζ
  have h_eq_hyp_8532 : ∀ x, D (ζ * x) = ζ * D x := by
    intro x; rw [D.leibniz, h_step_hyp_21540, smul_zero, add_zero, smul_eq_mul]
  refine ⟨ζ ^ 4, by rw [w.map_pow, h_lt_hyp_498, one_pow], ?_⟩
  have hmul := hap.mul
  simp only [Nat.cast_ofNat] at hmul
  have val_fld_4070 : norm_le_lem w c ≠ 0 := by rw [← h2']; exact (w.ne_zero_iff).mpr (coeff_ne_zero_of_val_lem 2)
  have hc : ∀ i, w (c i) ≤ norm_le_lem w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hP : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) * norm_le_lem w c ^ 2 := by
    intro i j
    have h1 : w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
      unfold tensor_liouville_eq_lem
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have matrix_linear_eq_zero_lem_508 : w (polynomial_rings_eq_lem D δ c 2) ≤ max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) * norm_le_lem w c ^ 3 := by
    have h1 : mvpolyPolySumDef_62 D w δ c 2 ≤ matrix_linear_ne_zero_lem_760 D w δ c :=
      Finset.le_sup (f := mvpolyPolySumDef_62 D w δ c) (Finset.mem_univ 2)
    have h3 : w (polynomial_rings_eq_lem D δ c 2) = mvpolyPolySumDef_62 D w δ c 2 * norm_le_lem w c ^ 3 := by
      unfold mvpolyPolySumDef_62; rw [div_mul_cancel₀ _ (pow_ne_zero 3 val_fld_4070)]
    rw [h3]; exact mul_le_mul' (h1.trans (le_max_right _ _)) le_rfl
  have he : ∀ i, w (δ (ζ * c i) - ζ * δ (c i) - c i * δ ζ) ≤ w 2 * norm_le_lem w c := by
    intro i
    have := hmul ζ (c i)
    rw [h_lt_hyp_498, one_mul] at this
    exact this.trans (mul_le_mul' le_rfl (hc i))
  have hs := artin_galois_le_lem_2898 w δ hap h2 h_le_hyp_11598 hζ
  have h_ne_zero_hyp_236 : w 2 ≤ 1 := h2.le
  have hc0 := hc 0
  have hc1 := hc 1
  have norm_le_lem_26 := hc 2
  have hc3 := hc 3
  have h_le_hyp_9974 := hP 1 3
  have h_le_hyp_5154 := hP 0 3
  have h_step_hyp_54066 := hP 0 1
  have he1 := he 1
  have h_eq_hyp_1590 := he 3
  have sumDef_588 : lin_indep_exists_lem ζ 2 c = ![c 0, ζ * c 3, c 2, ζ * c 1] := rfl
  rw [sumDef_588]
  have matrix_linear_eq_lem_4104 : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 0 = c 0 := rfl
  have mvpoly_poly_eq_lem_1986 : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 1 = ζ * c 3 := rfl
  have polynomial_rings_eq_lem_4406 : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 2 = c 2 := rfl
  have polynomial_rings_eq_lem_3516 : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 3 = ζ * c 1 := rfl
  have h_step_hyp_21612 : mvpoly_poly_coeff_ne_zero_lem D ![c 0, ζ * c 3, c 2, ζ * c 1] 1 3 = -(ζ ^ 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3) := by
    simp only [mvpoly_poly_coeff_ne_zero_lem, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_3516, h_eq_hyp_8532]; ring
  have h_step_hyp_5156 : mvpoly_poly_coeff_ne_zero_lem D ![c 0, ζ * c 3, c 2, ζ * c 1] 0 1 = ζ * mvpoly_poly_coeff_ne_zero_lem D c 0 3 := by
    simp only [mvpoly_poly_coeff_ne_zero_lem, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, h_eq_hyp_8532]; ring
  have hbe : artinGaloisDef_44 ![c 0, ζ * c 3, c 2, ζ * c 1] = c 1 ^ 8 + c 2 ^ 8 := by
    simp only [artinGaloisDef_44, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986]; linear_combination heq - c 3 ^ 8 * hζ
  have h_step_hyp_3000 : c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 = c 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 3 - c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 := by
    simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
  have h_step_hyp_45030 : polynomial_rings_eq_lem D δ ![c 0, ζ * c 3, c 2, ζ * c 1] 2 =
      ζ ^ 2 * (-(polynomial_rings_eq_lem D δ c 2) + ζ ^ 4 * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 3) +
      (4 * ζ * ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * mvpoly_poly_coeff_ne_zero_lem D c 0 3 -
        (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * mvpoly_poly_coeff_ne_zero_lem D c 0 1) +
        ζ ^ 2 * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 * -(4 * ζ ^ 7 * δ ζ + ζ ^ 4)) := by
    simp only [polynomial_rings_eq_lem, artin_galois_eq_lem_9030, Function.comp_apply, mvpoly_poly_coeff_ne_zero_lem, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_3516, h_eq_hyp_8532]
    linear_combination 4 * ζ * δ ζ * c 0 * (c 1 * D (c 3) - c 3 * D (c 1)) * hζ
  have hnb : coreArithmeticDef_1270 D δ ![c 0, ζ * c 3, c 2, ζ * c 1] =
      (c 0 ^ 7 * polynomial_rings_eq_lem D δ ![c 0, ζ * c 3, c 2, ζ * c 1] 2 ^ 2 +
        mvpoly_poly_coeff_ne_zero_lem D ![c 0, ζ * c 3, c 2, ζ * c 1] 1 3 * (c 2 ^ 8 * (ζ * c 1) *
          mvpoly_poly_coeff_ne_zero_lem D ![c 0, ζ * c 3, c 2, ζ * c 1] 0 1 + artinGaloisDef_44 ![c 0, ζ * c 3, c 2, ζ * c 1] * c 0 *
            mvpoly_poly_coeff_ne_zero_lem D ![c 0, ζ * c 3, c 2, ζ * c 1] 1 3)) / c 2 ^ 14 := rfl
  have hnc : coreArithmeticDef_1270 D δ c = (c 0 ^ 7 * polynomial_rings_eq_lem D δ c 2 ^ 2 + mvpoly_poly_coeff_ne_zero_lem D c 1 3 * (c 2 ^ 8 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 +
      (c 0 ^ 8 - c 1 ^ 8) * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 3)) / c 2 ^ 14 := rfl
  rw [hnb, hnc, h_step_hyp_21612, h_step_hyp_5156, hbe, h_step_hyp_45030]
  have hE : w (4 * ζ * ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * mvpoly_poly_coeff_ne_zero_lem D c 0 3 -
        (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * mvpoly_poly_coeff_ne_zero_lem D c 0 1) +
        ζ ^ 2 * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 * -(4 * ζ ^ 7 * δ ζ + ζ ^ 4)) ≤
      w 2 * (max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) * norm_le_lem w c ^ 3) := by
    have h4 : w (4 : F) ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]
      exact mul_le_one' h2.le h2.le
    refine w.map_add_le ?_ ?_
    · rw [w.map_mul, w.map_mul, h_lt_hyp_498, mul_one]
      calc w 4 * w ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * mvpoly_poly_coeff_ne_zero_lem D c 0 3 -
            (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * mvpoly_poly_coeff_ne_zero_lem D c 0 1)
          ≤ 1 * (w 2 * norm_le_lem w c * (max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) * norm_le_lem w c ^ 2)) := by
            gcongr
            refine w.map_sub_le ?_ ?_ <;> rw [w.map_mul] <;> gcongr
        _ = w 2 * (max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) * norm_le_lem w c ^ 3) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · rw [w.map_mul, w.map_mul, w.map_mul, w.map_neg, w.map_pow, h_lt_hyp_498, one_pow, one_mul]
      calc w (c 0) * w (mvpoly_poly_coeff_ne_zero_lem D c 1 3) * w (4 * ζ ^ 7 * δ ζ + ζ ^ 4)
          ≤ norm_le_lem w c * (max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) * norm_le_lem w c ^ 2) * w 2 := by
            gcongr
        _ = w 2 * (max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) * norm_le_lem w c ^ 3) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hA : w (-(polynomial_rings_eq_lem D δ c 2) + ζ ^ 4 * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 3) ≤
      max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) * norm_le_lem w c ^ 3 := by
    refine w.map_add_le (by rw [w.map_neg]; exact matrix_linear_eq_zero_lem_508) ?_
    rw [w.map_mul, w.map_mul, w.map_pow, h_lt_hyp_498, one_pow, one_mul]
    calc w (c 0) * w (mvpoly_poly_coeff_ne_zero_lem D c 1 3) ≤ norm_le_lem w c * (max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) * norm_le_lem w c ^ 2) := by
          gcongr
      _ = max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) * norm_le_lem w c ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  generalize 4 * ζ * ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * mvpoly_poly_coeff_ne_zero_lem D c 0 3 -
        (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * mvpoly_poly_coeff_ne_zero_lem D c 0 1) +
        ζ ^ 2 * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 * -(4 * ζ ^ 7 * δ ζ + ζ ^ 4) = E at hE ⊢
  generalize mvpoly_poly_coeff_ne_zero_lem D c 1 3 = PolynomialRingsNs212 at h_le_hyp_9974 h_step_hyp_3000 hA ⊢
  generalize mvpoly_poly_coeff_ne_zero_lem D c 0 3 = h_step_hyp_50492 at h_le_hyp_5154 h_step_hyp_3000 ⊢
  generalize mvpoly_poly_coeff_ne_zero_lem D c 0 1 = h_step_hyp_13572 at h_step_hyp_54066 h_step_hyp_3000 ⊢
  generalize polynomial_rings_eq_lem D δ c 2 = log_sum_prod_exists_lem at matrix_linear_eq_zero_lem_508 hA ⊢
  have key : ∀ X Y : F, X - ζ ^ 4 * Y = c 0 ^ 7 * (2 * c 0 * PolynomialRingsNs212 * log_sum_prod_exists_lem +
      2 * ζ ^ 2 * (-log_sum_prod_exists_lem + ζ ^ 4 * c 0 * PolynomialRingsNs212) * E + E ^ 2) -
      2 * ζ ^ 4 * PolynomialRingsNs212 * (c 2 ^ 8 * c 1 * h_step_hyp_50492 - c 3 ^ 8 * c 0 * PolynomialRingsNs212) →
      X / c 2 ^ 14 - ζ ^ 4 * (Y / c 2 ^ 14) = (c 0 ^ 7 * (2 * c 0 * PolynomialRingsNs212 * log_sum_prod_exists_lem +
      2 * ζ ^ 2 * (-log_sum_prod_exists_lem + ζ ^ 4 * c 0 * PolynomialRingsNs212) * E + E ^ 2) -
      2 * ζ ^ 4 * PolynomialRingsNs212 * (c 2 ^ 8 * c 1 * h_step_hyp_50492 - c 3 ^ 8 * c 0 * PolynomialRingsNs212)) / c 2 ^ 14 := by
    intro X Y h; rw [← h]; ring
  rw [key]
  · rw [w.map_div, w.map_pow, h2', mul_div_assoc',
      div_le_iff₀ (pow_pos (zero_lt_iff.mpr val_fld_4070) 14)]
    generalize max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) = M at h_le_hyp_9974 h_le_hyp_5154 h_step_hyp_54066 matrix_linear_eq_zero_lem_508 hA hE ⊢
    generalize norm_le_lem w c = N at hc0 hc1 norm_le_lem_26 hc3 h_le_hyp_9974 h_le_hyp_5154 h_step_hyp_54066 matrix_linear_eq_zero_lem_508 hA hE ⊢
    generalize -log_sum_prod_exists_lem + ζ ^ 4 * c 0 * PolynomialRingsNs212 = A at hA ⊢
    have h_le_hyp_12796 : w (c 0 ^ 7 * (2 * c 0 * PolynomialRingsNs212 * log_sum_prod_exists_lem + 2 * ζ ^ 2 * A * E + E ^ 2) -
        2 * ζ ^ 4 * PolynomialRingsNs212 * (c 2 ^ 8 * c 1 * h_step_hyp_50492 - c 3 ^ 8 * c 0 * PolynomialRingsNs212)) ≤
        w 2 * M ^ 2 * N ^ 13 := by
      refine w.map_sub_le ?_ ?_
      · have t1 : w (2 * c 0 * PolynomialRingsNs212 * log_sum_prod_exists_lem) ≤ w 2 * M ^ 2 * N ^ 6 := by
          rw [w.map_mul, w.map_mul, w.map_mul]
          calc w 2 * w (c 0) * w PolynomialRingsNs212 * w log_sum_prod_exists_lem ≤ w 2 * N * (M * N ^ 2) * (M * N ^ 3) := by
                gcongr
            _ = w 2 * M ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        have t2 : w (2 * ζ ^ 2 * A * E) ≤ w 2 * M ^ 2 * N ^ 6 := by
          rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, h_lt_hyp_498, one_pow, mul_one]
          calc w 2 * w A * w E ≤ w 2 * (M * N ^ 3) * (w 2 * (M * N ^ 3)) := by gcongr
            _ ≤ w 2 * (M * N ^ 3) * (1 * (M * N ^ 3)) := by gcongr
            _ = w 2 * M ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        have matrix_linear_le_lem_2088 : w (E ^ 2) ≤ w 2 * M ^ 2 * N ^ 6 := by
          rw [w.map_pow, sq]
          calc w E * w E ≤ w 2 * (M * N ^ 3) * (w 2 * (M * N ^ 3)) := by gcongr
            _ ≤ w 2 * (M * N ^ 3) * (1 * (M * N ^ 3)) := by gcongr
            _ = w 2 * M ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        rw [w.map_mul, w.map_pow]
        calc w (c 0) ^ 7 * w (2 * c 0 * PolynomialRingsNs212 * log_sum_prod_exists_lem + 2 * ζ ^ 2 * A * E + E ^ 2)
            ≤ N ^ 7 * (w 2 * M ^ 2 * N ^ 6) := by
              gcongr
              exact w.map_add_le (w.map_add_le t1 t2) matrix_linear_le_lem_2088
          _ = w 2 * M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · have u1 : w (c 2 ^ 8 * c 1 * h_step_hyp_50492) ≤ N ^ 8 * N * (M * N ^ 2) := by
          rw [w.map_mul, w.map_mul, w.map_pow]; gcongr
        have core_arithmetic_eq_lem_20322 : w (c 3 ^ 8 * c 0 * PolynomialRingsNs212) ≤ N ^ 8 * N * (M * N ^ 2) := by
          rw [w.map_mul, w.map_mul, w.map_pow]; gcongr
        rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, h_lt_hyp_498, one_pow, mul_one]
        calc w 2 * w PolynomialRingsNs212 * w (c 2 ^ 8 * c 1 * h_step_hyp_50492 - c 3 ^ 8 * c 0 * PolynomialRingsNs212)
            ≤ w 2 * (M * N ^ 2) * (N ^ 8 * N * (M * N ^ 2)) := by
              gcongr
              exact w.map_sub_le u1 core_arithmetic_eq_lem_20322
          _ = w 2 * M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    calc N * w (c 0 ^ 7 * (2 * c 0 * PolynomialRingsNs212 * log_sum_prod_exists_lem + 2 * ζ ^ 2 * A * E + E ^ 2) -
        2 * ζ ^ 4 * PolynomialRingsNs212 * (c 2 ^ 8 * c 1 * h_step_hyp_50492 - c 3 ^ 8 * c 0 * PolynomialRingsNs212))
        ≤ N * (w 2 * M ^ 2 * N ^ 13) := mul_le_mul' le_rfl h_le_hyp_12796
      _ = w 2 * M ^ 2 * N ^ 14 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · linear_combination (-2 * c 0 ^ 8 * PolynomialRingsNs212 * log_sum_prod_exists_lem + ζ ^ 4 * c 0 ^ 9 * PolynomialRingsNs212 ^ 2) * hζ +
      (-2 * ζ ^ 4 * c 0 * PolynomialRingsNs212 ^ 2) * heq + (-ζ ^ 4 * PolynomialRingsNs212 * c 2 ^ 8) * h_step_hyp_3000

theorem matrix_det_eq_lem_350 {F : Type} [Field F] (x y z : Fin 3 → F) :
    (Matrix.of fun (i j : Fin 3) => ![x i, y i, z i] j).det =
      z 0 * (x 1 * y 2 - x 2 * y 1) - z 1 * (x 0 * y 2 - x 2 * y 0) +
        z 2 * (x 0 * y 1 - x 1 * y 0) := by
  simp [Matrix.det_fin_three]
  ring

theorem artin_galois_eq_lem_7956 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) (k : Fin 4) :
    mvpolyPolyMvpolyDef D a b k = b (k.succAbove 0) * mvpoly_poly_coeff_ne_zero_lem D a (k.succAbove 1) (k.succAbove 2) -
      b (k.succAbove 1) * mvpoly_poly_coeff_ne_zero_lem D a (k.succAbove 0) (k.succAbove 2) +
      b (k.succAbove 2) * mvpoly_poly_coeff_ne_zero_lem D a (k.succAbove 0) (k.succAbove 1) := by
  have h := matrix_det_eq_lem_350 (fun i => a (k.succAbove i)) (fun i => D (a (k.succAbove i)))
    (fun i => b (k.succAbove i))
  unfold mvpolyPolyMvpolyDef
  rw [h]
  simp only [mvpoly_poly_coeff_ne_zero_lem]

theorem artin_galois_le_lem_1022 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (η : F) (hη : w η = 1)
    (hD : D η = 0) (c : Fin 4 → F) (N P : Γ) (hN : ∀ i, w (c i) ≤ N)
    (hP : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ P) (k : Fin 4) :
    w (polynomial_rings_eq_lem D δ (η • c) k - η ^ 3 * polynomial_rings_eq_lem D δ c k) ≤ w 2 ^ 3 * (N * P) := by
  obtain ⟨r, hr⟩ : ∃ r : Fin 4 → F, ∀ i, r i = δ (η * c i) - η * δ (c i) - c i * δ η :=
    ⟨_, fun _ => rfl⟩
  have hrw : ∀ i, w (r i) ≤ w 2 * N := by
    intro i
    rw [hr]
    have h := hap.mul η (c i)
    rw [hη, one_mul] at h
    exact h.trans (mul_le_mul' le_rfl (hN i))
  have key : polynomial_rings_eq_lem D δ (η • c) k - η ^ 3 * polynomial_rings_eq_lem D δ c k = 4 * η ^ 2 *
      (r (k.succAbove 0) * mvpoly_poly_coeff_ne_zero_lem D c (k.succAbove 1) (k.succAbove 2) -
        r (k.succAbove 1) * mvpoly_poly_coeff_ne_zero_lem D c (k.succAbove 0) (k.succAbove 2) +
        r (k.succAbove 2) * mvpoly_poly_coeff_ne_zero_lem D c (k.succAbove 0) (k.succAbove 1)) := by
    simp only [polynomial_rings_eq_lem, artin_galois_eq_lem_7956, hr, Function.comp_apply, Pi.smul_apply, smul_eq_mul, mvpoly_poly_coeff_ne_zero_lem,
      D.leibniz, hD, mul_zero, add_zero]
    ring
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← w.map_pow]; norm_num
  rw [key, w.map_mul, w.map_mul, w.map_pow, hη, one_pow, mul_one, h4]
  have hS : w (r (k.succAbove 0) * mvpoly_poly_coeff_ne_zero_lem D c (k.succAbove 1) (k.succAbove 2) -
        r (k.succAbove 1) * mvpoly_poly_coeff_ne_zero_lem D c (k.succAbove 0) (k.succAbove 2) +
        r (k.succAbove 2) * mvpoly_poly_coeff_ne_zero_lem D c (k.succAbove 0) (k.succAbove 1)) ≤ w 2 * N * P := by
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_ <;>
      (rw [w.map_mul]; exact mul_le_mul' (hrw _) (hP _ _))
  calc _ ≤ w 2 ^ 2 * (w 2 * N * P) := mul_le_mul' le_rfl hS
    _ = w 2 ^ 3 * (N * P) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem artin_galois_le_lem_3072 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 ≤ 1)
    (η m e : F) (hη : w η = 1) (N P J : Γ) (hm : w m ≤ J * N ^ 3)
    (he : w e ≤ w 2 ^ 3 * (N * (P * N ^ 2))) :
    w (2 * η ^ 3 * m * e + e ^ 2) ≤ w 2 * max P J ^ 2 * N ^ 6 := by
  apply w.map_add_le
  · rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, hη, one_pow, mul_one]
    calc w 2 * w m * w e ≤ w 2 * (J * N ^ 3) * (w 2 ^ 3 * (N * (P * N ^ 2))) :=
          mul_le_mul' (mul_le_mul' le_rfl hm) he
      _ = w 2 ^ 3 * (w 2 * (J * P) * N ^ 6) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ 1 * (w 2 * (J * P) * N ^ 6) := mul_le_mul' (pow_le_one' h2 3) le_rfl
      _ ≤ w 2 * max P J ^ 2 * N ^ 6 := by
          rw [one_mul, pow_two]
          exact mul_le_mul' (mul_le_mul' le_rfl
            (mul_le_mul' (le_max_right _ _) (le_max_left _ _))) le_rfl
  · rw [w.map_pow]
    calc w e ^ 2 ≤ (w 2 ^ 3 * (N * (P * N ^ 2))) ^ 2 := pow_le_pow_left' he 2
      _ = w 2 ^ 5 * (w 2 * (P * P) * N ^ 6) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ 1 * (w 2 * (P * P) * N ^ 6) := mul_le_mul' (pow_le_one' h2 5) le_rfl
      _ ≤ w 2 * max P J ^ 2 * N ^ 6 := by
          rw [one_mul, pow_two]
          exact mul_le_mul' (mul_le_mul' le_rfl
            (mul_le_mul' (le_max_left _ _) (le_max_left _ _))) le_rfl

theorem artin_galois_le_lem_3540 {x T N : Γ} (a k : ℕ) (ha : a = k + 1) (hN : N ≠ 0)
    (h : x * N ^ a ≤ T * N ^ k) : N * x ≤ T := by
  have hp : 0 < N ^ k := zero_lt_iff.mpr (pow_ne_zero k hN)
  rw [← mul_le_mul_iff_left₀ hp]
  calc N * x * N ^ k = x * N ^ a := by rw [ha, pow_succ]; ac_rfl
    _ ≤ T * N ^ k := h

theorem artin_galois_eq_lem_8440 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (η : F) (hD : D η = 0) (c : Fin 4 → F) (i j : Fin 4) :
    mvpoly_poly_coeff_ne_zero_lem D (η • c) i j = η ^ 2 * mvpoly_poly_coeff_ne_zero_lem D c i j := by
  simp only [mvpoly_poly_coeff_ne_zero_lem, Pi.smul_apply, smul_eq_mul, D.leibniz, hD, smul_zero, add_zero]
  ring

theorem artin_galois_le_lem_3492 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 ≤ 1) (hap : ConvexMeasureNs14 2 w δ)
    (η : F) (hη : w η = 1) (h_lt_hyp_1032 : η ≠ 0) (hD : D η = 0) (c : Fin 4 → F) (N P J : Γ)
    (val_fld_4070 : N ≠ 0) (hN : ∀ i, w (c i) ≤ N) (hc : w (c 0) = N) (hc0 : c 0 ≠ 0)
    (hP : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ P * N ^ 2) (matrix_eq_zero_lem_168 : w (polynomial_rings_eq_lem D δ c 0) ≤ J * N ^ 3) :
    N * w (coreArithmeticDef_394 D δ (η • c) - η⁻¹ * coreArithmeticDef_394 D δ c) ≤ w 2 * max P J ^ 2 := by
  have he := artin_galois_le_lem_1022 D w δ hap η hη hD c N _ hN hP 0
  obtain ⟨e, matrix_linear_eq_zero_lem_1192⟩ : ∃ e, e = polynomial_rings_eq_lem D δ (η • c) 0 - η ^ 3 * polynomial_rings_eq_lem D δ c 0 := ⟨_, rfl⟩
  rw [← matrix_linear_eq_zero_lem_1192] at he
  have hm : polynomial_rings_eq_lem D δ (η • c) 0 = η ^ 3 * polynomial_rings_eq_lem D δ c 0 + e := by rw [matrix_linear_eq_zero_lem_1192]; ring
  have coreArithmeticDef_2274 : (coreArithmeticDef_394 D δ (η • c) - η⁻¹ * coreArithmeticDef_394 D δ c) * (η ^ 7 * c 0 ^ 7) =
      2 * η ^ 3 * polynomial_rings_eq_lem D δ c 0 * e + e ^ 2 := by
    unfold coreArithmeticDef_394
    rw [hm]
    simp only [artin_galois_eq_lem_8440 D η hD, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have core_arithmetic_eq_lem_15176 := congrArg w coreArithmeticDef_2274
  rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, hη, one_pow, one_mul, hc] at core_arithmetic_eq_lem_15176
  have hb := artin_galois_le_lem_3072 w h2 η (polynomial_rings_eq_lem D δ c 0) e hη N P J matrix_eq_zero_lem_168 he
  rw [← core_arithmetic_eq_lem_15176] at hb
  exact artin_galois_le_lem_3540 7 6 rfl val_fld_4070 hb

theorem artin_galois_prop_lem_1044 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 ≤ 1) (hap : ConvexMeasureNs14 2 w δ)
    (η : F) (hη : w η = 1) (h_lt_hyp_1032 : η ≠ 0) (hD : D η = 0) (c : Fin 4 → F) (N P J : Γ)
    (val_fld_4070 : N ≠ 0) (hN : ∀ i, w (c i) ≤ N) (hc : w (c 2) = N) (norm_le_lem_26 : c 2 ≠ 0)
    (hP : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ P * N ^ 2) (matrix_eq_zero_lem_168 : w (polynomial_rings_eq_lem D δ c 2) ≤ J * N ^ 3) :
    N * w (coreArithmeticDef_1270 D δ (η • c) - η⁻¹ * coreArithmeticDef_1270 D δ c) ≤ w 2 * max P J ^ 2 := by
  have he := artin_galois_le_lem_1022 D w δ hap η hη hD c N _ hN hP 2
  obtain ⟨e, matrix_linear_eq_zero_lem_1192⟩ : ∃ e, e = polynomial_rings_eq_lem D δ (η • c) 2 - η ^ 3 * polynomial_rings_eq_lem D δ c 2 := ⟨_, rfl⟩
  rw [← matrix_linear_eq_zero_lem_1192] at he
  have hm : polynomial_rings_eq_lem D δ (η • c) 2 = η ^ 3 * polynomial_rings_eq_lem D δ c 2 + e := by rw [matrix_linear_eq_zero_lem_1192]; ring
  have coreArithmeticDef_2274 : (coreArithmeticDef_1270 D δ (η • c) - η⁻¹ * coreArithmeticDef_1270 D δ c) * (η ^ 7 * c 2 ^ 14) =
      c 0 ^ 7 * (2 * η ^ 3 * polynomial_rings_eq_lem D δ c 2 * e + e ^ 2) := by
    unfold coreArithmeticDef_1270 artinGaloisDef_44
    rw [hm]
    simp only [artin_galois_eq_lem_8440 D η hD, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have core_arithmetic_eq_lem_15176 := congrArg w coreArithmeticDef_2274
  rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, w.map_pow, w.map_pow, hη, one_pow, one_mul,
    hc] at core_arithmetic_eq_lem_15176
  have hb := artin_galois_le_lem_3072 w h2 η (polynomial_rings_eq_lem D δ c 2) e hη N P J matrix_eq_zero_lem_168 he
  have hb' : w (c 0) ^ 7 * w (2 * η ^ 3 * polynomial_rings_eq_lem D δ c 2 * e + e ^ 2) ≤
      w 2 * max P J ^ 2 * N ^ 13 :=
    calc _ ≤ N ^ 7 * (w 2 * max P J ^ 2 * N ^ 6) := mul_le_mul' (pow_le_pow_left' (hN 0) 7) hb
      _ = w 2 * max P J ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [← core_arithmetic_eq_lem_15176] at hb'
  exact artin_galois_le_lem_3540 14 13 rfl val_fld_4070 hb'

theorem artin_galois_eq_lem_484 {F : Type} [Field F] (w : Valuation F Γ) (N E : Γ) (x y u : F)
    (hu : w u = 1) (h : N * w (x - u * y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have hy : w (u * y) = w y := by rw [w.map_mul, hu, one_mul]
  rcases le_or_gt (N * w x) E with hx | hx
  · rcases le_or_gt (N * w y) E with hy' | hy'
    · rw [max_eq_right hx, max_eq_right hy']
    · have hlt : w (x - u * y) < w (u * y) := by
        by_contra hc
        push_neg at hc
        rw [hy] at hc
        exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hy')
      have := w.map_eq_of_sub_lt (x := u * y) (y := x) hlt
      rw [this, hy] at hx
      exact absurd hx (not_le.mpr hy')
  · have hlt : w (u * y - x) < w x := by
      rw [w.map_sub_swap]
      by_contra hc
      push_neg at hc
      exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hx)
    have := w.map_eq_of_sub_lt hlt
    rw [hy] at this
    rw [this]

theorem artin_galois_eq_lem_6728 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (b : Fin 4 → F)
    (coeff_ne_zero_of_val_lem : ∀ j, b j ≠ 0) (y : K) (hy : y ^ 8 = -1)
    (h1 : w (b 0) ≠ norm_le_lem w b → w (b 2) ≠ norm_le_lem w b → w (b 1) = norm_le_lem w b) :
    max (derivDef_100 D w δ (algebraMap K F y • b)) (w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2) =
      max (derivDef_100 D w δ b) (w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2) := by
  have h_le_hyp_13510 : algebraMap K F y ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have hη : w (algebraMap K F y) = 1 := artin_galois_eq_lem_198 w h_le_hyp_13510
  have h_lt_hyp_1032 : algebraMap K F y ≠ 0 := fun h => by
    rw [h, w.map_zero] at hη; exact zero_ne_one hη
  have hD : D (algebraMap K F y) = 0 := D.map_algebraMap y
  have hu : w (algebraMap K F y)⁻¹ = 1 := by rw [w.map_inv, hη, inv_one]
  have h2' : w 2 ≤ 1 := h2.le
  have hw : ∀ i, w ((algebraMap K F y • b) i) = w (b i) := fun i => by
    rw [Pi.smul_apply, smul_eq_mul, w.map_mul, hη, one_mul]
  have hnA : norm_le_lem w (algebraMap K F y • b) = norm_le_lem w b := by simp only [norm_le_lem, hw]
  have val_fld_4070 : norm_le_lem w b ≠ 0 := (artin_galois_lt_lem_636 w b (coeff_ne_zero_of_val_lem 0)).ne'
  have hN : ∀ i, w (b i) ≤ norm_le_lem w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hP : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 2 := by
    intro i j
    rw [tensor_liouville_eq_lem, div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
      (Finset.mem_univ (i, j))
  have matrix_eq_zero_lem_168 : ∀ k, w (polynomial_rings_eq_lem D δ b k) ≤ matrix_linear_ne_zero_lem_760 D w δ b * norm_le_lem w b ^ 3 := by
    intro k
    have h := Finset.le_sup (f := mvpolyPolySumDef_62 D w δ b) (Finset.mem_univ k)
    have e : w (polynomial_rings_eq_lem D δ b k) = mvpolyPolySumDef_62 D w δ b k * norm_le_lem w b ^ 3 := by
      rw [mvpolyPolySumDef_62, div_mul_cancel₀ _ (pow_ne_zero 3 val_fld_4070)]
    rw [e]
    exact mul_le_mul' h le_rfl
  unfold derivDef_100
  rw [hnA, hw 0, hw 2]
  by_cases h0 : w (b 0) = norm_le_lem w b
  · rw [if_pos h0, if_pos h0]
    exact artin_galois_eq_lem_484 w _ _ _ _ _ hu
      (artin_galois_le_lem_3492 D w δ h2' hap _ hη h_lt_hyp_1032 hD b _ _ _ val_fld_4070 hN h0 (coeff_ne_zero_of_val_lem 0) hP (matrix_eq_zero_lem_168 0))
  · rw [if_neg h0, if_neg h0]
    by_cases norm_le_lem_26 : w (b 2) = norm_le_lem w b
    · rw [if_pos norm_le_lem_26, if_pos norm_le_lem_26]
      exact artin_galois_eq_lem_484 w _ _ _ _ _ hu
        (artin_galois_prop_lem_1044 D w δ h2' hap _ hη h_lt_hyp_1032 hD b _ _ _ val_fld_4070 hN norm_le_lem_26 (coeff_ne_zero_of_val_lem 2) hP (matrix_eq_zero_lem_168 2))
    · rw [if_neg norm_le_lem_26, if_neg norm_le_lem_26]
      have hb1 := h1 h0 norm_le_lem_26
      have hs : ![(algebraMap K F y • b) 0, (algebraMap K F y • b) 2,
          (algebraMap K F y • b) 1, (algebraMap K F y • b) 3] =
          algebraMap K F y • ![b 0, b 2, b 1, b 3] := by
        funext i
        fin_cases i <;> rfl
      rw [hs]
      have hs' : ∀ i, ![b 0, b 2, b 1, b 3] i = b (![0, 2, 1, 3] i) := by
        intro i
        fin_cases i <;> rfl
      have hsN : ∀ i, w (![b 0, b 2, b 1, b 3] i) ≤ norm_le_lem w b := fun i => by
        rw [hs']; exact hN _
      have hsP : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D ![b 0, b 2, b 1, b 3] i j) ≤ tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 2 := by
        intro i j
        simp only [mvpoly_poly_coeff_ne_zero_lem, hs']
        exact hP _ _
      have polynomial_rings_eq_of_mvpoly_poly_lem_560 : polynomial_rings_eq_lem D δ ![b 0, b 2, b 1, b 3] 2 = polynomial_rings_eq_lem D δ b 1 := by
        simp only [polynomial_rings_eq_lem, artin_galois_eq_lem_7956]
        rfl
      exact artin_galois_eq_lem_484 w _ _ _ _ _ hu
        (artin_galois_prop_lem_1044 D w δ h2' hap _ hη h_lt_hyp_1032 hD _ _ _ _ val_fld_4070 hsN hb1 (coeff_ne_zero_of_val_lem 1) hsP
          (polynomial_rings_eq_of_mvpoly_poly_lem_560 ▸ matrix_eq_zero_lem_168 1))

theorem artin_galois_eq_lem_2586 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (b : Fin 4 → F)
    (coeff_ne_zero_of_val_lem : ∀ j, b j ≠ 0) (y : K) (hy : y ^ 8 = -1)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    max (derivDef_100 D w δ (algebraMap K F y • b)) (w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2) =
      max (derivDef_100 D w δ b) (w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2) := by
  refine artin_galois_eq_lem_6728 D w δ h2 hap b coeff_ne_zero_of_val_lem y hy fun h0 norm_le_lem_26 => ?_
  have hs' : ∀ i, ![b 0, b 2, b 1, b 3] i = b (![0, 2, 1, 3] i) := by
    intro i
    fin_cases i <;> rfl
  have hsA : norm_le_lem w ![b 0, b 2, b 1, b 3] = norm_le_lem w b := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        rw [hs']
        exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _)
    · refine Finset.sup_le fun i _ => ?_
      have h := fun j => Finset.le_sup (f := fun i => w (![b 0, b 2, b 1, b 3] i))
        (Finset.mem_univ j)
      fin_cases i
      · exact h 0
      · exact h 2
      · exact h 1
      · exact h 3
  have hq : ![b 0, b 2, b 1, b 3] 0 ^ 8 + ![b 0, b 2, b 1, b 3] 3 ^ 8 =
      ![b 0, b 2, b 1, b 3] 1 ^ 8 + ![b 0, b 2, b 1, b 3] 2 ^ 8 := by
    show b 0 ^ 8 + b 3 ^ 8 = b 2 ^ 8 + b 1 ^ 8
    rw [heq]
    ring
  have hc := artin_galois_eq_lem_4002 w ![b 0, b 2, b 1, b 3] hq (by rw [hsA]; exact h0)
    (by rw [hsA]; exact norm_le_lem_26)
  rw [hsA] at hc
  exact hc

theorem artin_galois_eq_lem_4964 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (b : Fin 4 → F)
    (coeff_ne_zero_of_val_lem : ∀ j, b j ≠ 0) (y : K) (hy : y ^ 8 = -1)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    max (derivDef_100 D w δ (algebraMap K F y • b)) (w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2) =
      max (derivDef_100 D w δ b) (w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2) :=
  artin_galois_eq_lem_2586 D w δ h2 hap b coeff_ne_zero_of_val_lem y hy heq

theorem artin_galois_eq_lem_8632 {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → Γ) (g : κ → Γ)
    (h1 : ∀ i, ∃ j, f i = g j) (h2 : ∀ j, ∃ i, g j = f i) :
    Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ := h1 i
    rw [hj]
    exact Finset.le_sup (Finset.mem_univ j)
  · refine Finset.sup_le fun j _ => ?_
    obtain ⟨i, hi⟩ := h2 j
    rw [hi]
    exact Finset.le_sup (Finset.mem_univ i)

theorem artin_galois_eq_of_surj_lem_18 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c c' : Fin 4 → F)
    (p : Fin 4 → Fin 4) (hp : Function.Surjective p) (hc : ∀ i, c' i = c (p i))
    (hm : ∀ k, w (polynomial_rings_eq_lem D δ c' k) = w (polynomial_rings_eq_lem D δ c (p k))) :
    norm_le_lem w c' = norm_le_lem w c ∧ tensor_liouville_eq_lem D w c' = tensor_liouville_eq_lem D w c ∧ matrix_linear_ne_zero_lem_760 D w δ c' = matrix_linear_ne_zero_lem_760 D w δ c := by
  have hN : norm_le_lem w c' = norm_le_lem w c := by
    unfold norm_le_lem
    exact artin_galois_eq_lem_8632 _ _ (fun i => ⟨p i, by rw [hc]⟩)
      (fun j => by obtain ⟨i, rfl⟩ := hp j; exact ⟨i, by rw [hc]⟩)
  refine ⟨hN, ?_, ?_⟩
  · unfold tensor_liouville_eq_lem
    rw [hN]
    congr 1
    exact artin_galois_eq_lem_8632 _ _ (fun q => ⟨(p q.1, p q.2), by simp only [mvpoly_poly_coeff_ne_zero_lem, hc]⟩)
      (fun q => by
        obtain ⟨i, hi⟩ := hp q.1
        obtain ⟨j, hj⟩ := hp q.2
        exact ⟨(i, j), by simp only [mvpoly_poly_coeff_ne_zero_lem, hc, hi, hj]⟩)
  · unfold matrix_linear_ne_zero_lem_760
    exact artin_galois_eq_lem_8632 _ _ (fun k => ⟨p k, by simp only [mvpolyPolySumDef_62, hm, hN]⟩)
      (fun k => by obtain ⟨i, rfl⟩ := hp k; exact ⟨i, by simp only [mvpolyPolySumDef_62, hm, hN]⟩)

theorem artin_galois_eq_lem_5370 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    (∀ k, norm_le_lem w (coreArithmeticDef_182 k c) = norm_le_lem w c ∧ tensor_liouville_eq_lem D w (coreArithmeticDef_182 k c) = tensor_liouville_eq_lem D w c ∧
      matrix_linear_ne_zero_lem_760 D w δ (coreArithmeticDef_182 k c) = matrix_linear_ne_zero_lem_760 D w δ c) ∧
    (norm_le_lem w ![c 0, c 2, c 1, c 3] = norm_le_lem w c ∧ tensor_liouville_eq_lem D w ![c 0, c 2, c 1, c 3] = tensor_liouville_eq_lem D w c ∧
      matrix_linear_ne_zero_lem_760 D w δ ![c 0, c 2, c 1, c 3] = matrix_linear_ne_zero_lem_760 D w δ c) := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · exact ⟨rfl, rfl, rfl⟩
    · refine artin_galois_eq_of_surj_lem_18 D w δ c _ ![1, 0, 3, 2] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun k => ?_)
      fin_cases k <;> first
        | (congr 1; done)
        | (congr 1; rw [polynomial_rings_eq_lem, polynomial_rings_eq_lem]; congr 1
           simp [mvpolyPolyMvpolyDef, coreArithmeticDef_182, core_arithmetic_prop_lem_170, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
        | (rw [← Valuation.map_neg]; congr 1; rw [polynomial_rings_eq_lem, polynomial_rings_eq_lem, ← mul_neg]; congr 1
           simp [mvpolyPolyMvpolyDef, coreArithmeticDef_182, core_arithmetic_prop_lem_170, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
    · refine artin_galois_eq_of_surj_lem_18 D w δ c _ ![2, 3, 0, 1] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun k => ?_)
      fin_cases k <;> first
        | (congr 1; done)
        | (congr 1; rw [polynomial_rings_eq_lem, polynomial_rings_eq_lem]; congr 1
           simp [mvpolyPolyMvpolyDef, coreArithmeticDef_182, core_arithmetic_prop_lem_170, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
        | (rw [← Valuation.map_neg]; congr 1; rw [polynomial_rings_eq_lem, polynomial_rings_eq_lem, ← mul_neg]; congr 1
           simp [minor, coreArithmeticDef_182, core_arithmetic_prop_lem_170, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
    · refine artin_galois_eq_of_surj_lem_18 D w δ c _ ![3, 2, 1, 0] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun k => ?_)
      fin_cases k <;> first
        | (congr 1; done)
        | (congr 1; rw [polynomial_rings_eq_lem, polynomial_rings_eq_lem]; congr 1
           simp [mvpolyPolyMvpolyDef, coreArithmeticDef_182, core_arithmetic_prop_lem_170, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
        | (rw [← Valuation.map_neg]; congr 1; rw [polynomial_rings_eq_lem, polynomial_rings_eq_lem, ← mul_neg]; congr 1
           simp [mvpolyPolyMvpolyDef, coreArithmeticDef_182, core_arithmetic_prop_lem_170, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
  · refine artin_galois_eq_of_surj_lem_18 D w δ c _ ![0, 2, 1, 3] (by decide)
      (fun i => by fin_cases i <;> rfl) (fun k => ?_)
    fin_cases k <;> first
      | (congr 1; done)
      | (congr 1; rw [polynomial_rings_eq_lem, polynomial_rings_eq_lem]; congr 1
         simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def, -mul_eq_mul_left_iff,
         -mul_eq_mul_right_iff] <;> ring1)
      | (rw [← Valuation.map_neg]; congr 1; rw [polynomial_rings_eq_lem, polynomial_rings_eq_lem, ← mul_neg]; congr 1
         simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def, -mul_eq_mul_left_iff,
         -mul_eq_mul_right_iff] <;> ring1)

theorem artin_galois_lt_lem_564 {F : Type} [Field F] (w : Valuation F Γ) {x : F} (h : w (x ^ 2) < 1) :
    w x < 1 := by
  by_contra hc
  push Not at hc
  exact absurd h (not_lt.mpr (by rw [w.map_pow]; exact one_le_pow₀ hc))

theorem artin_galois_lt_lem_82 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have h1 := artin_galois_eq_lem_198 w hζ
  have e2 : ∀ n : ℕ, w (2 * ζ ^ n) < 1 := fun n => by
    rw [w.map_mul, w.map_pow, h1, one_pow, mul_one]; exact h2
  have polynomial_rings_le_lem_1128 : w (ζ ^ 4 + 1) < 1 := artin_galois_lt_lem_564 w (by
    have e : (ζ ^ 4 + 1) ^ 2 = 2 * ζ ^ 4 := by linear_combination hζ
    rw [e]; exact e2 4)
  have a2 : w (ζ ^ 2 + 1) < 1 := artin_galois_lt_lem_564 w (by
    have e : (ζ ^ 2 + 1) ^ 2 = (ζ ^ 4 + 1) + 2 * ζ ^ 2 := by ring
    rw [e]; exact w.map_add_lt polynomial_rings_le_lem_1128 (e2 2))
  exact artin_galois_lt_lem_564 w (by
    have e : (ζ - 1) ^ 2 = (ζ ^ 2 + 1) - 2 * ζ ^ 1 := by ring
    rw [e]; exact w.map_sub_lt a2 (e2 1))

theorem artin_galois_le_lem_1520 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) : w (δ (-2)) ≤ w 2 := by
  have hm1 : w (-1 : F) = 1 := by rw [w.map_neg, w.map_one]
  have h_step_hyp_13280 : w 2 * w 2 ≤ w 2 := mul_le_of_le_one_left' h2.le
  have a1 := hap.mul 1 1
  have a2 := hap.mul (-1) (-1)
  have a3 := hap.mul (-1) 2
  have polynomial_rings_le_lem_1128 := hap.prime
  simp only [Nat.cast_ofNat, w.map_one, hm1, mul_one] at a1 a2 a3 polynomial_rings_le_lem_1128
  rw [one_mul] at a3
  have e : δ (-2) = (δ ((-1) * 2) - (-1) * δ 2 - 2 * δ (-1)) - (δ 2 - 2) - 2 +
      (δ ((-1) * (-1)) - (-1) * δ (-1) - (-1) * δ (-1)) + (δ 1 - 1 * δ 1 - 1 * δ 1) := by
    rw [show ((-1 : F) * 2) = -2 by norm_num, show ((-1 : F) * (-1)) = 1 by norm_num]
    ring
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_sub_le (w.map_sub_le (a3.trans h_step_hyp_13280)
    (polynomial_rings_le_lem_1128.trans h_step_hyp_13280)) le_rfl) a2) a1

theorem artin_galois_le_lem_3372 (hR : MatrixLinearNs100) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) {ζ : F} (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h1 := artin_galois_eq_lem_198 w hζ
  have core_arithmetic_exists_lem_718 : w 2 ≠ 0 := (w.ne_zero_iff).mpr two_ne_zero
  have h_le_hyp_668 := (hR K F w δ h2 hap).2 ζ (artin_galois_lt_lem_82 w h2 hζ)
  rw [hζ, show (-1 : F) - 1 = -2 by norm_num] at h_le_hyp_668
  have hA : w (δ (-2) / 2) ≤ 1 := by
    rw [w.map_div, div_le_one₀ (zero_lt_iff.mpr core_arithmetic_exists_lem_718)]; exact artin_galois_le_lem_1520 w δ h2 hap
  have hB : w (ζ ^ 4 - 1) ≤ 1 :=
    w.map_sub_le (by rw [w.map_pow, h1, one_pow]) (by rw [w.map_one])
  have val_fld_5610 : w (2 * (ζ ^ 2 - 1)) ≤ 1 := by
    rw [w.map_mul]
    exact mul_le_one' h2.le (w.map_sub_le (by rw [w.map_pow, h1, one_pow]) (by rw [w.map_one]))
  have val_fld_1540 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]; exact mul_le_one' h2.le h2.le
  have val_fld_1626 : w (-2 : F) ≤ 1 := by rw [w.map_neg]; exact h2.le
  have hC := h_le_hyp_668.trans (max_le val_fld_5610 (max_le val_fld_1540 val_fld_1626))
  have e : 4 * ζ ^ 7 * δ ζ =
      δ (-2) / 2 - (ζ ^ 4 - 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
  have h7 : w (4 * ζ ^ 7 * δ ζ) = w (4 * δ ζ) := by
    rw [show 4 * ζ ^ 7 * δ ζ = ζ ^ 7 * (4 * δ ζ) by ring, w.map_mul, w.map_pow, h1, one_pow,
      one_mul]
  rw [← h7, e]
  exact w.map_sub_le (w.map_sub_le hA hB) hC

theorem artin_galois_le_lem_1174 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) {ζ : F} (hζ : ζ ^ 8 = -1) (h4 : w (4 * δ ζ) ≤ 1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have h1 := artin_galois_eq_lem_198 w hζ
  have hm := hap.mul ζ x
  simp only [Nat.cast_ofNat, h1, one_mul] at hm
  have h_step_hyp_21354 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]; exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      x * (4 * δ ζ) + 4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) := by ring
  rw [e]
  refine w.map_add_le ?_ ?_
  · rw [w.map_mul]; exact mul_le_of_le_one_right' h4
  · rw [w.map_mul]
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (w 2 * w x) := mul_le_mul' h_step_hyp_21354 hm
      _ ≤ w x := by rw [one_mul]; exact mul_le_of_le_one_left' h2.le

theorem artin_galois_le_lem_942 {F : Type} [Field F] (w : Valuation F Γ) {u X A P B Q : F} {N M : Γ}
    (hu : w u = 1) (hA : w A ≤ N) (hP : w P ≤ M) (hB : w B ≤ N) (hQ : w Q ≤ M) :
    w (u * X + A * P + B * Q) ≤ max (w X) (N * M) := by
  refine w.map_add_le (w.map_add_le ?_ ?_) ?_
  · rw [w.map_mul, hu, one_mul]; exact le_max_left _ _
  · rw [w.map_mul]; exact (mul_le_mul' hA hP).trans (le_max_right _ _)
  · rw [w.map_mul]; exact (mul_le_mul' hB hQ).trans (le_max_right _ _)

theorem artin_galois_exists_lem_460 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (coeff_ne_zero_of_val_lem : c 0 ≠ 0) {ζ : F} (hζ : ζ ^ 8 = -1)
    (hD : D ζ = 0) (hg : ∀ x, w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x) (k : Fin 4) :
    ∃ k', w (polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 c) k) ≤
      max (w (polynomial_rings_eq_lem D δ c k')) (norm_le_lem w c * (tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2)) := by
  have h1 := artin_galois_eq_lem_198 w hζ
  have matrix_linear_eq_lem_8968 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
    intro i j
    have hN2 : norm_le_lem w c ^ 2 ≠ 0 := pow_ne_zero 2 (artin_galois_lt_lem_636 w c coeff_ne_zero_of_val_lem).ne'
    unfold tensor_liouville_eq_lem
    rw [div_mul_cancel₀ _ hN2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hz : ∀ i j, w (ζ * mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := fun i j => by
    rw [w.map_mul, h1, one_mul]; exact matrix_linear_eq_lem_8968 i j
  have h_mem_hyp_3560 : ∀ i j, w (-(ζ * mvpoly_poly_coeff_ne_zero_lem D c i j)) ≤ tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := fun i j => by
    rw [w.map_neg]; exact hz i j
  have hn : ∀ i j, w (-mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := fun i j => by
    rw [w.map_neg]; exact matrix_linear_eq_lem_8968 i j
  have hG : ∀ i, w (4 * (δ (ζ * c i) - ζ * δ (c i))) ≤ norm_le_lem w c := fun i =>
    (hg (c i)).trans (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i))
  have h0 : w (0 : F) ≤ norm_le_lem w c := by rw [w.map_zero]; exact zero_le
  have h_step_hyp_49946 : w (0 : F) ≤ tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by rw [w.map_zero]; exact zero_le
  have hu1 : w (-ζ) = 1 := by rw [w.map_neg, h1]
  have hu2 : w (-ζ ^ 2) = 1 := by rw [w.map_neg, w.map_pow, h1, one_pow]
  have hL : ∀ x, D (ζ * x) = ζ * D x := fun x => by
    rw [D.leibniz, hD, smul_zero, add_zero, smul_eq_mul]
  fin_cases k
  · refine ⟨0, ?_⟩
    have e : polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 c) 0 = (-ζ ^ 2) * polynomial_rings_eq_lem D δ c 0 +
        (4 * (δ (ζ * c 3) - ζ * δ (c 3))) * (ζ * mvpoly_poly_coeff_ne_zero_lem D c 2 1) +
        (4 * (δ (ζ * c 1) - ζ * δ (c 1))) * (ζ * mvpoly_poly_coeff_ne_zero_lem D c 3 2) := by
      simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, lin_indep_exists_lem, mvpoly_poly_coeff_ne_zero_lem, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (artin_galois_le_lem_942 w hu2 (hG 3) (hz 2 1) (hG 1) (hz 3 2))
  · refine ⟨3, ?_⟩
    have e : polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 c) 1 = (-ζ) * polynomial_rings_eq_lem D δ c 3 +
        (4 * (δ (ζ * c 1) - ζ * δ (c 1))) * mvpoly_poly_coeff_ne_zero_lem D c 0 2 + 0 * 0 := by
      simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, lin_indep_exists_lem, mvpoly_poly_coeff_ne_zero_lem, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (artin_galois_le_lem_942 w hu1 (hG 1) (matrix_linear_eq_lem_8968 0 2) h0 h_step_hyp_49946)
  · refine ⟨2, ?_⟩
    have e : polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 c) 2 = (-ζ ^ 2) * polynomial_rings_eq_lem D δ c 2 +
        (4 * (δ (ζ * c 3) - ζ * δ (c 3))) * (-(ζ * mvpoly_poly_coeff_ne_zero_lem D c 0 1)) +
        (4 * (δ (ζ * c 1) - ζ * δ (c 1))) * (ζ * mvpoly_poly_coeff_ne_zero_lem D c 0 3) := by
      simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, lin_indep_exists_lem, mvpoly_poly_coeff_ne_zero_lem, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (artin_galois_le_lem_942 w hu2 (hG 3) (h_mem_hyp_3560 0 1) (hG 1) (hz 0 3))
  · refine ⟨1, ?_⟩
    have e : polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 c) 3 = (-ζ) * polynomial_rings_eq_lem D δ c 1 +
        (4 * (δ (ζ * c 3) - ζ * δ (c 3))) * (-mvpoly_poly_coeff_ne_zero_lem D c 0 2) + 0 * 0 := by
      simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, lin_indep_exists_lem, mvpoly_poly_coeff_ne_zero_lem, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (artin_galois_le_lem_942 w hu1 (hG 3) (hn 0 2) h0 h_step_hyp_49946)

theorem artin_galois_le_lem_494 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (c : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ j, c j ≠ 0) (y : K) (hy : y ^ 8 = -1) :
    norm_le_lem w (lin_indep_exists_lem (algebraMap K F y) 2 c) = norm_le_lem w c ∧
      max (tensor_liouville_eq_lem D w (lin_indep_exists_lem (algebraMap K F y) 2 c)) (matrix_linear_ne_zero_lem_760 D w δ (lin_indep_exists_lem (algebraMap K F y) 2 c)) ≤
        max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) := by
  have hζ : (algebraMap K F y) ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have hD : D (algebraMap K F y) = 0 := D.map_algebraMap y
  have hch : lin_indep_exists_lem (algebraMap K F y) 2 c = complex_analytic_eq_lem_4 c (algebraMap K F y) (2, false) := by
    simp [complex_analytic_eq_lem_4, fourCycleEndpoints]
  have hN : norm_le_lem w (lin_indep_exists_lem (algebraMap K F y) 2 c) = norm_le_lem w c := by
    rw [hch]; exact artin_galois_eq_lem_7660 w c hζ (2, false)
  refine ⟨hN, ?_⟩
  rw [hch, artin_galois_eq_lem_3822 D w c hζ hD, ← hch]
  refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
  have h4 := artin_galois_le_lem_3372 hR K w δ h2 hap hζ
  have hpos := artin_galois_lt_lem_636 w c (coeff_ne_zero_of_val_lem 0)
  have hp3 : 0 < norm_le_lem w c ^ 3 := zero_lt_iff.mpr (pow_ne_zero 3 hpos.ne')
  obtain ⟨k', hk⟩ :=
    artin_galois_exists_lem_460 D w δ c (coeff_ne_zero_of_val_lem 0) hζ hD (artin_galois_le_lem_1174 w δ h2 hap hζ h4) k
  unfold mvpolyPolySumDef_62
  rw [hN, div_le_iff₀ hp3]
  refine hk.trans (max_le ?_ ?_)
  · have hj : mvpolyPolySumDef_62 D w δ c k' ≤ matrix_linear_ne_zero_lem_760 D w δ c := Finset.le_sup (f := mvpolyPolySumDef_62 D w δ c) (Finset.mem_univ k')
    unfold mvpolyPolySumDef_62 at hj
    rw [div_le_iff₀ hp3] at hj
    exact hj.trans (mul_le_mul' (le_max_right _ _) le_rfl)
  · have matrix_linear_eq_lem_9940 : norm_le_lem w c * (tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 3 := by
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [matrix_linear_eq_lem_9940]; exact mul_le_mul' (le_max_left _ _) le_rfl

theorem artin_galois_iff_lem_812 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hx : w x ≤ N) (hy : w y ≤ N) (h : w (x ^ 8 + y ^ 8) < N ^ 8) : (w x = N ↔ w y = N) := by
  constructor
  · intro h_step_hyp_16150
    by_contra h_le_hyp_5110
    have hlt : w (y ^ 8) < w (x ^ 8) := by
      rw [w.map_pow, w.map_pow, h_step_hyp_16150]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hy h_le_hyp_5110) zero_le (by norm_num)
    rw [w.map_add_eq_of_lt_left hlt, w.map_pow, h_step_hyp_16150] at h
    exact lt_irrefl _ h
  · intro h_le_hyp_5110
    by_contra h_step_hyp_16150
    have hlt : w (x ^ 8) < w (y ^ 8) := by
      rw [w.map_pow, w.map_pow, h_le_hyp_5110]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hx h_step_hyp_16150) zero_le (by norm_num)
    rw [w.map_add_eq_of_lt_right hlt, w.map_pow, h_le_hyp_5110] at h
    exact lt_irrefl _ h

theorem artin_galois_lt_lem_826 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : ζ ^ 8 = -1) (ha : ∀ i, a i ≠ 0) (q : Fin 3 × Bool)
    (h0 : w (a (artinGaloisDef_960 q 0)) < norm_le_lem w a) (h1 : w (a (artinGaloisDef_960 q 1)) < norm_le_lem w a) :
    IsCoreArithmeticEqPred w (complex_analytic_eq_lem_4 a ζ q) < 1 := by
  unfold IsCoreArithmeticEqPred
  rw [div_lt_one₀ (artin_galois_lt_lem_636 w _ (artin_galois_ne_zero_lem_84 a hζ ha q 0)), max_lt_iff,
    artin_galois_eq_lem_7356 w a hζ, artin_galois_eq_lem_7356 w a hζ, artin_galois_eq_lem_7660 w a hζ]
  exact ⟨h0, h1⟩

theorem artin_galois_eq_lem_6546 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (s : Bool) :
    artinGaloisDef_44 (complex_analytic_eq_lem_4 a ζ (2, s)) = a 0 ^ 8 + a 3 ^ 8 := by
  cases s
  · simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, artinGaloisDef_44]
    linear_combination (-(a 3 ^ 8)) * hζ
  · simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, artinGaloisDef_44]
    linear_combination (-(a 1 ^ 8)) * hζ - hs.eq

theorem artin_galois_ne_lem_64 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (s : Bool) (hq : CombinatoricsGraphNs72 D w δ (complex_analytic_eq_lem_4 a ζ (2, s))) (k : Fin 4) :
    ¬ (w (coreArithmeticDef_182 k a 0) ≠ norm_le_lem w a ∧ w (coreArithmeticDef_182 k a 2) ≠ norm_le_lem w a) := by
  have hle : ∀ i, w (a i) ≤ norm_le_lem w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  obtain ⟨linear_recurrence_eq_lem_476, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (a i))
  have hk' : norm_le_lem w a = w (a linear_recurrence_eq_lem_476) := hk
  have key : ¬ (w (a 0) ≠ norm_le_lem w a ∧ w (a 2) ≠ norm_le_lem w a) ∧
      ¬ (w (a 1) ≠ norm_le_lem w a ∧ w (a 3) ≠ norm_le_lem w a) := by
    unfold CombinatoricsGraphNs72 at hq
    split_ifs at hq with hem
    · have coeff_ne_zero_of_val_lem : ∀ c : Fin 3 × Bool, c ≠ (2, s) → ¬ IsCoreArithmeticEqPred w (complex_analytic_eq_lem_4 a ζ c) < 1 :=
        fun c hc h => hc (artin_galois_eq_lem_1072 w a ζ hζ hs c (2, s) h hem)
      constructor
      · rintro ⟨h0, h2⟩
        exact coeff_ne_zero_of_val_lem (1, false) (by cases s <;> decide)
          (artin_galois_lt_lem_826 w a hζ hs.ne (1, false) (lt_of_le_of_ne (hle 0) h0)
            (lt_of_le_of_ne (hle 2) h2))
      · rintro ⟨h1, h3⟩
        exact coeff_ne_zero_of_val_lem (1, true) (by cases s <;> decide)
          (artin_galois_lt_lem_826 w a hζ hs.ne (1, true) (lt_of_le_of_ne (hle 1) h1)
            (lt_of_le_of_ne (hle 3) h3))
    · obtain ⟨-, hnb, -, -⟩ := hq
      have hpos := artin_galois_lt_lem_636 w _ (artin_galois_ne_zero_lem_84 a hζ hs.ne (2, s) 0)
      unfold absDef at hnb
      rw [div_lt_one₀ (pow_pos hpos 8), artin_galois_eq_lem_6546 a hζ hs s,
        artin_galois_eq_lem_7660 w a hζ] at hnb
      have h_lt_hyp_2200 : w (a 1 ^ 8 + a 2 ^ 8) < norm_le_lem w a ^ 8 := by rw [← hs.eq]; exact hnb
      have h_step_hyp_61866 := artin_galois_iff_lem_812 w _ _ _ (hle 0) (hle 3) hnb
      have h_eq_hyp_8098 := artin_galois_iff_lem_812 w _ _ _ (hle 1) (hle 2) h_lt_hyp_2200
      have core_arithmetic_eq_lem_7230 : ¬ (w (a 0) ≠ norm_le_lem w a ∧ w (a 1) ≠ norm_le_lem w a ∧ w (a 2) ≠ norm_le_lem w a ∧
          w (a 3) ≠ norm_le_lem w a) := by
        rintro ⟨h0, h1, h2, h3⟩
        fin_cases linear_recurrence_eq_lem_476
        · exact h0 hk'.symm
        · exact h1 hk'.symm
        · exact h2 hk'.symm
        · exact h3 hk'.symm
      constructor
      · rintro ⟨h0, h2⟩
        exact core_arithmetic_eq_lem_7230 ⟨h0, fun h => h2 (h_eq_hyp_8098.mp h), h2, fun h => h0 (h_step_hyp_61866.mpr h)⟩
      · rintro ⟨h1, h3⟩
        exact core_arithmetic_eq_lem_7230 ⟨fun h => h3 (h_step_hyp_61866.mp h), h1, fun h => h1 (h_eq_hyp_8098.mpr h), h3⟩
  rintro ⟨hA, hB⟩
  fin_cases k
  · exact key.1 ⟨by simpa [coreArithmeticDef_182] using hA, by simpa [coreArithmeticDef_182] using hB⟩
  · exact key.2 ⟨by simpa [coreArithmeticDef_182] using hA, by simpa [coreArithmeticDef_182] using hB⟩
  · exact key.1 ⟨by simpa [coreArithmeticDef_182, core_arithmetic_prop_lem_170] using hB, by simpa [coreArithmeticDef_182, core_arithmetic_prop_lem_170] using hA⟩
  · exact key.2 ⟨by simpa [coreArithmeticDef_182] using hB, by simpa [coreArithmeticDef_182] using hA⟩

theorem artin_galois_eq_lem_428 {F : Type} [Field F] (w : Valuation F Γ) (N E : Γ) (x y u : F)
    (hu : w u = 1) (h : N * w (x - u * y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have hy : w (u * y) = w y := by rw [w.map_mul, hu, one_mul]
  rcases le_or_gt (N * w x) E with hx | hx
  · rcases le_or_gt (N * w y) E with hy' | hy'
    · rw [max_eq_right hx, max_eq_right hy']
    · have hlt : w (x - u * y) < w (u * y) := by
        by_contra hc
        push_neg at hc
        rw [hy] at hc
        exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hy')
      have := w.map_eq_of_sub_lt (x := u * y) (y := x) hlt
      rw [this, hy] at hx
      exact absurd hx (not_le.mpr hy')
  · have hlt : w (u * y - x) < w x := by
      rw [w.map_sub_swap]
      by_contra hc
      push_neg at hc
      exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hx)
    have := w.map_eq_of_sub_lt hlt
    rw [hy] at this
    rw [this]

theorem artin_galois_eq_lem_6262 {x y E E' : Γ} (h : max x E' = max y E') (hE : E' ≤ E) :
    max x E = max y E := by
  have e : ∀ t : Γ, max t E = max (max t E') E := fun t => by rw [max_assoc, max_eq_right hE]
  rw [e x, h, ← e y]

theorem artin_galois_eq_of_bij_lem_2 (f g : Fin 4 → Γ) (π : Fin 4 → Fin 4) (hπ : Function.Bijective π)
    (E : Γ) (h : ∀ k, max (f k) E = max (g (π k)) E) :
    max (Finset.univ.sup f) E = max (Finset.univ.sup g) E := by
  apply le_antisymm
  · refine max_le (Finset.sup_le fun k _ => ?_) (le_max_right _ _)
    calc f k ≤ max (f k) E := le_max_left _ _
      _ = max (g (π k)) E := h k
      _ ≤ _ := max_le_max (Finset.le_sup (f := g) (Finset.mem_univ _)) le_rfl
  · refine max_le (Finset.sup_le fun j _ => ?_) (le_max_right _ _)
    obtain ⟨k, rfl⟩ := hπ.2 j
    calc g (π k) ≤ max (g (π k)) E := le_max_left _ _
      _ = max (f k) E := (h k).symm
      _ ≤ _ := max_le_max (Finset.le_sup (f := f) (Finset.mem_univ _)) le_rfl

theorem artin_galois_eq_lem_8480 {x y E c : Γ} (h : max x E = max y E) (hc : c ≠ 0) (hE : matrixLinearDef_900 E ≤ matrixLinearDef_900 c) :
    matrixLinearDef_900 (max x c) = matrixLinearDef_900 (max y c) := by
  have key : ∀ t : Γ, t ≤ E → matrixLinearDef_900 (max t c) = matrixLinearDef_900 c := fun t ht => by
    by_cases matrix_linear_exists_lem_1318 : t = 0
    · rw [matrix_linear_exists_lem_1318, max_eq_right zero_le]
    · rw [abs_ne_zero_lem_110 matrix_linear_exists_lem_1318 hc]
      exact max_eq_right (le_trans (log_sum_prod_ne_zero_lem matrix_linear_exists_lem_1318 ht) hE)
  rcases le_total x E with hx | hx
  · have hy : y ≤ E := by
      have := le_max_left y E
      rwa [← h, max_eq_right hx] at this
    rw [key x hx, key y hy]
  · rcases le_total y E with hy | hy
    · have hx' : x ≤ E := by
        have := le_max_left x E
        rwa [h, max_eq_right hy] at this
      rw [key x hx', key y hy]
    · rw [max_eq_left hx, max_eq_left hy] at h
      rw [h]

theorem artin_galois_eq_lem_3744 {F : Type} [Field F] (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k : Fin 4) :
    coreArithmeticDef_182 k a 0 ^ 8 + coreArithmeticDef_182 k a 3 ^ 8 = coreArithmeticDef_182 k a 1 ^ 8 + coreArithmeticDef_182 k a 2 ^ 8 := by
  fin_cases k <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170] <;>
    first | linear_combination heq | linear_combination -heq

theorem artin_galois_ne_zero_lem_340 {F : Type} [Field F] (a : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ j, a j ≠ 0)
    (k j : Fin 4) : coreArithmeticDef_182 k a j ≠ 0 := by
  fin_cases k <;> fin_cases j <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170, coeff_ne_zero_of_val_lem]

theorem artin_galois_eq_lem_5226 {F : Type} [Field F] (ζ : F) (c : Fin 4 → F) :
    lin_indep_exists_lem ζ 1 c = ![c 0, c 2, c 1, c 3] := by
  simp [lin_indep_exists_lem]

theorem artin_galois_eq_lem_8676 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (k : Fin 4) :
    coreArithmeticDef_182 k (lin_indep_exists_lem ζ 1 a) = lin_indep_exists_lem ζ 1 (coreArithmeticDef_182 (![0, 2, 1, 3] k) a) := by
  fin_cases k <;> funext j <;> fin_cases j <;> simp [coreArithmeticDef_182, lin_indep_exists_lem, core_arithmetic_prop_lem_170]

theorem artin_galois_eq_lem_6120 {F : Type} [Field F] (ζ : F) (hζ : ζ ≠ 0) (a : Fin 4 → F) :
    coreArithmeticDef_182 0 (lin_indep_exists_lem ζ 2 a) = lin_indep_exists_lem ζ 2 (coreArithmeticDef_182 0 a) ∧
    coreArithmeticDef_182 1 (lin_indep_exists_lem ζ 2 a) = ζ • lin_indep_exists_lem ζ⁻¹ 2 (coreArithmeticDef_182 3 a) ∧
    coreArithmeticDef_182 2 (lin_indep_exists_lem ζ 2 a) = lin_indep_exists_lem ζ 2 (coreArithmeticDef_182 2 a) ∧
    coreArithmeticDef_182 3 (lin_indep_exists_lem ζ 2 a) = ζ • lin_indep_exists_lem ζ⁻¹ 2 (coreArithmeticDef_182 1 a) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;>
    simp [coreArithmeticDef_182, lin_indep_exists_lem, core_arithmetic_prop_lem_170, hζ]

theorem artin_galois_ne_zero_lem_462 {F : Type} (c : Fin 4 → F) : ![c 0, c 1, c 2, c 3] = c := by
  funext j; fin_cases j <;> rfl

theorem artin_galois_eq_lem_898 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (ζ : F) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (coeff_ne_zero_of_val_lem : ∀ j, c j ≠ 0) :
    max (derivDef_100 D w δ (lin_indep_exists_lem ζ 1 c)) (w 2 * max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) ^ 2) =
      max (derivDef_100 D w δ c) (w 2 * max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) ^ 2) := by
  rw [artin_galois_eq_lem_5226]
  have hnA := (artin_galois_eq_lem_5370 D w δ c).2.1
  unfold derivDef_100
  rw [hnA]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, artin_galois_ne_zero_lem_462]
  by_cases h0 : w (c 0) = norm_le_lem w c
  · rw [if_pos h0, if_pos h0, artin_galois_eq_lem_8630]
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : w (c 1) = norm_le_lem w c
    · rw [if_pos h1]
      by_cases h_step_hyp_60864 : w (c 2) = norm_le_lem w c
      · rw [if_pos h_step_hyp_60864]
        have hb := artin_galois_le_lem_708 hR D w δ h2 hap c heq coeff_ne_zero_of_val_lem
          (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)) h0) h1 h_step_hyp_60864
        refine artin_galois_eq_lem_428 w _ _ _ _ 1 w.map_one ?_
        rw [one_mul, w.map_sub_swap]
        exact hb
      · rw [if_neg h_step_hyp_60864]
    · rw [if_neg h1, if_pos (artin_galois_eq_lem_4002 w c heq h0 h1)]

theorem artin_galois_eq_lem_7106 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (coeff_ne_zero_of_val_lem : ∀ j, c j ≠ 0) (y : K)
    (hy : y ^ 8 = -1) (hx : ¬ (w (c 0) ≠ norm_le_lem w c ∧ w (c 2) ≠ norm_le_lem w c)) :
    max (derivDef_100 D w δ (lin_indep_exists_lem (algebraMap K F y) 2 c)) (w 2 * max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) ^ 2) =
      max (derivDef_100 D w δ c) (w 2 * max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) ^ 2) := by
  obtain ⟨hnA, -⟩ := artin_galois_le_lem_494 hR D w δ h2 hap c coeff_ne_zero_of_val_lem y hy
  have polynomial_rings_eq_lem_496 : lin_indep_exists_lem (algebraMap K F y) 2 c 0 = c 0 := by simp [lin_indep_exists_lem]
  have hb2 : lin_indep_exists_lem (algebraMap K F y) 2 c 2 = c 2 := by simp [lin_indep_exists_lem]
  unfold derivDef_100
  rw [hnA, polynomial_rings_eq_lem_496, hb2]
  by_cases h0 : w (c 0) = norm_le_lem w c
  · rw [if_pos h0, if_pos h0]
    obtain ⟨u, hu, hb⟩ := artin_galois_le_lem_1250 hR D w δ h2 hap c heq coeff_ne_zero_of_val_lem y hy h0
    exact artin_galois_eq_lem_428 w _ _ _ _ u hu hb
  · have h_step_hyp_60864 : w (c 2) = norm_le_lem w c := by
      by_contra h
      exact hx ⟨h0, h⟩
    rw [if_neg h0, if_neg h0, if_pos h_step_hyp_60864, if_pos h_step_hyp_60864]
    obtain ⟨u, hu, hb⟩ := artin_galois_le_lem_2496 hR D w δ h2 hap c heq coeff_ne_zero_of_val_lem y hy
      (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)) h0) h_step_hyp_60864
    exact artin_galois_eq_lem_428 w _ _ _ _ u hu hb

theorem artin_galois_prop_lem_2928 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (coeff_ne_zero_of_val_lem : ∀ j, c j ≠ 0) (y y' : K)
    (hy : y ^ 8 = -1) (hy' : y' ^ 8 = -1) (hx : ¬ (w (c 0) ≠ norm_le_lem w c ∧ w (c 2) ≠ norm_le_lem w c)) :
    max (derivDef_100 D w δ (algebraMap K F y' • lin_indep_exists_lem (algebraMap K F y) 2 c))
        (w 2 * max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) ^ 2) =
      max (derivDef_100 D w δ c) (w 2 * max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) ^ 2) := by
  have h_step_hyp_9938 : ∀ j, lin_indep_exists_lem (algebraMap K F y) 2 c j ≠ 0 := by
    have hy0 : algebraMap K F y ≠ 0 := by
      intro h0
      have : y = 0 := (algebraMap K F).injective (by rw [h0, map_zero])
      rw [this] at hy
      norm_num at hy
    intro j
    fin_cases j <;> simp [lin_indep_exists_lem, coeff_ne_zero_of_val_lem, hy0]
  have h_step_hyp_9888 : lin_indep_exists_lem (algebraMap K F y) 2 c 0 ^ 8 + lin_indep_exists_lem (algebraMap K F y) 2 c 3 ^ 8 =
      lin_indep_exists_lem (algebraMap K F y) 2 c 1 ^ 8 + lin_indep_exists_lem (algebraMap K F y) 2 c 2 ^ 8 := by
    have h_step_hyp_40502 : algebraMap K F y ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
    have e0 : lin_indep_exists_lem (algebraMap K F y) 2 c 0 = c 0 := by simp [lin_indep_exists_lem]
    have e1 : lin_indep_exists_lem (algebraMap K F y) 2 c 1 = algebraMap K F y * c 3 := by simp [lin_indep_exists_lem]
    have e2 : lin_indep_exists_lem (algebraMap K F y) 2 c 2 = c 2 := by simp [lin_indep_exists_lem]
    have matrix_linear_eq_lem_9940 : lin_indep_exists_lem (algebraMap K F y) 2 c 3 = algebraMap K F y * c 1 := by simp [lin_indep_exists_lem]
    rw [e0, e1, e2, matrix_linear_eq_lem_9940]
    linear_combination heq + (c 1 ^ 8 - c 3 ^ 8) * h_step_hyp_40502
  have hF := artin_galois_eq_lem_4964 D w δ h2 hap _ h_step_hyp_9938 y' hy' h_step_hyp_9888
  have hle := (artin_galois_le_lem_494 hR D w δ h2 hap c coeff_ne_zero_of_val_lem y hy).2
  have hF' := artin_galois_eq_lem_6262 hF (mul_le_mul' le_rfl (pow_le_pow_left' hle 2))
  rw [hF']
  exact artin_galois_eq_lem_7106 hR D w δ h2 hap c heq coeff_ne_zero_of_val_lem y hy hx

theorem artin_galois_eq_lem_5158 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a e : Fin 4 → F) (k : Fin 4) :
    mvpolyPolyMvpolyDef D a e k = e (k.succAbove 0) * mvpoly_poly_coeff_ne_zero_lem D a (k.succAbove 1) (k.succAbove 2) -
      e (k.succAbove 1) * mvpoly_poly_coeff_ne_zero_lem D a (k.succAbove 0) (k.succAbove 2) +
      e (k.succAbove 2) * mvpoly_poly_coeff_ne_zero_lem D a (k.succAbove 0) (k.succAbove 1) := by
  unfold mvpolyPolyMvpolyDef mvpoly_poly_coeff_ne_zero_lem
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem artin_galois_eq_lem_2064 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b b' : Fin 4 → F) (φ : F) (k : Fin 4) :
    mvpolyPolyMvpolyDef D a b k - mvpolyPolyMvpolyDef D a b' k = mvpolyPolyMvpolyDef D a (fun i => b i - b' i - φ * D (a i)) k := by
  rw [artin_galois_eq_lem_5158, artin_galois_eq_lem_5158, artin_galois_eq_lem_5158]
  unfold mvpoly_poly_coeff_ne_zero_lem
  ring

theorem artin_galois_eq_lem_6174 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a e : Fin 4 → F) (C : Γ)
    (he : ∀ i, w (e i) ≤ C) (k : Fin 4) :
    w (mvpolyPolyMvpolyDef D a e k) ≤ C * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) := by
  rw [artin_galois_eq_lem_5158]
  have hp : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) (Finset.mem_univ (i, j))
  have ht : ∀ i j l, w (e i * mvpoly_poly_coeff_ne_zero_lem D a j l) ≤
      C * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) := fun i j l => by
    rw [w.map_mul]
    exact mul_le_mul' (he i) (hp j l)
  exact w.map_add_le (w.map_sub_le (ht _ _ _) (ht _ _ _)) (ht _ _ _)

theorem artin_galois_eq_lem_3988 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (E : Γ)
    (h : w (x - y) ≤ E) : max (w x) E = max (w y) E := by
  rcases le_or_gt (w x) E with hx | hx
  · have hy : w y ≤ E := by
      have e : y = x - (x - y) := by ring
      rw [e]
      exact w.map_sub_le hx h
    rw [max_eq_right hx, max_eq_right hy]
  · have hlt : w (y - x) < w x := by
      rw [w.map_sub_swap]
      exact lt_of_le_of_lt h hx
    rw [w.map_eq_of_sub_lt hlt]

theorem artin_galois_le_lem_1954 (x y N : Γ) : max x y / N = max (x / N) (y / N) := by
  have hm : ∀ s t : Γ, s ≤ t → s / N ≤ t / N := fun s t h => by
    simp only [div_eq_mul_inv]
    exact mul_le_mul' h le_rfl
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (hm x y h)]
  · rw [max_eq_left h, max_eq_left (hm y x h)]

theorem artin_galois_eq_lem_3508 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ δ' : F → F) (a : Fin 4 → F) (φ : F) (C : Γ)
    (hC : C ≤ 1) (h4 : w 4 ≤ 1) (hnA : norm_le_lem w a ≠ 0)
    (hφ : ∀ i, w (δ' (a i) - δ (a i) - φ * D (a i)) ≤ C * w (a i)) (k : Fin 4) :
    max (mvpolyPolySumDef_62 D w δ' a k) (tensor_liouville_eq_lem D w a) = max (mvpolyPolySumDef_62 D w δ a k) (tensor_liouville_eq_lem D w a) := by
  have he : ∀ i, w ((δ' ∘ a) i - (δ ∘ a) i - φ * D (a i)) ≤ norm_le_lem w a := fun i => by
    refine le_trans (hφ i) ?_
    calc C * w (a i) ≤ 1 * norm_le_lem w a :=
          mul_le_mul' hC (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i))
      _ = norm_le_lem w a := one_mul _
  have hb : w (polynomial_rings_eq_lem D δ' a k - polynomial_rings_eq_lem D δ a k) ≤ tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3 := by
    have e1 : polynomial_rings_eq_lem D δ' a k - polynomial_rings_eq_lem D δ a k =
        4 * mvpolyPolyMvpolyDef D a (fun i => (δ' ∘ a) i - (δ ∘ a) i - φ * D (a i)) k := by
      unfold polynomial_rings_eq_lem
      rw [← artin_galois_eq_lem_2064 D a (δ' ∘ a) (δ ∘ a) φ k]
      ring
    have e2 : tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3 =
        norm_le_lem w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) := by
      unfold tensor_liouville_eq_lem
      rw [show norm_le_lem w a ^ 3 = norm_le_lem w a ^ 2 * norm_le_lem w a from pow_succ _ 2, ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 2 hnA), mul_comm]
    rw [e1, e2, w.map_mul]
    calc w 4 * w (mvpolyPolyMvpolyDef D a (fun i => (δ' ∘ a) i - (δ ∘ a) i - φ * D (a i)) k) ≤
          1 * (norm_le_lem w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) :=
        mul_le_mul' h4 (artin_galois_eq_lem_6174 D w a _ _ he k)
      _ = _ := one_mul _
  have hc := artin_galois_eq_lem_3988 w _ _ _ hb
  have hN : norm_le_lem w a ^ 3 ≠ 0 := pow_ne_zero 3 hnA
  unfold mvpolyPolySumDef_62
  calc max (w (polynomial_rings_eq_lem D δ' a k) / norm_le_lem w a ^ 3) (tensor_liouville_eq_lem D w a) =
        max (w (polynomial_rings_eq_lem D δ' a k) / norm_le_lem w a ^ 3) (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3 / norm_le_lem w a ^ 3) := by
        rw [mul_div_cancel_right₀ _ hN]
    _ = max (w (polynomial_rings_eq_lem D δ' a k)) (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3) / norm_le_lem w a ^ 3 :=
        (artin_galois_le_lem_1954 _ _ _).symm
    _ = max (w (polynomial_rings_eq_lem D δ a k)) (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3) / norm_le_lem w a ^ 3 := by rw [hc]
    _ = max (w (polynomial_rings_eq_lem D δ a k) / norm_le_lem w a ^ 3) (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3 / norm_le_lem w a ^ 3) :=
        artin_galois_le_lem_1954 _ _ _
    _ = _ := by rw [mul_div_cancel_right₀ _ hN]

theorem artin_galois_eq_lem_10598 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (hs : CoreArithmeticOneNs D a) (d : S.Dir) :
    matrixLinearDef_900 (max (tensor_liouville_eq_lem D (S.w d) a) (matrix_linear_ne_zero_lem_760 D (S.w d) (S.δ d) a)) =
      matrixLinearDef_900 (max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a)) := by
  have hw : ∀ g, CoreArithmeticNs1194 (S.w d g) (S.polynomial_rings_lt_lem_158 g) := fun g => artin_galois_prop_lem_598 S d g
  have s1 := (artin_galois_eq_lem_5508 D hw a).max (artin_galois_eq_lem_2520 D hw (S.δ d) a)
  rw [s1.2]
  congr 1
  obtain ⟨φ, hφ⟩ := S.compat d
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := S.small
  have h4 : S.polynomial_rings_lt_lem_158 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, S.polynomial_rings_lt_lem_158.map_mul]
    exact mul_le_one' h2.le h2.le
  have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    intro h
    have h0 : S.polynomial_rings_lt_lem_158 (a 0) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a :=
      Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (a i)) (Finset.mem_univ 0)
    rw [h] at h0
    exact hs.ne 0 ((map_eq_zero _).mp (le_antisymm h0 zero_le))
  have key : ∀ k, max (mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 (S.δ d) a k) (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) =
      max (mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 a k) (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) := fun k =>
    artin_galois_eq_lem_3508 D S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) a φ _ S.small.le h4 hnA (fun i => hφ (a i)) k
  unfold matrix_linear_ne_zero_lem_760
  rw [max_comm, max_comm (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)]
  exact artin_galois_eq_of_bij_lem_2 _ _ id Function.bijective_id _ key

theorem artin_galois_prop_lem_1550 (hR : MatrixLinearNs100) (hC : Choice) (hT : IsWittSubspaceEqPred) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (hB : ConvexMeasureNs48 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (i : Fin 3) (hi : i ≠ 0) (s : Bool)
    (hq : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)))
    (nd : ¬ IsMatrixLinearPropPred40 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) :
    matrixLinearDef_900 (max (coreArithmeticDef_458 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, false))) (S.polynomial_rings_lt_lem_158 2 * X)) =
      matrixLinearDef_900 (max (coreArithmeticDef_458 D (S.w d) (S.δ d) a) (S.polynomial_rings_lt_lem_158 2 * X)) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_step_hyp_43548 : S.w d 2 < 1 := by rw [artin_galois_eq_lem_2840 S d]; exact S.small
  have h_eq_hyp_9154 := S.ap d
  have heq := hs.eq
  have coeff_ne_zero_of_val_lem := hs.ne
  have h_step_hyp_21172 : algebraMap K F z ≠ 0 := by
    intro h
    rw [h] at hζ
    norm_num at hζ
  have hG : ∀ k, S.w d 2 * max (tensor_liouville_eq_lem D (S.w d) (coreArithmeticDef_182 k a)) (matrix_linear_ne_zero_lem_760 D (S.w d) (S.δ d) (coreArithmeticDef_182 k a)) ^ 2
      = S.w d 2 * max (tensor_liouville_eq_lem D (S.w d) a) (matrix_linear_ne_zero_lem_760 D (S.w d) (S.δ d) a) ^ 2 := fun k => by
    obtain ⟨-, e1, e2⟩ := (artin_galois_eq_lem_5370 D (S.w d) (S.δ d) a).1 k
    rw [e1, e2]
  have hch : complex_analytic_eq_lem_4 a (algebraMap K F z) (i, false) = lin_indep_exists_lem (algebraMap K F z) i a := by
    simp [complex_analytic_eq_lem_4, fourCycleEndpoints]
  have key : max (coreArithmeticDef_458 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, false)))
      (S.w d 2 * max (tensor_liouville_eq_lem D (S.w d) a) (matrix_linear_ne_zero_lem_760 D (S.w d) (S.δ d) a) ^ 2) =
      max (coreArithmeticDef_458 D (S.w d) (S.δ d) a)
      (S.w d 2 * max (tensor_liouville_eq_lem D (S.w d) a) (matrix_linear_ne_zero_lem_760 D (S.w d) (S.δ d) a) ^ 2) := by
    unfold coreArithmeticDef_458
    rw [hch]
    have hi' : i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
    rcases hi' with rfl | rfl
    · refine artin_galois_eq_of_bij_lem_2 _ _ ![0, 2, 1, 3] (by decide) _ fun k => ?_
      show max (derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 k (lin_indep_exists_lem (algebraMap K F z) 1 a))) _ =
        max (derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 (![0, 2, 1, 3] k) a)) _
      rw [artin_galois_eq_lem_8676, ← hG (![0, 2, 1, 3] k)]
      exact artin_galois_eq_lem_898 hR D _ _ h_step_hyp_43548 h_eq_hyp_9154 _ _ (artin_galois_eq_lem_3744 a heq _)
        (artin_galois_ne_zero_lem_340 a coeff_ne_zero_of_val_lem _)
    · have hx : ∀ k, ¬ (S.w d (coreArithmeticDef_182 k a 0) ≠ norm_le_lem (S.w d) (coreArithmeticDef_182 k a) ∧
          S.w d (coreArithmeticDef_182 k a 2) ≠ norm_le_lem (S.w d) (coreArithmeticDef_182 k a)) := fun k => by
        rw [((artin_galois_eq_lem_5370 D (S.w d) (S.δ d) a).1 k).1]
        exact artin_galois_ne_lem_64 (S.w d) (S.δ d) a _ hζ hs s hq k
      obtain ⟨linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := artin_galois_eq_lem_6120 _ h_step_hyp_21172 a
      have hzi : (algebraMap K F z)⁻¹ = algebraMap K F z⁻¹ := (map_inv₀ _ _).symm
      have h_step_hyp_1758 : z⁻¹ ^ 8 = -1 := by rw [inv_pow, hz]; norm_num
      have mvpolyPolyDef_862 := fun k => artin_galois_eq_lem_3744 a heq k
      have matrix_eq_lem_630 := fun k => artin_galois_ne_zero_lem_340 a coeff_ne_zero_of_val_lem k
      refine artin_galois_eq_of_bij_lem_2 _ _ ![0, 3, 2, 1] (by decide) _ fun k => ?_
      fin_cases k
      · show max (derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 0 (lin_indep_exists_lem (algebraMap K F z) 2 a))) _ =
          max (derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 0 a)) _
        rw [linear_recurrence_eq_lem_476, ← hG 0]
        exact artin_galois_eq_lem_7106 hR D _ _ h_step_hyp_43548 h_eq_hyp_9154 _ (mvpolyPolyDef_862 0) (matrix_eq_lem_630 0) z hz (hx 0)
      · show max (derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 1 (lin_indep_exists_lem (algebraMap K F z) 2 a))) _ =
          max (derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 3 a)) _
        rw [linear_recurrence_eq_lem_486, hzi, ← hG 3]
        exact artin_galois_prop_lem_2928 hR D _ _ h_step_hyp_43548 h_eq_hyp_9154 _ (mvpolyPolyDef_862 3) (matrix_eq_lem_630 3) z⁻¹ z h_step_hyp_1758 hz (hx 3)
      · show max (derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 2 (lin_indep_exists_lem (algebraMap K F z) 2 a))) _ =
          max (derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 2 a)) _
        rw [linear_recurrence_eq_lem_500, ← hG 2]
        exact artin_galois_eq_lem_7106 hR D _ _ h_step_hyp_43548 h_eq_hyp_9154 _ (mvpolyPolyDef_862 2) (matrix_eq_lem_630 2) z hz (hx 2)
      · show max (derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 3 (lin_indep_exists_lem (algebraMap K F z) 2 a))) _ =
          max (derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 1 a)) _
        rw [linear_recurrence_eq_lem_320, hzi, ← hG 1]
        exact artin_galois_prop_lem_2928 hR D _ _ h_step_hyp_43548 h_eq_hyp_9154 _ (mvpolyPolyDef_862 1) (matrix_eq_lem_630 1) z⁻¹ z h_step_hyp_1758 hz (hx 1)
  have h_le_hyp_11598 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := (S.polynomial_rings_lt_lem_158.ne_zero_iff).mpr two_ne_zero
  have hc : S.polynomial_rings_lt_lem_158 2 * X ≠ 0 := mul_ne_zero h_le_hyp_11598 hB.1
  refine artin_galois_eq_lem_8480 key hc ?_
  have prop_fld_1538 : max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (artin_galois_ne_zero_lem_342 S.polynomial_rings_lt_lem_158 a hs)) (le_max_left _ _))
  have h_log_hyp_324 : max (tensor_liouville_eq_lem D (S.w d) a) (matrix_linear_ne_zero_lem_760 D (S.w d) (S.δ d) a) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (artin_galois_ne_zero_lem_342 (S.w d) a hs)) (le_max_left _ _))
  have x0 : IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) =
      max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ^ 4 := by
    unfold IsCoreArithmeticExistsPred278
    rw [dif_neg h0, dif_neg (fun h => m0 h.choose h.choose_spec)]
  have h_step_hyp_42094 : max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ^ 2 ≤ X := by
    by_contra hlt
    push_neg at hlt
    have h4 := hB.2.2.1
    rw [x0] at h4
    have := pow_lt_pow_left₀ hlt zero_le (by norm_num : (2 : ℕ) ≠ 0)
    rw [← pow_mul] at this
    exact absurd h4 (not_le.mpr this)
  have h_step_hyp_30396 : ∀ t : Γ, t ≠ 0 → matrixLinearDef_900 (t ^ 2) = 2 * matrixLinearDef_900 t := fun t ht => by
    rw [pow_two, artin_galois_le_lem_1172 ht ht]; ring
  rw [artin_galois_eq_lem_2840 S d, artin_galois_le_lem_1172 h_le_hyp_11598 (pow_ne_zero 2 h_log_hyp_324), artin_galois_le_lem_1172 h_le_hyp_11598 hB.1, h_step_hyp_30396 _ h_log_hyp_324,
    artin_galois_eq_lem_10598 S a hs d, ← h_step_hyp_30396 _ prop_fld_1538]
  linarith [log_sum_prod_ne_zero_lem (pow_ne_zero 2 prop_fld_1538) h_step_hyp_42094]

theorem artin_galois_prop_lem_1034 (hR : MatrixLinearNs100) (hC : Choice) (hT : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (hB : ConvexMeasureNs48 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (hd : ∃ q, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) :
    matrixLinearDef_900 (max (matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.polynomial_rings_lt_lem_158 2 * X)) =
      matrixLinearDef_900 (max (matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z)) (S.polynomial_rings_lt_lem_158 2 * X)) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_step_hyp_43548 : S.w d 2 < 1 := by rw [artin_galois_eq_lem_2840 S d]; exact S.small
  have h_eq_hyp_7304 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h_step_hyp_43548 (S.ap d) hζ hs
  obtain ⟨⟨i, s⟩, hq⟩ := hd
  have coreArithmeticDef_430 := ((h_eq_hyp_7304 (i, s)).2 hq).2.1
  have polynomial_rings_eq_lem_496 := artin_galois_ne_zero_lem_84 a hζ hs.ne (i, s) 0
  have hem := artin_galois_le_lem_410 S.polynomial_rings_lt_lem_158 _ polynomial_rings_eq_lem_496
  by_cases M0 : ∃ q, IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1
  · have cont_eq_zero_lem : (i, s) = M0.choose := artin_galois_eq_lem_9832 S a hζ hs d _ _ M0.choose_spec hq
    have hc : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) < 1 := cont_eq_zero_lem ▸ M0.choose_spec
    have x0 : IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) =
        max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
          (mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) 2 ^ 2) ^ 2 := by
      unfold IsCoreArithmeticExistsPred278; rw [dif_neg h0, dif_pos M0, ← cont_eq_zero_lem]
    have nR : ¬ CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) := fun r => h0 ⟨_, r⟩
    unfold CombinatoricsGraphNs72 at nR
    rw [if_pos hc, artin_galois_eq_lem_3822 D S.polynomial_rings_lt_lem_158 a hζ hD] at nR
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ^ 4 ≤
        IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) := by
      rw [x0]
      by_cases hp : suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) <
          IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a
      · have hm := not_lt.mp (fun h => nR ⟨hp, h⟩)
        calc (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ^ 4
            = ((IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ^ 2) ^ 2 := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ (mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) 2 ^ 2) ^ 2 :=
            pow_le_pow_left' (pow_le_pow_left' hm 2) 2
          _ ≤ _ := pow_le_pow_left' (le_max_right _ _) 2
      · have hp' := not_lt.mp hp
        calc (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ^ 4
            = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ^ 2 *
              (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ^ 2 := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ^ 2 :=
            mul_le_of_le_one_left' (pow_le_one' hem 2)
          _ ≤ (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ^ 2 :=
            pow_le_pow_left' (mul_le_mul' hp' le_rfl) 2
          _ ≤ _ := pow_le_pow_left' (le_max_left _ _) 2
    have nd := artin_galois_not_lem_66 hC hT S a z X hz hs d (i, s) hq polynomial_rings_le_of_mvpoly_poly_lem_152
    have e0 : matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) =
        coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) := by
      unfold matrix_linear_eq_lem_166; rw [dif_neg h0, dif_pos M0, ← cont_eq_zero_lem]
    rw [coreArithmeticDef_430, artin_galois_eq_lem_648, if_neg nd, e0]
    exact artin_galois_prop_lem_1588 hR hC hT S a z X hz hs hB d (i, s) (Or.inr ⟨h0, Or.inl hc⟩)
      (fun q r _ => h0 ⟨q, r⟩)
  · have x0 : IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) =
        max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ^ 4 := by
      unfold IsCoreArithmeticExistsPred278; rw [dif_neg h0, dif_neg M0]
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ^ 4 ≤
        IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) := by
      rw [x0]
      calc (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ^ 4 ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4 :=
            pow_le_pow_left' (mul_le_of_le_one_left' hem) 4
        _ ≤ _ := pow_le_pow_left' (le_max_left _ _) 4
    have nd := artin_galois_not_lem_66 hC hT S a z X hz hs d (i, s) hq polynomial_rings_le_of_mvpoly_poly_lem_152
    have e0 : matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) = coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 a := by
      unfold matrix_linear_eq_lem_166; rw [dif_neg h0, dif_neg M0]
    have B := artin_galois_prop_lem_1588 hR hC hT S a z X hz hs hB d (0, false)
      (Or.inr ⟨h0, Or.inr ⟨rfl, fun q h => M0 ⟨q, h⟩⟩⟩) (fun q r _ => h0 ⟨q, r⟩)
    rw [artin_galois_eq_lem_2600] at B
    rw [coreArithmeticDef_430, artin_galois_eq_lem_648, if_neg nd, e0, artin_galois_eq_lem_3968 D (S.w d) (S.δ d) a _ i s, ← B]
    by_cases hi : i = 0
    · subst hi; rw [artin_galois_eq_lem_2600]
    · exact artin_galois_prop_lem_1550 hR hC hT S a z X hz hs hB d h0 (fun q h => M0 ⟨q, h⟩) i hi s hq nd

theorem artin_galois_eq_lem_6066 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
  simp [Fin.univ_succ, Finset.sup_insert]

theorem artin_galois_eq_lem_2882 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_le_lem w ![c 0, c 2, c 1, c 3] = norm_le_lem w c := by
  simp only [norm_le_lem, artin_galois_eq_lem_6066]
  simp
  rw [max_left_comm (w (c 2))]

theorem artin_galois_eq_lem_206 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    norm_le_lem w (coreArithmeticDef_182 k c) = norm_le_lem w c := by
  fin_cases k <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170, norm_le_lem, artin_galois_eq_lem_6066] <;> ac_rfl

theorem artin_galois_eq_lem_3572 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : coreArithmeticDef_394 D δ ![c 0, c 2, c 1, c 3] = coreArithmeticDef_394 D δ c := by
  simp only [coreArithmeticDef_394, polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem artin_galois_eq_lem_6854 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (h : w (c 1) = norm_le_lem w c ↔ w (c 2) ≠ norm_le_lem w c) :
    derivDef_100 D w δ ![c 0, c 2, c 1, c 3] = derivDef_100 D w δ c := by
  have hs : (![(![c 0, c 2, c 1, c 3] : Fin 4 → F) 0, (![c 0, c 2, c 1, c 3] : Fin 4 → F) 2,
      (![c 0, c 2, c 1, c 3] : Fin 4 → F) 1,
      (![c 0, c 2, c 1, c 3] : Fin 4 → F) 3] : Fin 4 → F) = c := by
    funext i; fin_cases i <;> rfl
  unfold derivDef_100
  have x0 : (![c 0, c 2, c 1, c 3] : Fin 4 → F) 0 = c 0 := rfl
  have core_arithmetic_le_lem_5742 : (![c 0, c 2, c 1, c 3] : Fin 4 → F) 2 = c 1 := rfl
  rw [hs, artin_galois_eq_lem_2882, artin_galois_eq_lem_3572, x0, core_arithmetic_le_lem_5742]
  by_cases h0 : w (c 0) = norm_le_lem w c
  · simp only [h0, ite_true]
  · by_cases h1 : w (c 1) = norm_le_lem w c
    · have h2 := h.mp h1
      simp only [h0, h1, h2, ite_false, ite_true]
    · have h2 : w (c 2) = norm_le_lem w c := by
        by_contra h2; exact h1 (h.mpr h2)
      simp only [h0, h1, h2, ite_false, ite_true]

theorem artin_galois_eq_lem_7124 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (h12 : w (a 1) = norm_le_lem w a ↔ w (a 2) ≠ norm_le_lem w a)
    (h_ne_zero_hyp_410 : w (a 0) = norm_le_lem w a ↔ w (a 3) ≠ norm_le_lem w a) :
    coreArithmeticDef_458 D w δ ![a 0, a 2, a 1, a 3] = coreArithmeticDef_458 D w δ a := by
  have matrix_linear_eq_lem_2540 : ∀ k k' : Fin 4, coreArithmeticDef_182 k ![a 0, a 2, a 1, a 3] = coreArithmeticDef_182 k' a →
      derivDef_100 D w δ (coreArithmeticDef_182 k ![a 0, a 2, a 1, a 3]) = derivDef_100 D w δ (coreArithmeticDef_182 k' a) := by
    intro k k' e; rw [e]
  have e0 : coreArithmeticDef_182 0 ![a 0, a 2, a 1, a 3] = ![(coreArithmeticDef_182 0 a) 0, (coreArithmeticDef_182 0 a) 2, (coreArithmeticDef_182 0 a) 1,
      (coreArithmeticDef_182 0 a) 3] := by funext i; fin_cases i <;> rfl
  have e1 : coreArithmeticDef_182 1 ![a 0, a 2, a 1, a 3] = ![(coreArithmeticDef_182 2 a) 0, (coreArithmeticDef_182 2 a) 2, (coreArithmeticDef_182 2 a) 1,
      (coreArithmeticDef_182 2 a) 3] := by funext i; fin_cases i <;> rfl
  have e2 : coreArithmeticDef_182 2 ![a 0, a 2, a 1, a 3] = ![(coreArithmeticDef_182 1 a) 0, (coreArithmeticDef_182 1 a) 2, (coreArithmeticDef_182 1 a) 1,
      (coreArithmeticDef_182 1 a) 3] := by funext i; fin_cases i <;> rfl
  have matrix_linear_eq_lem_9940 : coreArithmeticDef_182 3 ![a 0, a 2, a 1, a 3] = ![(coreArithmeticDef_182 3 a) 0, (coreArithmeticDef_182 3 a) 2, (coreArithmeticDef_182 3 a) 1,
      (coreArithmeticDef_182 3 a) 3] := by funext i; fin_cases i <;> rfl
  have g : ∀ k : Fin 4,
      (w (coreArithmeticDef_182 k a 1) = norm_le_lem w (coreArithmeticDef_182 k a) ↔ w (coreArithmeticDef_182 k a 2) ≠ norm_le_lem w (coreArithmeticDef_182 k a)) := by
    intro k
    rw [artin_galois_eq_lem_206]
    fin_cases k <;> simp only [coreArithmeticDef_182, core_arithmetic_prop_lem_170] <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact h12
    · exact h_ne_zero_hyp_410
    · constructor
      · intro e e'; exact (h_ne_zero_hyp_410.mp e') e
      · intro e; by_contra e'; exact e (h_ne_zero_hyp_410.mpr e')
    · constructor
      · intro e e'; exact (h12.mp e') e
      · intro e; by_contra e'; exact e (h12.mpr e')
  unfold coreArithmeticDef_458
  rw [artin_galois_eq_lem_6066, artin_galois_eq_lem_6066, e0, e1, e2, matrix_linear_eq_lem_9940, artin_galois_eq_lem_6854 D w δ _ (g 0),
    artin_galois_eq_lem_6854 D w δ _ (g 2), artin_galois_eq_lem_6854 D w δ _ (g 1),
    artin_galois_eq_lem_6854 D w δ _ (g 3)]
  rw [max_left_comm (derivDef_100 D w δ (coreArithmeticDef_182 2 a))]

theorem artin_galois_exists_lem_538 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k : Fin 4) (hk : w (a k) = norm_le_lem w a) :
    ∃ j, j ≠ k ∧ w (a j) = norm_le_lem w a := by
  by_contra hc
  push Not at hc
  have lt : ∀ j, j ≠ k → w (a j ^ 8) < norm_le_lem w a ^ 8 := fun j hj => by
    rw [map_pow]
    exact pow_lt_pow_left₀ (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (a i))
      (Finset.mem_univ j)) (hc j hj)) zero_le (by norm_num)
  have top : w (a k ^ 8) = norm_le_lem w a ^ 8 := by rw [map_pow, hk]
  have key : ∀ x y t : F, w x < norm_le_lem w a ^ 8 → w y < norm_le_lem w a ^ 8 → w t < norm_le_lem w a ^ 8 →
      w (x + y - t) < norm_le_lem w a ^ 8 := fun x y t hx hy ht =>
    (w.map_sub _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt hx hy)) ht)
  have h_step_hyp_56432 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases h_step_hyp_56432 with rfl | rfl | rfl | rfl
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 3 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 2 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 1 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 0 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this

theorem artin_galois_eq_lem_6932 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k l : Fin 4) (artin_galois_exists_lem_838 : k ≠ l)
    (hs : ∀ m, m ≠ k → m ≠ l → w (a m) < norm_le_lem w a) :
    w (a k) = norm_le_lem w a ∧ w (a l) = norm_le_lem w a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (a i))
  have ht' : w (a t) = norm_le_lem w a := ht.symm
  obtain ⟨t', htt', ht''⟩ := artin_galois_exists_lem_538 w a heq t ht'
  have mem : ∀ m, w (a m) = norm_le_lem w a → m = k ∨ m = l := fun m hm => by
    by_contra hc
    push Not at hc
    exact (hs m hc.1 hc.2).ne hm
  rcases mem t ht' with rfl | rfl <;> rcases mem t' ht'' with rfl | rfl
  · exact absurd rfl htt'
  · exact ⟨ht', ht''⟩
  · exact ⟨ht'', ht'⟩
  · exact absurd rfl htt'

theorem artin_galois_lt_lem_14 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (h : IsCoreArithmeticEqPred w b < 1) : w (b 0) < norm_le_lem w b ∧ w (b 1) < norm_le_lem w b := by
  have h0 : 0 < norm_le_lem w b := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  rw [IsCoreArithmeticEqPred, div_lt_one₀ h0] at h
  exact max_lt_iff.mp h

theorem artin_galois_eq_lem_524 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hs : CoreArithmeticOneNs D a) (s : Bool)
    (hq : IsCoreArithmeticEqPred w (complex_analytic_eq_lem_4 a ζ (1, s)) < 1) :
    coreArithmeticDef_458 D w δ (complex_analytic_eq_lem_4 a ζ (1, false)) = coreArithmeticDef_458 D w δ a := by
  have hc : complex_analytic_eq_lem_4 a ζ (1, false) = ![a 0, a 2, a 1, a 3] := rfl
  rw [hc]
  have heq := hs.eq
  cases s
  · rw [hc] at hq
    obtain ⟨p0, p2⟩ := artin_galois_lt_lem_14 w ![a 0, a 2, a 1, a 3] (hs.ne 0) hq
    rw [artin_galois_eq_lem_2882] at p0 p2
    have h_ne_zero_hyp_1878 : w (a 0) < norm_le_lem w a := p0
    have p2' : w (a 2) < norm_le_lem w a := p2
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_3516⟩ := artin_galois_eq_lem_6932 w a heq 1 3 (by decide) (fun m h1 h3 => by
      fin_cases m
      · exact h_ne_zero_hyp_1878
      · exact absurd rfl h1
      · exact p2'
      · exact absurd rfl h3)
    exact artin_galois_eq_lem_7124 D w δ a ⟨fun _ => p2'.ne, fun _ => mvpoly_poly_eq_lem_1986⟩
      ⟨fun e => absurd e h_ne_zero_hyp_1878.ne, fun e => absurd polynomial_rings_eq_lem_3516 e⟩
  · have hc' : complex_analytic_eq_lem_4 a ζ (1, true) = core_arithmetic_prop_lem_170 ![a 0, a 2, a 1, a 3] := rfl
    rw [hc'] at hq
    have hn : norm_le_lem w (core_arithmetic_prop_lem_170 ![a 0, a 2, a 1, a 3]) = norm_le_lem w a := by
      rw [show core_arithmetic_prop_lem_170 ![a 0, a 2, a 1, a 3] = coreArithmeticDef_182 2 ![a 0, a 2, a 1, a 3] from rfl,
        artin_galois_eq_lem_206, artin_galois_eq_lem_2882]
    obtain ⟨p1, core_arithmetic_ne_zero_lem_70⟩ := artin_galois_lt_lem_14 w (core_arithmetic_prop_lem_170 ![a 0, a 2, a 1, a 3]) (hs.ne 1) hq
    rw [hn] at p1 core_arithmetic_ne_zero_lem_70
    have p1' : w (a 1) < norm_le_lem w a := p1
    have h_step_hyp_10954 : w (a 3) < norm_le_lem w a := core_arithmetic_ne_zero_lem_70
    obtain ⟨matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_4406⟩ := artin_galois_eq_lem_6932 w a heq 0 2 (by decide) (fun m h0 h2 => by
      fin_cases m
      · exact absurd rfl h0
      · exact p1'
      · exact absurd rfl h2
      · exact h_step_hyp_10954)
    exact artin_galois_eq_lem_7124 D w δ a ⟨fun e => absurd e p1'.ne, fun e => absurd polynomial_rings_eq_lem_4406 e⟩
      ⟨fun _ => h_step_hyp_10954.ne, fun _ => matrix_linear_eq_lem_4104⟩

theorem artin_galois_eq_lem_4708 (u v : Fin 4 → Γ) (c : Γ) (hc : c ≠ 0)
    (h : ∀ k, matrixLinearDef_900 (max (u k) c) = matrixLinearDef_900 (max (v k) c)) :
    matrixLinearDef_900 (max (Finset.univ.sup u) c) = matrixLinearDef_900 (max (Finset.univ.sup v) c) := by
  have ne : ∀ x : Γ, max x c ≠ 0 := fun x e => hc (artin_galois_iff_lem_12.mp e).2
  have f : ∀ x y : Γ, matrixLinearDef_900 (max (max x y) c) = max (matrixLinearDef_900 (max x c)) (matrixLinearDef_900 (max y c)) := fun x y => by
    rw [← abs_ne_zero_lem_110 (ne x) (ne y), max_max_max_comm, max_self]
  rw [artin_galois_eq_lem_6066, artin_galois_eq_lem_6066, f, f, f, f, f, f, h 0, h 1, h 2, h 3]

theorem artin_galois_le_lem_822 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact w.map_add_le ih (le_of_eq w.map_one)

theorem artin_galois_le_lem_1206 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : w ζ = 1)
    (c k : ℕ) : w ((c : F) * ζ ^ k) ≤ 1 := by
  rw [w.map_mul, w.map_pow, hζ, one_pow, mul_one]
  exact artin_galois_le_lem_822 w c

theorem artin_galois_eq_lem_6870 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← w.map_pow, hζ, w.map_neg, w.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h

theorem artin_galois_lt_lem_654 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have hw := artin_galois_eq_lem_6870 w hζ
  have e : (ζ - 1) ^ 8 = 2 * (((14 : ℕ) : F) * ζ ^ 6 + ((35 : ℕ) : F) * ζ ^ 4 +
      ((14 : ℕ) : F) * ζ ^ 2 - (((4 : ℕ) : F) * ζ ^ 7 + ((28 : ℕ) : F) * ζ ^ 5 +
      ((28 : ℕ) : F) * ζ ^ 3 + ((4 : ℕ) : F) * ζ ^ 1)) := by
    push_cast; linear_combination hζ
  have hy : w (((14 : ℕ) : F) * ζ ^ 6 + ((35 : ℕ) : F) * ζ ^ 4 +
      ((14 : ℕ) : F) * ζ ^ 2 - (((4 : ℕ) : F) * ζ ^ 7 + ((28 : ℕ) : F) * ζ ^ 5 +
      ((28 : ℕ) : F) * ζ ^ 3 + ((4 : ℕ) : F) * ζ ^ 1)) ≤ 1 := by
    have t := artin_galois_le_lem_1206 w hw
    exact w.map_sub_le (w.map_add_le (w.map_add_le (t _ _) (t _ _)) (t _ _))
      (w.map_add_le (w.map_add_le (w.map_add_le (t _ _) (t _ _)) (t _ _)) (t _ _))
  have h_dvd_hyp_98 : w (ζ - 1) ^ 8 < 1 := by
    rw [← w.map_pow, e, w.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hy) h2
  exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp h_dvd_hyp_98

theorem artin_galois_le_lem_1906 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) : w (4 * δ ζ - ζ ^ 5) ≤ w 2 := by
  have hw := artin_galois_eq_lem_6870 w hζ
  have hrel := (hR K F w δ h2 hA).2 ζ (artin_galois_lt_lem_654 w h2 hζ)
  have h_dvd_hyp_98 : ζ ^ 8 - 1 = -2 := by rw [hζ]; norm_num
  rw [h_dvd_hyp_98] at hrel
  have h21 : w 2 ≤ 1 := h2.le
  have hr1 : w (2 * (ζ ^ 2 - 1)) ≤ w 2 := by
    rw [w.map_mul]
    refine mul_le_of_le_one_right' (w.map_sub_le ?_ (le_of_eq w.map_one))
    rw [w.map_pow, hw, one_pow]
  have norm_le_lem_480 : w 4 ≤ w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]
    exact mul_le_of_le_one_right' h21
  have hE : w (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) ≤ w 2 := by
    refine le_trans hrel (max_le hr1 (max_le norm_le_lem_480 ?_))
    rw [w.map_neg]
  have h0 : δ 0 = 0 := by
    have := hA.add 0 0
    rw [add_zero, map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff, sub_self,
      zero_sub, neg_eq_zero] at this
    exact this
  have hp := hA.prime
  have matrix_linear_le_lem_250 := hA.add 2 (-2)
  simp only [Nat.cast_ofNat] at hp matrix_linear_le_lem_250
  rw [add_neg_cancel, h0, w.map_neg, max_self] at matrix_linear_le_lem_250
  have he : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have : δ (-2) + 2 = -(0 - δ 2 - δ (-2)) - (δ 2 - 2) := by ring
    rw [this]
    exact w.map_sub_le (by rw [w.map_neg]; exact matrix_linear_le_lem_250) hp
  have h_ne_zero_hyp_740 : w (2 : F) ≠ 0 := by
    rw [Valuation.ne_zero_iff, ← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  have matrix_linear_eq_lem_6442 : w ((δ (-2) + 2) / 2) ≤ w 2 := by
    rw [map_div₀]
    calc w (δ (-2) + 2) / w 2 ≤ w 2 * w 2 / w 2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; gcongr
      _ = w 2 := by rw [mul_div_assoc, div_self h_ne_zero_hyp_740, mul_one]
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := fun e => h_ne_zero_hyp_740 (by rw [e, map_zero])
  have key : 4 * δ ζ - ζ ^ 5 = ζ * ((δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) -
      (δ (-2) + 2) / 2) := by
    linear_combination (4 * δ ζ) * hζ + ζ * inv_mul_cancel₀ h_ne_zero_hyp_556
  rw [key, w.map_mul, hw, one_mul]
  exact w.map_sub_le hE matrix_linear_eq_lem_6442

theorem abs_eq_lem_108 {x : Γ} (hx : x ≠ 0) (n : ℕ) : matrixLinearDef_900 (x ^ n) = n * matrixLinearDef_900 x := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one, artin_galois_eq_lem_6692]
    simp
  | succ n ih =>
    rw [pow_succ, artin_galois_le_lem_1172 (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

theorem artin_galois_ne_zero_lem_106 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1)
    (hs : CoreArithmeticOneNs D a) (hB : ConvexMeasureNs48 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) :
    max (tensor_liouville_eq_lem D (S.w d) a) (matrix_linear_ne_zero_lem_760 D (S.w d) (S.δ d) a) ≠ 0 ∧
      2 * matrixLinearDef_900 (max (tensor_liouville_eq_lem D (S.w d) a) (matrix_linear_ne_zero_lem_760 D (S.w d) (S.δ d) a)) ≤ matrixLinearDef_900 X := by
  have hw : ∀ g, CoreArithmeticNs1194 (S.w d g) (S.polynomial_rings_lt_lem_158 g) := artin_galois_prop_lem_598 S d
  have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    intro e
    have h := Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (a i)) (Finset.mem_univ 0)
    have h' : S.polynomial_rings_lt_lem_158 (a 0) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a := h
    rw [e] at h'
    exact (Valuation.ne_zero_iff _).mpr (hs.ne 0) (le_antisymm h' zero_le)
  have hep : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    unfold tensor_liouville_eq_lem
    refine div_ne_zero ?_ (pow_ne_zero 2 hnA)
    intro e
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ ((0 : Fin 4), (1 : Fin 4)))
    rw [e] at h
    exact (Valuation.ne_zero_iff _).mpr (hs.core_arithmetic_exists_lem_1016 0 1 (by decide)) (le_antisymm h zero_le)
  have h_dvd_hyp_98 : S.polynomial_rings_lt_lem_158 8 ≤ 1 := by
    have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]
    exact pow_le_one₀ zero_le h2.le
  have hmn : ∀ k, mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 (S.δ d) a k ≤ max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) := by
    intro k
    have hH := artin_galois_le_lem_3708 S d a k
    have h1 : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D (S.δ d) a k) ≤
        max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3 := by
      have e : polynomial_rings_eq_lem D (S.δ d) a k = (polynomial_rings_eq_lem D (S.δ d) a k - polynomial_rings_eq_lem D S.δ0 a k) + polynomial_rings_eq_lem D S.δ0 a k := by ring
      rw [e]
      refine (S.polynomial_rings_lt_lem_158.map_add _ _).trans (max_le ?_ ?_)
      · refine hH.trans ?_
        rw [← mul_assoc]
        refine mul_le_mul_left ?_ _
        calc S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≤ 1 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := mul_le_mul_left h_dvd_hyp_98 _
          _ = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := one_mul _
          _ ≤ max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) := le_max_left _ _
      · have h3 : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 a k) = mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 a k * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3 := by
          rw [mvpolyPolySumDef_62, div_mul_cancel₀ _ (pow_ne_zero 3 hnA)]
        rw [h3]
        refine mul_le_mul_left ?_ _
        exact (Finset.le_sup (f := mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 a) (Finset.mem_univ k)).trans
          (le_max_right _ _)
    rw [mvpolyPolySumDef_62, div_eq_mul_inv]
    calc S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D (S.δ d) a k) * (norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3)⁻¹ ≤
        max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3 * (norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3)⁻¹ :=
          mul_le_mul_left h1 _
      _ = max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) :=
          mul_inv_cancel_right₀ (pow_ne_zero 3 hnA) _
  have hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 (S.δ d) a ≤ max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) :=
    Finset.sup_le fun k _ => hmn k
  have h_step_hyp_52034 : CoreArithmeticNs1194 (max (tensor_liouville_eq_lem D (S.w d) a) (matrix_linear_ne_zero_lem_760 D (S.w d) (S.δ d) a))
      (max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 (S.δ d) a)) :=
    (artin_galois_eq_lem_5508 D hw a).max (artin_galois_eq_lem_2520 D hw (S.δ d) a)
  have hM' : max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 (S.δ d) a) ≠ 0 := fun e => hep (artin_galois_iff_lem_12.mp e).1
  have hle : max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 (S.δ d) a) ≤ max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) :=
    max_le (le_max_left _ _) hjm
  refine ⟨mt h_step_hyp_52034.1.mp hM', ?_⟩
  rw [h_step_hyp_52034.2]
  have l1 := log_sum_prod_ne_zero_lem hM' hle
  have prop_fld_1538 : max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ≠ 0 := fun e => hep (artin_galois_iff_lem_12.mp e).1
  have hx : IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) =
      max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ^ 4 := by
    rw [IsCoreArithmeticExistsPred278, dif_neg h0, dif_neg (fun ⟨q, hq⟩ => m0 q hq)]
  have sqrtNormIntegralDef := log_sum_prod_ne_zero_lem (pow_ne_zero 4 prop_fld_1538) (hx ▸ hB.2.2.1)
  rw [abs_eq_lem_108 prop_fld_1538, abs_eq_lem_108 hB.1] at sqrtNormIntegralDef
  push_cast at sqrtNormIntegralDef
  linarith

theorem artin_galois_eq_lem_2090 {ι : Type*} [Fintype ι] (e : ι ≃ ι) (f : ι → Γ) :
    Finset.univ.sup (fun i => f (e i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => f (e i)) (Finset.mem_univ (e.symm i))
    simpa using h

theorem artin_galois_lt_lem_590 {F : Type} (c : Fin 4 → F) : core_arithmetic_prop_lem_170 c = fun i => c (i + 2) := by
  funext i; fin_cases i <;> rfl

theorem artin_galois_eq_lem_6604 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (k : Fin 4) : polynomial_rings_eq_lem D δ (core_arithmetic_prop_lem_170 c) k = polynomial_rings_eq_lem D δ c (k + 2) := by
  unfold polynomial_rings_eq_lem
  congr 1
  fin_cases k <;> simp only [mvpolyPolyMvpolyDef, Matrix.det_fin_three] <;>
    simp [core_arithmetic_prop_lem_170, Fin.succAbove] <;> ring

theorem artin_galois_eq_lem_9444 {F : Type} (c : Fin 4 → F) (k : Fin 4) :
    coreArithmeticDef_182 k (core_arithmetic_prop_lem_170 c) = coreArithmeticDef_182 (k + 2) c := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem artin_galois_eq_lem_4384 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    tensor_liouville_eq_lem D w (core_arithmetic_prop_lem_170 c) = tensor_liouville_eq_lem D w c ∧ matrix_linear_ne_zero_lem_760 D w δ (core_arithmetic_prop_lem_170 c) = matrix_linear_ne_zero_lem_760 D w δ c ∧
      coreArithmeticDef_458 D w δ (core_arithmetic_prop_lem_170 c) = coreArithmeticDef_458 D w δ c := by
  have hA : norm_le_lem w (core_arithmetic_prop_lem_170 c) = norm_le_lem w c := artin_galois_eq_lem_206 w c 2
  refine ⟨?_, ?_, ?_⟩
  · unfold tensor_liouville_eq_lem
    rw [hA, artin_galois_lt_lem_590]
    exact congrArg (· / norm_le_lem w c ^ 2) (artin_galois_eq_lem_2090
      ((Equiv.addRight (2 : Fin 4)).prodCongr (Equiv.addRight (2 : Fin 4)))
      (fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)))
  · have hm : mvpolyPolySumDef_62 D w δ (core_arithmetic_prop_lem_170 c) = fun k => mvpolyPolySumDef_62 D w δ c (k + 2) := by
      funext k; simp only [mvpolyPolySumDef_62, hA, artin_galois_eq_lem_6604]
    unfold matrix_linear_ne_zero_lem_760
    rw [hm]
    exact artin_galois_eq_lem_2090 (Equiv.addRight (2 : Fin 4)) (mvpolyPolySumDef_62 D w δ c)
  · unfold coreArithmeticDef_458
    simp only [artin_galois_eq_lem_9444]
    exact artin_galois_eq_lem_2090 (Equiv.addRight (2 : Fin 4)) (fun k => derivDef_100 D w δ (coreArithmeticDef_182 k c))

theorem artin_galois_eq_lem_7610 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (ζ : F) (h_step_hyp_21540 : D ζ = 0) (a : Fin 4 → F) :
    polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 0 + ζ ^ 2 * (polynomial_rings_eq_lem D δ a 0 + ζ ^ 4 * (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 1 2 + a 1 * mvpoly_poly_coeff_ne_zero_lem D a 2 3))
        = -ζ * ((4 * δ ζ - ζ ^ 5) * a 3) * mvpoly_poly_coeff_ne_zero_lem D a 1 2 + -ζ * ((4 * δ ζ - ζ ^ 5) * a 1) * mvpoly_poly_coeff_ne_zero_lem D a 2 3
          + -ζ * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) * mvpoly_poly_coeff_ne_zero_lem D a 1 2
          + -ζ * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) * mvpoly_poly_coeff_ne_zero_lem D a 2 3 ∧
      polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 1 + ζ * (polynomial_rings_eq_lem D δ a 3 - ζ ^ 4 * (a 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 2))
        = 1 * ((4 * δ ζ - ζ ^ 5) * a 1) * mvpoly_poly_coeff_ne_zero_lem D a 0 2
          + 1 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) * mvpoly_poly_coeff_ne_zero_lem D a 0 2 ∧
      polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 2 + ζ ^ 2 * (polynomial_rings_eq_lem D δ a 2 - ζ ^ 4 * (a 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 3 - a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 1))
        = ζ * ((4 * δ ζ - ζ ^ 5) * a 1) * mvpoly_poly_coeff_ne_zero_lem D a 0 3 + -ζ * ((4 * δ ζ - ζ ^ 5) * a 3) * mvpoly_poly_coeff_ne_zero_lem D a 0 1
          + ζ * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) * mvpoly_poly_coeff_ne_zero_lem D a 0 3
          + -ζ * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) * mvpoly_poly_coeff_ne_zero_lem D a 0 1 ∧
      polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 3 + ζ * (polynomial_rings_eq_lem D δ a 1 + ζ ^ 4 * (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2))
        = -1 * ((4 * δ ζ - ζ ^ 5) * a 3) * mvpoly_poly_coeff_ne_zero_lem D a 0 2
          + -1 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) * mvpoly_poly_coeff_ne_zero_lem D a 0 2 := by
  simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, lin_indep_exists_lem]
  simp [Fin.succAbove, h_step_hyp_21540]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem artin_galois_le_lem_1280 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (h_step_hyp_21540 : D ζ = 0) (h_eq_hyp_1382 : w (4 * δ ζ - ζ ^ 5) ≤ w 2) (a : Fin 4 → F)
    (coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0) :
    w (polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 0 + ζ ^ 2 * (polynomial_rings_eq_lem D δ a 0 + ζ ^ 4 * (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 1 2 + a 1 * mvpoly_poly_coeff_ne_zero_lem D a 2 3)))
        ≤ w 2 * (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3) ∧
      w (polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 1 + ζ * (polynomial_rings_eq_lem D δ a 3 - ζ ^ 4 * (a 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 2)))
        ≤ w 2 * (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3) ∧
      w (polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 2 + ζ ^ 2 * (polynomial_rings_eq_lem D δ a 2 - ζ ^ 4 * (a 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 3 - a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 1)))
        ≤ w 2 * (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3) ∧
      w (polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 3 + ζ * (polynomial_rings_eq_lem D δ a 1 + ζ ^ 4 * (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2)))
        ≤ w 2 * (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3) := by
  have hnA : norm_le_lem w a ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 0)))
    (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0)))
  have hai : ∀ i, w (a i) ≤ norm_le_lem w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have matrix_linear_eq_lem_8968 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2 := fun i j => by
    rw [tensor_liouville_eq_lem, div_mul_cancel₀ _ (pow_ne_zero 2 hnA)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hz : w ζ = 1 := by
    have h_dvd_hyp_98 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd h_dvd_hyp_98 (pow_lt_one₀ zero_le h (by norm_num)).ne
    · exact h
    · exact absurd h_dvd_hyp_98 (one_lt_pow₀ h (by norm_num)).ne'
  have h2' : w (2 : F) ≤ 1 := h2.le
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact (mul_le_mul' h2' h2').trans (by rw [one_mul])
  have hE : ∀ i, w (4 * (δ (ζ * a i) - ζ * δ (a i) - a i * δ ζ)) ≤ w 2 * norm_le_lem w a := fun i => by
    have := hA.mul ζ (a i)
    rw [Nat.cast_ofNat, hz, one_mul] at this
    rw [map_mul]
    exact (mul_le_mul' h4 (this.trans (mul_le_mul' le_rfl (hai i)))).trans (by rw [one_mul])
  have hη : ∀ i, w ((4 * δ ζ - ζ ^ 5) * a i) ≤ w 2 * norm_le_lem w a := fun i => by
    rw [map_mul]; exact mul_le_mul' h_eq_hyp_1382 (hai i)
  have term : ∀ c x i j, w c ≤ 1 → w x ≤ w 2 * norm_le_lem w a →
      w (c * x * mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ w 2 * (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3) := fun c x i j hc hx => by
    rw [map_mul, map_mul]
    refine (mul_le_mul' (mul_le_mul' hc hx) (matrix_linear_eq_lem_8968 i j)).trans (le_of_eq ?_)
    rw [one_mul, show norm_le_lem w a ^ 3 = norm_le_lem w a ^ 2 * norm_le_lem w a from pow_succ _ 2]
    ac_rfl
  have wz : w ζ ≤ 1 := hz.le
  have matrix_linear_eq_lem_9372 : w (-ζ) ≤ 1 := by rw [Valuation.map_neg]; exact wz
  have abelianHeightsDef_260 : w (1 : F) ≤ 1 := by rw [map_one]
  have h_step_hyp_30950 : w (-1 : F) ≤ 1 := by rw [Valuation.map_neg, map_one]
  obtain ⟨e0, e1, e2, matrix_linear_eq_lem_9940⟩ := artin_galois_eq_lem_7610 D δ ζ h_step_hyp_21540 a
  rw [e0, e1, e2, matrix_linear_eq_lem_9940]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact w.map_add_le (w.map_add_le (w.map_add_le (term _ _ _ _ matrix_linear_eq_lem_9372 (hη 3))
      (term _ _ _ _ matrix_linear_eq_lem_9372 (hη 1))) (term _ _ _ _ matrix_linear_eq_lem_9372 (hE 3))) (term _ _ _ _ matrix_linear_eq_lem_9372 (hE 1))
  · exact w.map_add_le (term _ _ _ _ abelianHeightsDef_260 (hη 1)) (term _ _ _ _ abelianHeightsDef_260 (hE 1))
  · exact w.map_add_le (w.map_add_le (w.map_add_le (term _ _ _ _ wz (hη 1))
      (term _ _ _ _ matrix_linear_eq_lem_9372 (hη 3))) (term _ _ _ _ wz (hE 1))) (term _ _ _ _ matrix_linear_eq_lem_9372 (hE 3))
  · exact w.map_add_le (term _ _ _ _ h_step_hyp_30950 (hη 3)) (term _ _ _ _ h_step_hyp_30950 (hE 3))

theorem artin_galois_eq_lem_8030 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with l | l | l
  · exact absurd h (pow_lt_one₀ zero_le l (by norm_num)).ne
  · exact l
  · exact absurd h (one_lt_pow₀ l (by norm_num)).ne'

theorem artin_galois_eq_lem_3144 {F : Type} [Field F] (w : Valuation F Γ) (N E : Γ) (x y u : F)
    (hu : w u = 1) (h : N * w (x - u * y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have hy : w (u * y) = w y := by rw [map_mul, hu, one_mul]
  have hx := w.map_add (x - u * y) (u * y)
  rw [sub_add_cancel] at hx
  have hy' := w.map_sub x (x - u * y)
  rw [sub_sub_cancel, hy] at hy'
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    rcases le_total (w (x - u * y)) (w (u * y)) with l | l
    · rw [max_eq_right l, hy] at hx
      exact (mul_le_mul_right hx N).trans (le_max_left _ _)
    · rw [max_eq_left l] at hx
      exact ((mul_le_mul_right hx N).trans h).trans (le_max_right _ _)
  · refine max_le ?_ (le_max_right _ _)
    rcases le_total (w x) (w (x - u * y)) with l | l
    · rw [max_eq_right l] at hy'
      exact ((mul_le_mul_right hy' N).trans h).trans (le_max_right _ _)
    · rw [max_eq_left l] at hy'
      exact (mul_le_mul_right hy' N).trans (le_max_left _ _)

theorem artin_galois_eq_lem_10380 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (a : Fin 4 → F) :
    polynomial_rings_eq_lem D δ ![a 2, ζ * a 1, a 0, ζ * a 3] 0 = polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 2 := by
  simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef]
  congr 1
  simp only [Matrix.det_fin_three]
  simp [Fin.succAbove, lin_indep_exists_lem]
  ring

theorem artin_galois_eq_lem_762 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) : polynomial_rings_eq_lem D δ ![a 2, a 3, a 0, a 1] 0 = polynomial_rings_eq_lem D δ a 2 := by
  simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef]
  congr 1
  simp only [Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem artin_galois_eq_lem_5266 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (h_step_hyp_21540 : D ζ = 0) (h_eq_hyp_1382 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : CoreArithmeticOneNs D a) (hq : IsCoreArithmeticEqPred w (lin_indep_exists_lem ζ 2 a) < 1) :
    matrixLinearDef_900 (max (derivDef_100 D w δ (coreArithmeticDef_182 2 (lin_indep_exists_lem ζ 2 a))) (w 2 * max (tensor_liouville_eq_lem D w a) (matrix_linear_ne_zero_lem_760 D w δ a) ^ 2)) =
      matrixLinearDef_900 (max (derivDef_100 D w δ (coreArithmeticDef_182 2 a)) (w 2 * max (tensor_liouville_eq_lem D w a) (matrix_linear_ne_zero_lem_760 D w δ a) ^ 2)) := by
  have hz := artin_galois_eq_lem_8030 w ζ hζ
  have h_step_hyp_11988 : w (ζ ^ 4) = 1 := by rw [map_pow, hz, one_pow]
  have hb : lin_indep_exists_lem ζ 2 a = ![a 0, ζ * a 3, a 2, ζ * a 1] := rfl
  have hnb : norm_le_lem w (lin_indep_exists_lem ζ 2 a) = norm_le_lem w a := by
    rw [hb]; simp only [norm_le_lem, artin_galois_eq_lem_6066]; simp [hz]; ac_rfl
  obtain ⟨convexMeasureDef_642, core_arithmetic_le_lem_1308⟩ := artin_galois_lt_lem_14 w (lin_indep_exists_lem ζ 2 a) (hs.ne 0) hq
  rw [hnb] at convexMeasureDef_642 core_arithmetic_le_lem_1308
  have h_step_hyp_50664 : w (a 0) < norm_le_lem w a := convexMeasureDef_642
  have h_step_hyp_9928 : w (a 3) < norm_le_lem w a := by
    have e : w ((lin_indep_exists_lem ζ 2 a) 1) = w (a 3) := by rw [hb]; simp [hz]
    rwa [e] at core_arithmetic_le_lem_1308
  obtain ⟨e1, e2⟩ := artin_galois_eq_lem_6932 w a hs.eq 1 2 (by decide) (fun m h1 h2 => by
    fin_cases m
    · exact h_step_hyp_50664
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact h_step_hyp_9928)
  have val_fld_4070 : norm_le_lem w a ≠ 0 := by rw [← e1]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have hc : coreArithmeticDef_182 2 (lin_indep_exists_lem ζ 2 a) = ![a 2, ζ * a 1, a 0, ζ * a 3] := by
    funext i; fin_cases i <;> rfl
  have hc' : coreArithmeticDef_182 2 a = ![a 2, a 3, a 0, a 1] := by funext i; fin_cases i <;> rfl
  have hnc : norm_le_lem w (coreArithmeticDef_182 2 (lin_indep_exists_lem ζ 2 a)) = norm_le_lem w a := by rw [artin_galois_eq_lem_206, hnb]
  have h_step_hyp_14948 : norm_le_lem w (coreArithmeticDef_182 2 a) = norm_le_lem w a := artin_galois_eq_lem_206 w a 2
  have hu1 : derivDef_100 D w δ (coreArithmeticDef_182 2 (lin_indep_exists_lem ζ 2 a)) = norm_le_lem w a * w (coreArithmeticDef_394 D δ (coreArithmeticDef_182 2 (lin_indep_exists_lem ζ 2 a))) := by
    unfold derivDef_100; rw [hnc, if_pos]; rw [hc]; exact e2
  have h_lt_hyp_1928 : derivDef_100 D w δ (coreArithmeticDef_182 2 a) = norm_le_lem w a * w (coreArithmeticDef_394 D δ (coreArithmeticDef_182 2 a)) := by
    unfold derivDef_100; rw [h_step_hyp_14948, if_pos]; rw [hc']; exact e2
  have ha : ∀ i, w (a i) ≤ norm_le_lem w a := fun i => Finset.le_sup (f := fun i => w (a i))
    (Finset.mem_univ i)
  have matrix_linear_eq_lem_8968 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2 := fun i j => by
    unfold tensor_liouville_eq_lem; rw [div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) (Finset.mem_univ (i, j))
  have hmi : ∀ k, w (polynomial_rings_eq_lem D δ a k) ≤ matrix_linear_ne_zero_lem_760 D w δ a * norm_le_lem w a ^ 3 := fun k => by
    have h1 : mvpolyPolySumDef_62 D w δ a k ≤ matrix_linear_ne_zero_lem_760 D w δ a := Finset.le_sup (f := mvpolyPolySumDef_62 D w δ a) (Finset.mem_univ k)
    calc w (polynomial_rings_eq_lem D δ a k) = mvpolyPolySumDef_62 D w δ a k * norm_le_lem w a ^ 3 := by
          rw [mvpolyPolySumDef_62, div_mul_cancel₀ _ (pow_ne_zero 3 val_fld_4070)]
      _ ≤ _ := mul_le_mul_left h1 _
  obtain ⟨M, hM⟩ : ∃ M, M = max (tensor_liouville_eq_lem D w a) (matrix_linear_ne_zero_lem_760 D w δ a) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = M * norm_le_lem w a ^ 3 := ⟨_, rfl⟩
  have h_measurable_hyp_90 : w (polynomial_rings_eq_lem D δ a 2) ≤ G :=
    (hmi 2).trans (by rw [hG, hM]; exact mul_le_mul_left (le_max_right _ _) _)
  have h_eq_hyp_2620 : ∀ i j l, w (a i * mvpoly_poly_coeff_ne_zero_lem D a j l) ≤ G := fun i j l => by
    rw [map_mul]
    calc w (a i) * w (mvpoly_poly_coeff_ne_zero_lem D a j l) ≤ norm_le_lem w a * (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2) := mul_le_mul' (ha i) (matrix_linear_eq_lem_8968 j l)
      _ = tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3 := by
          rw [show norm_le_lem w a ^ 3 = norm_le_lem w a * norm_le_lem w a ^ 2 from pow_succ' _ 2]; ac_rfl
      _ ≤ G := by rw [hG, hM]; exact mul_le_mul_left (le_max_left _ _) _
  obtain ⟨-, -, val_fld_3162, -⟩ := artin_galois_le_lem_1280 D w δ h2 hA ζ hζ h_step_hyp_21540 h_eq_hyp_1382 a hs.ne
  obtain ⟨m, hm⟩ : ∃ m, m = polynomial_rings_eq_lem D δ a 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = a 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 3 - a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 2 + ζ ^ 2 * (m - ζ ^ 4 * Q) := ⟨_, rfl⟩
  rw [← hm, ← hQ, ← he] at val_fld_3162
  rw [← hm] at h_measurable_hyp_90
  have h_step_hyp_26470 : w e ≤ w 2 * G := val_fld_3162.trans (mul_le_mul_right (by
    rw [hG, hM]; exact mul_le_mul_left (le_max_left _ _) _) _)
  have h_le_hyp_8314 : w e ≤ G := h_step_hyp_26470.trans (mul_le_of_le_one_left' h2.le)
  have h_le_hyp_3070 : w Q ≤ G := by rw [hQ]; exact Valuation.map_sub_le w (h_eq_hyp_2620 1 0 3) (h_eq_hyp_2620 3 0 1)
  obtain ⟨X, hX⟩ : ∃ X, X = -(ζ ^ 2 * (m - ζ ^ 4 * Q)) := ⟨_, rfl⟩
  have hGX : w X ≤ G := by
    rw [hX, Valuation.map_neg, map_mul, map_pow, hz, one_pow, one_mul]
    exact Valuation.map_sub_le w h_measurable_hyp_90 (by rw [map_mul, h_step_hyp_11988, one_mul]; exact h_le_hyp_3070)
  have h_step_hyp_26368 : a 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 3 - a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 1 = a 0 * mvpoly_poly_coeff_ne_zero_lem D a 1 3 := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
  have hp1 : mvpoly_poly_coeff_ne_zero_lem D ![a 2, ζ * a 1, a 0, ζ * a 3] 1 3 = ζ ^ 2 * mvpoly_poly_coeff_ne_zero_lem D a 1 3 := by
    simp [mvpoly_poly_coeff_ne_zero_lem, h_step_hyp_21540]; ring
  have hp2 : mvpoly_poly_coeff_ne_zero_lem D ![a 2, ζ * a 1, a 0, ζ * a 3] 2 3 = ζ * mvpoly_poly_coeff_ne_zero_lem D a 0 3 := by
    simp [mvpoly_poly_coeff_ne_zero_lem, h_step_hyp_21540]; ring
  have hp3 : mvpoly_poly_coeff_ne_zero_lem D ![a 2, a 3, a 0, a 1] 1 3 = -mvpoly_poly_coeff_ne_zero_lem D a 1 3 := by simp [mvpoly_poly_coeff_ne_zero_lem]
  have h_le_hyp_6776 : mvpoly_poly_coeff_ne_zero_lem D ![a 2, a 3, a 0, a 1] 2 3 = mvpoly_poly_coeff_ne_zero_lem D a 0 1 := by simp [mvpoly_poly_coeff_ne_zero_lem]
  have hb2 : polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 2 = e + X := by rw [he, hX]; ring
  have hA1 : coreArithmeticDef_394 D δ (coreArithmeticDef_182 2 (lin_indep_exists_lem ζ 2 a)) =
      ((e + X) ^ 2 + ζ * a 1 * a 0 * (ζ ^ 2 * mvpoly_poly_coeff_ne_zero_lem D a 1 3) * (ζ * mvpoly_poly_coeff_ne_zero_lem D a 0 3)) / a 2 ^ 7 := by
    rw [hc]; unfold coreArithmeticDef_394; rw [artin_galois_eq_lem_10380, hb2, hp1, hp2]; rfl
  have hA2 : coreArithmeticDef_394 D δ (coreArithmeticDef_182 2 a) =
      (m ^ 2 + a 3 * a 0 * (-mvpoly_poly_coeff_ne_zero_lem D a 1 3) * mvpoly_poly_coeff_ne_zero_lem D a 0 1) / a 2 ^ 7 := by
    rw [hc']; unfold coreArithmeticDef_394; rw [artin_galois_eq_lem_762, ← hm, hp3, h_le_hyp_6776]; rfl
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * (m * (a 0 * mvpoly_poly_coeff_ne_zero_lem D a 1 3) +
      ζ ^ 4 * ((a 0 * mvpoly_poly_coeff_ne_zero_lem D a 1 3) * (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 1)) + X * e) + e ^ 2 := ⟨_, rfl⟩
  have h7 : a 2 ^ 7 ≠ 0 := pow_ne_zero 7 (hs.ne 2)
  have hdiff : (coreArithmeticDef_394 D δ (coreArithmeticDef_182 2 (lin_indep_exists_lem ζ 2 a)) - ζ ^ 4 * coreArithmeticDef_394 D δ (coreArithmeticDef_182 2 a)) * a 2 ^ 7 = T := by
    rw [hA1, hA2, sub_mul, div_mul_cancel₀ _ h7, mul_assoc (ζ ^ 4), div_mul_cancel₀ _ h7]
    rw [hT, hX, hQ]
    linear_combination (-2 * m * (a 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 3 - a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 1) +
      ζ ^ 4 * (a 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 3 - a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 1) ^ 2) * hζ +
      (2 * m - ζ ^ 4 * (a 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 3 - a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 1)) * h_step_hyp_26368
  have h_step_hyp_14776 : w T ≤ w 2 * (G * G) := by
    rw [hT]
    refine Valuation.map_add_le w ?_ ?_
    · rw [map_mul]
      refine mul_le_mul_right ?_ _
      refine Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_
      · rw [map_mul]; exact mul_le_mul' h_measurable_hyp_90 (h_eq_hyp_2620 0 1 3)
      · rw [map_mul, h_step_hyp_11988, one_mul, map_mul]; exact mul_le_mul' (h_eq_hyp_2620 0 1 3) (h_eq_hyp_2620 3 0 1)
      · rw [map_mul]; exact mul_le_mul' hGX h_le_hyp_8314
    · rw [map_pow, pow_two, ← mul_assoc]; exact mul_le_mul' h_step_hyp_26470 h_le_hyp_8314
  have h_eq_hyp_322 : norm_le_lem w a * w (coreArithmeticDef_394 D δ (coreArithmeticDef_182 2 (lin_indep_exists_lem ζ 2 a)) - ζ ^ 4 * coreArithmeticDef_394 D δ (coreArithmeticDef_182 2 a)) ≤
      w 2 * M ^ 2 := by
    have pos : 0 < norm_le_lem w a ^ 6 := zero_lt_iff.mpr (pow_ne_zero 6 val_fld_4070)
    rw [← mul_le_mul_iff_left₀ pos]
    calc norm_le_lem w a * w (coreArithmeticDef_394 D δ (coreArithmeticDef_182 2 (lin_indep_exists_lem ζ 2 a)) - ζ ^ 4 * coreArithmeticDef_394 D δ (coreArithmeticDef_182 2 a)) * norm_le_lem w a ^ 6
        = w T := by
          rw [← hdiff, map_mul, map_pow, e2,
            show norm_le_lem w a ^ 7 = norm_le_lem w a ^ 6 * norm_le_lem w a from pow_succ _ 6]
          ac_rfl
      _ ≤ w 2 * (G * G) := h_step_hyp_14776
      _ = w 2 * M ^ 2 * norm_le_lem w a ^ 6 := by
          rw [hG, pow_two, show norm_le_lem w a ^ 6 = norm_le_lem w a ^ 3 * norm_le_lem w a ^ 3 by rw [← pow_add]]; ac_rfl
  rw [hu1, h_lt_hyp_1928, ← hM, artin_galois_eq_lem_3144 w _ _ _ _ _ h_step_hyp_11988 h_eq_hyp_322]

theorem artin_galois_eq_lem_7152 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with l | e | g
  · exact absurd h (pow_lt_one₀ zero_le l (by norm_num)).ne
  · exact e
  · exact absurd h (one_lt_pow₀ g (by norm_num)).ne'

theorem artin_galois_eq_lem_5692 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (s t : Γ)
    (h : s * w (x - y) ≤ t) : max (s * w x) t = max (s * w y) t := by
  have key : ∀ u v : F, s * w (u - v) ≤ t → max (s * w u) t ≤ max (s * w v) t := by
    intro u v huv
    refine max_le ?_ (le_max_right _ _)
    have hu : w u ≤ max (w v) (w (u - v)) := by
      have e : u = v + (u - v) := by ring
      calc w u = w (v + (u - v)) := congrArg w e
        _ ≤ _ := w.map_add _ _
    rcases le_max_iff.mp hu with l | l
    · exact (mul_le_mul' le_rfl l).trans (le_max_left _ _)
    · exact ((mul_le_mul' le_rfl l).trans huv).trans (le_max_right _ _)
  exact le_antisymm (key x y h) (key y x (by rw [Valuation.map_sub_swap]; exact h))

theorem artin_galois_eq_lem_7900 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) :
    polynomial_rings_eq_lem D δ (coreArithmeticDef_182 3 b) 0 = -polynomial_rings_eq_lem D δ b 3 ∧ polynomial_rings_eq_lem D δ (coreArithmeticDef_182 1 b) 0 = -polynomial_rings_eq_lem D δ b 1 := by
  constructor <;> simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, coreArithmeticDef_182, Fin.succAbove] <;> ring

theorem artin_galois_eq_lem_3024 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hζ : ζ ^ 8 = -1) (h_step_hyp_21540 : D ζ = 0) (a : Fin 4 → F) (ha : a 1 ≠ 0)
    (hz : ζ ≠ 0) :
    (coreArithmeticDef_394 D δ (coreArithmeticDef_182 3 (lin_indep_exists_lem ζ 2 a)) - ζ ^ 3 * coreArithmeticDef_394 D δ (coreArithmeticDef_182 1 a)) * (ζ ^ 7 * a 1 ^ 7) =
      (polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 3 + ζ * (polynomial_rings_eq_lem D δ a 1 + ζ ^ 4 * (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2))) ^ 2 -
        2 * (polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 3 + ζ * (polynomial_rings_eq_lem D δ a 1 + ζ ^ 4 * (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2))) *
          (ζ * polynomial_rings_eq_lem D δ a 1 + ζ ^ 5 * (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2)) +
        2 * ζ ^ 2 * polynomial_rings_eq_lem D δ a 1 ^ 2 + 2 * ζ ^ 6 * polynomial_rings_eq_lem D δ a 1 * (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2) := by
  obtain ⟨h3, -⟩ := artin_galois_eq_lem_7900 D δ (lin_indep_exists_lem ζ 2 a)
  obtain ⟨-, h1⟩ := artin_galois_eq_lem_7900 D δ a
  have e1 : coreArithmeticDef_394 D δ (coreArithmeticDef_182 3 (lin_indep_exists_lem ζ 2 a)) * (ζ ^ 7 * a 1 ^ 7) =
      polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 3 ^ 2 + ζ ^ 2 * (a 2 * a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2 * mvpoly_poly_coeff_ne_zero_lem D a 0 3) := by
    rw [coreArithmeticDef_394, h3]
    have c0 : coreArithmeticDef_182 3 (lin_indep_exists_lem ζ 2 a) 0 = ζ * a 1 := rfl
    have c1 : coreArithmeticDef_182 3 (lin_indep_exists_lem ζ 2 a) 1 = a 2 := rfl
    have c2 : coreArithmeticDef_182 3 (lin_indep_exists_lem ζ 2 a) 2 = ζ * a 3 := rfl
    have matrix_linear_eq_lem_12938 : coreArithmeticDef_182 3 (lin_indep_exists_lem ζ 2 a) 3 = a 0 := rfl
    simp only [mvpoly_poly_coeff_ne_zero_lem, c0, c1, c2, matrix_linear_eq_lem_12938, Derivation.leibniz, h_step_hyp_21540, smul_eq_mul, mul_zero, add_zero]
    rw [show ζ ^ 7 * a 1 ^ 7 = (ζ * a 1) ^ 7 by ring,
      div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero hz ha))]
    ring
  have e2 : coreArithmeticDef_394 D δ (coreArithmeticDef_182 1 a) * a 1 ^ 7 =
      polynomial_rings_eq_lem D δ a 1 ^ 2 - a 0 * a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2 * mvpoly_poly_coeff_ne_zero_lem D a 2 3 := by
    rw [coreArithmeticDef_394, h1]
    have c0 : coreArithmeticDef_182 1 a 0 = a 1 := rfl
    have c1 : coreArithmeticDef_182 1 a 1 = a 0 := rfl
    have c2 : coreArithmeticDef_182 1 a 2 = a 3 := rfl
    have matrix_linear_eq_lem_12938 : coreArithmeticDef_182 1 a 3 = a 2 := rfl
    simp only [mvpoly_poly_coeff_ne_zero_lem, c0, c1, c2, matrix_linear_eq_lem_12938]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ ha)]
    ring
  simp only [mvpoly_poly_coeff_ne_zero_lem] at e1 e2 ⊢
  linear_combination e1 - ζ ^ 10 * e2 +
    (ζ ^ 2 * (a 3 * (a 0 * D (a 2) - a 2 * D (a 0)) * (a 0 * (a 2 * D (a 3) - a 3 * D (a 2)) +
      a 3 * (a 0 * D (a 2) - a 2 * D (a 0))) - polynomial_rings_eq_lem D δ a 1 ^ 2)) * hζ

theorem artin_galois_eq_lem_9888 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (h_step_hyp_21540 : D ζ = 0) (h_eq_hyp_1382 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : CoreArithmeticOneNs D a) (hq : IsCoreArithmeticEqPred w (lin_indep_exists_lem ζ 2 a) < 1) :
    matrixLinearDef_900 (max (derivDef_100 D w δ (coreArithmeticDef_182 3 (lin_indep_exists_lem ζ 2 a))) (w 2 * max (tensor_liouville_eq_lem D w a) (matrix_linear_ne_zero_lem_760 D w δ a) ^ 2)) =
      matrixLinearDef_900 (max (derivDef_100 D w δ (coreArithmeticDef_182 1 a)) (w 2 * max (tensor_liouville_eq_lem D w a) (matrix_linear_ne_zero_lem_760 D w δ a) ^ 2)) := by
  have coeff_ne_zero_of_val_lem := hs.ne
  have artin_galois_eq_lem_706 := artin_galois_eq_lem_7152 w ζ hζ
  have hz : ζ ≠ 0 := fun e => by rw [e, map_zero] at artin_galois_eq_lem_706; exact zero_ne_one artin_galois_eq_lem_706
  have hpos : 0 < norm_le_lem w a := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 0)))
    (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
  have hN : norm_le_lem w a ≠ 0 := hpos.ne'
  have h_step_hyp_32168 : norm_le_lem w (lin_indep_exists_lem ζ 2 a) = norm_le_lem w a := by
    simp only [norm_le_lem, artin_galois_eq_lem_6066]
    simp [lin_indep_exists_lem, artin_galois_eq_lem_706]
    ac_rfl
  obtain ⟨p0, p1⟩ := artin_galois_lt_lem_14 w (lin_indep_exists_lem ζ 2 a) (coeff_ne_zero_of_val_lem 0) hq
  rw [h_step_hyp_32168] at p0 p1
  have h_ne_zero_hyp_1878 : w (a 0) < norm_le_lem w a := p0
  have h_step_hyp_10954 : w (a 3) < norm_le_lem w a := by
    have e : lin_indep_exists_lem ζ 2 a 1 = ζ * a 3 := rfl
    rwa [e, map_mul, artin_galois_eq_lem_706, one_mul] at p1
  obtain ⟨mvpoly_poly_eq_lem_1986, -⟩ := artin_galois_eq_lem_6932 w a hs.eq 1 2 (by decide) (fun m h1 h2 => by
      fin_cases m
      · exact h_ne_zero_hyp_1878
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact h_step_hyp_10954)
  have c0 : w (coreArithmeticDef_182 3 (lin_indep_exists_lem ζ 2 a) 0) = norm_le_lem w a := by
    show w (ζ * a 1) = norm_le_lem w a
    rw [map_mul, artin_galois_eq_lem_706, one_mul, mvpoly_poly_eq_lem_1986]
  have n1 : derivDef_100 D w δ (coreArithmeticDef_182 3 (lin_indep_exists_lem ζ 2 a)) = norm_le_lem w a * w (coreArithmeticDef_394 D δ (coreArithmeticDef_182 3 (lin_indep_exists_lem ζ 2 a))) := by
    rw [derivDef_100, artin_galois_eq_lem_206, h_step_hyp_32168, if_pos c0]
  have polynomial_rings_not_lem_24 : derivDef_100 D w δ (coreArithmeticDef_182 1 a) = norm_le_lem w a * w (coreArithmeticDef_394 D δ (coreArithmeticDef_182 1 a)) := by
    rw [derivDef_100, artin_galois_eq_lem_206, if_pos (show w (coreArithmeticDef_182 1 a 0) = norm_le_lem w a from mvpoly_poly_eq_lem_1986)]
  rw [n1, polynomial_rings_not_lem_24]
  congr 1
  set M := max (tensor_liouville_eq_lem D w a) (matrix_linear_ne_zero_lem_760 D w δ a) with hM
  have hm : w (polynomial_rings_eq_lem D δ a 1) ≤ M * norm_le_lem w a ^ 3 := by
    calc w (polynomial_rings_eq_lem D δ a 1) = mvpolyPolySumDef_62 D w δ a 1 * norm_le_lem w a ^ 3 := (div_mul_cancel₀ _ (pow_ne_zero _ hN)).symm
      _ ≤ M * norm_le_lem w a ^ 3 := mul_le_mul' ((Finset.le_sup (f := mvpolyPolySumDef_62 D w δ a)
          (Finset.mem_univ 1)).trans (le_max_right _ _)) le_rfl
  have hp : w (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2) ≤ M * norm_le_lem w a ^ 3 := by
    have matrix_linear_eq_lem_8968 : w (mvpoly_poly_coeff_ne_zero_lem D a 0 2) ≤ tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2 := by
      rw [tensor_liouville_eq_lem, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
        (Finset.mem_univ (0, 2))
    calc w (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2) = w (a 3) * w (mvpoly_poly_coeff_ne_zero_lem D a 0 2) := map_mul _ _ _
      _ ≤ norm_le_lem w a * (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2) :=
          mul_le_mul' (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 3)) matrix_linear_eq_lem_8968
      _ = tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3 := by
          rw [show norm_le_lem w a ^ 3 = norm_le_lem w a ^ 2 * norm_le_lem w a from pow_succ _ 2]; ac_rfl
      _ ≤ M * norm_le_lem w a ^ 3 := mul_le_mul' (le_max_left _ _) le_rfl
  set Q := M * norm_le_lem w a ^ 3 with hQ
  have hE : w (polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 3 + ζ * (polynomial_rings_eq_lem D δ a 1 + ζ ^ 4 * (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2))) ≤
      w 2 * Q :=
    (artin_galois_le_lem_1280 D w δ h2 hA ζ hζ h_step_hyp_21540 h_eq_hyp_1382 a coeff_ne_zero_of_val_lem).2.2.2.trans
      (mul_le_mul' le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
  have h_le_hyp_1350 : w (polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 3 + ζ * (polynomial_rings_eq_lem D δ a 1 + ζ ^ 4 * (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2))) ≤ Q :=
    hE.trans (by simpa using mul_le_mul' h2.le (le_refl Q))
  have hS : w (ζ * polynomial_rings_eq_lem D δ a 1 + ζ ^ 5 * (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2)) ≤ Q :=
    Valuation.map_add_le _ (by rw [map_mul, artin_galois_eq_lem_706, one_mul]; exact hm)
      (by rw [map_mul, map_pow, artin_galois_eq_lem_706, one_pow, one_mul]; exact hp)
  have hR : w ((polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 3 + ζ * (polynomial_rings_eq_lem D δ a 1 + ζ ^ 4 * (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2))) ^ 2 -
        2 * (polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 3 + ζ * (polynomial_rings_eq_lem D δ a 1 + ζ ^ 4 * (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2))) *
          (ζ * polynomial_rings_eq_lem D δ a 1 + ζ ^ 5 * (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2)) +
        2 * ζ ^ 2 * polynomial_rings_eq_lem D δ a 1 ^ 2 + 2 * ζ ^ 6 * polynomial_rings_eq_lem D δ a 1 * (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2)) ≤
      w 2 * Q ^ 2 := by
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · rw [map_pow, sq]
      calc _ ≤ (w 2 * Q) * Q := mul_le_mul' hE h_le_hyp_1350
        _ = w 2 * Q ^ 2 := by rw [sq, mul_assoc]
    · rw [map_mul, map_mul]
      calc _ ≤ w 2 * Q * Q := mul_le_mul' (mul_le_mul' le_rfl h_le_hyp_1350) hS
        _ = w 2 * Q ^ 2 := by rw [sq, mul_assoc]
    · rw [map_mul, map_mul, map_pow, map_pow, artin_galois_eq_lem_706, one_pow, mul_one, sq]
      calc _ ≤ w 2 * (Q * Q) := mul_le_mul' le_rfl (mul_le_mul' hm hm)
        _ = w 2 * Q ^ 2 := by rw [sq]
    · rw [map_mul, map_mul, map_mul, map_pow, artin_galois_eq_lem_706, one_pow, mul_one]
      calc _ ≤ w 2 * Q * Q := mul_le_mul' (mul_le_mul' le_rfl hm) hp
        _ = w 2 * Q ^ 2 := by rw [sq, mul_assoc]
  have h7 : w (coreArithmeticDef_394 D δ (coreArithmeticDef_182 3 (lin_indep_exists_lem ζ 2 a)) - ζ ^ 3 * coreArithmeticDef_394 D δ (coreArithmeticDef_182 1 a)) * norm_le_lem w a ^ 7 ≤
      w 2 * Q ^ 2 := by
    have e := congrArg w (artin_galois_eq_lem_3024 D δ ζ hζ h_step_hyp_21540 a (coeff_ne_zero_of_val_lem 1) hz)
    rw [map_mul, map_mul, map_pow, map_pow, artin_galois_eq_lem_706, one_pow, one_mul, mvpoly_poly_eq_lem_1986] at e
    rw [e]
    exact hR
  have key : norm_le_lem w a * w (coreArithmeticDef_394 D δ (coreArithmeticDef_182 3 (lin_indep_exists_lem ζ 2 a)) - ζ ^ 3 * coreArithmeticDef_394 D δ (coreArithmeticDef_182 1 a)) ≤
      w 2 * M ^ 2 := by
    refine le_of_mul_le_mul_right (a := norm_le_lem w a ^ 6) ?_ (pow_pos hpos 6)
    calc _ = w (coreArithmeticDef_394 D δ (coreArithmeticDef_182 3 (lin_indep_exists_lem ζ 2 a)) - ζ ^ 3 * coreArithmeticDef_394 D δ (coreArithmeticDef_182 1 a)) * norm_le_lem w a ^ 7 := by
          rw [show norm_le_lem w a ^ 7 = norm_le_lem w a * norm_le_lem w a ^ 6 by rw [← pow_succ']]; ac_rfl
      _ ≤ w 2 * Q ^ 2 := h7
      _ = w 2 * M ^ 2 * norm_le_lem w a ^ 6 := by
          rw [hQ, mul_pow, ← pow_mul, mul_assoc]
  rw [artin_galois_eq_lem_5692 w _ _ _ _ key, map_mul, map_pow, artin_galois_eq_lem_706, one_pow, one_mul]

theorem artin_galois_prop_lem_1488 {F : Type} [Field F] (x0 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 z PolynomialRingsNs212 h_step_hyp_50492 h_step_hyp_13572 m e : F)
    (hz : z ^ 8 = -1) (heq : x0 ^ 8 + core_arithmetic_le_lem_5916 ^ 8 = x1 ^ 8 + core_arithmetic_le_lem_5742 ^ 8)
    (hp : x0 * PolynomialRingsNs212 - x1 * h_step_hyp_50492 + core_arithmetic_le_lem_5916 * h_step_hyp_13572 = 0) :
    x0 ^ 7 * (e - z ^ 2 * (m - z ^ 4 * (x1 * h_step_hyp_50492 - core_arithmetic_le_lem_5916 * h_step_hyp_13572))) ^ 2 +
        -(z ^ 2 * PolynomialRingsNs212) * (core_arithmetic_le_lem_5742 ^ 8 * (z * x1) * (z * h_step_hyp_50492) +
          (x0 ^ 8 - (z * core_arithmetic_le_lem_5916) ^ 8) * x0 * -(z ^ 2 * PolynomialRingsNs212)) -
      z ^ 4 * (x0 ^ 7 * m ^ 2 + PolynomialRingsNs212 * (core_arithmetic_le_lem_5742 ^ 8 * core_arithmetic_le_lem_5916 * h_step_hyp_13572 + (x0 ^ 8 - x1 ^ 8) * x0 * PolynomialRingsNs212)) =
    2 * (x0 ^ 8 * m * PolynomialRingsNs212 - z ^ 4 * x1 * core_arithmetic_le_lem_5742 ^ 8 * PolynomialRingsNs212 * h_step_hyp_50492 + z ^ 4 * x0 * core_arithmetic_le_lem_5916 ^ 8 * PolynomialRingsNs212 ^ 2) +
      x0 ^ 7 * e * (e - 2 * z ^ 2 * (m - z ^ 4 * x0 * PolynomialRingsNs212)) := by
  linear_combination
    (x0 * (h_step_hyp_13572 ^ 2 * x0 ^ 6 * core_arithmetic_le_lem_5916 ^ 2 * z ^ 4 - 2 * h_step_hyp_13572 * h_step_hyp_50492 * x0 ^ 6 * x1 * core_arithmetic_le_lem_5916 * z ^ 4 +
      2 * h_step_hyp_13572 * m * x0 ^ 6 * core_arithmetic_le_lem_5916 + h_step_hyp_50492 ^ 2 * x0 ^ 6 * x1 ^ 2 * z ^ 4 - 2 * h_step_hyp_50492 * m * x0 ^ 6 * x1 -
      PolynomialRingsNs212 ^ 2 * core_arithmetic_le_lem_5916 ^ 8 * z ^ 4)) * hz +
    (-(PolynomialRingsNs212 ^ 2 * x0 * z ^ 4)) * heq +
    (-(h_step_hyp_13572 * x0 ^ 7 * core_arithmetic_le_lem_5916 * z ^ 4) + h_step_hyp_50492 * x0 ^ 7 * x1 * z ^ 4 + PolynomialRingsNs212 * x0 ^ 8 * z ^ 4 -
      PolynomialRingsNs212 * core_arithmetic_le_lem_5742 ^ 8 * z ^ 4 - 2 * e * x0 ^ 7 * z ^ 6 - 2 * m * x0 ^ 7) * hp

theorem artin_galois_eq_lem_2856 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N E : Γ)
    (h : N * w (x - y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have k : ∀ u v : F, N * w (u - v) ≤ E → max (N * w u) E ≤ max (N * w v) E := by
    intro u v huv
    refine max_le ?_ (le_max_right _ _)
    have hu : w u ≤ max (w v) (w (u - v)) := by
      have := w.map_add v (u - v)
      rwa [add_sub_cancel] at this
    rcases le_max_iff.mp hu with l | l
    · exact (mul_le_mul_right l N).trans (le_max_left _ _)
    · exact ((mul_le_mul_right l N).trans huv).trans (le_max_right _ _)
  refine le_antisymm (k x y h) (k y x ?_)
  rwa [Valuation.map_sub_swap]

theorem artin_galois_eq_lem_8088 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h_dvd_hyp_98 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with l | l | l
  · exact absurd h_dvd_hyp_98 (ne_of_lt (pow_lt_one₀ zero_le l (by norm_num)))
  · exact l
  · exact absurd h_dvd_hyp_98 (ne_of_gt (one_lt_pow₀ l (by norm_num)))

theorem artin_galois_eq_lem_7516 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (h_step_hyp_21540 : D ζ = 0) (h_eq_hyp_1382 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : CoreArithmeticOneNs D a) (hq : IsCoreArithmeticEqPred w (lin_indep_exists_lem ζ 2 a) < 1) :
    matrixLinearDef_900 (max (derivDef_100 D w δ (coreArithmeticDef_182 0 (lin_indep_exists_lem ζ 2 a))) (w 2 * max (tensor_liouville_eq_lem D w a) (matrix_linear_ne_zero_lem_760 D w δ a) ^ 2)) =
      matrixLinearDef_900 (max (derivDef_100 D w δ (coreArithmeticDef_182 0 a)) (w 2 * max (tensor_liouville_eq_lem D w a) (matrix_linear_ne_zero_lem_760 D w δ a) ^ 2)) := by
  have hwz := artin_galois_eq_lem_8088 w ζ hζ
  have heq := hs.eq
  set N := norm_le_lem w a with h_step_hyp_57466
  set M := max (tensor_liouville_eq_lem D w a) (matrix_linear_ne_zero_lem_760 D w δ a) with h_step_hyp_22732
  have hai : ∀ i, w (a i) ≤ N := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have val_fld_4070 : N ≠ 0 := fun e =>
    (Valuation.ne_zero_iff w).mpr (hs.ne 0) (le_antisymm ((hai 0).trans (le_of_eq e)) zero_le)
  have matrix_linear_eq_lem_8968 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ M * N ^ 2 := by
    intro i j
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (i, j))
    have e : tensor_liouville_eq_lem D w a * N ^ 2 = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) := by
      rw [tensor_liouville_eq_lem, div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070)]
    exact this.trans (le_of_eq e.symm) |>.trans (mul_le_mul_left (le_max_left _ _) _)
  have hmi : ∀ k, w (polynomial_rings_eq_lem D δ a k) ≤ M * N ^ 3 := by
    intro k
    have := Finset.le_sup (f := mvpolyPolySumDef_62 D w δ a) (Finset.mem_univ k)
    have e : mvpolyPolySumDef_62 D w δ a k * N ^ 3 = w (polynomial_rings_eq_lem D δ a k) := by
      rw [mvpolyPolySumDef_62, div_mul_cancel₀ _ (pow_ne_zero 3 val_fld_4070)]
    rw [← e]
    exact mul_le_mul_left (this.trans (le_max_right _ _)) _
  have core_arithmetic_exists_lem_718 : w 2 ≤ 1 := h2.le
  have hnb : norm_le_lem w (lin_indep_exists_lem ζ 2 a) = N := by
    simp only [h_step_hyp_57466, norm_le_lem, artin_galois_eq_lem_6066]
    simp [lin_indep_exists_lem, hwz]
    ac_rfl
  obtain ⟨p0, p1⟩ := artin_galois_lt_lem_14 w (lin_indep_exists_lem ζ 2 a) (hs.ne 0) hq
  rw [hnb] at p0 p1
  have h_ne_zero_hyp_1878 : w (a 0) < N := p0
  have h_step_hyp_10954 : w (a 3) < N := by
    have : w (ζ * a 3) < N := p1
    rwa [map_mul, hwz, one_mul] at this
  obtain ⟨-, polynomial_rings_eq_lem_4406⟩ := artin_galois_eq_lem_6932 w a heq 1 2 (by decide) (fun m h1 h2 => by
    fin_cases m
    · exact h_ne_zero_hyp_1878
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact h_step_hyp_10954)
  have matrix_linear_eq_lem_13958 : derivDef_100 D w δ (coreArithmeticDef_182 0 a) = N * w (coreArithmeticDef_1270 D δ a) := by
    rw [show coreArithmeticDef_182 0 a = a from rfl]
    unfold derivDef_100
    rw [if_neg h_ne_zero_hyp_1878.ne, if_pos polynomial_rings_eq_lem_4406]
  have artin_galois_le_lem_2990 : derivDef_100 D w δ (coreArithmeticDef_182 0 (lin_indep_exists_lem ζ 2 a)) = N * w (coreArithmeticDef_1270 D δ (lin_indep_exists_lem ζ 2 a)) := by
    rw [show coreArithmeticDef_182 0 (lin_indep_exists_lem ζ 2 a) = lin_indep_exists_lem ζ 2 a from rfl]
    unfold derivDef_100
    rw [hnb, show (lin_indep_exists_lem ζ 2 a) 0 = a 0 from rfl, show (lin_indep_exists_lem ζ 2 a) 2 = a 2 from rfl,
      if_neg h_ne_zero_hyp_1878.ne, if_pos polynomial_rings_eq_lem_4406]
  have h_step_hyp_13354 : mvpoly_poly_coeff_ne_zero_lem D (lin_indep_exists_lem ζ 2 a) 1 3 = -(ζ ^ 2 * mvpoly_poly_coeff_ne_zero_lem D a 1 3) := by
    simp [mvpoly_poly_coeff_ne_zero_lem, lin_indep_exists_lem, Derivation.leibniz, h_step_hyp_21540]
    ring
  have witt_subspace_lt_lem_56 : mvpoly_poly_coeff_ne_zero_lem D (lin_indep_exists_lem ζ 2 a) 0 1 = ζ * mvpoly_poly_coeff_ne_zero_lem D a 0 3 := by
    simp [mvpoly_poly_coeff_ne_zero_lem, lin_indep_exists_lem, Derivation.leibniz, h_step_hyp_21540]
    ring
  have hp : a 0 * mvpoly_poly_coeff_ne_zero_lem D a 1 3 - a 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 3 + a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 1 = 0 := by
    simp only [mvpoly_poly_coeff_ne_zero_lem]
    ring
  obtain ⟨-, -, hE, -⟩ := artin_galois_le_lem_1280 D w δ h2 hA ζ hζ h_step_hyp_21540 h_eq_hyp_1382 a hs.ne
  set e := polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 2 + ζ ^ 2 * (polynomial_rings_eq_lem D δ a 2 - ζ ^ 4 *
    (a 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 3 - a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 1)) with he
  have hmb : polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 2 = e - ζ ^ 2 * (polynomial_rings_eq_lem D δ a 2 - ζ ^ 4 *
      (a 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 3 - a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 1)) := by
    rw [he]
    ring
  have hdiff : coreArithmeticDef_1270 D δ (lin_indep_exists_lem ζ 2 a) - ζ ^ 4 * coreArithmeticDef_1270 D δ a =
      (2 * (a 0 ^ 8 * polynomial_rings_eq_lem D δ a 2 * mvpoly_poly_coeff_ne_zero_lem D a 1 3 -
          ζ ^ 4 * a 1 * a 2 ^ 8 * mvpoly_poly_coeff_ne_zero_lem D a 1 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 3 +
          ζ ^ 4 * a 0 * a 3 ^ 8 * mvpoly_poly_coeff_ne_zero_lem D a 1 3 ^ 2) +
        a 0 ^ 7 * e * (e - 2 * ζ ^ 2 * (polynomial_rings_eq_lem D δ a 2 - ζ ^ 4 * a 0 * mvpoly_poly_coeff_ne_zero_lem D a 1 3))) / a 2 ^ 14 := by
    rw [← artin_galois_prop_lem_1488 (a 0) (a 1) (a 2) (a 3) ζ (mvpoly_poly_coeff_ne_zero_lem D a 1 3) (mvpoly_poly_coeff_ne_zero_lem D a 0 3) (mvpoly_poly_coeff_ne_zero_lem D a 0 1)
      (polynomial_rings_eq_lem D δ a 2) e hζ heq hp]
    unfold coreArithmeticDef_1270 artinGaloisDef_44
    rw [h_step_hyp_13354, witt_subspace_lt_lem_56, hmb]
    simp only [lin_indep_exists_lem, Matrix.cons_val]
    ring
  have h_step_hyp_34748 : N * (M * N ^ 2) = M * N ^ 3 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hY : w (polynomial_rings_eq_lem D δ a 2 - ζ ^ 4 * a 0 * mvpoly_poly_coeff_ne_zero_lem D a 1 3) ≤ M * N ^ 3 := by
    refine Valuation.map_sub_le _ (hmi 2) ?_
    rw [map_mul, map_mul, map_pow, hwz, one_pow, one_mul, ← h_step_hyp_34748]
    exact mul_le_mul' (hai 0) (matrix_linear_eq_lem_8968 1 3)
  have h_exp_le_hyp_114 : w e ≤ w 2 * (M * N ^ 3) :=
    hE.trans (mul_le_mul_right (mul_le_mul_left (le_max_left _ _) _) _)
  have val_fld_2826 : w e ≤ M * N ^ 3 := h_exp_le_hyp_114.trans (mul_le_of_le_one_left' core_arithmetic_exists_lem_718)
  have IsConvexMeasureExistsPred82 : w (e - 2 * ζ ^ 2 * (polynomial_rings_eq_lem D δ a 2 - ζ ^ 4 * a 0 * mvpoly_poly_coeff_ne_zero_lem D a 1 3)) ≤ M * N ^ 3 := by
    refine Valuation.map_sub_le _ val_fld_2826 ?_
    rw [map_mul, map_mul, map_pow, hwz, one_pow, mul_one]
    exact (mul_le_of_le_one_left' core_arithmetic_exists_lem_718).trans hY
  have hS : w (a 0 ^ 8 * polynomial_rings_eq_lem D δ a 2 * mvpoly_poly_coeff_ne_zero_lem D a 1 3 -
      ζ ^ 4 * a 1 * a 2 ^ 8 * mvpoly_poly_coeff_ne_zero_lem D a 1 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 3 +
      ζ ^ 4 * a 0 * a 3 ^ 8 * mvpoly_poly_coeff_ne_zero_lem D a 1 3 ^ 2) ≤ M ^ 2 * N ^ 13 := by
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
    · simp only [map_mul, map_pow]
      calc w (a 0) ^ 8 * w (polynomial_rings_eq_lem D δ a 2) * w (mvpoly_poly_coeff_ne_zero_lem D a 1 3)
          ≤ N ^ 8 * (M * N ^ 3) * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' (pow_le_pow_left' (hai 0) 8) (hmi 2)) (matrix_linear_eq_lem_8968 1 3)
        _ = M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · simp only [map_mul, map_pow, hwz, one_pow, one_mul]
      calc w (a 1) * w (a 2) ^ 8 * w (mvpoly_poly_coeff_ne_zero_lem D a 1 3) * w (mvpoly_poly_coeff_ne_zero_lem D a 0 3)
          ≤ N * N ^ 8 * (M * N ^ 2) * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (hai 1) (pow_le_pow_left' (hai 2) 8))
              (matrix_linear_eq_lem_8968 1 3)) (matrix_linear_eq_lem_8968 0 3)
        _ = M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · simp only [map_mul, map_pow, hwz, one_pow, one_mul]
      calc w (a 0) * w (a 3) ^ 8 * w (mvpoly_poly_coeff_ne_zero_lem D a 1 3) ^ 2
          ≤ N * N ^ 8 * (M * N ^ 2) ^ 2 :=
            mul_le_mul' (mul_le_mul' (hai 0) (pow_le_pow_left' (hai 3) 8))
              (pow_le_pow_left' (matrix_linear_eq_lem_8968 1 3) 2)
        _ = M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hR : w (2 * (a 0 ^ 8 * polynomial_rings_eq_lem D δ a 2 * mvpoly_poly_coeff_ne_zero_lem D a 1 3 -
          ζ ^ 4 * a 1 * a 2 ^ 8 * mvpoly_poly_coeff_ne_zero_lem D a 1 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 3 +
          ζ ^ 4 * a 0 * a 3 ^ 8 * mvpoly_poly_coeff_ne_zero_lem D a 1 3 ^ 2) +
        a 0 ^ 7 * e * (e - 2 * ζ ^ 2 * (polynomial_rings_eq_lem D δ a 2 - ζ ^ 4 * a 0 * mvpoly_poly_coeff_ne_zero_lem D a 1 3))) ≤
      w 2 * M ^ 2 * N ^ 13 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, mul_assoc (w 2)]
      exact mul_le_mul_right hS _
    · rw [map_mul, map_mul, map_pow]
      calc w (a 0) ^ 7 * w e * w (e - 2 * ζ ^ 2 * (polynomial_rings_eq_lem D δ a 2 - ζ ^ 4 * a 0 * mvpoly_poly_coeff_ne_zero_lem D a 1 3))
          ≤ N ^ 7 * (w 2 * (M * N ^ 3)) * (M * N ^ 3) :=
            mul_le_mul' (mul_le_mul' (pow_le_pow_left' (hai 0) 7) h_exp_le_hyp_114) IsConvexMeasureExistsPred82
        _ = w 2 * M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hb : N * w (coreArithmeticDef_1270 D δ (lin_indep_exists_lem ζ 2 a) - ζ ^ 4 * coreArithmeticDef_1270 D δ a) ≤ w 2 * M ^ 2 := by
    rw [hdiff, map_div₀, map_pow, polynomial_rings_eq_lem_4406, ← mul_div_assoc,
      show N ^ 14 = N * N ^ 13 by rw [← pow_succ'], mul_div_mul_left _ _ val_fld_4070,
      div_le_iff₀ (pow_pos (zero_lt_iff.mpr val_fld_4070) 13)]
    exact hR
  rw [matrix_linear_eq_lem_13958, artin_galois_le_lem_2990, artin_galois_eq_lem_2856 w _ _ N _ hb, map_mul, map_pow, hwz, one_pow, one_mul]

theorem artin_galois_eq_lem_5432 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← w.map_pow, hζ, w.map_neg, w.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h

theorem artin_galois_eq_lem_1650 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : polynomial_rings_eq_lem D δ (coreArithmeticDef_182 1 c) 2 = -polynomial_rings_eq_lem D δ c 3 := by
  simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three]
  simp [coreArithmeticDef_182, Fin.succAbove]
  ring

theorem artin_galois_eq_lem_460 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : polynomial_rings_eq_lem D δ (coreArithmeticDef_182 3 c) 2 = -polynomial_rings_eq_lem D δ c 1 := by
  simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three]
  simp [coreArithmeticDef_182, Fin.succAbove]
  ring

theorem artin_galois_eq_lem_10336 {F : Type} [Field F] (z a0 a1 a2 a3 d0 d2 d3 m n : F)
    (hz : z ^ 8 = -1) (he : a0 ^ 8 + a3 ^ 8 = a1 ^ 8 + a2 ^ 8) :
    (z * a3) ^ 7 * m ^ 2 + (a0 * d2 - a2 * d0) * ((z * a1) ^ 8 * a2 * (z * a3 * d0 - a0 * (z * d3))
      + ((z * a3) ^ 8 - a0 ^ 8) * (z * a3) * (a0 * d2 - a2 * d0))
      + z ^ 17 * (a3 ^ 7 * n ^ 2 + (a2 * d0 - a0 * d2) * (a1 ^ 8 * a0 * (a3 * d2 - a2 * d3)
      + (a3 ^ 8 - a2 ^ 8) * a3 * (a2 * d0 - a0 * d2))) =
    z ^ 7 * a3 ^ 7 * ((m + z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0)))) *
      ((m + z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0))))
        - 2 * (z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0)))))) +
    2 * (-z * (a0 * d2 - a2 * d0) * (z ^ 4 * a3 ^ 8 * n
      + (a2 ^ 8 - a3 ^ 8) * a3 * (a0 * d2 - a2 * d0) - a0 * a1 ^ 8 * (a2 * d3 - a3 * d2))) := by
  linear_combination (a0^2*a1^8*a2*d2*d3*z^9 - 2*a0^2*a1^8*a2*d2*d3*z - a0^2*a1^8*a3*d2^2*z^9
      + a0^2*a1^8*a3*d2^2*z - a0^2*a2^8*a3*d2^2*z^9 + a0^2*a2^8*a3*d2^2*z + 2*a0^2*a3^9*d2^2*z^9
      - a0^2*a3^9*d2^2*z - a0*a1^8*a2^2*d0*d3*z^9 + 2*a0*a1^8*a2^2*d0*d3*z
      + a0*a1^8*a2*a3*d0*d2*z^9 + 2*a0*a2^9*a3*d0*d2*z^9 - 2*a0*a2^9*a3*d0*d2*z
      - 4*a0*a2*a3^9*d0*d2*z^9 + 2*a0*a2*a3^9*d0*d2*z + 2*a0*a3^8*d2*n*z^5 - a1^8*a2^2*a3*d0^2*z
      - a2^10*a3*d0^2*z^9 + a2^10*a3*d0^2*z + 2*a2^2*a3^9*d0^2*z^9 - a2^2*a3^9*d0^2*z
      - 2*a2*a3^8*d0*n*z^5 + a3^7*n^2*z^9) * hz
    + (-a0^2*a3*d2^2*z + 2*a0*a2*a3*d0*d2*z - a2^2*a3*d0^2*z) * he

theorem artin_galois_le_lem_1930 {F : Type} [Field F] (w : Valuation F Γ) (z a0 a1 a2 a3 n P Q X Y : F)
    (M N : Γ) (wz : w z = 1) (h2 : w 2 ≤ 1) (h0 : w a0 ≤ N) (h1 : w a1 ≤ N) (h2' : w a2 ≤ N)
    (h3 : w a3 ≤ N) (hP : w P ≤ M * N ^ 2) (hQ : w Q ≤ M * N ^ 2) (hn : w n ≤ M * N ^ 3)
    (hX : w X ≤ M * N ^ 3) (hY : w Y ≤ w 2 * (M * N ^ 3)) :
    w (z ^ 7 * a3 ^ 7 * (Y * (Y - 2 * (z * X))) +
      2 * (-z * P * (z ^ 4 * a3 ^ 8 * n + (a2 ^ 8 - a3 ^ 8) * a3 * P - a0 * a1 ^ 8 * Q))) ≤
      w 2 * (M ^ 2 * N ^ 13) := by
  have h_le_hyp_910 : w (2 * (z * X)) ≤ w 2 * (M * N ^ 3) := by
    rw [w.map_mul, w.map_mul, wz, one_mul]
    exact mul_le_mul' le_rfl hX
  have h_mem_hyp_2592 : w (Y - 2 * (z * X)) ≤ w 2 * (M * N ^ 3) := w.map_sub_le hY h_le_hyp_910
  apply w.map_add_le
  · rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, wz, one_pow, one_mul, w.map_mul]
    calc w a3 ^ 7 * (w Y * w (Y - 2 * (z * X)))
        ≤ N ^ 7 * ((w 2 * (M * N ^ 3)) * (w 2 * (M * N ^ 3))) :=
          mul_le_mul' (pow_le_pow_left' h3 7) (mul_le_mul' hY h_mem_hyp_2592)
      _ ≤ N ^ 7 * ((w 2 * (M * N ^ 3)) * (1 * (M * N ^ 3))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' h2 le_rfl))
      _ = w 2 * (M ^ 2 * N ^ 13) := by
          rw [show (13 : ℕ) = 7 + 3 + 3 from rfl, pow_add, pow_add, pow_two M]; ac_rfl
  · rw [w.map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [w.map_mul, w.map_mul, w.map_neg, wz, one_mul]
    have core_arithmetic_le_lem_4728 : w (z ^ 4 * a3 ^ 8 * n) ≤ M * N ^ 11 := by
      rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, wz, one_pow, one_mul]
      calc w a3 ^ 8 * w n ≤ N ^ 8 * (M * N ^ 3) := mul_le_mul' (pow_le_pow_left' h3 8) hn
        _ = M * N ^ 11 := by rw [show (11 : ℕ) = 8 + 3 from rfl, pow_add]; ac_rfl
    have core_arithmetic_le_lem_2850 : w ((a2 ^ 8 - a3 ^ 8) * a3 * P) ≤ M * N ^ 11 := by
      have d : w (a2 ^ 8 - a3 ^ 8) ≤ N ^ 8 := w.map_sub_le
        (by rw [w.map_pow]; exact pow_le_pow_left' h2' 8)
        (by rw [w.map_pow]; exact pow_le_pow_left' h3 8)
      rw [w.map_mul, w.map_mul]
      calc w (a2 ^ 8 - a3 ^ 8) * w a3 * w P ≤ N ^ 8 * N * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' d h3) hP
        _ = M * N ^ 11 := by
          rw [show (11 : ℕ) = 8 + 1 + 2 from rfl, pow_add, pow_add, pow_one]; ac_rfl
    have core_arithmetic_le_lem_3670 : w (a0 * a1 ^ 8 * Q) ≤ M * N ^ 11 := by
      rw [w.map_mul, w.map_mul, w.map_pow]
      calc w a0 * w a1 ^ 8 * w Q ≤ N * N ^ 8 * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' h0 (pow_le_pow_left' h1 8)) hQ
        _ = M * N ^ 11 := by
          rw [show (11 : ℕ) = 1 + 8 + 2 from rfl, pow_add, pow_add, pow_one]; ac_rfl
    calc w P * w (z ^ 4 * a3 ^ 8 * n + (a2 ^ 8 - a3 ^ 8) * a3 * P - a0 * a1 ^ 8 * Q)
        ≤ (M * N ^ 2) * (M * N ^ 11) := mul_le_mul' hP (w.map_sub_le (w.map_add_le core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850) core_arithmetic_le_lem_3670)
      _ = M ^ 2 * N ^ 13 := by rw [show (13 : ℕ) = 2 + 11 from rfl, pow_add, pow_two M]; ac_rfl

theorem artin_galois_prop_lem_1998 {F : Type} [Field F] (w : Valuation F Γ)
    (z a0 a1 a2 a3 d0 d2 d3 m n L : F) (M N : Γ) (hz : z ^ 8 = -1)
    (he : a0 ^ 8 + a3 ^ 8 = a1 ^ 8 + a2 ^ 8) (h2 : w 2 ≤ 1)
    (h0 : w a0 ≤ N) (h1 : w a1 ≤ N) (h2' : w a2 ≤ N) (h3 : w a3 ≤ N)
    (hP : w (a0 * d2 - a2 * d0) ≤ M * N ^ 2) (hQ : w (a2 * d3 - a3 * d2) ≤ M * N ^ 2)
    (hn : w n ≤ M * N ^ 3)
    (hm : w (m + z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0)))) ≤ w 2 * (M * N ^ 3))
    (hL : L = (z * a3) ^ 7 * m ^ 2 + (a0 * d2 - a2 * d0) * ((z * a1) ^ 8 * a2 *
      (z * a3 * d0 - a0 * (z * d3)) + ((z * a3) ^ 8 - a0 ^ 8) * (z * a3) * (a0 * d2 - a2 * d0))
      + z ^ 17 * (a3 ^ 7 * n ^ 2 + (a2 * d0 - a0 * d2) * (a1 ^ 8 * a0 * (a3 * d2 - a2 * d3)
      + (a3 ^ 8 - a2 ^ 8) * a3 * (a2 * d0 - a0 * d2)))) :
    w L ≤ w 2 * (M ^ 2 * N ^ 13) := by
  have wz := artin_galois_eq_lem_5432 w hz
  have hX : w (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0))) ≤ M * N ^ 3 := by
    apply w.map_add_le hn
    rw [w.map_mul, w.map_pow, wz, one_pow, one_mul, w.map_mul]
    calc w a3 * w (a0 * d2 - a2 * d0) ≤ N * (M * N ^ 2) := mul_le_mul' h3 hP
      _ = M * N ^ 3 := by rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one]; ac_rfl
  rw [hL, artin_galois_eq_lem_10336 z a0 a1 a2 a3 d0 d2 d3 m n hz he]
  exact artin_galois_le_lem_1930 w z a0 a1 a2 a3 n _ _ _ _ M N wz h2 h0 h1 h2' h3 hP hQ hn hX hm

theorem artin_galois_eq_lem_4578 {F : Type} [Field F] (w : Valuation F Γ) (x y u : F) (N T : Γ)
    (hu : w u = 1) (h : N * w (x + u * y) ≤ T) : max (N * w x) T = max (N * w y) T := by
  have e1 : w x ≤ max (w (x + u * y)) (w y) := by
    have := w.map_sub (x + u * y) (u * y)
    rwa [add_sub_cancel_right, w.map_mul, hu, one_mul] at this
  have e2 : w y ≤ max (w (x + u * y)) (w x) := by
    have := w.map_sub (x + u * y) x
    rwa [add_sub_cancel_left, w.map_mul, hu, one_mul] at this
  have g : ∀ s t : Γ, s ≤ max (w (x + u * y)) t → N * s ≤ max (N * t) T := by
    intro s t hs
    calc N * s ≤ N * max (w (x + u * y)) t := mul_le_mul' le_rfl hs
      _ ≤ max (N * t) T := by
        rcases le_total (w (x + u * y)) t with h' | h'
        · rw [max_eq_right h']; exact le_max_left _ _
        · rw [max_eq_left h']; exact h.trans (le_max_right _ _)
  exact le_antisymm (max_le (g _ _ e1) (le_max_right _ _)) (max_le (g _ _ e2) (le_max_right _ _))

theorem artin_galois_eq_lem_7688 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (h_step_hyp_21540 : D ζ = 0) (h_eq_hyp_1382 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : CoreArithmeticOneNs D a) (hq : IsCoreArithmeticEqPred w (lin_indep_exists_lem ζ 2 a) < 1) :
    matrixLinearDef_900 (max (derivDef_100 D w δ (coreArithmeticDef_182 1 (lin_indep_exists_lem ζ 2 a))) (w 2 * max (tensor_liouville_eq_lem D w a) (matrix_linear_ne_zero_lem_760 D w δ a) ^ 2)) =
      matrixLinearDef_900 (max (derivDef_100 D w δ (coreArithmeticDef_182 3 a)) (w 2 * max (tensor_liouville_eq_lem D w a) (matrix_linear_ne_zero_lem_760 D w δ a) ^ 2)) := by
  have wz := artin_galois_eq_lem_5432 w hζ
  have h_step_hyp_21172 : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  have hb : norm_le_lem w (lin_indep_exists_lem ζ 2 a) = norm_le_lem w a := by
    simp only [norm_le_lem, artin_galois_eq_lem_6066]
    show max (w (a 0)) (max (w (ζ * a 3)) (max (w (a 2)) (w (ζ * a 1)))) =
      max (w (a 0)) (max (w (a 1)) (max (w (a 2)) (w (a 3))))
    rw [w.map_mul, w.map_mul, wz, one_mul, one_mul]
    ac_rfl
  obtain ⟨q0, p1⟩ := artin_galois_lt_lem_14 w (lin_indep_exists_lem ζ 2 a) (hs.ne 0) hq
  rw [hb] at q0 p1
  have matrix_linear_ne_zero_lem_334 : w (a 3) < norm_le_lem w a := by
    have e : w (lin_indep_exists_lem ζ 2 a 1) = w (a 3) := by
      show w (ζ * a 3) = _
      rw [w.map_mul, wz, one_mul]
    rw [← e]
    exact p1
  have h_ne_zero_hyp_1076 : w (a 0) < norm_le_lem w a := q0
  obtain ⟨t1, -⟩ := artin_galois_eq_lem_6932 w a hs.eq 1 2 (by decide) (fun k h1 h2 => by
    fin_cases k
    · exact h_ne_zero_hyp_1076
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact matrix_linear_ne_zero_lem_334)
  have n1 : derivDef_100 D w δ (coreArithmeticDef_182 1 (lin_indep_exists_lem ζ 2 a)) = norm_le_lem w a * w (coreArithmeticDef_1270 D δ (coreArithmeticDef_182 1 (lin_indep_exists_lem ζ 2 a))) := by
    have c0 : w (coreArithmeticDef_182 1 (lin_indep_exists_lem ζ 2 a) 0) ≠ norm_le_lem w a := by
      show w (ζ * a 3) ≠ _
      rw [w.map_mul, wz, one_mul]
      exact matrix_linear_ne_zero_lem_334.ne
    have c2 : w (coreArithmeticDef_182 1 (lin_indep_exists_lem ζ 2 a) 2) = norm_le_lem w a := by
      show w (ζ * a 1) = _
      rw [w.map_mul, wz, one_mul]
      exact t1
    unfold derivDef_100
    rw [artin_galois_eq_lem_206, hb, if_neg c0, if_pos c2]
  have convexMeasureDef_106 : derivDef_100 D w δ (coreArithmeticDef_182 3 a) = norm_le_lem w a * w (coreArithmeticDef_1270 D δ (coreArithmeticDef_182 3 a)) := by
    unfold derivDef_100
    rw [artin_galois_eq_lem_206, if_neg (show w (coreArithmeticDef_182 3 a 0) ≠ norm_le_lem w a from matrix_linear_ne_zero_lem_334.ne),
      if_pos (show w (coreArithmeticDef_182 3 a 2) = norm_le_lem w a from t1)]
  have hN : norm_le_lem w a ≠ 0 := by
    rw [← t1]
    exact (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have ha : ∀ i, w (a i) ≤ norm_le_lem w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have matrix_linear_eq_lem_8968 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ max (tensor_liouville_eq_lem D w a) (matrix_linear_ne_zero_lem_760 D w δ a) * norm_le_lem w a ^ 2 := by
    intro i j
    have e : w (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2 := by
      unfold tensor_liouville_eq_lem
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
        (Finset.mem_univ (i, j))
    exact e.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hmi : w (polynomial_rings_eq_lem D δ a 1) ≤ max (tensor_liouville_eq_lem D w a) (matrix_linear_ne_zero_lem_760 D w δ a) * norm_le_lem w a ^ 3 := by
    have e1 : mvpolyPolySumDef_62 D w δ a 1 ≤ matrix_linear_ne_zero_lem_760 D w δ a := Finset.le_sup (f := mvpolyPolySumDef_62 D w δ a) (Finset.mem_univ 1)
    have e2 : w (polynomial_rings_eq_lem D δ a 1) = mvpolyPolySumDef_62 D w δ a 1 * norm_le_lem w a ^ 3 := by
      unfold mvpolyPolySumDef_62
      rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
    rw [e2]
    exact mul_le_mul' (e1.trans (le_max_right _ _)) le_rfl
  have hY := (artin_galois_le_lem_1280 D w δ h2 hA ζ hζ h_step_hyp_21540 h_eq_hyp_1382 a hs.ne).2.2.2
  have hY' : w (polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 3 + ζ * (polynomial_rings_eq_lem D δ a 1 + ζ ^ 4 * (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2))) ≤
      w 2 * (max (tensor_liouville_eq_lem D w a) (matrix_linear_ne_zero_lem_760 D w δ a) * norm_le_lem w a ^ 3) :=
    hY.trans (mul_le_mul' le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
  have val_fld_3162 : D (ζ * a 3) = ζ * D (a 3) := by
    rw [Derivation.leibniz, h_step_hyp_21540, smul_zero, add_zero, smul_eq_mul]
  have e1 : coreArithmeticDef_1270 D δ (coreArithmeticDef_182 1 (lin_indep_exists_lem ζ 2 a)) = ((ζ * a 3) ^ 7 * (-polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 3) ^ 2 +
      (a 0 * D (a 2) - a 2 * D (a 0)) * ((ζ * a 1) ^ 8 * a 2 *
      (ζ * a 3 * D (a 0) - a 0 * D (ζ * a 3)) + ((ζ * a 3) ^ 8 - a 0 ^ 8) * (ζ * a 3) *
      (a 0 * D (a 2) - a 2 * D (a 0)))) / (ζ * a 1) ^ 14 := by
    unfold coreArithmeticDef_1270 artinGaloisDef_44 mvpoly_poly_coeff_ne_zero_lem
    rw [artin_galois_eq_lem_1650]
    rfl
  have matrix_linear_eq_lem_9940 : coreArithmeticDef_1270 D δ (coreArithmeticDef_182 3 a) = (a 3 ^ 7 * (-polynomial_rings_eq_lem D δ a 1) ^ 2 + (a 2 * D (a 0) - a 0 * D (a 2)) *
      (a 1 ^ 8 * a 0 * (a 3 * D (a 2) - a 2 * D (a 3)) + (a 3 ^ 8 - a 2 ^ 8) * a 3 *
      (a 2 * D (a 0) - a 0 * D (a 2)))) / a 1 ^ 14 := by
    unfold coreArithmeticDef_1270 artinGaloisDef_44 mvpoly_poly_coeff_ne_zero_lem
    rw [artin_galois_eq_lem_460]
    rfl
  have polynomial_rings_lt_lem_106 := hs.ne 1
  have hB := artin_galois_prop_lem_1998 w ζ (a 0) (a 1) (a 2) (a 3) (D (a 0)) (D (a 2)) (D (a 3))
    (polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 3) (polynomial_rings_eq_lem D δ a 1)
    ((coreArithmeticDef_1270 D δ (coreArithmeticDef_182 1 (lin_indep_exists_lem ζ 2 a)) + ζ ^ 3 * coreArithmeticDef_1270 D δ (coreArithmeticDef_182 3 a)) * (ζ ^ 14 * a 1 ^ 14))
    (max (tensor_liouville_eq_lem D w a) (matrix_linear_ne_zero_lem_760 D w δ a)) (norm_le_lem w a) hζ hs.eq h2.le (ha 0) (ha 1) (ha 2) (ha 3)
    (matrix_linear_eq_lem_8968 0 2) (matrix_linear_eq_lem_8968 2 3) hmi hY' (by
      rw [e1, matrix_linear_eq_lem_9940, val_fld_3162]
      field_simp)
  rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, wz, one_pow, one_mul, t1] at hB
  have hfin : norm_le_lem w a * w (coreArithmeticDef_1270 D δ (coreArithmeticDef_182 1 (lin_indep_exists_lem ζ 2 a)) + ζ ^ 3 * coreArithmeticDef_1270 D δ (coreArithmeticDef_182 3 a)) ≤
      w 2 * max (tensor_liouville_eq_lem D w a) (matrix_linear_ne_zero_lem_760 D w δ a) ^ 2 := by
    have hpos : 0 < norm_le_lem w a ^ 13 := zero_lt_iff.mpr (pow_ne_zero 13 hN)
    rw [← mul_le_mul_iff_left₀ hpos]
    calc norm_le_lem w a * w (coreArithmeticDef_1270 D δ (coreArithmeticDef_182 1 (lin_indep_exists_lem ζ 2 a)) + ζ ^ 3 * coreArithmeticDef_1270 D δ (coreArithmeticDef_182 3 a)) * norm_le_lem w a ^ 13
        = w (coreArithmeticDef_1270 D δ (coreArithmeticDef_182 1 (lin_indep_exists_lem ζ 2 a)) + ζ ^ 3 * coreArithmeticDef_1270 D δ (coreArithmeticDef_182 3 a)) * norm_le_lem w a ^ 14 := by
          rw [show (14 : ℕ) = 1 + 13 from rfl, pow_add, pow_one]; ac_rfl
      _ ≤ w 2 * (max (tensor_liouville_eq_lem D w a) (matrix_linear_ne_zero_lem_760 D w δ a) ^ 2 * norm_le_lem w a ^ 13) := hB
      _ = w 2 * max (tensor_liouville_eq_lem D w a) (matrix_linear_ne_zero_lem_760 D w δ a) ^ 2 * norm_le_lem w a ^ 13 := (mul_assoc _ _ _).symm
  rw [n1, convexMeasureDef_106, artin_galois_eq_lem_4578 w _ _ (ζ ^ 3) _ _ (by rw [w.map_pow, wz, one_pow]) hfin]

theorem artin_galois_eq_lem_5612 {u v c c' : Γ} (hc : c ≠ 0) (hc' : c' ≠ 0) (hl : matrixLinearDef_900 c ≤ matrixLinearDef_900 c')
    (h : matrixLinearDef_900 (max u c) = matrixLinearDef_900 (max v c)) : matrixLinearDef_900 (max u c') = matrixLinearDef_900 (max v c') := by
  have key : ∀ x : Γ, matrixLinearDef_900 (max x c') = max (matrixLinearDef_900 (max x c)) (matrixLinearDef_900 c') := by
    intro x
    by_cases hx : x = 0
    · rw [hx, max_eq_right zero_le, max_eq_right zero_le, max_eq_right hl]
    · rw [abs_ne_zero_lem_110 hx hc', abs_ne_zero_lem_110 hx hc, max_assoc, max_eq_right hl]
  rw [key u, key v, h]

theorem artin_galois_eq_lem_312 {x0 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 sumDef_200 core_arithmetic_le_lem_1694 y2 h_val_hyp_172 c : Γ} (hc : c ≠ 0)
    (h0 : matrixLinearDef_900 (max x0 c) = matrixLinearDef_900 (max sumDef_200 c)) (h1 : matrixLinearDef_900 (max x1 c) = matrixLinearDef_900 (max core_arithmetic_le_lem_1694 c))
    (h2 : matrixLinearDef_900 (max core_arithmetic_le_lem_5742 c) = matrixLinearDef_900 (max y2 c)) (h3 : matrixLinearDef_900 (max core_arithmetic_le_lem_5916 c) = matrixLinearDef_900 (max h_val_hyp_172 c)) :
    matrixLinearDef_900 (max (max x0 (max x1 (max core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916))) c) = matrixLinearDef_900 (max (max sumDef_200 (max core_arithmetic_le_lem_1694 (max y2 h_val_hyp_172))) c) := by
  have ne : ∀ x : Γ, max x c ≠ 0 := fun x e => hc (artin_galois_iff_lem_12.mp e).2
  have f : ∀ x y : Γ, matrixLinearDef_900 (max (max x y) c) = max (matrixLinearDef_900 (max x c)) (matrixLinearDef_900 (max y c)) := fun x y => by
    rw [← abs_ne_zero_lem_110 (ne x) (ne y), max_max_max_comm, max_self]
  rw [f, f, f, f, f, f, h0, h1, h2, h3]

theorem artin_galois_prop_lem_2094 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (h_step_hyp_21540 : D ζ = 0) (h_eq_hyp_1382 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : CoreArithmeticOneNs D a) (hq : IsCoreArithmeticEqPred w (lin_indep_exists_lem ζ 2 a) < 1)
    (hE : w 2 * max (tensor_liouville_eq_lem D w a) (matrix_linear_ne_zero_lem_760 D w δ a) ^ 2 ≠ 0) :
    matrixLinearDef_900 (max (coreArithmeticDef_458 D w δ (lin_indep_exists_lem ζ 2 a)) (w 2 * max (tensor_liouville_eq_lem D w a) (matrix_linear_ne_zero_lem_760 D w δ a) ^ 2)) =
      matrixLinearDef_900 (max (coreArithmeticDef_458 D w δ a) (w 2 * max (tensor_liouville_eq_lem D w a) (matrix_linear_ne_zero_lem_760 D w δ a) ^ 2)) := by
  have e0 := artin_galois_eq_lem_7516 D w δ h2 hA ζ hζ h_step_hyp_21540 h_eq_hyp_1382 a hs hq
  have e1 := artin_galois_eq_lem_7688 D w δ h2 hA ζ hζ h_step_hyp_21540 h_eq_hyp_1382 a hs hq
  have e2 := artin_galois_eq_lem_5266 D w δ h2 hA ζ hζ h_step_hyp_21540 h_eq_hyp_1382 a hs hq
  have matrix_linear_eq_lem_9940 := artin_galois_eq_lem_9888 D w δ h2 hA ζ hζ h_step_hyp_21540 h_eq_hyp_1382 a hs hq
  unfold coreArithmeticDef_458
  rw [artin_galois_eq_lem_6066, artin_galois_eq_lem_6066]
  have r : max (derivDef_100 D w δ (coreArithmeticDef_182 0 a)) (max (derivDef_100 D w δ (coreArithmeticDef_182 1 a))
      (max (derivDef_100 D w δ (coreArithmeticDef_182 2 a)) (derivDef_100 D w δ (coreArithmeticDef_182 3 a)))) =
      max (derivDef_100 D w δ (coreArithmeticDef_182 0 a)) (max (derivDef_100 D w δ (coreArithmeticDef_182 3 a))
      (max (derivDef_100 D w δ (coreArithmeticDef_182 2 a)) (derivDef_100 D w δ (coreArithmeticDef_182 1 a)))) := by ac_rfl
  rw [r]
  exact artin_galois_eq_lem_312 hE e0 e1 e2 matrix_linear_eq_lem_9940

theorem artin_galois_prop_lem_1516 (hR : MatrixLinearNs100) (hC : Choice) (hT : IsWittSubspaceEqPred) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (hB : ConvexMeasureNs48 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (hd : ¬ ∃ q, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (s : Bool)
    (hq : IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) < 1) :
    matrixLinearDef_900 (max (coreArithmeticDef_458 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, false))) (S.polynomial_rings_lt_lem_158 2 * X)) =
      matrixLinearDef_900 (max (coreArithmeticDef_458 D (S.w d) (S.δ d) a) (S.polynomial_rings_lt_lem_158 2 * X)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_hyp_21540 : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have h2 : S.w d 2 < 1 := by rw [artin_galois_eq_lem_2840 S d]; exact S.small
  have hA := S.ap d
  have h_eq_hyp_1382 := artin_galois_le_lem_1906 hR (K := K) (S.w d) (S.δ d) h2 hA (algebraMap K F z) hζ
  obtain ⟨h_step_hyp_4904, hfl⟩ := artin_galois_ne_zero_lem_106 S a z X hz hs hB d h0 m0
  have h_step_hyp_61424 : X ≠ 0 := hB.1
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hc : S.w d 2 * max (tensor_liouville_eq_lem D (S.w d) a) (matrix_linear_ne_zero_lem_760 D (S.w d) (S.δ d) a) ^ 2 ≠ 0 := by
    rw [artin_galois_eq_lem_2840 S d]; exact mul_ne_zero core_arithmetic_exists_lem_718 (pow_ne_zero 2 h_step_hyp_4904)
  have hc' : S.polynomial_rings_lt_lem_158 2 * X ≠ 0 := mul_ne_zero core_arithmetic_exists_lem_718 h_step_hyp_61424
  have hl : matrixLinearDef_900 (S.w d 2 * max (tensor_liouville_eq_lem D (S.w d) a) (matrix_linear_ne_zero_lem_760 D (S.w d) (S.δ d) a) ^ 2) ≤
      matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2 * X) := by
    rw [artin_galois_eq_lem_2840 S d, artin_galois_le_lem_1172 core_arithmetic_exists_lem_718 (pow_ne_zero 2 h_step_hyp_4904), artin_galois_le_lem_1172 core_arithmetic_exists_lem_718 h_step_hyp_61424, pow_two, artin_galois_le_lem_1172 h_step_hyp_4904 h_step_hyp_4904]
    linarith
  have hch : complex_analytic_eq_lem_4 a (algebraMap K F z) (2, false) = lin_indep_exists_lem (algebraMap K F z) 2 a := by
    simp [complex_analytic_eq_lem_4, fourCycleEndpoints]
  rw [hch]
  cases s
  · have hq' : IsCoreArithmeticEqPred (S.w d) (lin_indep_exists_lem (algebraMap K F z) 2 a) < 1 := by rw [← hch]; exact hq
    exact artin_galois_eq_lem_5612 hc hc' hl
      (artin_galois_prop_lem_2094 D (S.w d) (S.δ d) h2 hA _ hζ h_step_hyp_21540 h_eq_hyp_1382 a hs           hq' hc)
  · have hsa : CoreArithmeticOneNs D (core_arithmetic_prop_lem_170 a) := by
      have e : complex_analytic_eq_lem_4 a (algebraMap K F z) (0, true) = core_arithmetic_prop_lem_170 a := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
      rw [← e]
      exact (hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 hA hζ hs (0, true)).1
    have hf : lin_indep_exists_lem (algebraMap K F z) 2 (core_arithmetic_prop_lem_170 a) = core_arithmetic_prop_lem_170 (lin_indep_exists_lem (algebraMap K F z) 2 a) := by
      funext i; fin_cases i <;> rfl
    have hct : complex_analytic_eq_lem_4 a (algebraMap K F z) (2, true) = core_arithmetic_prop_lem_170 (lin_indep_exists_lem (algebraMap K F z) 2 a) := by
      simp [complex_analytic_eq_lem_4, fourCycleEndpoints]
    have hq' : IsCoreArithmeticEqPred (S.w d) (lin_indep_exists_lem (algebraMap K F z) 2 (core_arithmetic_prop_lem_170 a)) < 1 := by
      rw [hf, ← hct]; exact hq
    obtain ⟨hep, hjm, h_eq_hyp_2426⟩ := artin_galois_eq_lem_4384 D (S.w d) (S.δ d) a
    have norm_le_lem_26 : S.w d 2 * max (tensor_liouville_eq_lem D (S.w d) (core_arithmetic_prop_lem_170 a)) (matrix_linear_ne_zero_lem_760 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 a)) ^ 2 ≠ 0 := by
      rw [hep, hjm]; exact hc
    have key := artin_galois_prop_lem_2094 D (S.w d) (S.δ d) h2 hA _ hζ h_step_hyp_21540 h_eq_hyp_1382 (core_arithmetic_prop_lem_170 a) hsa hq' norm_le_lem_26
    rw [hf, (artin_galois_eq_lem_4384 D (S.w d) (S.δ d) (lin_indep_exists_lem (algebraMap K F z) 2 a)).2.2, hep, hjm, h_eq_hyp_2426] at key
    exact artin_galois_eq_lem_5612 hc hc' hl key

theorem artin_galois_prop_lem_2562 (hR : MatrixLinearNs100) (hC : Choice) (hT : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (hB : ConvexMeasureNs48 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (hd : ¬ ∃ q, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (finrankDef_12 : ∃ q, IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) :
    matrixLinearDef_900 (max (matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.polynomial_rings_lt_lem_158 2 * X)) =
      matrixLinearDef_900 (max (matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z)) (S.polynomial_rings_lt_lem_158 2 * X)) := by
  have e0 : matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) = coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 a := by
    unfold matrix_linear_eq_lem_166
    rw [dif_neg h0, dif_neg (fun h => by obtain ⟨q, hq⟩ := h; exact m0 q hq)]
  have core_arithmetic_exists_lem_920 : matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z) =
      coreArithmeticDef_458 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) finrankDef_12.choose) := by
    unfold matrix_linear_eq_lem_166
    rw [dif_neg hd, dif_pos finrankDef_12]
  have hB0 := artin_galois_prop_lem_1588 hR hC hT S a z X hz hs hB d (0, false)
    (Or.inr ⟨h0, Or.inr ⟨rfl, m0⟩⟩) (fun q r _ => h0 ⟨q, r⟩)
  rw [artin_galois_eq_lem_2600] at hB0
  rw [e0, core_arithmetic_exists_lem_920, ← hB0]
  have hq := finrankDef_12.choose_spec
  generalize finrankDef_12.choose = q at hq ⊢
  obtain ⟨i, s⟩ := q
  rw [artin_galois_eq_lem_3968 D (S.w d) (S.δ d) a _ i s]
  have abs_exists_lem_466 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases abs_exists_lem_466 with rfl | rfl | rfl
  · rw [artin_galois_eq_lem_2600]
  · rw [artin_galois_eq_lem_524 D (S.w d) (S.δ d) a _ hs s hq]
  · exact artin_galois_prop_lem_1516 hR hC hT S a z X hz hs hB d h0 hd m0 s hq

end ArtinGaloisNs1216

theorem ArtinGaloisNs1216 : CoreArithmeticNs228 IsArtinGaloisEqPred1328 := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz hs hB d
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_step_hyp_43548 : S.w d 2 < 1 := by rw [ArtinGaloisNs1216.artin_galois_eq_lem_2840 S d]; exact S.small
  have val_fld_5594 := hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) S.small S.matrix_linear_eq_lem_1908 hζ hs
  have h_eq_hyp_7304 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h_step_hyp_43548 (S.ap d) hζ hs
  have h_step_hyp_26526 := ((hT K F D S a z X hz hs).2 d).2.2
  by_cases MatrixLinearNs1918 : ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)
  · obtain ⟨⟨i0, t0⟩, polynomial_rings_eq_lem_1442⟩ := MatrixLinearNs1918
    obtain ⟨s1, hs1⟩ := h_step_hyp_26526 i0 ⟨t0, polynomial_rings_eq_lem_1442⟩
    have e0 := ((val_fld_5594 (i0, t0)).2 polynomial_rings_eq_lem_1442).2.1
    have core_arithmetic_exists_lem_920 := ((h_eq_hyp_7304 (i0, s1)).2 hs1).2.1
    by_cases CoreArithmeticNs646 : ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ∧
        ArtinGaloisNs1216.IsMatrixLinearPropPred40 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)
    · by_cases complexAnalyticDef_62 : ∃ q, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ∧
          ArtinGaloisNs1216.IsMatrixLinearPropPred40 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)
      · obtain ⟨⟨core_arithmetic_le_lem_4728, t1⟩, r1, d1⟩ := CoreArithmeticNs646
        obtain ⟨⟨core_arithmetic_le_lem_2850, t2⟩, r2, d2⟩ := complexAnalyticDef_62
        have f1 : core_arithmetic_le_lem_4728 = i0 := ((val_fld_5594 (i0, t0)).2 polynomial_rings_eq_lem_1442).2.2 (core_arithmetic_le_lem_4728, t1) r1
        have f2 : core_arithmetic_le_lem_2850 = i0 := ((h_eq_hyp_7304 (i0, s1)).2 hs1).2.2 (core_arithmetic_le_lem_2850, t2) r2
        rw [((val_fld_5594 (core_arithmetic_le_lem_4728, t1)).2 r1).2.1, ((h_eq_hyp_7304 (core_arithmetic_le_lem_2850, t2)).2 r2).2.1, ArtinGaloisNs1216.artin_galois_eq_lem_648,
          ArtinGaloisNs1216.artin_galois_eq_lem_648, if_pos d1, if_pos d2, f1, f2]
        exact ArtinGaloisNs1216.artin_galois_eq_lem_5390 (ArtinGaloisNs1216.artin_galois_prop_lem_508 S a _ d i0 t2 t1)
      · exact ArtinGaloisNs1216.artin_galois_prop_lem_2088 hR hC hT S a z X hz hs hB d ⟨(i0, t0), polynomial_rings_eq_lem_1442⟩
          (fun h => complexAnalyticDef_62 (h.mp CoreArithmeticNs646))
    · by_cases complexAnalyticDef_62 : ∃ q, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ∧
          ArtinGaloisNs1216.IsMatrixLinearPropPred40 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)
      · exact ArtinGaloisNs1216.artin_galois_prop_lem_2088 hR hC hT S a z X hz hs hB d ⟨(i0, t0), polynomial_rings_eq_lem_1442⟩
          (fun h => CoreArithmeticNs646 (h.mpr complexAnalyticDef_62))
      · have n0 : ¬ ArtinGaloisNs1216.IsMatrixLinearPropPred40 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i0, t0)) :=
          fun h => CoreArithmeticNs646 ⟨_, polynomial_rings_eq_lem_1442, h⟩
        have nd : ¬ ArtinGaloisNs1216.IsMatrixLinearPropPred40 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (i0, s1)) :=
          fun h => complexAnalyticDef_62 ⟨_, hs1, h⟩
        rw [e0, core_arithmetic_exists_lem_920, ArtinGaloisNs1216.artin_galois_eq_lem_648, ArtinGaloisNs1216.artin_galois_eq_lem_648, if_neg n0, if_neg nd,
          ArtinGaloisNs1216.artin_galois_eq_lem_3968 D (S.w d) (S.δ d) a _ i0 s1,
          ArtinGaloisNs1216.artin_galois_eq_lem_3968 D S.polynomial_rings_lt_lem_158 S.δ0 a _ i0 t0]
        exact ArtinGaloisNs1216.artin_galois_prop_lem_1588 hR hC hT S a z X hz hs hB d (i0, false)
          (Or.inl ⟨t0, polynomial_rings_eq_lem_1442⟩) (fun q r h => CoreArithmeticNs646 ⟨q, r, h⟩)
  · by_cases ConvexMeasureNs1340 : ∃ q, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)
    · exact ArtinGaloisNs1216.artin_galois_prop_lem_1034 hR hC hT S a z X hz hs hB d MatrixLinearNs1918 ConvexMeasureNs1340
    · have e0 : matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) =
          if h : ∃ q, IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1 then
            coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) h.choose) else coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 a := by
        unfold matrix_linear_eq_lem_166; rw [dif_neg MatrixLinearNs1918]
      have core_arithmetic_exists_lem_920 : matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z) =
          if h : ∃ q, IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1 then
            coreArithmeticDef_458 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) h.choose) else coreArithmeticDef_458 D (S.w d) (S.δ d) a := by
        unfold matrix_linear_eq_lem_166; rw [dif_neg ConvexMeasureNs1340]
      by_cases M0 : ∃ q, IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1
      · have MatrixLinearNs1644 : ∃ q, IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1 :=
          ⟨M0.choose, ArtinGaloisNs1216.artin_galois_lt_lem_462 S d _ M0.choose_spec⟩
        have cont_eq_zero_lem : MatrixLinearNs1644.choose = M0.choose :=
          ArtinGaloisNs1216.artin_galois_eq_lem_1072 (S.w d) a _ hζ hs _ _ MatrixLinearNs1644.choose_spec
            (ArtinGaloisNs1216.artin_galois_lt_lem_462 S d _ M0.choose_spec)
        rw [e0, core_arithmetic_exists_lem_920, dif_pos M0, dif_pos MatrixLinearNs1644, cont_eq_zero_lem]
        exact ArtinGaloisNs1216.artin_galois_prop_lem_1588 hR hC hT S a z X hz hs hB d M0.choose
          (Or.inr ⟨MatrixLinearNs1918, Or.inl M0.choose_spec⟩) (fun q r _ => MatrixLinearNs1918 ⟨q, r⟩)
      · by_cases MatrixLinearNs1644 : ∃ q, IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1
        · exact ArtinGaloisNs1216.artin_galois_prop_lem_2562 hR hC hT S a z X hz hs hB d MatrixLinearNs1918 ConvexMeasureNs1340
            (fun q h => M0 ⟨q, h⟩) MatrixLinearNs1644
        · rw [e0, core_arithmetic_exists_lem_920, dif_neg M0, dif_neg MatrixLinearNs1644]
          have := ArtinGaloisNs1216.artin_galois_prop_lem_1588 hR hC hT S a z X hz hs hB d (0, false)
            (Or.inr ⟨MatrixLinearNs1918, Or.inr ⟨rfl, fun q h => M0 ⟨q, h⟩⟩⟩) (fun q r _ => MatrixLinearNs1918 ⟨q, r⟩)
          rwa [ArtinGaloisNs1216.artin_galois_eq_lem_2600] at this

end Arithmetic2.ArtinGaloisNs1284
