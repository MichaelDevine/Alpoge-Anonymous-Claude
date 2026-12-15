import Proofs.ArtinGalois.ArtinGaloisNs1284AbsSumNe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1284

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 IntermediateField

namespace ArtinGaloisNs1056

theorem combinatorics_graph_lt_lem_342 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 x = IsPolynomialRingsIffPred48 y) (h : x < y) : matrixLinearDef_900 x < matrixLinearDef_900 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at matrix_linear_eq_lem_1488 ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt] at h
  have h2 : (ofLex (Multiplicative.toAdd x')).2 = (ofLex (Multiplicative.toAdd y')).2 := by omega
  rcases Prod.Lex.lt_iff.mp h with h | ⟨_, h⟩
  · exact h
  · exact absurd h2 (ne_of_lt h)

theorem abs_eq_zero_lem_464 {x y : Γ} (hy : y ≠ 0) (h : matrixLinearDef_900 x < matrixLinearDef_900 y) (hx : x ≠ 0) : x < y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem core_arithmetic_eq_lem_5866 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : matrixLinearDef_900 x = matrixLinearDef_900 y)
    (ho : IsPolynomialRingsIffPred48 x = IsPolynomialRingsIffPred48 y) : x = y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have h : ofLex (Multiplicative.toAdd x') = ofLex (Multiplicative.toAdd y') :=
    Prod.ext hl (by omega)
  rw [ofLex_inj] at h
  rw [Multiplicative.toAdd.injective h]

theorem core_arithmetic_le_lem_1328 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : matrixLinearDef_900 x ≤ matrixLinearDef_900 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem artin_galois_ne_zero_lem_252 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem artin_galois_eq_zero_lem_178 {x y : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (hy : IsPolynomialRingsIffPred48 y = 0) : IsPolynomialRingsIffPred48 (x * y) = 0 := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; simp [IsPolynomialRingsIffPred48]
  by_cases h1 : y = 0
  · rw [h1, mul_zero]; simp [IsPolynomialRingsIffPred48]
  rw [artin_galois_ne_zero_lem_252 h0 h1, hx, hy, add_zero]

theorem abs_eq_zero_lem_368 {x y : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (hy : IsPolynomialRingsIffPred48 y = 0) : IsPolynomialRingsIffPred48 (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem artin_galois_prop_lem_2302 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

theorem complexAnalyticDef_38 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : S.w d 2 = S.polynomial_rings_lt_lem_158 2 := by
  have := artin_galois_prop_lem_2302 (K := K) (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  apply core_arithmetic_eq_lem_5866 ((Valuation.ne_zero_iff _).mpr h2)
    ((Valuation.ne_zero_iff _).mpr h2) (S.size d 2)
  rw [S.prop_fld_810, e, S.const]

theorem artin_galois_eq_zero_lem_868 : matrixLinearDef_900 (1 : Γ) = 0 ∧ IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  constructor <;> simp [matrixLinearDef_900, IsPolynomialRingsIffPred48] <;> rfl

theorem artin_galois_eq_zero_lem_134 {γ : Γ} (h : matrixLinearDef_900 γ < 0) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  · exact abs_eq_zero_lem_464 one_ne_zero (by rw [artin_galois_eq_zero_lem_868.1]; exact h) h0

theorem abs_ne_zero_lem_196 {γ : Γ} (hl : matrixLinearDef_900 γ ≤ 0) (ho : IsPolynomialRingsIffPred48 γ = 0) : γ ≤ 1 := by
  rcases hl.lt_or_eq with h | h
  · exact (artin_galois_eq_zero_lem_134 h).le
  · by_cases h0 : γ = 0
    · rw [h0]; exact zero_le
    · exact (core_arithmetic_eq_lem_5866 h0 one_ne_zero (h.trans artin_galois_eq_zero_lem_868.1.symm)
        (ho.trans artin_galois_eq_zero_lem_868.2.symm)).le

theorem artin_galois_le_lem_188 {γ : Γ} (h0 : γ ≠ 0) (h : γ ≤ 1) : matrixLinearDef_900 γ ≤ 0 :=
  (core_arithmetic_le_lem_1328 h0 h).trans artin_galois_eq_zero_lem_868.1.le

theorem artin_galois_lt_lem_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {g : F} (h : S.polynomial_rings_lt_lem_158 g < 1) :
    S.w d g < 1 := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_lt_one
  have h0 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  apply artin_galois_eq_zero_lem_134
  rw [S.size]
  exact (combinatorics_graph_lt_lem_342 h0 one_ne_zero ((S.prop_fld_810 g).trans artin_galois_eq_zero_lem_868.2.symm) h).trans_eq
    artin_galois_eq_zero_lem_868.1

theorem artin_galois_le_lem_3342 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {g : F} (h : S.w d g ≤ 1) :
    S.polynomial_rings_lt_lem_158 g ≤ 1 := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  apply abs_ne_zero_lem_196 _ (S.prop_fld_810 g)
  rw [← S.size d]
  exact artin_galois_le_lem_188 ((Valuation.ne_zero_iff _).mpr hg) h

theorem artin_galois_le_lem_2456 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : K)
    (h : S.polynomial_rings_lt_lem_158 (algebraMap K F c) ≤ 1) : S.w d (algebraMap K F c) ≤ 1 := by
  by_cases hg : algebraMap K F c = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  apply abs_ne_zero_lem_196 _ (S.const d c)
  rw [S.size d]
  exact artin_galois_le_lem_188 ((Valuation.ne_zero_iff _).mpr hg) h

theorem artin_galois_le_lem_2536 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) {g : F} (hg : S.polynomial_rings_lt_lem_158 g ≤ 1) (c : K)
    (hc : S.polynomial_rings_lt_lem_158 (g - algebraMap K F c) < 1) (d : S.Dir) : S.w d g ≤ 1 := by
  have h1 : S.polynomial_rings_lt_lem_158 (algebraMap K F c) ≤ 1 := by
    have := Valuation.map_sub S.polynomial_rings_lt_lem_158 g (g - algebraMap K F c)
    rw [sub_sub_cancel] at this
    exact this.trans (max_le hg hc.le)
  have h2 := Valuation.map_add (S.w d) (algebraMap K F c) (g - algebraMap K F c)
  rw [add_sub_cancel] at h2
  exact h2.trans (max_le (artin_galois_le_lem_2456 S d c h1) (artin_galois_lt_lem_6 S d hc).le)

theorem artin_galois_iff_lem_690 {F : Type} [Field F] (v : Valuation F Γ) {x y : F} (hy : y ≠ 0) :
    v (x / y) ≤ 1 ↔ v x ≤ v y := by
  have core_arithmetic_eq_lem_15176 : v y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  rw [Valuation.map_div]
  exact div_le_one₀ (zero_lt_iff.mpr core_arithmetic_eq_lem_15176)

theorem artin_galois_mem_lem_1336 {F : Type} [Field F] {L : List F} (p q : Fin L.length) (hpq : p ≠ q) :
    L.get p / L.get q ∈ IsPolynomialRingsLePred30 200 L := by
  refine ⟨fun m => if m = p then 1 else if m = q then -1 else 0, fun m => ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · rw [Finset.prod_eq_mul p q hpq]
    · simp [hpq.symm, div_eq_mul_inv]
    · intro c _ hc
      simp [hc.1, hc.2]
    · simp
    · simp

theorem artin_galois_lt_lem_296 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (k : Fin 4) :
    ∃ h : k.val + 1 < (ArtinGaloisNs1284.complex_analytic_eq_lem_98 D δ a ζ).length,
      (ArtinGaloisNs1284.complex_analytic_eq_lem_98 D δ a ζ).get ⟨k.val + 1, h⟩ = a k := by
  have hl : 5 ≤ (ArtinGaloisNs1284.complex_analytic_eq_lem_98 D δ a ζ).length := by
    simp [ArtinGaloisNs1284.complex_analytic_eq_lem_98]
  refine ⟨by omega, ?_⟩
  fin_cases k <;> simp [ArtinGaloisNs1284.complex_analytic_eq_lem_98]

theorem artin_galois_mem_lem_754 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) {k i : Fin 4} (h : k ≠ i) :
    a k / a i ∈ ArtinGaloisNs1284.sum_eq_lem_2612 D δ a ζ := by
  obtain ⟨hk, mvpolyPolyDef_862⟩ := artin_galois_lt_lem_296 D δ a ζ k
  obtain ⟨hi, matrixLinearDef_166⟩ := artin_galois_lt_lem_296 D δ a ζ i
  rw [← mvpolyPolyDef_862, ← matrixLinearDef_166]
  exact artin_galois_mem_lem_1336 _ _ fun e => h (Fin.ext (by have := Fin.mk.inj_iff.mp e; omega))

theorem artin_galois_ne_zero_lem_428 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {a : Fin 4 → F} (ha : ArtinGaloisNs1284.CoreArithmeticOneNs D a) {i j : Fin 4} (hij : i ≠ j) :
    D (a i / a j) ≠ 0 := by
  intro h0
  apply ha.core_arithmetic_exists_lem_1016 i j hij
  have e : a i = a i / a j * a j := (div_mul_cancel₀ _ (ha.ne j)).symm
  have hD : D (a i) = a i / a j * D (a j) := by
    conv_lhs => rw [e]
    rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]
  rw [mvpoly_poly_coeff_ne_zero_lem, hD, show a j * (a i / a j * D (a j)) = a i * D (a j) by
    field_simp [ha.ne j], sub_self]

theorem artin_galois_le_lem_2792 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ k, a k ≠ 0)
    (hS : ¬ ConvexMeasureNs1152 S a) {i : Fin 4} (hi : S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a) (d : S.Dir) (k : Fin 4) :
    S.w d (a k / a i) ≤ 1 := by
  simp only [ConvexMeasureNs1152, not_exists, not_and, not_forall, not_not] at hS
  obtain ⟨c, hc⟩ := hS i k hi
  refine artin_galois_le_lem_2536 S ?_ c hc d
  rw [artin_galois_iff_lem_690 _ (coeff_ne_zero_of_val_lem i), hi]
  exact Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (a i)) (Finset.mem_univ k)

theorem artin_galois_eq_lem_184 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (a : Fin 4 → F) (ζ : F) {B : Set F}
    (C : Complex 2 K F D B fun δ => ArtinGaloisNs1284.sum_eq_lem_2612 D δ a ζ) (coeff_ne_zero_of_val_lem : ∀ k, a k ≠ 0) (x y : C.V)
    (d : (C.S x).Dir) (d' : (C.S y).Dir) (he : C.Edge ⟨x, d⟩ ⟨y, d'⟩) (hx : ¬ ConvexMeasureNs1152 (C.S x) a)
    {i : Fin 4} (hi : (C.S x).polynomial_rings_lt_lem_158 (a i) = norm_le_lem (C.S x).polynomial_rings_lt_lem_158 a) :
    (C.S y).polynomial_rings_lt_lem_158 (a i) = norm_le_lem (C.S y).polynomial_rings_lt_lem_158 a := by
  obtain ⟨-, len, -, hg⟩ := C.edge _ _ he
  have hk : ∀ k, (C.S y).polynomial_rings_lt_lem_158 (a k) ≤ (C.S y).polynomial_rings_lt_lem_158 (a i) := by
    intro k
    rw [← artin_galois_iff_lem_690 _ (coeff_ne_zero_of_val_lem i)]
    by_cases hki : k = i
    · rw [hki, div_self (coeff_ne_zero_of_val_lem i), Valuation.map_one]
    apply artin_galois_le_lem_3342 (C.S y) d'
    exact ((hg _ (artin_galois_mem_lem_754 D _ a ζ hki)).2.2).mp
      (artin_galois_le_lem_2792 (C.S x) a coeff_ne_zero_of_val_lem hx hi d k)
  apply le_antisymm (Finset.le_sup (f := fun k => (C.S y).polynomial_rings_lt_lem_158 (a k)) (Finset.mem_univ i))
  exact Finset.sup_le fun k _ => hk k

theorem artin_galois_exists_lem_826 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) (ζ : F) {B : Set F} (C : Complex 2 K F D B fun δ => sum_eq_lem_2612 D δ a ζ)
    (hC : Core C) (ha : CoreArithmeticOneNs D a) (hB : ArtinGaloisStruct12 D a ⊆ B) : ∃ x, ConvexMeasureNs1152 (C.S x) a := by
  by_contra hno
  simp only [not_exists] at hno
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun k => (C.S C.root).polynomial_rings_lt_lem_158 (a k)
  have hP : ∀ x, (C.S x).polynomial_rings_lt_lem_158 (a i) = norm_le_lem (C.S x).polynomial_rings_lt_lem_158 a := by
    intro x
    have hcx := C.conn x
    induction hcx with
    | refl => exact hi.symm
    | tail _ hbc ih =>
      obtain ⟨d, d', he⟩ := hbc
      exact artin_galois_eq_lem_184 a ζ C ha.ne _ _ d d' he (hno _) ih
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨x, d, hlt⟩ := hC.full (a i) (hB ⟨i, i, Or.inl rfl⟩) (a j) (hB ⟨j, j, Or.inl rfl⟩)
    (artin_galois_ne_zero_lem_428 ha hj.symm)
  have hle := artin_galois_le_lem_2792 (C.S x) a ha.ne (hno x) (hP x) d j
  rw [artin_galois_iff_lem_690 _ (ha.ne i)] at hle
  exact absurd hlt (not_lt.mpr hle)

theorem artin_galois_eq_lem_8566 {x : Γ} (hx : x ≠ 0) : IsPolynomialRingsIffPred48 x⁻¹ = -IsPolynomialRingsIffPred48 x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem artin_galois_eq_zero_lem_498 {x y : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (hy : IsPolynomialRingsIffPred48 y = 0) : IsPolynomialRingsIffPred48 (x / y) = 0 := by
  rw [div_eq_mul_inv]
  refine artin_galois_eq_zero_lem_178 hx ?_
  by_cases h1 : y = 0
  · rw [h1, inv_zero]; simp [IsPolynomialRingsIffPred48]
  rw [artin_galois_eq_lem_8566 h1, hy, neg_zero]

theorem abs_eq_zero_lem_224 {x : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (n : ℕ) : IsPolynomialRingsIffPred48 (x ^ n) = 0 := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [IsPolynomialRingsIffPred48]
    rfl
  | succ n ih => rw [pow_succ]; exact artin_galois_eq_zero_lem_178 ih hx

theorem artin_galois_eq_zero_lem_28 {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Γ)
    (h : ∀ i, IsPolynomialRingsIffPred48 (f i) = 0) : IsPolynomialRingsIffPred48 (s.sup f) = 0 := by
  induction s using Finset.induction_on with
  | empty => show IsPolynomialRingsIffPred48 ⊥ = 0; rw [show (⊥ : Γ) = 0 from rfl]; simp [IsPolynomialRingsIffPred48]
  | insert b s hb ih => rw [Finset.sup_insert]; exact abs_eq_zero_lem_368 (h b) ih

theorem artin_galois_eq_zero_lem_556 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0)
    (a : Fin 4 → F) :
    IsPolynomialRingsIffPred48 (IsCoreArithmeticLtPred20 D w δ a) = 0 ∧ IsPolynomialRingsIffPred48 (IsCoreArithmeticLePred184 D w δ a) = 0 ∧ IsPolynomialRingsIffPred48 (coreArithmeticDef_458 D w δ a) = 0 ∧
      IsPolynomialRingsIffPred48 (suppCoeffSumDef_2 D w a) = 0 ∧ IsPolynomialRingsIffPred48 (tensor_liouville_eq_lem D w a) = 0 ∧ IsPolynomialRingsIffPred48 (mvpolyPolySumDef_62 D w δ a 2) = 0 ∧
      IsPolynomialRingsIffPred48 (matrix_linear_ne_zero_lem_760 D w δ a) = 0 := by
  have hA : ∀ b : Fin 4 → F, IsPolynomialRingsIffPred48 (norm_le_lem w b) = 0 := fun b =>
    artin_galois_eq_zero_lem_28 _ _ fun i => hw _
  have hep : ∀ b : Fin 4 → F, IsPolynomialRingsIffPred48 (tensor_liouville_eq_lem D w b) = 0 := fun b =>
    artin_galois_eq_zero_lem_498 (artin_galois_eq_zero_lem_28 _ _ fun q => hw _) (abs_eq_zero_lem_224 (hA b) _)
  have hnn : IsPolynomialRingsIffPred48 (polynomial_rings_eq_lem_2 D w a) = 0 :=
    artin_galois_eq_zero_lem_498 (abs_eq_zero_lem_368 (hw _) (hw _)) (abs_eq_zero_lem_224 (hA a) _)
  have hem : IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred w a) = 0 := artin_galois_eq_zero_lem_498 (abs_eq_zero_lem_368 (hw _) (hw _)) (hA a)
  have hnb : IsPolynomialRingsIffPred48 (absDef w a) = 0 := artin_galois_eq_zero_lem_498 (hw _) (abs_eq_zero_lem_224 (hA a) _)
  have hmn : ∀ k, IsPolynomialRingsIffPred48 (mvpolyPolySumDef_62 D w δ a k) = 0 := fun k =>
    artin_galois_eq_zero_lem_498 (hw _) (abs_eq_zero_lem_224 (hA a) _)
  have hjm : IsPolynomialRingsIffPred48 (matrix_linear_ne_zero_lem_760 D w δ a) = 0 := artin_galois_eq_zero_lem_28 _ _ hmn
  have hpos : IsPolynomialRingsIffPred48 (coreArithmeticDef D w a) = 0 := by
    unfold coreArithmeticDef
    refine artin_galois_eq_zero_lem_498 (artin_galois_eq_zero_lem_178 (abs_eq_zero_lem_224 (hep a) _)
      (abs_eq_zero_lem_224 hnb _)) (artin_galois_eq_zero_lem_178 (abs_eq_zero_lem_224 hem _) (abs_eq_zero_lem_368 hnb ?_))
    exact artin_galois_eq_zero_lem_178 (hw _) (abs_eq_zero_lem_224 hem _)
  have hz2 : IsPolynomialRingsIffPred48 (IsCoreArithmeticLtPred20 D w δ a) = 0 := by
    unfold IsCoreArithmeticLtPred20
    refine abs_eq_zero_lem_368 (abs_eq_zero_lem_368 (abs_eq_zero_lem_224 (artin_galois_eq_zero_lem_178 hnn (hep a)) _) hpos) ?_
    split_ifs
    · exact abs_eq_zero_lem_224 (hw _) _
    · simp [IsPolynomialRingsIffPred48]
  have h_eq_hyp_2426 : ∀ b : Fin 4 → F, IsPolynomialRingsIffPred48 (derivDef_100 D w δ b) = 0 := fun b => by
    unfold derivDef_100
    refine artin_galois_eq_zero_lem_178 (hA b) ?_
    split_ifs <;> exact hw _
  have h_le_hyp_9430 : IsPolynomialRingsIffPred48 (coreArithmeticDef_458 D w δ a) = 0 := artin_galois_eq_zero_lem_28 _ _ fun k => h_eq_hyp_2426 _
  refine ⟨hz2, ?_, h_le_hyp_9430, artin_galois_eq_zero_lem_498 (hw _) (abs_eq_zero_lem_224 (hA a) _), hep a,
    hmn 2, hjm⟩
  unfold IsCoreArithmeticLePred184
  split_ifs
  · exact artin_galois_eq_zero_lem_178 hnn (hep a)
  · exact h_le_hyp_9430

theorem artin_galois_eq_zero_lem_420 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hw : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0) :
    IsPolynomialRingsIffPred48 (IsCoreArithmeticExistsPred278 D w δ a ζ) = 0 ∧ IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_166 D w δ a ζ) = 0 := by
  have P := artin_galois_eq_zero_lem_556 D w δ hw
  constructor
  · unfold IsCoreArithmeticExistsPred278
    split_ifs with h1 h2
    · exact (P _).1
    · exact abs_eq_zero_lem_224 (abs_eq_zero_lem_368 (artin_galois_eq_zero_lem_178 (P _).2.2.2.1 (P a).2.2.2.2.1)
        (abs_eq_zero_lem_224 (P _).2.2.2.2.2.1 _)) _
    · exact abs_eq_zero_lem_224 (abs_eq_zero_lem_368 (P a).2.2.2.2.1 (P a).2.2.2.2.2.2) _
  · unfold matrix_linear_eq_lem_166
    split_ifs with h1 h2
    · exact (P _).2.1
    · exact (P _).2.2.1
    · exact (P a).2.2.1

theorem artin_galois_le_lem_852 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : matrixLinearDef_900 x = matrixLinearDef_900 y)
    (ho : IsPolynomialRingsIffPred48 y ≤ IsPolynomialRingsIffPred48 x) : x ≤ y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
  exact Prod.Lex.le_iff.mpr (Or.inr ⟨hl, by omega⟩)

theorem artin_galois_prop_lem_1878 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (linear_recurrence_eq_lem_96 : C.V → Γ)
    (fd : ∀ x, (C.S x).Dir → Γ) (h0 : ∀ x, linear_recurrence_eq_lem_96 x ≠ 0 ∧ IsPolynomialRingsIffPred48 (linear_recurrence_eq_lem_96 x) = 0)
    (hd : ∀ x d, fd x d ≠ 0 ∧ matrixLinearDef_900 (fd x d) = matrixLinearDef_900 (linear_recurrence_eq_lem_96 x))
    (he : ∀ e e' : (Σ x, (C.S x).Dir), C.Edge e e' → IsPolynomialRingsIffPred48 (fd e.1 e.2) < 0 →
      matrixLinearDef_900 (fd e.1 e.2) < matrixLinearDef_900 (fd e'.1 e'.2))
    (hn : ∀ x d, (∀ e', ¬ C.Edge ⟨x, d⟩ e') → 0 ≤ IsPolynomialRingsIffPred48 (fd x d)) :
    ∃ x₀, ∀ x, linear_recurrence_eq_lem_96 x ≤ linear_recurrence_eq_lem_96 x₀ ∧ ∀ d, fd x d ≤ linear_recurrence_eq_lem_96 x₀ := by
  have := C.finite
  have : Nonempty C.V := ⟨C.root⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max (fun x => matrixLinearDef_900 (linear_recurrence_eq_lem_96 x))
  have core_arithmetic_eq_zero_lem_46 : ∀ x, linear_recurrence_eq_lem_96 x ≤ linear_recurrence_eq_lem_96 x₀ := by
    intro x
    rcases (hx₀ x).lt_or_eq with h | h
    · exact (abs_eq_zero_lem_464 (h0 x₀).1 h (h0 x).1).le
    · exact (core_arithmetic_eq_lem_5866 (h0 x).1 (h0 x₀).1 h (by rw [(h0 x).2, (h0 x₀).2])).le
  refine ⟨x₀, fun x => ⟨core_arithmetic_eq_zero_lem_46 x, fun d => ?_⟩⟩
  have hle : matrixLinearDef_900 (fd x d) ≤ matrixLinearDef_900 (linear_recurrence_eq_lem_96 x₀) := by rw [(hd x d).2]; exact hx₀ x
  rcases hle.lt_or_eq with h | h
  · exact (abs_eq_zero_lem_464 (h0 x₀).1 h (hd x d).1).le
  · have matrix_linear_eq_lem_1488 : 0 ≤ IsPolynomialRingsIffPred48 (fd x d) := by
      by_cases hE : ∃ e', C.Edge ⟨x, d⟩ e'
      · obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := hE
        by_contra hneg
        have h1 : matrixLinearDef_900 (fd x d) < matrixLinearDef_900 (fd e'.1 e'.2) := he ⟨x, d⟩ e' matrix_linear_eq_zero_lem_1192 (not_le.mp hneg)
        have h2 : matrixLinearDef_900 (fd e'.1 e'.2) ≤ matrixLinearDef_900 (linear_recurrence_eq_lem_96 x₀) := by rw [(hd e'.1 e'.2).2]; exact hx₀ e'.1
        linarith
      · exact hn x d fun e' matrix_linear_eq_zero_lem_1192 => hE ⟨e', matrix_linear_eq_zero_lem_1192⟩
    exact artin_galois_le_lem_852 (hd x d).1 (h0 x₀).1 h (by rw [(h0 x₀).2]; exact matrix_linear_eq_lem_1488)

theorem artin_galois_iff_lem_606 {F : Type} [Field F] {w w' : Valuation F Γ} {g : F} {x x' : Γ}
    {len : ℝ} (hx : x = w g) (hx' : x' = w' g) (ho : IsPolynomialRingsIffPred48 (w' g) = -IsPolynomialRingsIffPred48 (w g))
    (hl : matrixLinearDef_900 (w' g) = matrixLinearDef_900 (w g) - len * IsPolynomialRingsIffPred48 (w g)) :
    (x' = 0 ↔ x = 0) ∧ IsPolynomialRingsIffPred48 x' = -IsPolynomialRingsIffPred48 x ∧ matrixLinearDef_900 x' = matrixLinearDef_900 x - len * IsPolynomialRingsIffPred48 x := by
  subst hx hx'
  exact ⟨by simp only [Valuation.zero_iff], ho, hl⟩

theorem artin_galois_iff_lem_764 (hM : IsWittSubspaceIffPred4) {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (a : Fin 4 → F) (ζ : F) {B : Set F}
    (C : Complex 2 K F D B fun δ => sum_eq_lem_2612 D δ a ζ) (hz : ζ ^ 8 = -1) (ha : CoreArithmeticOneNs D a)
    (e e' : Σ x, (C.S x).Dir) (h : C.Edge e e') : ∃ len : ℝ, 0 < len ∧
    ((IsCoreArithmeticExistsPred278 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ = 0 ↔
        IsCoreArithmeticExistsPred278 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ = 0) ∧
      IsPolynomialRingsIffPred48 (IsCoreArithmeticExistsPred278 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        -IsPolynomialRingsIffPred48 (IsCoreArithmeticExistsPred278 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) ∧
      matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) -
          len * IsPolynomialRingsIffPred48 (IsCoreArithmeticExistsPred278 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ)) ∧
    ((matrix_linear_eq_lem_166 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ = 0 ↔
        matrix_linear_eq_lem_166 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ = 0) ∧
      IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_166 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        -IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_166 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) ∧
      matrixLinearDef_900 (matrix_linear_eq_lem_166 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        matrixLinearDef_900 (matrix_linear_eq_lem_166 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) -
          len * IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_166 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ)) := by
  have : CharZero F := artin_galois_prop_lem_2302 (K := K) (F := F)
  obtain ⟨hδ, len, hlen, hg⟩ := C.edge e e' h
  rw [← hδ]
  obtain ⟨hf, -⟩ := hM K F D ((C.S e.1).w e.2) ((C.S e'.1).w e'.2) ((C.S e.1).δ e.2) a ζ hz ha
    (fun g hg' => (hg g hg').2.2)
  obtain ⟨g1, hg1, h1, h_eq_hyp_8490⟩ := hf _ (Set.mem_insert _ _)
  obtain ⟨g2, hg2, h2, h2'⟩ := hf _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  exact ⟨len, hlen, artin_galois_iff_lem_606 h1 h_eq_hyp_8490 (hg g1 hg1).1 (hg g1 hg1).2.1,
    artin_galois_iff_lem_606 h2 h2' (hg g2 hg2).1 (hg g2 hg2).2.1⟩

theorem artin_galois_le_lem_1662 (hF : IsWittSubspaceLePred176) (hE : IsWittSubspaceNeZeroPred48) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (a : Fin 4 → F) (z : K)
    {B : Set F} (C : Complex 2 K F D B fun δ => sum_eq_lem_2612 D δ a (algebraMap K F z))
    (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a) (hm : IsArtinGaloisNePred2 K a) (hB : ArtinGaloisStruct12 D a ⊆ B) (x : C.V)
    (d : (C.S x).Dir) (hd : ∀ e', ¬ C.Edge ⟨x, d⟩ e') :
    0 ≤ IsPolynomialRingsIffPred48 (IsCoreArithmeticExistsPred278 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) ∧
      0 ≤ IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_166 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) := by
  rcases C.kinds x d with h | h | ⟨n, hn, h⟩
  · exact absurd h fun ⟨e', matrix_linear_eq_zero_lem_1192⟩ => hd e' matrix_linear_eq_zero_lem_1192
  · obtain ⟨h1, h2, -⟩ := hF K F D (C.S x) a z 1 hz ha d B hB h
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := hE K F D (C.S x) a z 1 hz ha hm d n hn h
    exact ⟨h1, h2⟩

theorem artin_galois_mem_lem_146 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) :
    (2 : F) ∈ sum_eq_lem_2612 D δ a ζ := by
  have hlen : 0 < (complex_analytic_eq_lem_98 D δ a ζ).length := by simp [complex_analytic_eq_lem_98]
  refine ⟨Pi.single ⟨0, hlen⟩ 1, fun i => ?_, ?_⟩
  · by_cases h : i = ⟨0, hlen⟩
    · subst h; simp
    · simp [h]
  · rw [Finset.prod_eq_single ⟨0, hlen⟩]
    · rw [Pi.single_eq_same, zpow_one]; simp [complex_analytic_eq_lem_98]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem artin_galois_eq_lem_7536 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (a : Fin 4 → F) (ζ : F) {B : Set F}
    (C : Complex 2 K F D B fun δ => sum_eq_lem_2612 D δ a ζ) (x : C.V) :
    (C.S x).polynomial_rings_lt_lem_158 2 = (C.S C.root).polynomial_rings_lt_lem_158 2 := by
  have := artin_galois_prop_lem_2302 (K := K) (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have e2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hc := C.conn x
  induction hc with
  | refl => rfl
  | @tail b c _ hbc ih =>
    obtain ⟨d, d', he⟩ := hbc
    rw [← ih, ← complexAnalyticDef_38 (C.S c) d', ← complexAnalyticDef_38 (C.S b) d]
    obtain ⟨-, len, -, H⟩ := C.edge ⟨b, d⟩ ⟨c, d'⟩ he
    obtain ⟨-, hl, -⟩ := H 2 (artin_galois_mem_lem_146 D _ a ζ)
    have ho : ∀ (y : C.V) (d : (C.S y).Dir), IsPolynomialRingsIffPred48 ((C.S y).w d 2) = 0 := fun y d => by
      rw [e2, (C.S y).const]
    apply core_arithmetic_eq_lem_5866 ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
    · simp only at hl
      rw [hl, ho b d]; simp
    · rw [ho c d', ho b d]

theorem artin_galois_ne_zero_lem_636 {γ : Γ} (h0 : γ ≠ 0) (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 γ = 0) :
    ∃ X : Γ, X ≠ 0 ∧ IsPolynomialRingsIffPred48 X = 0 ∧ X ^ 2 = γ := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by
    simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at matrix_linear_eq_lem_1488
    omega
  refine ⟨((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd g)).1 / 2, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ), WithZero.coe_ne_zero, ?_, ?_⟩
  · simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_ofAdd,
      ofLex_toLex, neg_zero]
  · rw [sq, ← WithZero.coe_mul, WithZero.coe_inj]
    apply Multiplicative.toAdd.injective
    apply ofLex_inj.mp
    rw [toAdd_mul, ofLex_add, toAdd_ofAdd, ofLex_toLex]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]
      ring
    · simp only [Prod.snd_add, h2, add_zero]

theorem artin_galois_prop_lem_382 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (P : C.V → Prop) (x₁ : C.V)
    (h1 : P x₁) (core_arithmetic_exists_lem_630 : ∀ x d y d', P x → C.Edge ⟨x, d⟩ ⟨y, d'⟩ → P y) : ∀ x, P x := by
  have hiff : ∀ y z,
      Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) y z →
      (P y ↔ P z) := by
    intro y z h
    induction h with
    | refl => exact Iff.rfl
    | tail _ hbc ih =>
      obtain ⟨d, d', he⟩ := hbc
      exact ih.trans ⟨fun hb => core_arithmetic_exists_lem_630 _ d _ d' hb he,
        fun hc => core_arithmetic_exists_lem_630 _ d' _ d hc (C.symm _ _ he)⟩
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : P C.root := (hiff _ _ (C.conn x₁)).mpr h1
  intro x
  exact (hiff _ _ (C.conn x)).mp witt_subspace_prop_of_mvpoly_poly_lem_138


theorem norm_sum_exists_of_diff_on_diff_lem : IsArtinGaloisEqPred1846 := by
  intro h_step_hyp_40530 h_step_hyp_48560 h_step_hyp_56652 h_step_hyp_46974 h_step_hyp_52572 h_step_hyp_34918 K F _ _ _ _ _ D a z B C hz ha h_step_hyp_49642 hB h_norm_lt_hyp_26
  have hCF : CharZero F := artin_galois_prop_lem_2302 (K := K) (F := F)
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨x₀, hx₀⟩ := artin_galois_prop_lem_1878 C
    (fun x => IsCoreArithmeticExistsPred278 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 a (algebraMap K F z))
    (fun x d => IsCoreArithmeticExistsPred278 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z))
    (fun x => ⟨(h_step_hyp_40530 K F D (C.S x) a z 1 hz ha).1,
      (artin_galois_eq_zero_lem_420 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 a _ (C.S x).prop_fld_810).1⟩)
    (fun x d => ⟨((h_step_hyp_40530 K F D (C.S x) a z 1 hz ha).2 d).1,
      ((h_step_hyp_40530 K F D (C.S x) a z 1 hz ha).2 d).2.1⟩)
    (fun e e' h hneg => by
      obtain ⟨len, hlen, ⟨-, -, hl⟩, -⟩ := artin_galois_iff_lem_764 h_step_hyp_34918 a _ C hz' ha e e' h
      have h_eventually_hyp_108 : ((IsPolynomialRingsIffPred48 (IsCoreArithmeticExistsPred278 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z)) : ℤ) : ℝ)
          < 0 := by exact_mod_cast hneg
      rw [hl]
      have := mul_neg_of_pos_of_neg hlen h_eventually_hyp_108
      linarith)
    (fun x d h => (artin_galois_le_lem_1662 h_step_hyp_46974 h_step_hyp_52572 a z C hz ha h_step_hyp_49642 hB x d h).1)
  obtain ⟨X, h_step_hyp_61424, h_step_hyp_28160, hX2⟩ := artin_galois_ne_zero_lem_636 (h_step_hyp_40530 K F D (C.S x₀) a z 1 hz ha).1
    (artin_galois_eq_zero_lem_420 D (C.S x₀).polynomial_rings_lt_lem_158 (C.S x₀).δ0 a _ (C.S x₀).prop_fld_810).1
  have h_step_hyp_16512 : ∀ x, ConvexMeasureNs48 (C.S x) a (algebraMap K F z) X := fun x =>
    ⟨h_step_hyp_61424, h_step_hyp_28160, by rw [hX2]; exact (hx₀ x).1, fun d => by rw [hX2]; exact (hx₀ x).2 d⟩
  obtain ⟨wittSubspaceDef_836, hxm⟩ := artin_galois_exists_lem_826 a (algebraMap K F z) C h_norm_lt_hyp_26 ha hB
  obtain ⟨T, h_step_hyp_60652⟩ : ∃ T, T = (C.S C.root).polynomial_rings_lt_lem_158 2 * X := ⟨_, rfl⟩
  have h_ne_zero_hyp_740 : (C.S C.root).polynomial_rings_lt_lem_158 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have val_fld_2864 : T ≠ 0 := by rw [h_step_hyp_60652]; exact mul_ne_zero h_ne_zero_hyp_740 h_step_hyp_61424
  have h_lt_hyp_770 : IsPolynomialRingsIffPred48 T = 0 := by rw [h_step_hyp_60652]; exact artin_galois_eq_zero_lem_178 ((C.S C.root).prop_fld_810 2) h_step_hyp_28160
  have h_step_hyp_20156 : ∀ x, (C.S x).polynomial_rings_lt_lem_158 2 * X = T := fun x => by rw [h_step_hyp_60652, artin_galois_eq_lem_7536 a _ C x]
  have h_step_hyp_26526 : ∀ x d, (C.S x).w d 2 * X = T := fun x d => by rw [complexAnalyticDef_38 (C.S x) d, h_step_hyp_20156]
  have h_step_hyp_54768 : ∀ x, IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_166 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 a (algebraMap K F z)) = 0 := fun x =>
    (artin_galois_eq_zero_lem_420 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 a _ (C.S x).prop_fld_810).2
  have hN : ∀ x d, matrixLinearDef_900 (max (matrix_linear_eq_lem_166 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T) =
      matrixLinearDef_900 (max (matrix_linear_eq_lem_166 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 a (algebraMap K F z)) T) := fun x d => by
    have := h_step_hyp_48560 K F D (C.S x) a z X hz ha (h_step_hyp_16512 x) d
    rw [h_step_hyp_20156 x] at this
    exact this
  have h_le_hyp_11478 : ∀ x, max (matrix_linear_eq_lem_166 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 a (algebraMap K F z)) T ≠ 0 := fun x =>
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr val_fld_2864) (le_max_right _ _))
  have h_step_hyp_58880 : ∀ x d, max (matrix_linear_eq_lem_166 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T ≠ 0 :=
    fun x d => ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr val_fld_2864) (le_max_right _ _))
  obtain ⟨x₁, hx₁⟩ := artin_galois_prop_lem_1878 C
    (fun x => max (matrix_linear_eq_lem_166 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 a (algebraMap K F z)) T)
    (fun x d => max (matrix_linear_eq_lem_166 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T)
    (fun x => ⟨h_le_hyp_11478 x, abs_eq_zero_lem_368 (h_step_hyp_54768 x) h_lt_hyp_770⟩)
    (fun x d => ⟨h_step_hyp_58880 x d, hN x d⟩)
    (fun e e' h hneg => by
      obtain ⟨len, hlen, -, h_step_hyp_21172, -, hl⟩ := artin_galois_iff_lem_764 h_step_hyp_34918 a _ C hz' ha e e' h
      rcases max_choice (matrix_linear_eq_lem_166 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z)) T
        with hm | hm
      · rw [hm] at hneg ⊢
        have coeff_ne_zero_of_val_lem : matrix_linear_eq_lem_166 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z) ≠ 0 := by
          intro h0; rw [h0] at hneg; simp [IsPolynomialRingsIffPred48] at hneg
        have hne' : matrix_linear_eq_lem_166 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a (algebraMap K F z) ≠ 0 :=
          fun h0 => coeff_ne_zero_of_val_lem (h_step_hyp_21172.mp h0)
        have h_eventually_hyp_108 : ((IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_166 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z)) : ℤ) : ℝ)
            < 0 := by exact_mod_cast hneg
        have := mul_neg_of_pos_of_neg hlen h_eventually_hyp_108
        refine lt_of_lt_of_le ?_ (core_arithmetic_le_lem_1328 hne' (le_max_left _ T))
        rw [hl]
        linarith
      · rw [hm, h_lt_hyp_770] at hneg
        exact absurd hneg (lt_irrefl 0))
    (fun x d h => by
      rcases max_choice (matrix_linear_eq_lem_166 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T with hm | hm
      · rw [hm]; exact (artin_galois_le_lem_1662 h_step_hyp_46974 h_step_hyp_52572 a z C hz ha h_step_hyp_49642 hB x d h).2
      · rw [hm, h_lt_hyp_770])
  have hTop : ∀ x, matrix_linear_eq_lem_166 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 a (algebraMap K F z) ≤ T ∧
      ∀ d, matrix_linear_eq_lem_166 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) ≤ T := by
    by_cases hle : matrix_linear_eq_lem_166 D (C.S x₁).polynomial_rings_lt_lem_158 (C.S x₁).δ0 a (algebraMap K F z) ≤ T
    · have hg : max (matrix_linear_eq_lem_166 D (C.S x₁).polynomial_rings_lt_lem_158 (C.S x₁).δ0 a (algebraMap K F z)) T = T :=
        max_eq_right hle
      intro x
      refine ⟨le_trans (le_max_left _ T) (le_of_le_of_eq (hx₁ x).1 hg),
        fun d => le_trans (le_max_left _ T) (le_of_le_of_eq ((hx₁ x).2 d) hg)⟩
    · exfalso
      replace hle := not_le.mp hle
      have h_step_hyp_13806 : ∀ x, T < matrix_linear_eq_lem_166 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 a (algebraMap K F z) →
          max (matrix_linear_eq_lem_166 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 a (algebraMap K F z)) T =
            max (matrix_linear_eq_lem_166 D (C.S x₁).polynomial_rings_lt_lem_158 (C.S x₁).δ0 a (algebraMap K F z)) T →
          ¬ ConvexMeasureNs1152 (C.S x) a ∧ ∀ d, matrix_linear_eq_lem_166 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) =
            matrix_linear_eq_lem_166 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 a (algebraMap K F z) := by
        intro x hlt heq
        have hg : max (matrix_linear_eq_lem_166 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 a (algebraMap K F z)) T =
            matrix_linear_eq_lem_166 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 a (algebraMap K F z) := max_eq_left hlt.le
        refine h_step_hyp_56652 K F D (C.S x) a z X hz ha (h_step_hyp_16512 x) (by rw [h_step_hyp_20156 x]; exact hlt) (fun d => ?_)
        calc matrix_linear_eq_lem_166 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)
            ≤ max (matrix_linear_eq_lem_166 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T := le_max_left _ _
          _ ≤ max (matrix_linear_eq_lem_166 D (C.S x₁).polynomial_rings_lt_lem_158 (C.S x₁).δ0 a (algebraMap K F z)) T := (hx₁ x).2 d
          _ = matrix_linear_eq_lem_166 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 a (algebraMap K F z) := by rw [← heq, hg]
      have core_arithmetic_eq_lem_7230 := artin_galois_prop_lem_382 C
        (fun x => T < matrix_linear_eq_lem_166 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 a (algebraMap K F z) ∧
          max (matrix_linear_eq_lem_166 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 a (algebraMap K F z)) T =
            max (matrix_linear_eq_lem_166 D (C.S x₁).polynomial_rings_lt_lem_158 (C.S x₁).δ0 a (algebraMap K F z)) T)
        x₁ ⟨hle, rfl⟩ (fun x d y d' hP h => by
          obtain ⟨-, core_arithmetic_eq_lem_7230⟩ := h_step_hyp_13806 x hP.1 hP.2
          obtain ⟨len, hlen, -, h_step_hyp_21172, matrix_linear_eq_lem_1488, hl⟩ :=
            artin_galois_iff_lem_764 h_step_hyp_34918 a _ C hz' ha ⟨x, d⟩ ⟨y, d'⟩ h
          dsimp only at h_step_hyp_21172 matrix_linear_eq_lem_1488 hl
          have hed := core_arithmetic_eq_lem_7230 d
          have h_step_hyp_35728 : matrix_linear_eq_lem_166 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 a (algebraMap K F z) ≠ 0 :=
            ne_of_gt (lt_of_le_of_lt zero_le hP.1)
          have h_step_hyp_17744 : IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_166 D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z)) = 0 := by
            rw [matrix_linear_eq_lem_1488, hed, h_step_hyp_54768 x, neg_zero]
          have hl' : matrixLinearDef_900 (matrix_linear_eq_lem_166 D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z)) =
              matrixLinearDef_900 (matrix_linear_eq_lem_166 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 a (algebraMap K F z)) := by
            rw [hl, hed, h_step_hyp_54768 x]; simp
          have hne' : matrix_linear_eq_lem_166 D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z) ≠ 0 := by
            intro h0; exact h_step_hyp_35728 (hed ▸ h_step_hyp_21172.mp h0)
          have hlt' : T < matrix_linear_eq_lem_166 D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z) :=
            abs_eq_zero_lem_464 hne' (by
              rw [hl']; exact combinatorics_graph_lt_lem_342 val_fld_2864 h_step_hyp_35728 (by rw [h_lt_hyp_770, h_step_hyp_54768 x]) hP.1) val_fld_2864
          have h_step_hyp_55162 : matrixLinearDef_900 (max (matrix_linear_eq_lem_166 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 a (algebraMap K F z)) T) =
              matrixLinearDef_900 (matrix_linear_eq_lem_166 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 a (algebraMap K F z)) := by
            rw [← hN y d', max_eq_left hlt'.le, hl']
          have h_step_hyp_56244 : max (matrix_linear_eq_lem_166 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 a (algebraMap K F z)) T =
              max (matrix_linear_eq_lem_166 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 a (algebraMap K F z)) T :=
            core_arithmetic_eq_lem_5866 (h_le_hyp_11478 y) (h_le_hyp_11478 x) (by rw [h_step_hyp_55162, max_eq_left hP.1.le])
              (by rw [abs_eq_zero_lem_368 (h_step_hyp_54768 y) h_lt_hyp_770, abs_eq_zero_lem_368 (h_step_hyp_54768 x) h_lt_hyp_770])
          refine ⟨?_, h_step_hyp_56244.trans hP.2⟩
          by_contra hn
          replace hn := not_lt.mp hn
          rw [max_eq_right hn, max_eq_left hP.1.le] at h_step_hyp_56244
          exact absurd h_step_hyp_56244 (ne_of_lt hP.1))
      exact (h_step_hyp_13806 wittSubspaceDef_836 (core_arithmetic_eq_lem_7230 wittSubspaceDef_836).1 (core_arithmetic_eq_lem_7230 wittSubspaceDef_836).2).1 hxm
  refine ⟨⟨wittSubspaceDef_836, hxm⟩, X, ⟨x₀, ?_⟩, fun x hx => ?_⟩
  · exact ⟨h_step_hyp_16512 x₀, hX2.symm, by rw [h_step_hyp_20156 x₀]; exact (hTop x₀).1,
      fun d => by rw [h_step_hyp_26526 x₀ d]; exact (hTop x₀).2 d⟩
  · exact ⟨h_step_hyp_16512 x, hx, by rw [h_step_hyp_20156 x]; exact (hTop x).1, fun d => by rw [h_step_hyp_26526 x d]; exact (hTop x).2 d⟩

end ArtinGaloisNs1056

theorem ArtinGaloisNs1056 : IsArtinGaloisEqPred1846 := by
  exact ArtinGaloisNs1056.norm_sum_exists_of_diff_on_diff_lem

end Arithmetic2.ArtinGaloisNs1284
