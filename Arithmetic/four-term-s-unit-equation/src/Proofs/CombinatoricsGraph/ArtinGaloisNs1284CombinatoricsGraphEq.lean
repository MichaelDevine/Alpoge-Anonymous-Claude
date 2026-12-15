import Proofs.CoreArithmetic.ArtinGaloisNs1284CoreArithmeticEq

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1284

open Arithmetic2.ArtinGaloisNs304
open Classical Arithmetic2.CoreArithmeticNs2070

namespace CombinatoricsGraphNs872

theorem combinatorics_graph_eq_lem_612 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ = matrixLinearDef_900 γ')
    (ho : IsPolynomialRingsIffPred48 γ = IsPolynomialRingsIffPred48 γ') : γ = γ' := by
  rw [← WithZero.coe_unzero h, ← WithZero.coe_unzero h']
  congr 1
  unfold matrixLinearDef_900 at hl
  unfold IsPolynomialRingsIffPred48 at ho
  simp only [h, h', ↓reduceDIte] at hl ho
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (neg_inj.mp ho)

theorem combinatorics_graph_eq_lem_1056 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : S.w d 2 = S.polynomial_rings_lt_lem_158 2 := by
  by_cases h2 : (2 : F) = 0
  · rw [h2, map_zero, map_zero]
  · apply combinatorics_graph_eq_lem_612 ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
    · exact S.size d 2
    · rw [S.prop_fld_810]
      have h := S.const d 2
      rwa [map_ofNat] at h

theorem combinatorics_graph_eq_zero_lem_192 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : IsPolynomialRingsIffPred48 (S.w d 2) = 0 := by
  rw [combinatorics_graph_eq_lem_1056, S.prop_fld_810]

theorem combinatorics_graph_mem_lem_12 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (ζ : F) : (2 : F) ∈ sum_eq_lem_2612 D δ a ζ := by
  have h0 : 0 < (complex_analytic_eq_lem_98 D δ a ζ).length := by simp [complex_analytic_eq_lem_98]
  refine ⟨fun i => if i = ⟨0, h0⟩ then 1 else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs <;> simp
  · rw [Fintype.prod_eq_single ⟨0, h0⟩ (fun i hi => by simp [hi])]
    simp [complex_analytic_eq_lem_98]

theorem combinatorics_graph_eq_lem_4686 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) (ζ : F) (B : Set F) (C : Complex 2 K F D B fun δ => sum_eq_lem_2612 D δ a ζ)
    {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') : (C.S e'.1).polynomial_rings_lt_lem_158 2 = (C.S e.1).polynomial_rings_lt_lem_158 2 := by
  obtain ⟨-, len, -, hg⟩ := C.edge e e' he
  obtain ⟨-, hlg, -⟩ := hg 2 (combinatorics_graph_mem_lem_12 _ a ζ)
  rw [← combinatorics_graph_eq_lem_1056 (C.S e'.1) e'.2, ← combinatorics_graph_eq_lem_1056 (C.S e.1) e.2]
  by_cases h2 : (2 : F) = 0
  · rw [h2, map_zero, map_zero]
  · apply combinatorics_graph_eq_lem_612 ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
    · rw [hlg, combinatorics_graph_eq_zero_lem_192, Int.cast_zero, mul_zero, sub_zero]
    · rw [combinatorics_graph_eq_zero_lem_192, combinatorics_graph_eq_zero_lem_192]

theorem combinatorics_graph_eq_lem_282 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) (ζ : F) (B : Set F) (C : Complex 2 K F D B fun δ => sum_eq_lem_2612 D δ a ζ) (x : C.V) :
    (C.S x).polynomial_rings_lt_lem_158 2 = (C.S C.root).polynomial_rings_lt_lem_158 2 := by
  induction C.conn x with
  | refl => rfl
  | tail _ hyz ih =>
    obtain ⟨d, d', he⟩ := hyz
    rw [← ih]
    exact combinatorics_graph_eq_lem_4686 a ζ B C he

theorem combinatorics_graph_eq_lem_1934 (m : Multiplicative (ℝ ×ₗ ℤ)) :
    IsPolynomialRingsIffPred48 (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
  simp [IsPolynomialRingsIffPred48]

theorem abs_eq_zero_lem_86 (x y : Γ) (hx : IsPolynomialRingsIffPred48 x = 0) (hy : IsPolynomialRingsIffPred48 y = 0) : IsPolynomialRingsIffPred48 (x * y) = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => simp [IsPolynomialRingsIffPred48]
  | coe m =>
    induction y using WithZero.recZeroCoe with
    | zero => simp [IsPolynomialRingsIffPred48]
    | coe n =>
      rw [← WithZero.coe_mul, combinatorics_graph_eq_lem_1934]
      rw [combinatorics_graph_eq_lem_1934] at hx hy
      simp only [toAdd_mul, ofLex_add, Prod.snd_add]
      omega

theorem abs_eq_zero_lem_178 (x : Γ) (hx : IsPolynomialRingsIffPred48 x = 0) : IsPolynomialRingsIffPred48 x⁻¹ = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => simp [IsPolynomialRingsIffPred48]
  | coe m =>
    rw [← WithZero.coe_inv, combinatorics_graph_eq_lem_1934]
    rw [combinatorics_graph_eq_lem_1934] at hx
    simp only [toAdd_inv, ofLex_neg, Prod.snd_neg]
    omega

theorem combinatorics_graph_eq_zero_lem_82 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, IsPolynomialRingsIffPred48 (w (b j)) = 0) : IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred w b) = 0 := by
  unfold IsCoreArithmeticEqPred norm_le_lem
  rw [div_eq_mul_inv]
  apply abs_eq_zero_lem_86
  · rcases max_choice (w (b 0)) (w (b 1)) with h | h <;> rw [h] <;> exact hb _
  · apply abs_eq_zero_lem_178
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (b i)
    rw [hi]
    exact hb i

theorem combinatorics_graph_eq_zero_lem_560 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (a : Fin 4 → F) (z : K) (hz : IsPolynomialRingsIffPred48 (w (algebraMap K F z)) = 0) (ha : ∀ j, IsPolynomialRingsIffPred48 (w (a j)) = 0)
    (q : Fin 3 × Bool) (j : Fin 4) : IsPolynomialRingsIffPred48 (w (complex_analytic_eq_lem_4 a (algebraMap K F z) q j)) = 0 := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases j <;>
    simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, map_mul] <;>
    first | exact ha _ | exact abs_eq_zero_lem_86 _ _ hz (ha _)

theorem combinatorics_graph_exists_lem_346 (hF : IsWittSubspaceLePred176) (hE : IsWittSubspaceNeZeroPred48) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => sum_eq_lem_2612 D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a)
    (hm : IsArtinGaloisNePred2 K a) (hB : ArtinGaloisStruct12 D a ⊆ B) (x : C.V) (q : Fin 3 × Bool) (d : (C.S x).Dir)
    (hd : IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ≠ 0) :
    ∃ e', C.Edge ⟨x, d⟩ e' := by
  rcases C.kinds x d with h | h | ⟨n, hn, h⟩
  · exact h
  · exfalso
    apply hd
    have h0 := (hF K F D (C.S x) a z 0 hz ha d B hB h).2.2
    apply combinatorics_graph_eq_zero_lem_82
    apply combinatorics_graph_eq_zero_lem_560
    · exact (C.S x).const d z
    · intro j
      exact h0 (a j) ⟨j, j, Or.inl rfl⟩
  · exfalso
    apply hd
    exact ((hE K F D (C.S x) a z 0 hz ha hm d n hn h).2.2.2 q).1

theorem combinatorics_graph_eq_lem_438 {F : Type} [Field F] (v : Valuation F Γ) (x : F) (hx : x ^ 8 = -1) :
    v x = 1 := by
  have h : v x ^ 8 = 1 := by rw [← map_pow, hx, Valuation.map_neg, map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h

theorem combinatorics_graph_eq_lem_4582 {F : Type} [Field F] (v : Valuation F Γ) (a b : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) (hb : ∀ k, v (b k) = v (a (π k))) : norm_le_lem v b = norm_le_lem v a := by
  unfold norm_le_lem
  rw [show (fun i => v (b i)) = (fun i => v (a i)) ∘ π from funext hb]
  conv_rhs => rw [← Finset.map_univ_equiv π, Finset.sup_map]
  rfl

theorem combinatorics_graph_prop_lem_422 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (a b : Fin 4 → F) (π : Equiv.Perm (Fin 4)) (u : Fin 4 → K)
    (hu : ∀ k, S.polynomial_rings_lt_lem_158 (algebraMap K F (u k)) = 1) (hb : ∀ k, b k = algebraMap K F (u k) * a (π k))
    (h_cont_hyp_126 : ConvexMeasureNs1152 S a) : ConvexMeasureNs1152 S b := by
  have core_arithmetic_eq_lem_15176 : ∀ k, S.polynomial_rings_lt_lem_158 (b k) = S.polynomial_rings_lt_lem_158 (a (π k)) := fun k => by rw [hb, map_mul, hu, one_mul]
  have hu0 : ∀ k, algebraMap K F (u k) ≠ 0 := fun k h => by
    have := hu k
    rw [h, map_zero] at this
    exact zero_ne_one this
  obtain ⟨i, j, hi, hj⟩ := h_cont_hyp_126
  refine ⟨π.symm i, π.symm j, ?_, ?_⟩
  · rw [core_arithmetic_eq_lem_15176, Equiv.apply_symm_apply, hi, combinatorics_graph_eq_lem_4582 _ _ _ π core_arithmetic_eq_lem_15176]
  intro c hc
  apply hj (c * u (π.symm i) / u (π.symm j))
  have key : a j / a i - algebraMap K F (c * u (π.symm i) / u (π.symm j)) =
      algebraMap K F (u (π.symm i) / u (π.symm j)) *
        (b (π.symm j) / b (π.symm i) - algebraMap K F c) := by
    rw [hb (π.symm j), hb (π.symm i), Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      mul_div_mul_comm]
    have h1 := hu0 (π.symm i)
    have h2 := hu0 (π.symm j)
    generalize a j / a i = r
    simp only [map_div₀, map_mul]
    field_simp
  rw [key, Valuation.map_mul, map_div₀, Valuation.map_div, hu, hu, div_one, one_mul]
  exact hc

theorem combinatorics_graph_eq_lem_4018 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (ha : CoreArithmeticOneNs D a) (h_cont_hyp_126 : ConvexMeasureNs1152 S a)
    (k l : Fin 4) (artin_galois_exists_lem_838 : k ≠ l) : max (S.polynomial_rings_lt_lem_158 (a k)) (S.polynomial_rings_lt_lem_158 (a l)) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
  set w := S.polynomial_rings_lt_lem_158 with hw
  have hle : ∀ m, w (a m) ≤ norm_le_lem w a := fun m =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ m)
  have val_fld_4070 : norm_le_lem w a ≠ 0 := by
    intro h
    have := hle 0
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact ha.ne 0 this
  obtain ⟨i, j, hi, hj⟩ := h_cont_hyp_126
  have hai : a i ≠ 0 := fun h => by rw [h, Valuation.map_zero] at hi; exact val_fld_4070 hi.symm
  have hwi : 0 < w (a i) := by rw [hi]; exact zero_lt_iff.mpr val_fld_4070
  have hj0 : w (a j) = norm_le_lem w a := by
    by_contra h
    apply hj 0
    rw [map_zero, sub_zero, Valuation.map_div, div_lt_one₀ hwi, hi]
    exact lt_of_le_of_ne (hle j) h
  have hij : i ≠ j := by
    rintro rfl
    apply hj 1
    rw [div_self hai, map_one, sub_self, Valuation.map_zero]
    exact zero_lt_one
  by_contra coeff_ne_zero_of_val_lem
  have hlt : max (w (a k)) (w (a l)) < norm_le_lem w a := lt_of_le_of_ne (max_le (hle k) (hle l)) coeff_ne_zero_of_val_lem
  have hk : w (a k) < norm_le_lem w a := lt_of_le_of_lt (le_max_left _ _) hlt
  have hl : w (a l) < norm_le_lem w a := lt_of_le_of_lt (le_max_right _ _) hlt
  have hki : k ≠ i := fun h => by rw [h, hi] at hk; exact lt_irrefl _ hk
  have hkj : k ≠ j := fun h => by rw [h, hj0] at hk; exact lt_irrefl _ hk
  have hli : l ≠ i := fun h => by rw [h, hi] at hl; exact lt_irrefl _ hl
  have hlj : l ≠ j := fun h => by rw [h, hj0] at hl; exact lt_irrefl _ hl
  have h_prod_mem_hyp_4 : ∀ m, m ≠ i → m ≠ j → w (a m) < norm_le_lem w a := by
    intro m hmi h_le_hyp_3750
    have h4 : ∀ i j k l m : Fin 4, k ≠ l → i ≠ j → k ≠ i → k ≠ j → l ≠ i → l ≠ j → m ≠ i →
        m ≠ j → m = k ∨ m = l := by decide
    have : m = k ∨ m = l := h4 i j k l m artin_galois_exists_lem_838 hij hki hkj hli hlj hmi h_le_hyp_3750
    rcases this with rfl | rfl
    · exact hk
    · exact hl
  let s : Fin 4 → K := ![1, -1, -1, 1]
  have hss : ∀ m, s m * s m = 1 := by intro m; fin_cases m <;> simp [s]
  have artin_galois_eq_lem_4258 : ∀ m, w (algebraMap K F (s m)) = 1 := by
    intro m; fin_cases m <;> simp [s]
  let f : Fin 4 → F := fun m => algebraMap K F (s m) * (a m / a i) ^ 8
  have hsum : ∑ m, f m = 0 := by
    have h0 : ∑ m, algebraMap K F (s m) * a m ^ 8 = 0 := by
      simp only [Fin.sum_univ_four, s]
      simp
      linear_combination ha.eq
    have : ∑ m, f m = (∑ m, algebraMap K F (s m) * a m ^ 8) / a i ^ 8 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [f]
      rw [div_pow, mul_div_assoc]
    rw [this, h0, zero_div]
  have h_step_hyp_47216 : w (∑ m ∈ (Finset.univ.erase i).erase j, f m) < 1 := by
    apply Valuation.map_sum_lt _ one_ne_zero
    intro m hm
    have h_le_hyp_3750 := Finset.ne_of_mem_erase hm
    have hmi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
    simp only [f]
    rw [Valuation.map_mul, artin_galois_eq_lem_4258, one_mul, Valuation.map_pow, Valuation.map_div]
    apply pow_lt_one₀ zero_le _ (by norm_num)
    rw [div_lt_one₀ hwi, hi]
    exact h_prod_mem_hyp_4 m hmi h_le_hyp_3750
  have hsplit : f i + (f j + ∑ m ∈ (Finset.univ.erase i).erase j, f m) = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact hsum
  set r := a j / a i with hr
  have hfi : f i = algebraMap K F (s i) := by simp only [f]; rw [div_self hai, one_pow, mul_one]
  have htop : w (r ^ 8 + algebraMap K F (s i * s j)) < 1 := by
    have e : r ^ 8 + algebraMap K F (s i * s j) =
        -(algebraMap K F (s j) * ∑ m ∈ (Finset.univ.erase i).erase j, f m) := by
      have hj2 : algebraMap K F (s j) * algebraMap K F (s j) = 1 := by
        rw [← map_mul, hss, map_one]
      rw [hfi] at hsplit
      simp only [f] at hsplit
      rw [map_mul]
      linear_combination (algebraMap K F (s j)) * hsplit - r ^ 8 * hj2
    rw [e, Valuation.map_neg, Valuation.map_mul, artin_galois_eq_lem_4258, one_mul]
    exact h_step_hyp_47216
  let P : Polynomial K := Polynomial.X ^ 8 + Polynomial.C (s i * s j)
  have hP : P.Monic := Polynomial.monic_X_pow_add_C _ (by norm_num)
  have hPs : P = (P.roots.map fun x => Polynomial.X - Polynomial.C x).prod :=
    (IsAlgClosed.splits P).eq_prod_roots_of_monic hP
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : Polynomial.aeval r P = ((P.roots.map fun x => r - algebraMap K F x)).prod := by
    conv_lhs => rw [hPs]
    rw [map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun x _ => ?_
    simp
  have h_eq_hyp_6872 : Polynomial.aeval r P = r ^ 8 + algebraMap K F (s i * s j) := by simp [P]
  have IsSumExistsPred28 : 1 ≤ w (Polynomial.aeval r P) := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, map_multiset_prod, Multiset.map_map]
    apply Multiset.one_le_prod_map
    intro x _
    exact not_lt.mp (hj x)
  rw [h_eq_hyp_6872] at IsSumExistsPred28
  exact absurd htop (not_lt.mpr IsSumExistsPred28)

theorem combinatorics_graph_eq_lem_1976 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a)
    (q : Fin 3 × Bool) (h_cont_hyp_126 : ConvexMeasureNs1152 S a) :
    ConvexMeasureNs1152 S (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ∧ matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) = 1 := by
  have hζ : S.polynomial_rings_lt_lem_158 (algebraMap K F z) = 1 :=
    combinatorics_graph_eq_lem_438 _ _ (by rw [← map_pow, hz, map_neg, map_one])
  obtain ⟨π, u, hu, hb⟩ : ∃ (π : Equiv.Perm (Fin 4)) (u : Fin 4 → K),
      (∀ k, S.polynomial_rings_lt_lem_158 (algebraMap K F (u k)) = 1) ∧
        ∀ k, complex_analytic_eq_lem_4 a (algebraMap K F z) q k = algebraMap K F (u k) * a (π k) := by
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨1, 1, fun k => by simp, fun k => by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]⟩
    · exact ⟨⟨![2, 3, 0, 1], ![2, 3, 0, 1], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, 1, fun k => by simp,
        fun k => by fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
    · exact ⟨⟨![0, 2, 1, 3], ![0, 2, 1, 3], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, 1, fun k => by simp,
        fun k => by fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]⟩
    · exact ⟨⟨![1, 3, 0, 2], ![2, 0, 3, 1], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, 1, fun k => by simp,
        fun k => by fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
    · exact ⟨⟨![0, 3, 2, 1], ![0, 3, 2, 1], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, ![1, z, 1, z], fun k => by fin_cases k <;> simp [hζ],
        fun k => by fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]⟩
    · exact ⟨⟨![2, 1, 0, 3], ![2, 1, 0, 3], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, ![1, z, 1, z], fun k => by fin_cases k <;> simp [hζ],
        fun k => by fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  refine ⟨combinatorics_graph_prop_lem_422 S a _ π u hu hb h_cont_hyp_126, ?_⟩
  have core_arithmetic_eq_lem_15176 : ∀ k, S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q k) = S.polynomial_rings_lt_lem_158 (a (π k)) := fun k => by
    rw [hb, map_mul, hu, one_mul]
  have hN : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    intro h
    have := Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (a i)) (Finset.mem_univ 0)
    change S.polynomial_rings_lt_lem_158 (a 0) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a at this
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact ha.ne 0 this
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  simp only [core_arithmetic_eq_lem_15176]
  rw [combinatorics_graph_eq_lem_4582 _ _ _ π core_arithmetic_eq_lem_15176,
    combinatorics_graph_eq_lem_4018 S a ha h_cont_hyp_126 _ _ (π.injective.ne (by decide)),
    combinatorics_graph_eq_lem_4018 S a ha h_cont_hyp_126 _ _ (π.injective.ne (by decide)), min_self, div_self hN]

theorem combinatorics_graph_eq_lem_906 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    norm_le_lem w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem combinatorics_graph_eq_lem_4080 {F : Type} [Field F] (w : Valuation F Γ) (g h : F) (M : Γ)
    (hM : max (w g) (w h) = M) (hlt : w (g ^ 8 - h ^ 8) < M ^ 8) : w g = w h := by
  by_contra coeff_ne_zero_of_val_lem
  rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h1 | h1
  · have h_dvd_hyp_98 : w (g ^ 8) < w (h ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h1 zero_le (by norm_num)
    rw [w.map_sub_eq_of_lt_right h_dvd_hyp_98, map_pow, ← hM, max_eq_right h1.le] at hlt
    exact lt_irrefl _ hlt
  · have h_dvd_hyp_98 : w (h ^ 8) < w (g ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h1 zero_le (by norm_num)
    rw [w.map_sub_eq_of_lt_left h_dvd_hyp_98, map_pow, ← hM, max_eq_left h1.le] at hlt
    exact lt_irrefl _ hlt

theorem combinatorics_graph_le_lem_200 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (b : Fin 4 → F) (X L : Γ) (hb : CoreArithmeticOneNs D b) (hF : Flat S b X) (hS : IsArtinGaloisExistsPred454 S b L)
    (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b < 1) (hN : ¬ MatrixLinearExpansionNs S.polynomial_rings_lt_lem_158 b) (hX : X = S.polynomial_rings_lt_lem_158 2 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b ^ 4 * L ^ 2) :
    S.polynomial_rings_lt_lem_158 (b 0) = S.polynomial_rings_lt_lem_158 (b 1) ∧ S.polynomial_rings_lt_lem_158 (b 2) = norm_le_lem S.polynomial_rings_lt_lem_158 b ∧ S.polynomial_rings_lt_lem_158 (b 3) = norm_le_lem S.polynomial_rings_lt_lem_158 b ∧
      S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b ^ 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b * norm_le_lem S.polynomial_rings_lt_lem_158 b ^ 2 := by
  have hA := combinatorics_graph_eq_lem_906 S.polynomial_rings_lt_lem_158 b
  have coeff_ne_zero_of_val_lem : ∀ i, S.polynomial_rings_lt_lem_158 (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hb.ne i)
  have h_ne_zero_hyp_1368 : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 b :=
    lt_of_lt_of_le (zero_lt_iff.2 (coeff_ne_zero_of_val_lem 0)) (by rw [hA]; exact le_max_of_le_left (le_max_left _ _))
  have prop_fld_1538 : 0 < max (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1)) :=
    lt_of_lt_of_le (zero_lt_iff.2 (coeff_ne_zero_of_val_lem 0)) (le_max_left _ _)
  have h_step_hyp_54680 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b = max (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1)) / norm_le_lem S.polynomial_rings_lt_lem_158 b := rfl
  have h_mem_hyp_444 : max (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1)) < norm_le_lem S.polynomial_rings_lt_lem_158 b := by
    have h := hem
    rwa [h_step_hyp_54680, div_lt_iff₀ h_ne_zero_hyp_1368, one_mul] at h
  have h_le_hyp_7634 : max (S.polynomial_rings_lt_lem_158 (b 2)) (S.polynomial_rings_lt_lem_158 (b 3)) = norm_le_lem S.polynomial_rings_lt_lem_158 b := by
    rcases le_max_iff.1 (le_of_eq hA) with h | h
    · exact absurd h (not_le.2 h_mem_hyp_444)
    · exact le_antisymm (by rw [hA]; exact le_max_right _ _) h
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 b = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [h_le_hyp_7634, min_eq_left h_mem_hyp_444.le, h_step_hyp_54680]
  have he0 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b ≠ 0 := div_ne_zero prop_fld_1538.ne' h_ne_zero_hyp_1368.ne'
  have h_step_hyp_25252 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (hb.core_arithmetic_exists_lem_1016 0 1 (by decide))
  have h_lt_hyp_838 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b ≠ 0 := by
    unfold tensor_liouville_eq_lem
    refine div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h_step_hyp_25252) ?_)) (pow_ne_zero _ h_ne_zero_hyp_1368.ne')
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
      (Finset.mem_univ (0, 1))
  have hp : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b = L * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b := by
    have h := hS.1
    unfold sumDef_20 at h
    rw [mvpoly_poly_supp_mem_lem_114] at h
    exact (div_eq_iff he0).1 h
  have hXe : X = S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) ^ 2 := by
    rw [hX, hp]
    simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  have h4 : S.polynomial_rings_lt_lem_158 4 = S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 2 := by
    rw [← map_mul]
    norm_num
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  obtain ⟨-, -, ⟨⟨s, h_step_hyp_31214, hz2, h_le_hyp_13008⟩, -⟩, -⟩ := hF
  cases s with
  | true =>
    exfalso
    have hac : core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 b) = b := by
      funext i
      fin_cases i <;> rfl
    have h_step_hyp_32266 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 b) = 1 := by
      unfold IsCoreArithmeticEqPred
      have h_step_hyp_54776 : norm_le_lem S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 b) = norm_le_lem S.polynomial_rings_lt_lem_158 b := by
        rw [combinatorics_graph_eq_lem_906, hA]
        simp [core_arithmetic_prop_lem_170, max_comm]
      rw [h_step_hyp_54776]
      simp only [core_arithmetic_prop_lem_170]
      simp [h_le_hyp_7634, h_ne_zero_hyp_1368.ne']
    unfold fourCycleEndpoints CombinatoricsGraphNs72 at h_step_hyp_31214
    simp only [ite_true, h_step_hyp_32266, lt_irrefl, ite_false] at h_step_hyp_31214
    rw [hac] at h_step_hyp_31214
    exact absurd h_step_hyp_31214.1 (ne_of_lt hem)
  | false =>
    have finrank_le_lem_260 : fourCycleEndpoints false b = b := rfl
    rw [finrank_le_lem_260] at h_step_hyp_31214 hz2 h_le_hyp_13008
    have hbe : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 b) ≤ max (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1)) ^ 8 := by
      unfold artinGaloisDef_44
      refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_pow] <;>
        exact pow_le_pow_left₀ zero_le (by simp) 8
    have hQ : 0 < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b ^ 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b ^ 4 :=
      zero_lt_iff.2 (mul_ne_zero (pow_ne_zero _ h_lt_hyp_838) (pow_ne_zero _ he0))
    have hnb : absDef S.polynomial_rings_lt_lem_158 b ≠ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b ^ 8 := by
      intro h
      have hmax : max (absDef S.polynomial_rings_lt_lem_158 b) (S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b ^ 8) = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b ^ 8 := by
        rw [h]
        refine max_eq_left (mul_le_of_le_one_left zero_le ?_)
        rw [h4]
        exact mul_le_one' core_arithmetic_exists_lem_718.le core_arithmetic_exists_lem_718.le
      have hpos : coreArithmeticDef D S.polynomial_rings_lt_lem_158 b = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b ^ 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b ^ 4 := by
        unfold coreArithmeticDef
        rw [hmax, h, div_eq_iff (mul_ne_zero (pow_ne_zero _ he0) (pow_ne_zero _ he0))]
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
      have hle : coreArithmeticDef D S.polynomial_rings_lt_lem_158 b ≤ X ^ 2 := by
        rw [← hz2]
        unfold IsCoreArithmeticLtPred20
        exact le_max_of_le_left (le_max_right _ _)
      have hX2 : X ^ 2 = S.polynomial_rings_lt_lem_158 2 * (S.polynomial_rings_lt_lem_158 2 * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b ^ 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b ^ 4)) := by
        rw [hXe]
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
      rw [hpos, hX2] at hle
      have h1 := mul_lt_of_lt_one_left hQ core_arithmetic_exists_lem_718
      have h2 := mul_le_of_le_one_left (zero_le (a := S.polynomial_rings_lt_lem_158 2 * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b ^ 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b ^ 4)))
        core_arithmetic_exists_lem_718.le
      exact absurd (hle.trans h2) (not_le.2 h1)
    have hlt : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 b) < max (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1)) ^ 8 := by
      refine lt_of_le_of_ne hbe fun h => hnb ?_
      unfold absDef
      rw [h, h_step_hyp_54680, div_pow]
    have matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (b 0) = S.polynomial_rings_lt_lem_158 (b 1) := combinatorics_graph_eq_lem_4080 S.polynomial_rings_lt_lem_158 (b 0) (b 1) _ rfl hlt
    have h_step_hyp_1680 : artinGaloisDef_44 b = b 2 ^ 8 - b 3 ^ 8 := by
      unfold artinGaloisDef_44
      linear_combination hb.eq
    have h_step_hyp_52230 : S.polynomial_rings_lt_lem_158 (b 2 ^ 8 - b 3 ^ 8) < norm_le_lem S.polynomial_rings_lt_lem_158 b ^ 8 := by
      rw [← h_step_hyp_1680]
      exact hlt.trans (pow_lt_pow_left₀ h_mem_hyp_444 zero_le (by norm_num))
    have h23 : S.polynomial_rings_lt_lem_158 (b 2) = S.polynomial_rings_lt_lem_158 (b 3) := combinatorics_graph_eq_lem_4080 S.polynomial_rings_lt_lem_158 (b 2) (b 3) _ h_le_hyp_7634 h_step_hyp_52230
    have h2 : S.polynomial_rings_lt_lem_158 (b 2) = norm_le_lem S.polynomial_rings_lt_lem_158 b := by rw [← h_le_hyp_7634, ← h23, max_self]
    refine ⟨matrix_linear_le_lem_662, h2, h23 ▸ h2, ?_⟩
    have h_le_hyp_10186 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b ≤ S.polynomial_rings_lt_lem_158 2 * X := by
      unfold IsCoreArithmeticLePred184 at h_le_hyp_13008
      split_ifs at h_le_hyp_13008 with hc
      · exact h_le_hyp_13008
      · exact absurd (by rw [hz2, hXe]) hc
    have hnn : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 b ≤ S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b ^ 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b := by
      refine le_of_mul_le_mul_right (h_le_hyp_10186.trans (le_of_eq ?_)) (zero_lt_iff.2 h_lt_hyp_838)
      rw [hXe, h4]
      simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
    have hA2 : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 b ^ 2 := pow_pos h_ne_zero_hyp_1368 2
    have matrix_linear_eq_lem_8968 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 b * norm_le_lem S.polynomial_rings_lt_lem_158 b ^ 2 := by
      rw [← div_le_iff₀ hA2]
      exact div_le_div_of_nonneg_right (le_max_left _ _) zero_le
    exact matrix_linear_eq_lem_8968.trans (mul_le_mul_of_nonneg_right hnn zero_le)

theorem combinatorics_graph_le_lem_620 {F : Type} [Field F] (w : Valuation F Γ) {c x y : F} {B : Γ}
    (hc : c ≠ 0) (hxy : c * x = y) (hy : w y ≤ w c * B) : w x ≤ B := by
  have hc0 : 0 < w c := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc)
  rw [← hxy, map_mul] at hy
  exact (mul_le_mul_iff_right₀ hc0).1 hy

theorem combinatorics_graph_ne_zero_lem_174 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (8 : F) ≠ 0 := by
  have := (algebraMap K F).injective.ne (show (8 : K) ≠ 0 by norm_num)
  rwa [map_ofNat, map_zero] at this

theorem combinatorics_graph_eq_lem_5682 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : CoreArithmeticOneNs D b) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h := congrArg D hb.eq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  apply mul_left_cancel₀ (combinatorics_graph_ne_zero_lem_174 (K := K) (F := F))
  linear_combination h

theorem combinatorics_graph_eq_lem_1906 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : CoreArithmeticOneNs D b) (κ : K) :
    D (artinGaloisDef_44 b / b 3 ^ 8) / (artinGaloisDef_44 b / b 3 ^ 8) - algebraMap K F (8 * κ) =
      8 * (lam D b - algebraMap K F κ) - 8 * (b 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 / (b 1 * artinGaloisDef_44 b)) := by
  have coeff_ne_zero_of_val_lem := hb.ne
  have hbe : artinGaloisDef_44 b ≠ 0 := sub_ne_zero.2 hb.off.1
  have hD : D (artinGaloisDef_44 b) = 8 * b 0 ^ 7 * D (b 0) - 8 * b 1 ^ 7 * D (b 1) := by
    simp only [artinGaloisDef_44, map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have val_fld_3162 : D (b 3 ^ 8) = 8 * b 3 ^ 7 * D (b 3) := by
    simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have h0 := coeff_ne_zero_of_val_lem 0
  have h1 := coeff_ne_zero_of_val_lem 1
  have h3 := coeff_ne_zero_of_val_lem 3
  rw [Derivation.leibniz_div, hD, val_fld_3162, map_mul, map_ofNat]
  simp only [smul_eq_mul, lam, mvpoly_poly_coeff_ne_zero_lem]
  field_simp
  unfold artinGaloisDef_44
  ring

theorem combinatorics_graph_prop_lem_1332 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (b : Fin 4 → F) (L : Γ) (hb : CoreArithmeticOneNs D b) (hS : IsArtinGaloisExistsPred454 S b L) (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b < 1)
    (hN : ¬ MatrixLinearExpansionNs S.polynomial_rings_lt_lem_158 b) (matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (b 0) = S.polynomial_rings_lt_lem_158 (b 1)) (h2 : S.polynomial_rings_lt_lem_158 (b 2) = norm_le_lem S.polynomial_rings_lt_lem_158 b)
    (h3 : S.polynomial_rings_lt_lem_158 (b 3) = norm_le_lem S.polynomial_rings_lt_lem_158 b)
    (hp : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b ^ 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b * norm_le_lem S.polynomial_rings_lt_lem_158 b ^ 2) :
    ∃ κ : K, S.polynomial_rings_lt_lem_158 (lam D b - algebraMap K F κ) < S.polynomial_rings_lt_lem_158 (algebraMap K F κ) ∧
      S.polynomial_rings_lt_lem_158 (D (artinGaloisDef_44 b / b 3 ^ 8) / (artinGaloisDef_44 b / b 3 ^ 8) - algebraMap K F (8 * κ)) <
        S.polynomial_rings_lt_lem_158 (algebraMap K F (8 * κ)) := by
  obtain ⟨κ, hκ⟩ := hS.2.2 matrix_linear_le_lem_662 (h2.trans h3.symm)
  refine ⟨κ, hκ, ?_⟩
  have coeff_ne_zero_of_val_lem := hb.ne
  have hbe : artinGaloisDef_44 b ≠ 0 := sub_ne_zero.2 hb.off.1
  have hpos : ∀ i, 0 < S.polynomial_rings_lt_lem_158 (b i) := fun i => zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem i))
  have hlk : S.polynomial_rings_lt_lem_158 (lam D b) = S.polynomial_rings_lt_lem_158 (algebraMap K F κ) := Valuation.map_eq_of_sub_lt _ hκ
  have h_lt_hyp_1132 : 0 < S.polynomial_rings_lt_lem_158 (algebraMap K F κ) := lt_of_le_of_lt zero_le hκ
  set w := S.polynomial_rings_lt_lem_158 with hw
  set N := norm_le_lem w b with h_step_hyp_57466
  set m := w (b 0) with h_step_hyp_22828
  set E := tensor_liouville_eq_lem D w b with h_step_hyp_46612
  set T := max (w (lam D b)) E with h_step_hyp_60652
  have val_fld_4070 : 0 < N := h2 ▸ hpos 2
  have hm0 : 0 < m := hpos 0
  have h_step_hyp_47662 : IsCoreArithmeticEqPred w b = m / N := by
    unfold IsCoreArithmeticEqPred
    rw [← matrix_linear_le_lem_662, max_self]
  have hmN : m < N := by
    have := hem
    rwa [h_step_hyp_47662, div_lt_one₀ val_fld_4070] at this
  have h_eq_hyp_6362 : m ≤ N := hmN.le
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w b = m / N := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [← matrix_linear_le_lem_662, max_self, h2, h3, max_self, min_eq_left h_eq_hyp_6362]
  have hnb : w 4 * m ^ 8 ≤ w (artinGaloisDef_44 b) := by
    simp only [MatrixLinearExpansionNs, absDef, not_lt] at hN
    rw [mvpoly_poly_supp_mem_lem_114, div_pow, le_div_iff₀ (pow_pos val_fld_4070 8), mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 8 val_fld_4070.ne')] at hN
    exact hN
  have h_step_hyp_54066 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ w 4 * m ^ 2 * E := by
    refine hp.trans (le_of_eq ?_)
    rw [h_step_hyp_47662, div_pow, div_eq_mul_inv]
    calc w 4 * (m ^ 2 * (N ^ 2)⁻¹) * E * N ^ 2 = w 4 * m ^ 2 * E * ((N ^ 2)⁻¹ * N ^ 2) := by
          ac_rfl
      _ = w 4 * m ^ 2 * E := by rw [inv_mul_cancel₀ (pow_ne_zero 2 val_fld_4070.ne'), mul_one]
  have h_step_hyp_21354 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    exact mul_le_one' S.small.le S.small.le
  have h_norm_hyp_30 : w (lam D b) ≤ T := le_max_left _ _
  have h_le_hyp_7238 : E ≤ T := le_max_right _ _
  have h_step_hyp_54530 : w (artinGaloisDef_44 b) ≤ m ^ 8 := by
    unfold artinGaloisDef_44
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_pow]
    · rw [map_pow, ← matrix_linear_le_lem_662]
  have h_step_hyp_13572 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ m * N * T := by
    refine h_step_hyp_54066.trans ?_
    calc w 4 * m ^ 2 * E ≤ 1 * (m * N) * T := by
          rw [sq]
          gcongr
      _ = m * N * T := by rw [one_mul]
  have h_step_hyp_41330 : N * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ m * (m * N * T) := by
    calc N * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ N * (w 4 * m ^ 2 * E) := mul_le_mul_right h_step_hyp_54066 _
      _ = w 4 * (m * (m * N * E)) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ 1 * (m * (m * N * T)) := by gcongr
      _ = m * (m * N * T) := one_mul _
  have h_step_hyp_27858 : w (mvpoly_poly_coeff_ne_zero_lem D b 3 1) ≤ m * N * T := by
    have e : mvpoly_poly_coeff_ne_zero_lem D b 3 1 = lam D b * (b 1 * b 3) := by
      unfold lam
      field_simp [coeff_ne_zero_of_val_lem 1, coeff_ne_zero_of_val_lem 3]
    rw [e, map_mul, map_mul, ← matrix_linear_le_lem_662, h3]
    exact (mul_comm _ _).trans_le (mul_le_mul_right h_norm_hyp_30 _)
  have h_step_hyp_34294 : w (mvpoly_poly_coeff_ne_zero_lem D b 3 0) ≤ m * N * T := by
    refine combinatorics_graph_le_lem_620 w (coeff_ne_zero_of_val_lem 1)
      (show b 1 * mvpoly_poly_coeff_ne_zero_lem D b 3 0 = b 0 * mvpoly_poly_coeff_ne_zero_lem D b 3 1 - b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 by unfold mvpoly_poly_coeff_ne_zero_lem; ring) ?_
    rw [← matrix_linear_le_lem_662]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul]
      exact mul_le_mul_right h_step_hyp_27858 _
    · rw [map_mul, h3]
      exact h_step_hyp_41330
  have h_step_hyp_38274 : w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) ≤ m * N * T := by
    have hd := combinatorics_graph_eq_lem_5682 D b hb
    refine combinatorics_graph_le_lem_620 w (c := b 0 * b 1 * b 2 ^ 8)
      (by simp [coeff_ne_zero_of_val_lem 0, coeff_ne_zero_of_val_lem 1, coeff_ne_zero_of_val_lem 2])
      (show b 0 * b 1 * b 2 ^ 8 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 =
        b 0 ^ 8 * b 2 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 - artinGaloisDef_44 b * b 0 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 3 1 by
        unfold mvpoly_poly_coeff_ne_zero_lem artinGaloisDef_44
        linear_combination (b 0 * b 1 * b 2 * b 3) * hd - (b 0 * b 1 * b 2 * D (b 3)) * hb.eq) ?_
    have hc : w (b 0 * b 1 * b 2 ^ 8) = m * m * N ^ 8 := by
      rw [map_mul, map_mul, map_pow, ← matrix_linear_le_lem_662, h2]
    rw [hc]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, map_mul, map_mul, map_pow, h2, h3]
      calc m ^ 8 * N * N * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ m ^ 8 * N * N * (w 4 * m ^ 2 * E) :=
            mul_le_mul_right h_step_hyp_54066 _
        _ = w 4 * ((m ^ 3 * N ^ 2 * E) * m ^ 7) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ 1 * ((m ^ 3 * N ^ 2 * T) * N ^ 7) := by gcongr
        _ = m * m * N ^ 8 * (m * N * T) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
    · rw [map_mul, map_mul, map_mul, h2]
      calc w (artinGaloisDef_44 b) * m * N * w (mvpoly_poly_coeff_ne_zero_lem D b 3 1) ≤ m ^ 8 * m * N * (m * N * T) := by gcongr
        _ = (m ^ 3 * N ^ 2 * T) * m ^ 7 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ (m ^ 3 * N ^ 2 * T) * N ^ 7 := by gcongr
        _ = m * m * N ^ 8 * (m * N * T) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
  have h_step_hyp_4518 : w (mvpoly_poly_coeff_ne_zero_lem D b 2 1) ≤ m * N * T := by
    refine combinatorics_graph_le_lem_620 w (coeff_ne_zero_of_val_lem 3)
      (show b 3 * mvpoly_poly_coeff_ne_zero_lem D b 2 1 = b 2 * mvpoly_poly_coeff_ne_zero_lem D b 3 1 + b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 by unfold mvpoly_poly_coeff_ne_zero_lem; ring) ?_
    rw [h3]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, h2]
      exact mul_le_mul_right h_step_hyp_27858 _
    · rw [map_mul, ← matrix_linear_le_lem_662]
      exact mul_le_mul' h_eq_hyp_6362 h_step_hyp_38274
  have h_step_hyp_62522 : w (mvpoly_poly_coeff_ne_zero_lem D b 2 0) ≤ m * N * T := by
    refine combinatorics_graph_le_lem_620 w (coeff_ne_zero_of_val_lem 1)
      (show b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 0 = b 0 * mvpoly_poly_coeff_ne_zero_lem D b 2 1 - b 2 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 by unfold mvpoly_poly_coeff_ne_zero_lem; ring) ?_
    rw [← matrix_linear_le_lem_662]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul]
      exact mul_le_mul_right h_step_hyp_4518 _
    · rw [map_mul, h2]
      exact h_step_hyp_41330
  have hsym : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) = w (mvpoly_poly_coeff_ne_zero_lem D b j i) := by
    intro i j
    rw [show mvpoly_poly_coeff_ne_zero_lem D b i j = -mvpoly_poly_coeff_ne_zero_lem D b j i by unfold mvpoly_poly_coeff_ne_zero_lem; ring, Valuation.map_neg]
  have core_arithmetic_eq_lem_7230 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ m * N * T := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact h_step_hyp_13572 | exact h_step_hyp_27858 | exact h_step_hyp_34294 | exact h_step_hyp_38274 | exact h_step_hyp_4518 | exact h_step_hyp_62522
      | exact (hsym _ _).trans_le h_step_hyp_13572 | exact (hsym _ _).trans_le h_step_hyp_27858
      | exact (hsym _ _).trans_le h_step_hyp_34294 | exact (hsym _ _).trans_le h_step_hyp_38274
      | exact (hsym _ _).trans_le h_step_hyp_4518 | exact (hsym _ _).trans_le h_step_hyp_62522
      | simp [mvpoly_poly_coeff_ne_zero_lem]
  have h_step_hyp_4898 : E < w (lam D b) := by
    have hs : E * N ^ 2 ≤ m * N * T := by
      rw [h_step_hyp_46612]
      unfold tensor_liouville_eq_lem
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070.ne')]
      exact Finset.sup_le fun q _ => core_arithmetic_eq_lem_7230 q.1 q.2
    by_contra hc
    push Not at hc
    have h_step_hyp_4904 : 0 < E := lt_of_lt_of_le (hlk ▸ h_lt_hyp_1132) hc
    rw [h_step_hyp_60652, max_eq_right hc] at hs
    have h' : (E * N) * N ≤ (E * N) * m := by
      calc (E * N) * N = E * N ^ 2 := by rw [sq, mul_assoc]
        _ ≤ m * N * E := hs
        _ = (E * N) * m := by ac_rfl
    exact absurd ((mul_le_mul_iff_right₀ (mul_pos h_step_hyp_4904 val_fld_4070)).1 h') (not_le.2 hmN)
  have hX : w (b 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 / (b 1 * artinGaloisDef_44 b)) ≤ E := by
    refine combinatorics_graph_le_lem_620 w (mul_ne_zero (coeff_ne_zero_of_val_lem 1) hbe)
      (show b 1 * artinGaloisDef_44 b * (b 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 / (b 1 * artinGaloisDef_44 b)) = b 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 by
        field_simp [coeff_ne_zero_of_val_lem 1, hbe]) ?_
    rw [map_mul, map_mul, map_pow, ← matrix_linear_le_lem_662]
    calc m ^ 7 * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ m ^ 7 * (w 4 * m ^ 2 * E) := mul_le_mul_right h_step_hyp_54066 _
      _ = m * (w 4 * m ^ 8) * E := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ m * w (artinGaloisDef_44 b) * E := by gcongr
  have h_step_hyp_35968 : 0 < w 8 := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (combinatorics_graph_ne_zero_lem_174 (K := K)))
  rw [combinatorics_graph_eq_lem_1906 D b hb κ, map_mul, map_ofNat]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_left hκ h_step_hyp_35968
  · rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_left (hX.trans_lt (h_step_hyp_4898.trans_eq hlk)) h_step_hyp_35968

theorem combinatorics_graph_eq_lem_3940 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    IsPolynomialRingsIffPred48 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [IsPolynomialRingsIffPred48]

theorem combinatorics_graph_eq_lem_5232 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    matrixLinearDef_900 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [matrixLinearDef_900]

theorem combinatorics_graph_eq_lem_550 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    IsPolynomialRingsIffPred48 (γ * γ') = IsPolynomialRingsIffPred48 γ + IsPolynomialRingsIffPred48 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul, combinatorics_graph_eq_lem_3940, combinatorics_graph_eq_lem_3940, combinatorics_graph_eq_lem_3940,
    toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem abs_eq_lem_970 (γ : Γ) : IsPolynomialRingsIffPred48 γ⁻¹ = -IsPolynomialRingsIffPred48 γ := by
  rcases eq_or_ne γ 0 with rfl | h
  · simp [IsPolynomialRingsIffPred48]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [← WithZero.coe_inv, combinatorics_graph_eq_lem_3940, combinatorics_graph_eq_lem_3940, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem combinatorics_graph_eq_lem_2764 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    IsPolynomialRingsIffPred48 (γ / γ') = IsPolynomialRingsIffPred48 γ - IsPolynomialRingsIffPred48 γ' := by
  rw [div_eq_mul_inv, combinatorics_graph_eq_lem_550 h (inv_ne_zero h'), abs_eq_lem_970,
    sub_eq_add_neg]

theorem abs_ne_zero_lem_252 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (γ ^ n) = n * IsPolynomialRingsIffPred48 γ := by
  induction n with
  | zero => rw [pow_zero, ← WithZero.coe_one, combinatorics_graph_eq_lem_3940]; simp
  | succ n ih =>
    rw [pow_succ, combinatorics_graph_eq_lem_550 (pow_ne_zero _ h) h, ih]
    push_cast
    ring

theorem combinatorics_graph_lt_lem_190 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ < matrixLinearDef_900 γ') :
    γ < γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [combinatorics_graph_eq_lem_5232, combinatorics_graph_eq_lem_5232] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
  exact (Prod.Lex.toLex_lt_toLex (x := ofLex (Multiplicative.toAdd x))
    (y := ofLex (Multiplicative.toAdd y))).mpr (Or.inl hl)

theorem combinatorics_graph_lt_lem_482 {γ γ' : Γ} (h : γ ≠ 0) (hlt : γ < γ') (ho : IsPolynomialRingsIffPred48 γ = IsPolynomialRingsIffPred48 γ') :
    matrixLinearDef_900 γ < matrixLinearDef_900 γ' := by
  have h' : γ' ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [combinatorics_graph_eq_lem_3940, combinatorics_graph_eq_lem_3940, neg_inj] at ho
  rw [combinatorics_graph_eq_lem_5232, combinatorics_graph_eq_lem_5232]
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt] at hlt
  rcases (Prod.Lex.toLex_lt_toLex (x := ofLex (Multiplicative.toAdd x))
    (y := ofLex (Multiplicative.toAdd y))).mp hlt with hlt | ⟨-, hlt⟩
  · exact hlt
  · exact absurd ho hlt.ne

theorem combinatorics_graph_lt_lem_64 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {g h : F} (hgh : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact not_lt_zero hgh
  have h_step_hyp_18508 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero]
    exact zero_lt_iff.mpr h_step_hyp_18508
  have h_step_hyp_20044 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  apply combinatorics_graph_lt_lem_190 h_step_hyp_20044 h_step_hyp_18508
  rw [S.size, S.size]
  exact combinatorics_graph_lt_lem_482 ((Valuation.ne_zero_iff _).mpr hg) hgh (by rw [S.prop_fld_810, S.prop_fld_810])


theorem combinatorics_graph_prop_lem_1306 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (b : Fin 4 → F) (X : Γ) (d : S.Dir) (κ : K) (hb : CoreArithmeticOneNs D b) (hX : IsPolynomialRingsIffPred48 X = 0)
    (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b < 1) (h23 : S.polynomial_rings_lt_lem_158 (b 2) = S.polynomial_rings_lt_lem_158 (b 3))
    (hl : S.polynomial_rings_lt_lem_158 (lam D b - algebraMap K F κ) < S.polynomial_rings_lt_lem_158 (algebraMap K F κ))
    (hg : S.polynomial_rings_lt_lem_158 (D (artinGaloisDef_44 b / b 3 ^ 8) / (artinGaloisDef_44 b / b 3 ^ 8) - algebraMap K F (8 * κ)) <
      S.polynomial_rings_lt_lem_158 (algebraMap K F (8 * κ)))
    (hres : TensorRestricts S d) (hd : S.w d (card_iff_lem_12 D b) = X ∨ IsPolynomialRingsIffPred48 (absDef (S.w d) b) = 0) : False := by
  have hcz : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have coeff_ne_zero_of_val_lem := hb.ne
  obtain ⟨c, -, hc⟩ := hres
  have h_step_hyp_14068 : b 1 / b 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have h_le_hyp_4588 : artinGaloisDef_44 b ≠ 0 := sub_ne_zero.mpr hb.off.1
  have h_ne_zero_hyp_1506 : artinGaloisDef_44 b / b 3 ^ 8 ≠ 0 := div_ne_zero h_le_hyp_4588 (pow_ne_zero _ (coeff_ne_zero_of_val_lem 3))
  have h_eq_hyp_8736 : D (b 1 / b 3) / (b 1 / b 3) = lam D b := by
    simp only [lam, mvpoly_poly_coeff_ne_zero_lem, Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have hκ : S.polynomial_rings_lt_lem_158 (algebraMap K F κ) ≠ 0 := (lt_of_le_of_lt zero_le hl).ne'
  have h_dvd_hyp_98 : S.polynomial_rings_lt_lem_158 (algebraMap K F (8 * κ)) = S.polynomial_rings_lt_lem_158 4 * S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (algebraMap K F κ) := by
    rw [map_mul, map_ofNat, show (8 : F) = 4 * 2 by norm_num, Valuation.map_mul,
      Valuation.map_mul]
  have h4 : S.polynomial_rings_lt_lem_158 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have h_step_hyp_26484 : S.polynomial_rings_lt_lem_158 (algebraMap K F (8 * κ)) ≠ 0 := by
    rw [h_dvd_hyp_98]
    exact mul_ne_zero (mul_ne_zero h4 ((Valuation.ne_zero_iff _).mpr two_ne_zero)) hκ
  have hm := (hc (b 1 / b 3) h_step_hyp_14068).2 κ (by rw [h_eq_hyp_8736]; exact hl)
  have hG := (hc (artinGaloisDef_44 b / b 3 ^ 8) h_ne_zero_hyp_1506).2 (8 * κ) hg
  rcases hd with hd | hd
  · have h_diff_hyp_84 := combinatorics_graph_lt_lem_64 S d hl
    have val_fld_4140 : S.w d (lam D b) = S.w d (algebraMap K F κ) := by
      have e := Valuation.map_add_eq_of_lt_left (S.w d) h_diff_hyp_84
      rwa [add_sub_cancel] at e
    have h_le_hyp_11608 : lam D b ≠ 0 := by
      intro h0
      rw [h0, zero_sub, Valuation.map_neg] at hl
      exact lt_irrefl _ hl
    have h_step_hyp_43854 : IsPolynomialRingsIffPred48 (S.w d 2) = 0 := by
      have e := S.const d 2
      rwa [map_ofNat] at e
    have deriv_sum_eq_of_diff_lem_2 : card_iff_lem_12 D b = lam D b ^ 2 * (artinGaloisDef_44 b / b 3 ^ 8) / (2 * (b 1 / b 3) ^ 4) := by
      have := coeff_ne_zero_of_val_lem 1
      have := coeff_ne_zero_of_val_lem 3
      unfold card_iff_lem_12
      field_simp
    have nz : ∀ g : F, g ≠ 0 → S.w d g ≠ 0 := fun g hg => (Valuation.ne_zero_iff _).mpr hg
    have matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 (S.w d (card_iff_lem_12 D b)) = 2 * IsPolynomialRingsIffPred48 (S.w d (lam D b)) + IsPolynomialRingsIffPred48 (S.w d (artinGaloisDef_44 b / b 3 ^ 8)) -
        (IsPolynomialRingsIffPred48 (S.w d 2) + 4 * IsPolynomialRingsIffPred48 (S.w d (b 1 / b 3))) := by
      rw [deriv_sum_eq_of_diff_lem_2, map_div₀, map_mul, map_mul, map_pow, map_pow,
        combinatorics_graph_eq_lem_2764 (mul_ne_zero (pow_ne_zero _ (nz _ h_le_hyp_11608)) (nz _ h_ne_zero_hyp_1506))
          (mul_ne_zero (nz _ two_ne_zero) (pow_ne_zero _ (nz _ h_step_hyp_14068))),
        combinatorics_graph_eq_lem_550 (pow_ne_zero _ (nz _ h_le_hyp_11608)) (nz _ h_ne_zero_hyp_1506),
        combinatorics_graph_eq_lem_550 (nz _ two_ne_zero) (pow_ne_zero _ (nz _ h_step_hyp_14068)),
        abs_ne_zero_lem_252 (nz _ h_le_hyp_11608), abs_ne_zero_lem_252 (nz _ h_step_hyp_14068)]
      push_cast
      ring
    rw [hd, hX, val_fld_4140, S.const d κ, h_step_hyp_43854] at matrix_linear_eq_lem_1488
    have h_ne_zero_hyp_72 : IsPolynomialRingsIffPred48 (S.w d (artinGaloisDef_44 b / b 3 ^ 8)) = 4 * IsPolynomialRingsIffPred48 (S.w d (b 1 / b 3)) := by linarith
    rw [h_ne_zero_hyp_72, h_dvd_hyp_98] at hG
    push_cast at hG
    rw [mul_assoc, Valuation.map_mul, hm] at hG
    rw [mul_right_comm (S.polynomial_rings_lt_lem_158 4)] at hG
    have h2 : S.polynomial_rings_lt_lem_158 2 = 1 :=
      mul_left_cancel₀ (mul_ne_zero h4 hκ) (hG.symm.trans (mul_one _).symm)
    have hs := S.small
    rw [Nat.cast_ofNat, h2] at hs
    exact lt_irrefl _ hs
  · have hpos : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 b := lt_of_lt_of_le
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem 3)))
      (Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (b i)) (Finset.mem_univ 3))
    have h_step_hyp_8160 : max (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1)) < norm_le_lem S.polynomial_rings_lt_lem_158 b := by
      have e := hem
      unfold IsCoreArithmeticEqPred at e
      rwa [div_lt_one₀ hpos] at e
    have h_ne_zero_hyp_894 : norm_le_lem S.polynomial_rings_lt_lem_158 b = S.polynomial_rings_lt_lem_158 (b 3) := by
      obtain ⟨i, -, hi⟩ :=
        Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => S.polynomial_rings_lt_lem_158 (b i)
      have hi' : norm_le_lem S.polynomial_rings_lt_lem_158 b = S.polynomial_rings_lt_lem_158 (b i) := hi
      fin_cases i
      · exact absurd hi' (ne_of_gt (lt_of_le_of_lt (le_max_left _ _) h_step_hyp_8160))
      · exact absurd hi' (ne_of_gt (lt_of_le_of_lt (le_max_right _ _) h_step_hyp_8160))
      · exact hi'.trans h23
      · exact hi'
    rw [h_ne_zero_hyp_894] at h_step_hyp_8160
    have h0 : S.polynomial_rings_lt_lem_158 (b 0) < S.polynomial_rings_lt_lem_158 (b 3) := lt_of_le_of_lt (le_max_left _ _) h_step_hyp_8160
    have h1 : S.polynomial_rings_lt_lem_158 (b 1) < S.polynomial_rings_lt_lem_158 (b 3) := lt_of_le_of_lt (le_max_right _ _) h_step_hyp_8160
    have hbe : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 b) < S.polynomial_rings_lt_lem_158 (b 3 ^ 8) := by
      unfold artinGaloisDef_44
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h0 zero_le (by norm_num)
      · rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h1 zero_le (by norm_num)
    have h_eq_hyp_5678 := combinatorics_graph_lt_lem_64 S d hbe
    have h_step_hyp_43548 : S.w d (b 2) ≤ S.w d (b 3) := by
      have e : b 2 ^ 8 = b 3 ^ 8 + artinGaloisDef_44 b := by
        unfold artinGaloisDef_44
        linear_combination -hb.eq
      have witt_subspace_eq_lem_2668 : S.w d (b 2) ^ 8 = S.w d (b 3) ^ 8 := by
        rw [← map_pow, ← map_pow, e, Valuation.map_add_eq_of_lt_left _ h_eq_hyp_5678]
      by_contra hlt
      replace hlt := lt_of_not_ge hlt
      exact (pow_lt_pow_left₀ hlt zero_le (by norm_num : (8 : ℕ) ≠ 0)).ne' witt_subspace_eq_lem_2668
    have h_step_hyp_23284 : norm_le_lem (S.w d) b = S.w d (b 3) := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_)
        (Finset.le_sup (f := fun i => S.w d (b i)) (Finset.mem_univ 3))
      fin_cases i
      · exact (combinatorics_graph_lt_lem_64 S d h0).le
      · exact (combinatorics_graph_lt_lem_64 S d h1).le
      · exact h_step_hyp_43548
      · exact le_rfl
    have hnb : absDef (S.w d) b = S.w d (artinGaloisDef_44 b / b 3 ^ 8) := by
      unfold absDef
      rw [h_step_hyp_23284, map_div₀, map_pow]
    rw [hnb] at hd
    rw [hd, Int.cast_zero, zero_mul, map_zero] at hG
    exact h_step_hyp_26484 hG.symm

theorem combinatorics_graph_iff_lem_294 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ matrixLinearDef_900 γ < matrixLinearDef_900 γ' ∨ (matrixLinearDef_900 γ = matrixLinearDef_900 γ' ∧ IsPolynomialRingsIffPred48 γ' < IsPolynomialRingsIffPred48 γ) := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_lt_coe]
  rw [← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩

theorem combinatorics_graph_eq_lem_1040 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    matrixLinearDef_900 (γ * γ') = matrixLinearDef_900 γ + matrixLinearDef_900 γ' ∧ IsPolynomialRingsIffPred48 (γ * γ') = IsPolynomialRingsIffPred48 γ + IsPolynomialRingsIffPred48 γ' := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul]
  constructor
  · rfl
  · show -((ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd u')).2) = _
    ring

theorem combinatorics_graph_eq_lem_3628 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (h1 : matrixLinearDef_900 γ = matrixLinearDef_900 γ')
    (h2 : IsPolynomialRingsIffPred48 γ = IsPolynomialRingsIffPred48 γ') : γ = γ' := by
  rcases lt_trichotomy γ γ' with h3 | h3 | h3
  · rcases (combinatorics_graph_iff_lem_294 h h').mp h3 with h4 | ⟨-, h4⟩ <;> [linarith; omega]
  · exact h3
  · rcases (combinatorics_graph_iff_lem_294 h' h).mp h3 with h4 | ⟨-, h4⟩ <;> [linarith; omega]

def combinatoricsGraphDef_178 : Γ →*₀ Γ :=
  WithZero.map'
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd (toLex (_, (0 : ℤ))) =
          Multiplicative.ofAdd (toLex (_ + _, 0 + 0))
        simp <;> rfl }

theorem combinatorics_graph_eq_lem_3538 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    combinatoricsGraphDef_178 (x : Γ) =
      ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ))) :
        Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem mono_abs_eq_lem_2 : Monotone combinatoricsGraphDef_178 := by
  intro γ γ' h
  rcases eq_or_ne γ 0 with rfl | h0
  · simp
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp (ne_bot_of_le_ne_bot h0 h)
  rw [combinatorics_graph_eq_lem_3538, combinatorics_graph_eq_lem_3538, WithZero.coe_le_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rw [← Multiplicative.toAdd_le, toAdd_ofAdd, toAdd_ofAdd, Prod.Lex.le_iff]
  simp only [ofLex_toLex]
  rcases h with h | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem combinatorics_graph_eq_zero_lem_28 (γ : Γ) :
    matrixLinearDef_900 (combinatoricsGraphDef_178 γ) = matrixLinearDef_900 γ ∧ IsPolynomialRingsIffPred48 (combinatoricsGraphDef_178 γ) = 0 := by
  rcases eq_or_ne γ 0 with rfl | h0
  · simp [matrixLinearDef_900, IsPolynomialRingsIffPred48]
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  rw [combinatorics_graph_eq_lem_3538]
  simp [matrixLinearDef_900, IsPolynomialRingsIffPred48]

theorem combinatorics_graph_iff_lem_160 {γ : Γ} (h : γ ≠ 0) :
    (γ < combinatoricsGraphDef_178 γ ↔ 0 < IsPolynomialRingsIffPred48 γ) ∧ (combinatoricsGraphDef_178 γ < γ ↔ IsPolynomialRingsIffPred48 γ < 0) ∧
      (combinatoricsGraphDef_178 γ = γ ↔ IsPolynomialRingsIffPred48 γ = 0) := by
  have h' : combinatoricsGraphDef_178 γ ≠ 0 := by
    obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
    rw [combinatorics_graph_eq_lem_3538]; exact WithZero.coe_ne_zero
  obtain ⟨h1, h2⟩ := combinatorics_graph_eq_zero_lem_28 γ
  refine ⟨?_, ?_, ?_⟩
  · rw [combinatorics_graph_iff_lem_294 h h', h1, h2]; constructor
    · rintro (h | ⟨-, h⟩) <;> [exact absurd h (lt_irrefl _); exact h]
    · intro h; exact Or.inr ⟨rfl, h⟩
  · rw [combinatorics_graph_iff_lem_294 h' h, h1, h2]; constructor
    · rintro (h | ⟨-, h⟩) <;> [exact absurd h (lt_irrefl _); exact h]
    · intro h; exact Or.inr ⟨rfl, h⟩
  · constructor
    · intro e; rw [← e, h2]
    · intro e; exact combinatorics_graph_eq_lem_3628 h' h h1 (h2.trans e.symm)


theorem combinatorics_graph_ne_zero_lem_192 {γ : Γ} (h : γ ≠ 0) : combinatoricsGraphDef_178 γ ≠ 0 := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [combinatorics_graph_eq_lem_3538]; exact WithZero.coe_ne_zero

theorem combinatorics_graph_eq_lem_5534 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    combinatoricsGraphDef_178 (norm_le_lem w b) = norm_le_lem (w.map combinatoricsGraphDef_178 mono_abs_eq_lem_2) b := by
  unfold norm_le_lem
  rw [Finset.comp_sup_eq_sup_comp_of_is_total _ mono_abs_eq_lem_2 (by simp)]
  rfl

theorem combinatorics_graph_eq_lem_5982 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    combinatoricsGraphDef_178 (IsCoreArithmeticEqPred w b) = IsCoreArithmeticEqPred (w.map combinatoricsGraphDef_178 mono_abs_eq_lem_2) b ∧
    combinatoricsGraphDef_178 (matrix_linear_eq_of_mvpoly_poly_lem_4 w b) = matrix_linear_eq_of_mvpoly_poly_lem_4 (w.map combinatoricsGraphDef_178 mono_abs_eq_lem_2) b ∧
    combinatoricsGraphDef_178 (absDef w b) = absDef (w.map combinatoricsGraphDef_178 mono_abs_eq_lem_2) b := by
  refine ⟨?_, ?_, ?_⟩
  · unfold IsCoreArithmeticEqPred
    rw [map_div₀, combinatorics_graph_eq_lem_5534, Monotone.map_max mono_abs_eq_lem_2]
    rfl
  · unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [map_div₀, combinatorics_graph_eq_lem_5534, Monotone.map_min mono_abs_eq_lem_2,
      Monotone.map_max mono_abs_eq_lem_2, Monotone.map_max mono_abs_eq_lem_2]
    rfl
  · unfold absDef
    rw [map_div₀, map_pow, combinatorics_graph_eq_lem_5534]
    rfl

theorem combinatorics_graph_eq_lem_2942 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) :
    S.polynomial_rings_lt_lem_158.map combinatoricsGraphDef_178 mono_abs_eq_lem_2 = S.polynomial_rings_lt_lem_158 ∧
      (S.w d).map combinatoricsGraphDef_178 mono_abs_eq_lem_2 = S.polynomial_rings_lt_lem_158 := by
  have h0 : ∀ g, combinatoricsGraphDef_178 (S.polynomial_rings_lt_lem_158 g) = S.polynomial_rings_lt_lem_158 g := by
    intro g
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    exact (combinatorics_graph_iff_lem_160 ((Valuation.ne_zero_iff _).mpr hg)).2.2.mpr (S.prop_fld_810 g)
  refine ⟨Valuation.ext fun g => h0 g, Valuation.ext fun g => ?_⟩
  rw [Valuation.map_apply, ← h0 g]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have ha := (Valuation.ne_zero_iff (S.w d)).mpr hg
  have hb := (Valuation.ne_zero_iff S.polynomial_rings_lt_lem_158).mpr hg
  exact combinatorics_graph_eq_lem_3628 (combinatorics_graph_ne_zero_lem_192 ha) (combinatorics_graph_ne_zero_lem_192 hb)
    (by rw [(combinatorics_graph_eq_zero_lem_28 _).1, (combinatorics_graph_eq_zero_lem_28 _).1, S.size])
    (by rw [(combinatorics_graph_eq_zero_lem_28 _).2, (combinatorics_graph_eq_zero_lem_28 _).2])

theorem combinatorics_graph_le_lem_1526 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    IsCoreArithmeticEqPred w b ≤ 1 := by
  unfold IsCoreArithmeticEqPred
  rcases eq_or_ne (norm_le_lem w b) 0 with h | h
  · rw [h, div_zero]; exact zero_le_one
  rw [div_le_one₀ (zero_lt_iff.mpr h)]
  exact max_le (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))

theorem combinatorics_graph_eq_lem_4574 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (g : F) (X : Γ) (hX : X ≠ 0) (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 X = 0) (d : S.Dir) (h : S.w d g = X) :
    S.polynomial_rings_lt_lem_158 g = X := by
  have hg : g ≠ 0 := by rintro rfl; simp at h; exact hX h.symm
  exact combinatorics_graph_eq_lem_3628 ((Valuation.ne_zero_iff _).mpr hg) hX (by rw [← h, S.size])
    (by rw [S.prop_fld_810, matrix_linear_eq_lem_1488])

theorem combinatorics_graph_prop_lem_656 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (b : Fin 4 → F) (hb : ∀ k, b k ≠ 0) (h : MatrixLinearExpansionNs S.polynomial_rings_lt_lem_158 b) (d : S.Dir) :
    MatrixLinearExpansionNs (S.w d) b := by
  unfold MatrixLinearExpansionNs at *
  by_contra hc
  have h1 := mono_abs_eq_lem_2 (not_lt.mp hc)
  rw [map_mul, map_pow, (combinatorics_graph_eq_lem_5982 _ _).2.1, (combinatorics_graph_eq_lem_5982 _ _).2.2,
    ← Valuation.map_apply combinatoricsGraphDef_178 mono_abs_eq_lem_2 (S.w d),
    (combinatorics_graph_eq_lem_2942 S d).2] at h1
  exact absurd h (not_lt.mpr h1)


theorem combinatorics_graph_eq_lem_1712 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    norm_le_lem w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  unfold norm_le_lem
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp [Finset.sup_insert, max_assoc]

theorem combinatorics_graph_eq_lem_6206 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h : matrix_linear_eq_of_mvpoly_poly_lem_4 w b = 1) : IsCoreArithmeticEqPred w b = 1 := by
  refine le_antisymm (combinatorics_graph_le_lem_1526 w b) ?_
  rw [← h]
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4 IsCoreArithmeticEqPred
  rw [div_eq_mul_inv, div_eq_mul_inv]
  first | (gcongr; exact min_le_left _ _) | gcongr

theorem combinatorics_graph_not_lem_42 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) (h1 : IsCoreArithmeticEqPred w b < 1) (h2 : IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 b) < 1) : False := by
  have hN : norm_le_lem w (core_arithmetic_prop_lem_170 b) = norm_le_lem w b := by
    rw [combinatorics_graph_eq_lem_1712, combinatorics_graph_eq_lem_1712]
    simp only [core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    exact max_comm _ _
  unfold IsCoreArithmeticEqPred at h1 h2
  rw [hN] at h2
  have h : norm_le_lem w b ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))
  rw [div_lt_one₀ (zero_lt_iff.mpr h)] at h1 h2
  have h3 := combinatorics_graph_eq_lem_1712 w b
  simp only [core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three] at h2
  rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h4 | h4
  · rw [h4] at h3; exact absurd h3 h1.ne'
  · rw [h4] at h3; exact absurd h3 h2.ne'

theorem combinatorics_graph_lt_lem_212 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (b : Fin 4 → F) (d : S.Dir) (h1 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b = 1) (h : IsCoreArithmeticEqPred (S.w d) b < 1) :
    0 < IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred (S.w d) b) := by
  have hr : combinatoricsGraphDef_178 (IsCoreArithmeticEqPred (S.w d) b) = 1 := by
    rw [(combinatorics_graph_eq_lem_5982 _ _).1, (combinatorics_graph_eq_lem_2942 S d).2, h1]
  have h0 : IsCoreArithmeticEqPred (S.w d) b ≠ 0 := by
    intro h0; rw [h0, map_zero] at hr; exact zero_ne_one hr
  exact (combinatorics_graph_iff_lem_160 h0).1.mp (hr ▸ h)

theorem combinatorics_graph_prop_lem_1344 (hI : ArtinGaloisDegreeNs) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (i : Fin 3) (X L : Γ)
    (h_exists_hyp_20 : ∀ s, CoreArithmeticOneNs D (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)))
    (h_mem_hyp_3848 : ∀ s, Flat S (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) X ∧
      IsArtinGaloisExistsPred454 S (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) L)
    (hlt : X < S.polynomial_rings_lt_lem_158 2 * L ^ 2)
    (h_cont_hyp_126 : ∀ s, ConvexMeasureNs1152 S (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) ∧
      matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) = 1) :
    ∃ d1 d2 : S.Dir, d1 ≠ d2 ∧ 0 < IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred (S.w d1) (fourCycleEndpoints false (lin_indep_exists_lem (algebraMap K F z) i a))) ∧
      0 < IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred (S.w d2) (fourCycleEndpoints true (lin_indep_exists_lem (algebraMap K F z) i a))) ∧
      ∀ s, MatrixLinearExpansionNs S.polynomial_rings_lt_lem_158 (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) := by
  have hIn := fun s => (hI K F D S _ z X hz (h_exists_hyp_20 s) L (h_mem_hyp_3848 s).1 (h_mem_hyp_3848 s).2).2 hlt (h_cont_hyp_126 s).2
  obtain ⟨-, ⟨d1, h1⟩, ⟨d2, h2⟩⟩ := (hIn false).2 (h_cont_hyp_126 false).1
  have he : core_arithmetic_prop_lem_170 (fourCycleEndpoints false (lin_indep_exists_lem (algebraMap K F z) i a)) =
      fourCycleEndpoints true (lin_indep_exists_lem (algebraMap K F z) i a) := by simp [fourCycleEndpoints]
  rw [he] at h2
  refine ⟨d1, d2, ?_, combinatorics_graph_lt_lem_212 S _ d1 (combinatorics_graph_eq_lem_6206 _ _ (h_cont_hyp_126 false).2) h1,
    combinatorics_graph_lt_lem_212 S _ d2 (combinatorics_graph_eq_lem_6206 _ _ (h_cont_hyp_126 true).2) h2, fun s => (hIn s).1⟩
  intro h_diff_on_diff_hyp_6
  rw [h_diff_on_diff_hyp_6] at h1
  rw [← he] at h2
  exact combinatorics_graph_not_lem_42 _ _ ((h_exists_hyp_20 false).ne 0) h1 h2


theorem prod_mem_of_abs_sum_lem {F : Type} [Field F] (L : List F) {n : ℕ} (x : Fin n → F)
    (hx : ∀ j, x j ∈ L) (coeff_ne_zero_of_val_lem : ∀ j, x j ≠ 0) (k : Fin n → ℤ) (N : ℕ) (hN : ∑ j, |k j| ≤ N) :
    ∏ j, x j ^ k j ∈ IsPolynomialRingsLePred30 N L := by
  choose idx hidx using fun j => List.mem_iff_get.mp (hx j)
  have key : ∀ (c : F) (s : Finset (Fin n)), (∀ j ∈ s, x j = c) →
      ∏ j ∈ s, x j ^ k j = c ^ ∑ j ∈ s, k j := by
    intro c s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      intro h
      have hjc := h j (Finset.mem_insert_self j s)
      rw [Finset.prod_insert hj, Finset.sum_insert hj,
        ih (fun j' hj' => h j' (Finset.mem_insert_of_mem hj')), hjc, zpow_add₀ (hjc ▸ coeff_ne_zero_of_val_lem j)]
  refine ⟨fun i => ∑ j with idx j = i, k j, fun i => ?_, ?_⟩
  · calc |∑ j with idx j = i, k j| ≤ ∑ j with idx j = i, |k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |k j| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => abs_nonneg _)
      _ ≤ N := hN
  · rw [← Finset.prod_fiberwise Finset.univ idx (fun j => x j ^ k j)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hc : ∀ j ∈ Finset.univ.filter (fun j => idx j = i), x j = L.get i := by
      intro j hj
      rw [← hidx j, (Finset.mem_filter.mp hj).2]
    exact key _ _ hc


theorem combinatorics_graph_eq_lem_1158 {F : Type} [Field F] (v : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    v ζ = 1 := by
  have h_dvd_hyp_98 : v ζ ^ 8 = 1 := by rw [← Valuation.map_pow, hζ, Valuation.map_neg, Valuation.map_one]
  rcases lt_trichotomy (v ζ) 1 with h | h | h
  · exact absurd h_dvd_hyp_98 (pow_lt_one₀ zero_le h (by norm_num)).ne
  · exact h
  · exact absurd h_dvd_hyp_98 (one_lt_pow₀ h (by norm_num)).ne'

theorem combinatorics_graph_eq_lem_5950 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (h_step_hyp_21540 : D ζ = 0)
    (ha : CoreArithmeticOneNs D a) (δ : F → F) (q : Fin 3 × Bool) (hq : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a ζ q)) :
    ∃ g ∈ sum_eq_lem_2612 D δ a ζ, ∀ v : Valuation F Γ, v (card_iff_lem_12 D (complex_analytic_eq_lem_4 a ζ q)) = v g := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have core_arithmetic_eq_lem_15176 := fun v => combinatorics_graph_eq_lem_1158 v ζ hζ
  have prop_fld_972 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  obtain ⟨m, n, p, r, c, c1, matrix_linear_eq_lem_12938, hmn, matrix_linear_eq_lem_8968, h1, h3, hc⟩ : ∃ (m n p r : Fin 4) (c c1 matrix_linear_eq_lem_12938 : F), m ≠ n ∧
      mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a ζ q) 3 1 = c * mvpoly_poly_coeff_ne_zero_lem D a m n ∧ complex_analytic_eq_lem_4 a ζ q 1 = c1 * a p ∧ complex_analytic_eq_lem_4 a ζ q 3 = matrix_linear_eq_lem_12938 * a r ∧
      ∀ v : Valuation F Γ, v c = 1 ∧ v c1 = 1 ∧ v matrix_linear_eq_lem_12938 = 1 := by
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨3, 1, 1, 3, 1, 1, 1, by decide, by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem], by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem],
        by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem], fun v => by simp⟩
    · exact ⟨1, 3, 3, 1, 1, 1, 1, by decide, by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, mvpoly_poly_coeff_ne_zero_lem],
        by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170], by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170], fun v => by simp⟩
    · exact ⟨3, 2, 2, 3, 1, 1, 1, by decide, by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, mvpoly_poly_coeff_ne_zero_lem],
        by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem], by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem], fun v => by simp⟩
    · exact ⟨2, 3, 3, 2, 1, 1, 1, by decide, by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, mvpoly_poly_coeff_ne_zero_lem],
        by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170], by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170], fun v => by simp⟩
    · refine ⟨1, 3, 3, 1, ζ ^ 2, ζ, ζ, by decide, ?_, by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem],
        by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem], fun v => by simp [core_arithmetic_eq_lem_15176 v]⟩
      simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, mvpoly_poly_coeff_ne_zero_lem, Derivation.leibniz, h_step_hyp_21540]
      ring
    · refine ⟨3, 1, 1, 3, ζ ^ 2, ζ, ζ, by decide, ?_, by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170],
        by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170], fun v => by simp [core_arithmetic_eq_lem_15176 v]⟩
      simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, mvpoly_poly_coeff_ne_zero_lem, Derivation.leibniz, h_step_hyp_21540]
      ring
  have hbe : artinGaloisDef_44 (complex_analytic_eq_lem_4 a ζ q) ≠ 0 := sub_ne_zero.mpr hq.off.1
  have hmem : ∀ j, ![2, a p, a r, mvpoly_poly_coeff_ne_zero_lem D a m n, artinGaloisDef_44 (complex_analytic_eq_lem_4 a ζ q)] j ∈ complex_analytic_eq_lem_98 D δ a ζ := by
    intro j
    fin_cases j
    · simp [complex_analytic_eq_lem_98]
    · simp [complex_analytic_eq_lem_98]
      fin_cases p <;> simp
    · simp [complex_analytic_eq_lem_98]
      fin_cases r <;> simp
    · simp only [complex_analytic_eq_lem_98, List.mem_cons, List.mem_append, List.mem_ofFn, List.mem_flatMap,
        List.mem_finRange, true_and]
      simp
    · obtain ⟨i, s⟩ := q
      simp [complex_analytic_eq_lem_98]
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, if s then 2 else 0, Or.inl ?_⟩)))))
      cases s <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, coreArithmeticDef_182]
  have coeff_ne_zero_of_val_lem : ∀ j, ![2, a p, a r, mvpoly_poly_coeff_ne_zero_lem D a m n, artinGaloisDef_44 (complex_analytic_eq_lem_4 a ζ q)] j ≠ 0 := by
    intro j
    fin_cases j <;> simp [ha.ne, ha.core_arithmetic_exists_lem_1016 m n hmn, hbe]
  refine ⟨∏ j, ![2, a p, a r, mvpoly_poly_coeff_ne_zero_lem D a m n, artinGaloisDef_44 (complex_analytic_eq_lem_4 a ζ q)] j ^ ![(-1 : ℤ), -6, -6, 2, 1] j,
    prod_mem_of_abs_sum_lem _ _ hmem coeff_ne_zero_of_val_lem _ 200 (by simp [Fin.sum_univ_five]), fun v => ?_⟩
  obtain ⟨hc0, hc1, hc3⟩ := hc v
  have hn1 : c1 ≠ 0 := by rintro rfl; rw [map_zero] at hc1; exact zero_ne_one hc1
  have hn3 : matrix_linear_eq_lem_12938 ≠ 0 := by rintro rfl; rw [map_zero] at hc3; exact zero_ne_one hc3
  have coreArithmeticDef_2274 : card_iff_lem_12 D (complex_analytic_eq_lem_4 a ζ q) = c ^ 2 / (c1 ^ 6 * matrix_linear_eq_lem_12938 ^ 6) *
      ∏ j, ![2, a p, a r, mvpoly_poly_coeff_ne_zero_lem D a m n, artinGaloisDef_44 (complex_analytic_eq_lem_4 a ζ q)] j ^ ![(-1 : ℤ), -6, -6, 2, 1] j := by
    unfold card_iff_lem_12 lam
    rw [matrix_linear_eq_lem_8968, h1, h3]
    have := ha.ne p
    have := ha.ne r
    simp [Fin.prod_univ_five, zpow_neg]
    field_simp
    try ring
  rw [coreArithmeticDef_2274, map_mul, map_div₀, map_mul, map_pow, map_pow, map_pow, hc0, hc1, hc3]
  simp


theorem combinatorics_graph_ne_zero_lem_160 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ k, b k ≠ 0) : IsCoreArithmeticEqPred w b ≠ 0 := by
  unfold IsCoreArithmeticEqPred
  have h0 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hb 0))
  have hm : max (w (b 0)) (w (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le h0 (le_max_left _ _))
  have hn : norm_le_lem w b ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))
  exact div_ne_zero hm hn

theorem combinatorics_graph_prop_lem_848 {K F : Type} [Field K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (h_step_hyp_21540 : D ζ = 0) (ha : CoreArithmeticOneNs D a) (B : Set F) (C : Complex 2 K F D B fun δ => sum_eq_lem_2612 D δ a ζ)
    (X : Γ) (hX : X ≠ 0) (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 X = 0) (q : Fin 3 × Bool) (hq : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a ζ q)) {x y : C.V}
    {d : (C.S x).Dir} {d' : (C.S y).Dir} (he : C.Edge ⟨x, d⟩ ⟨y, d'⟩)
    (h : (C.S x).w d (card_iff_lem_12 D (complex_analytic_eq_lem_4 a ζ q)) = X) : (C.S y).w d' (card_iff_lem_12 D (complex_analytic_eq_lem_4 a ζ q)) = X := by
  obtain ⟨-, len, -, hE⟩ := C.edge _ _ he
  obtain ⟨g, hg, core_arithmetic_eq_lem_15176⟩ := combinatorics_graph_eq_lem_5950 D a ζ hζ h_step_hyp_21540 ha ((C.S x).δ d) q hq
  obtain ⟨ho, hl, -⟩ := hE g hg
  rw [core_arithmetic_eq_lem_15176] at h ⊢
  have hg0 : g ≠ 0 := by rintro rfl; rw [map_zero] at h; exact hX h.symm
  have h_step_hyp_17744 : IsPolynomialRingsIffPred48 ((C.S y).w d' g) = 0 := by rw [ho, h, matrix_linear_eq_lem_1488, neg_zero]
  exact combinatorics_graph_eq_lem_3628 ((Valuation.ne_zero_iff _).mpr hg0) hX (by rw [hl, h, matrix_linear_eq_lem_1488]; simp)
    (by rw [h_step_hyp_17744, matrix_linear_eq_lem_1488])

theorem combinatorics_graph_prop_lem_784 (hM : IsWittSubspaceIffPred4) {K F : Type} [Field K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (ha : CoreArithmeticOneNs D a) (B : Set F) (C : Complex 2 K F D B fun δ => sum_eq_lem_2612 D δ a ζ) (X : Γ)
    (hX : X ≠ 0) (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 X = 0) (h_step_hyp_21540 : D ζ = 0) (q : Fin 3 × Bool) (hq : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a ζ q))
    {x y : C.V}
    {d : (C.S x).Dir} {d' : (C.S y).Dir} (he : C.Edge ⟨x, d⟩ ⟨y, d'⟩) :
    IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S y).w d') (complex_analytic_eq_lem_4 a ζ q)) = -IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d) (complex_analytic_eq_lem_4 a ζ q)) ∧
      (0 < IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d) (complex_analytic_eq_lem_4 a ζ q)) →
        IsCoreArithmeticEqPred (C.S y).polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ q) < IsCoreArithmeticEqPred (C.S x).polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ q)) ∧
      (IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d) (complex_analytic_eq_lem_4 a ζ q)) < 0 →
        IsCoreArithmeticEqPred (C.S x).polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ q) < IsCoreArithmeticEqPred (C.S y).polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ q)) ∧
      (MatrixLinearExpansionNs ((C.S x).w d) (complex_analytic_eq_lem_4 a ζ q) → MatrixLinearExpansionNs ((C.S y).w d') (complex_analytic_eq_lem_4 a ζ q)) ∧
      ((C.S x).w d (card_iff_lem_12 D (complex_analytic_eq_lem_4 a ζ q)) = X → (C.S y).w d' (card_iff_lem_12 D (complex_analytic_eq_lem_4 a ζ q)) = X) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨-, len, hlen, hE⟩ := C.edge _ _ he
  have hT : ∀ g ∈ sum_eq_lem_2612 D ((C.S x).δ d) a ζ, ((C.S x).w d g ≤ 1 ↔ (C.S y).w d' g ≤ 1) :=
    fun g hg => (hE g hg).2.2
  obtain ⟨-, hq'⟩ := hM K F D ((C.S x).w d) ((C.S y).w d') ((C.S x).δ d) a ζ hζ ha hT
  obtain ⟨-, log_le_fld_16, hf⟩ := hq' q
  obtain ⟨g, hg, h1, h2⟩ := hf _ (Set.mem_insert _ _)
  beta_reduce at h1 h2
  have h_eq_hyp_538 : g ∈ sum_eq_lem_2612 D ((C.S x).δ d) a ζ := by
    obtain ⟨e, matrix_linear_eq_zero_lem_1192, rfl⟩ := hg
    exact ⟨e, fun k => (matrix_linear_eq_zero_lem_1192 k).trans (by norm_num), rfl⟩
  obtain ⟨ho, hl, -⟩ := hE g h_eq_hyp_538
  have artinGaloisDef_132 : IsCoreArithmeticEqPred (C.S x).polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ q) = combinatoricsGraphDef_178 (IsCoreArithmeticEqPred ((C.S x).w d) (complex_analytic_eq_lem_4 a ζ q)) := by
    rw [(combinatorics_graph_eq_lem_5982 _ _).1, (combinatorics_graph_eq_lem_2942 _ d).2]
  have ideal_norm_ideal_iff_lem : IsCoreArithmeticEqPred (C.S y).polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ q) = combinatoricsGraphDef_178 (IsCoreArithmeticEqPred ((C.S y).w d') (complex_analytic_eq_lem_4 a ζ q)) := by
    rw [(combinatorics_graph_eq_lem_5982 _ _).1, (combinatorics_graph_eq_lem_2942 _ d').2]
  have IsCombinatoricsGraphLePred60 := combinatorics_graph_ne_zero_lem_192 (combinatorics_graph_ne_zero_lem_160 ((C.S x).w d) _ hq.ne)
  have ny := combinatorics_graph_ne_zero_lem_192 (combinatorics_graph_ne_zero_lem_160 ((C.S y).w d') _ hq.ne)
  have hlg : matrixLinearDef_900 (combinatoricsGraphDef_178 (IsCoreArithmeticEqPred ((C.S y).w d') (complex_analytic_eq_lem_4 a ζ q))) =
      matrixLinearDef_900 (combinatoricsGraphDef_178 (IsCoreArithmeticEqPred ((C.S x).w d) (complex_analytic_eq_lem_4 a ζ q))) -
        len * IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d) (complex_analytic_eq_lem_4 a ζ q)) := by
    rw [(combinatorics_graph_eq_zero_lem_28 _).1, (combinatorics_graph_eq_zero_lem_28 _).1, h1, h2, hl]
  refine ⟨by rw [h1, h2, ho], fun hp => ?_, fun hn => ?_, log_le_fld_16.mp,
    combinatorics_graph_prop_lem_848 D a ζ hζ h_step_hyp_21540 ha B C X hX matrix_linear_eq_lem_1488 q hq he⟩
  · rw [artinGaloisDef_132, ideal_norm_ideal_iff_lem, combinatorics_graph_iff_lem_294 ny IsCombinatoricsGraphLePred60]
    left
    rw [hlg]
    have : (0 : ℝ) < len * IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d) (complex_analytic_eq_lem_4 a ζ q)) := mul_pos hlen (by exact_mod_cast hp)
    linarith
  · rw [artinGaloisDef_132, ideal_norm_ideal_iff_lem, combinatorics_graph_iff_lem_294 IsCombinatoricsGraphLePred60 ny]
    left
    rw [hlg]
    have : len * IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d) (complex_analytic_eq_lem_4 a ζ q)) < 0 :=
      mul_neg_of_pos_of_neg hlen (by exact_mod_cast hn)
    linarith


theorem combinatorics_graph_eq_lem_5460 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hb : ∀ k, b k ≠ 0) (h4 : w 4 ≤ 1)
    (hN : MatrixLinearExpansionNs w b) (hem : IsCoreArithmeticEqPred w b < 1) : IsCoreArithmeticEqPred w b = w (b 0 / b 3) := by
  have h0 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hb 0))
  have hA := combinatorics_graph_eq_lem_1712 w b
  have hn : norm_le_lem w b ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))
  have hlt : max (w (b 0)) (w (b 1)) < norm_le_lem w b := by
    unfold IsCoreArithmeticEqPred at hem; rwa [div_lt_one₀ (zero_lt_iff.mpr hn)] at hem
  have h23 : norm_le_lem w b = max (w (b 2)) (w (b 3)) := by
    rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h | h
    · rw [h] at hA; exact absurd hA hlt.ne'
    · rw [h] at hA; exact hA
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w b = IsCoreArithmeticEqPred w b := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4 IsCoreArithmeticEqPred; rw [min_eq_left (h23 ▸ hlt.le)]
  have hbe : w (artinGaloisDef_44 b) < max (w (b 0)) (w (b 1)) ^ 8 := by
    unfold MatrixLinearExpansionNs absDef at hN
    rw [mvpoly_poly_supp_mem_lem_114] at hN; unfold IsCoreArithmeticEqPred at hN
    rw [div_lt_iff₀ (zero_lt_iff.mpr (pow_ne_zero 8 hn)), div_pow, mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 8 hn)] at hN
    exact lt_of_lt_of_le hN (mul_le_of_le_one_left zero_le h4)
  have matrix_linear_le_lem_662 : w (b 0) = w (b 1) := by
    by_contra coeff_ne_zero_of_val_lem
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
    · have h_dvd_hyp_98 : w (b 0 ^ 8) < w (b 1 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      have := Valuation.map_sub_eq_of_lt_right w h_dvd_hyp_98
      unfold artinGaloisDef_44 at hbe; rw [this, Valuation.map_pow, max_eq_right h.le] at hbe
      exact lt_irrefl _ hbe
    · have h_dvd_hyp_98 : w (b 1 ^ 8) < w (b 0 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      have := Valuation.map_sub_eq_of_lt_left w h_dvd_hyp_98
      unfold artinGaloisDef_44 at hbe; rw [this, Valuation.map_pow, max_eq_left h.le] at hbe
      exact lt_irrefl _ hbe
  have h_step_hyp_46502 : artinGaloisDef_44 b = b 2 ^ 8 - b 3 ^ 8 := by unfold artinGaloisDef_44; linear_combination heq
  have hm : max (w (b 0)) (w (b 1)) ^ 8 < norm_le_lem w b ^ 8 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
  have h_eq_hyp_7186 : w (b 2) = w (b 3) := by
    by_contra coeff_ne_zero_of_val_lem
    rw [h_step_hyp_46502] at hbe
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
    · have h_dvd_hyp_98 : w (b 2 ^ 8) < w (b 3 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_right w h_dvd_hyp_98, Valuation.map_pow] at hbe
      rw [h23, max_eq_right h.le] at hm
      exact lt_asymm hbe hm
    · have h_dvd_hyp_98 : w (b 3 ^ 8) < w (b 2 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left w h_dvd_hyp_98, Valuation.map_pow] at hbe
      rw [h23, max_eq_left h.le] at hm
      exact lt_asymm hbe hm
  unfold IsCoreArithmeticEqPred
  rw [h23, matrix_linear_le_lem_662, h_eq_hyp_7186, max_self, max_self, ← matrix_linear_le_lem_662, Valuation.map_div]

theorem combinatorics_graph_exists_lem_256 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (b : Fin 4 → F) (hb : CoreArithmeticOneNs D b) (hN : MatrixLinearExpansionNs S.polynomial_rings_lt_lem_158 b) (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b < 1)
    (d : S.Dir) (hd : IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred (S.w d) b) ≠ 0) :
    ∃ d', IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred (S.w d') b) * IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred (S.w d) b) < 0 := by
  have key : ∀ e, IsCoreArithmeticEqPred (S.w e) b = S.w e (b 0 / b 3) := by
    intro e
    have hN' := combinatorics_graph_prop_lem_656 S b hb.ne hN e
    have hr : combinatoricsGraphDef_178 (IsCoreArithmeticEqPred (S.w e) b) = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b := by
      rw [(combinatorics_graph_eq_lem_5982 _ _).1, (combinatorics_graph_eq_lem_2942 S e).2]
    have h_step_hyp_8160 : IsCoreArithmeticEqPred (S.w e) b < 1 := by
      by_contra hc
      have := mono_abs_eq_lem_2 (not_lt.mp hc)
      rw [map_one, hr] at this
      exact absurd hem (not_lt.mpr this)
    have h2 : S.w e 2 < 1 := by
      by_contra hc
      have := mono_abs_eq_lem_2 (not_lt.mp hc)
      rw [map_one, ← Valuation.map_apply combinatoricsGraphDef_178 mono_abs_eq_lem_2 (S.w e),
        (combinatorics_graph_eq_lem_2942 S e).2] at this
      exact absurd (by simpa using S.small) (not_lt.mpr this)
    have h4 : S.w e 4 ≤ 1 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this, map_mul]; exact mul_le_one' h2.le h2.le
    exact combinatorics_graph_eq_lem_5460 (S.w e) b hb.eq hb.ne h4 hN' h_step_hyp_8160
  have hs := S.sum (b 0 / b 3)
  have hf : Function.HasFiniteSupport fun e => IsPolynomialRingsIffPred48 (S.w e (b 0 / b 3)) := S.fin _
  simp only [key] at hd ⊢
  by_contra hc
  push Not at hc
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have core_arithmetic_eq_lem_7230 : ∀ e, 0 ≤ -IsPolynomialRingsIffPred48 (S.w e (b 0 / b 3)) := fun e => by nlinarith [hc e]
    have hf' : Function.HasFiniteSupport fun e => -IsPolynomialRingsIffPred48 (S.w e (b 0   / b 3)) := by
      simpa [Function.HasFiniteSupport] using hf
    have := finsum_pos core_arithmetic_eq_lem_7230 ⟨d, by linarith⟩ hf'
    rw [finsum_neg_distrib, hs] at this
    simp at this
  · have core_arithmetic_eq_lem_7230 : ∀ e, 0 ≤ IsPolynomialRingsIffPred48 (S.w e (b 0 / b 3)) := fun e => by nlinarith [hc e]
    have := finsum_pos core_arithmetic_eq_lem_7230 ⟨d, hpos⟩ hf
    rw [hs] at this
    exact lt_irrefl _ this


theorem combinatorics_graph_eq_lem_824 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (b : Fin 4 → F) (hb : ∀ k, b k ≠ 0) (j : Fin 4) (hj : j = 0 ∨ j = 1)
    (hjm : S.polynomial_rings_lt_lem_158 (b j) = norm_le_lem S.polynomial_rings_lt_lem_158 b)
    (hr : ∀ k, ∃ c : K, S.polynomial_rings_lt_lem_158 (b k / b j - algebraMap K F c) < 1) (e : S.Dir) :
    IsCoreArithmeticEqPred (S.w e) b = 1 := by
  have h_step_hyp_45502 : ∀ g, combinatoricsGraphDef_178 (S.w e g) = S.polynomial_rings_lt_lem_158 g := fun g => by
    rw [← Valuation.map_apply combinatoricsGraphDef_178 mono_abs_eq_lem_2 (S.w e),
      (combinatorics_graph_eq_lem_2942 S e).2]
  have h_le_hyp_13486 : S.w e (b j) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hb j)
  have hle : ∀ k, S.w e (b k) ≤ S.w e (b j) := by
    intro k
    obtain ⟨c, hc⟩ := hr k
    have hr' : S.w e (b k / b j - algebraMap K F c) < 1 := by
      by_contra h
      have := mono_abs_eq_lem_2 (not_lt.mp h)
      rw [map_one, h_step_hyp_45502] at this
      exact absurd hc (not_lt.mpr this)
    have hkj : S.polynomial_rings_lt_lem_158 (b k / b j) ≤ 1 := by
      rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hb j))),
        hjm]
      exact Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (b i)) (Finset.mem_univ k)
    have hc1 : S.polynomial_rings_lt_lem_158 (algebraMap K F c) ≤ 1 := by
      by_contra h
      have h' := lt_trans hc (not_le.mp h)
      have : b k / b j = algebraMap K F c + (b k / b j - algebraMap K F c) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left _ h'] at hkj
      exact absurd hkj h
    have hce : S.w e (algebraMap K F c) ≤ 1 := by
      rcases eq_or_ne c 0 with rfl | hc0
      · simp
      have coeff_ne_zero_of_val_lem : S.w e (algebraMap K F c) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr hc0)
      rw [← (combinatorics_graph_iff_lem_160 coeff_ne_zero_of_val_lem).2.2.mpr (S.const e c), h_step_hyp_45502]
      exact hc1
    have hq : S.w e (b k / b j) ≤ 1 := by
      have : b k / b j = algebraMap K F c + (b k / b j - algebraMap K F c) := by ring
      rw [this]
      exact le_trans (Valuation.map_add _ _ _) (max_le hce hr'.le)
    rwa [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr h_le_hyp_13486)] at hq
  have hn : norm_le_lem (S.w e) b = S.w e (b j) :=
    le_antisymm (Finset.sup_le fun k _ => hle k)
      (Finset.le_sup (f := fun i => S.w e (b i)) (Finset.mem_univ j))
  have hm : max (S.w e (b 0)) (S.w e (b 1)) = S.w e (b j) := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    rcases hj with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  unfold IsCoreArithmeticEqPred
  rw [hm, hn, div_self h_le_hyp_13486]

theorem combinatorics_graph_lt_of_surj_lem {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (a b : Fin 4 → F) (ha : ∀ k, a k ≠ 0) (h_cont_hyp_126 : ¬ ConvexMeasureNs1152 S a) (π : Fin 4 → Fin 4)
    (hπ : Function.Surjective π) (u : Fin 4 → K) (hu : ∀ k, S.polynomial_rings_lt_lem_158 (algebraMap K F (u k)) = 1)
    (hb : ∀ k, b k = algebraMap K F (u k) * a (π k)) (j : Fin 4) (hj : S.polynomial_rings_lt_lem_158 (b j) = norm_le_lem S.polynomial_rings_lt_lem_158 b) :
    ∀ k, ∃ c : K, S.polynomial_rings_lt_lem_158 (b k / b j - algebraMap K F c) < 1 := by
  have hwb : ∀ k, S.polynomial_rings_lt_lem_158 (b k) = S.polynomial_rings_lt_lem_158 (a (π k)) := fun k => by rw [hb, map_mul, hu, one_mul]
  have hn : norm_le_lem S.polynomial_rings_lt_lem_158 b = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
    unfold norm_le_lem
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.sup_le fun k _ => ?_)
    · rw [hwb]; exact Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (a i)) (Finset.mem_univ _)
    · obtain ⟨k', rfl⟩ := hπ k
      rw [← hwb]; exact Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (b i)) (Finset.mem_univ _)
  have hj' : S.polynomial_rings_lt_lem_158 (a (π j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by rw [← hwb, hj, hn]
  intro k
  unfold ConvexMeasureNs1152 at h_cont_hyp_126
  push Not at h_cont_hyp_126
  obtain ⟨c, hc⟩ := h_cont_hyp_126 (π j) (π k) hj'
  have h_val_hyp_190 : algebraMap K F (u j) ≠ 0 := by
    intro h; have := hu j; rw [h, map_zero] at this; exact zero_ne_one this
  have h_ne_zero_hyp_714 : u j ≠ 0 := fun h => h_val_hyp_190 (by rw [h, map_zero])
  refine ⟨u k / u j * c, ?_⟩
  have : b k / b j - algebraMap K F (u k / u j * c) =
      algebraMap K F (u k) / algebraMap K F (u j) * (a (π k) / a (π j) - algebraMap K F c) := by
    rw [hb, hb, map_mul, map_div₀]
    field_simp [ha (π j)]
  rw [this, map_mul, map_div₀, hu, hu, div_one, one_mul]
  exact hc

theorem combinatorics_graph_eq_zero_lem_528 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a) (i : Fin 3)
    (s : Bool) (h_cont_hyp_126 : ¬ ConvexMeasureNs1152 S a) (h1 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) = 1)
    (d : S.Dir) : IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred (S.w d) (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a))) = 0 := by
  have matrix_linear_eq_lem_13028 : S.polynomial_rings_lt_lem_158 (algebraMap K F z) = 1 := by
    have h_dvd_hyp_98 : S.polynomial_rings_lt_lem_158 (algebraMap K F z) ^ 8 = 1 := by
      rw [← Valuation.map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg,
        Valuation.map_one]
    rcases lt_trichotomy (S.polynomial_rings_lt_lem_158 (algebraMap K F z)) 1 with h | h | h
    · exact absurd h_dvd_hyp_98 (pow_lt_one₀ zero_le h (by norm_num)).ne
    · exact h
    · exact absurd h_dvd_hyp_98 (one_lt_pow₀ h (by norm_num)).ne'
  set b := fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a) with h_step_hyp_54758
  have key : ∃ (π : Fin 4 → Fin 4) (u : Fin 4 → K), Function.Surjective π ∧
      (∀ k, S.polynomial_rings_lt_lem_158 (algebraMap K F (u k)) = 1) ∧ ∀ k, b k = algebraMap K F (u k) * a (π k) := by
    fin_cases i <;> cases s
    · exact ⟨![0, 1, 2, 3], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [h_step_hyp_54758, fourCycleEndpoints, lin_indep_exists_lem]⟩
    · exact ⟨![2, 3, 0, 1], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [h_step_hyp_54758, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
    · exact ⟨![0, 2, 1, 3], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [h_step_hyp_54758, fourCycleEndpoints, lin_indep_exists_lem]⟩
    · exact ⟨![1, 3, 0, 2], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [h_step_hyp_54758, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
    · exact ⟨![0, 3, 2, 1], ![1, z, 1, z], by decide, fun k => by fin_cases k <;> simp [matrix_linear_eq_lem_13028],
        fun k => by fin_cases k <;> simp [h_step_hyp_54758, fourCycleEndpoints, lin_indep_exists_lem]⟩
    · exact ⟨![2, 1, 0, 3], ![1, z, 1, z], by decide, fun k => by fin_cases k <;> simp [matrix_linear_eq_lem_13028],
        fun k => by fin_cases k <;> simp [h_step_hyp_54758, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  obtain ⟨π, u, hπ, hu, hb⟩ := key
  have h_step_hyp_9938 : ∀ k, b k ≠ 0 := by
    intro k h
    rw [hb] at h
    rcases mul_eq_zero.mp h with h | h
    · have := hu k; rw [h, map_zero] at this; exact zero_ne_one this
    · exact ha.ne _ h
  have hmax : ∃ j : Fin 4, (j = 0 ∨ j = 1) ∧ S.polynomial_rings_lt_lem_158 (b j) = norm_le_lem S.polynomial_rings_lt_lem_158 b := by
    have hn : norm_le_lem S.polynomial_rings_lt_lem_158 b ≠ 0 := ne_of_gt (lt_of_lt_of_le
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (h_step_hyp_9938 0)))
      (Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (b i)) (Finset.mem_univ 0)))
    have he : max (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1)) = norm_le_lem S.polynomial_rings_lt_lem_158 b := by
      unfold IsCoreArithmeticEqPred at h1; rwa [div_eq_one_iff_eq hn] at h1
    rcases max_choice (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1)) with h | h
    · exact ⟨0, Or.inl rfl, h ▸ he⟩
    · exact ⟨1, Or.inr rfl, h ▸ he⟩
  obtain ⟨j, hj, hjm⟩ := hmax
  have hem := combinatorics_graph_eq_lem_824 S b h_step_hyp_9938 j hj hjm
    (combinatorics_graph_lt_of_surj_lem S a b ha.ne h_cont_hyp_126 π hπ u hu hb j hjm) d
  rw [hem]
  first | (simp [IsPolynomialRingsIffPred48]; rfl) | simp [IsPolynomialRingsIffPred48]

theorem combinatorics_graph_lt_lem_316 {X c e e' L : Γ} (hX : X ≠ 0) (h : X = c * e ^ 4 * L ^ 2)
    (he : e < e') :
    X < c * e' ^ 4 * L ^ 2 := by
  have hc : c ≠ 0 := by rintro rfl; simp at h; exact hX h
  have hL : L ≠ 0 := by rintro rfl; simp at h; exact hX h
  rw [h]
  have h4 : e ^ 4 < e' ^ 4 := pow_lt_pow_left₀ he zero_le (by norm_num)
  have hc' : 0 < c := zero_lt_iff.mpr hc
  have hL' : 0 < L ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hL)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h4 hc') hL'

theorem combinatorics_graph_lt_lem_176 {X c e e' L : Γ} (h : X < c * e ^ 4 * L ^ 2) (he : e ≤ e') :
    X < c * e' ^ 4 * L ^ 2 := lt_of_lt_of_le h (by gcongr)

theorem combinatorics_graph_prop_lem_88 {V : Type} [Finite V] {β : Type} [LinearOrder β] (f : V → β)
    (P : V → Prop) (h : ∀ x, (∀ y, f y < f x → P y) → P x) : ∀ x, P x := by
  have wf : WellFounded (fun y x : V => f y < f x) := by
    have : IsTrans V (fun y x : V => f y < f x) := ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
    have : Std.Irrefl (fun y x : V => f y < f x) := ⟨fun _ h => lt_irrefl _ h⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  intro x
  exact wf.induction x h


theorem combinatorics_graph_prop_lem_220 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (H : Core C) (a : Fin 4 → F)
    (b : Bool → Fin 4 → F)
    (X L : Γ) (hX : X ≠ 0) (h2 : ∀ x y, (C.S x).polynomial_rings_lt_lem_158 2 = (C.S y).polynomial_rings_lt_lem_158 2)
    (core_arithmetic_exists_lem_630 : ∀ s x y (d : (C.S x).Dir) (d' : (C.S y).Dir), C.Edge ⟨x, d⟩ ⟨y, d'⟩ →
      IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S y).w d') (b s)) = -IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d) (b s)) ∧
      (0 < IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d) (b s)) → IsCoreArithmeticEqPred (C.S y).polynomial_rings_lt_lem_158 (b s) < IsCoreArithmeticEqPred (C.S x).polynomial_rings_lt_lem_158 (b s)) ∧
      (IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d) (b s)) < 0 → IsCoreArithmeticEqPred (C.S x).polynomial_rings_lt_lem_158 (b s) < IsCoreArithmeticEqPred (C.S y).polynomial_rings_lt_lem_158 (b s)) ∧
      (MatrixLinearExpansionNs ((C.S x).w d) (b s) → MatrixLinearExpansionNs ((C.S y).w d') (b s)) ∧
      ((C.S x).w d (card_iff_lem_12 D (b s)) = X → (C.S y).w d' (card_iff_lem_12 D (b s)) = X))
    (h_eq_hyp_7536 : ∀ s x (d : (C.S x).Dir), 0 < IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d) (b s)) → ∃ e', C.Edge ⟨x, d⟩ e')
    (h_step_hyp_6826 : ∀ s x (d : (C.S x).Dir), MatrixLinearExpansionNs ((C.S x).w d) (b s) → IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d) (b s)) < 0 →
      ∃ e', C.Edge ⟨x, d⟩ e')
    (h_step_hyp_47996 : ∀ s x, MatrixLinearExpansionNs (C.S x).polynomial_rings_lt_lem_158 (b s) → ∀ d, MatrixLinearExpansionNs ((C.S x).w d) (b s))
    (h_step_hyp_31850 : ∀ s x, MatrixLinearExpansionNs (C.S x).polynomial_rings_lt_lem_158 (b s) → IsCoreArithmeticEqPred (C.S x).polynomial_rings_lt_lem_158 (b s) < 1 → ∀ d,
      IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d) (b s)) ≠ 0 →
        ∃ d', IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d') (b s)) * IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d) (b s)) < 0)
    (h_not_hyp_184 : ∀ s x, ¬ ConvexMeasureNs1152 (C.S x) a → IsCoreArithmeticEqPred (C.S x).polynomial_rings_lt_lem_158 (b s) = 1 →
      ∀ d, IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d) (b s)) = 0)
    (hle : ∀ s x, IsCoreArithmeticEqPred (C.S x).polynomial_rings_lt_lem_158 (b s) ≤ 1)
    (h_step_hyp_41494 : ∀ s x d0, IsCoreArithmeticEqPred (C.S x).polynomial_rings_lt_lem_158 (b s) < 1 → ¬ MatrixLinearExpansionNs (C.S x).polynomial_rings_lt_lem_158 (b s) →
      MatrixLinearExpansionNs ((C.S x).w d0) (b s) →
      X = (C.S x).polynomial_rings_lt_lem_158 2 * IsCoreArithmeticEqPred (C.S x).polynomial_rings_lt_lem_158 (b s) ^ 4 * L ^ 2 ∧
      ((∃ d, (MatrixLinearExpansionNs ((C.S x).w d) (b s) ∧ IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d) (b s)) < 0) ∧
          (C.S x).w d (card_iff_lem_12 D (b s)) = X) ∨
        ∃ d d', d ≠ d' ∧ (MatrixLinearExpansionNs ((C.S x).w d) (b s) ∧ IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d) (b s)) < 0) ∧
          (MatrixLinearExpansionNs ((C.S x).w d') (b s) ∧ IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d') (b s)) < 0)))
    (h_step_hyp_4550 : ∀ s x, MatrixLinearExpansionNs (C.S x).polynomial_rings_lt_lem_158 (b s) →
      (C.S x).polynomial_rings_lt_lem_158 (card_iff_lem_12 D (b s)) < X ∨ ∀ d, (C.S x).w d (card_iff_lem_12 D (b s)) = X)
    (h_exp_hyp_36 : ∀ s x, ConvexMeasureNs1152 (C.S x) a → (C.S x).polynomial_rings_lt_lem_158 (card_iff_lem_12 D (b s)) < X)
    (hw0 : ∀ s x d, (C.S x).w d (card_iff_lem_12 D (b s)) = X → (C.S x).polynomial_rings_lt_lem_158 (card_iff_lem_12 D (b s)) = X)
    (hsplit : ∀ x, ConvexMeasureNs1152 (C.S x) a → ∃ d1 d2 : (C.S x).Dir, d1 ≠ d2 ∧
      0 < IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d1) (b false)) ∧
      0 < IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d2) (b true)) ∧ ∀ s, MatrixLinearExpansionNs (C.S x).polynomial_rings_lt_lem_158 (b s))
    (h_step_hyp_9872 : ∃ x, ConvexMeasureNs1152 (C.S x) a) :
    ∃ x s, ∃ d0 : (C.S x).Dir, IsCoreArithmeticEqPred (C.S x).polynomial_rings_lt_lem_158 (b s) < 1 ∧ ¬ MatrixLinearExpansionNs (C.S x).polynomial_rings_lt_lem_158 (b s) ∧
      MatrixLinearExpansionNs ((C.S x).w d0) (b s) ∧ ∀ d, IsArtinGaloisLtPred44 (C.S x) (b s) d → TensorRestricts (C.S x) d := by
  have hfin : Finite C.V := C.finite
  have deriv_sum_eq_of_diff_lem_2 : ∀ s x, (∃ d, 0 < IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d) (b s)) ∧ MatrixLinearExpansionNs ((C.S x).w d) (b s) ∧
      (C.S x).w d (card_iff_lem_12 D (b s)) = X) →
      X < (C.S x).polynomial_rings_lt_lem_158 2 * IsCoreArithmeticEqPred (C.S x).polynomial_rings_lt_lem_158 (b s) ^ 4 * L ^ 2 → False := by
    intro s
    refine combinatorics_graph_prop_lem_88 (fun x => OrderDual.toDual (IsCoreArithmeticEqPred (C.S x).polynomial_rings_lt_lem_158 (b s))) _ ?_
    rintro x IH ⟨d, hd, hN, h_mem_hyp_2866⟩ hlt
    have hw := hw0 s x d h_mem_hyp_2866
    rcases (hle s x).lt_or_eq with hem | hem
    · by_cases val_fld_4070 : MatrixLinearExpansionNs (C.S x).polynomial_rings_lt_lem_158 (b s)
      · rcases h_step_hyp_4550 s x val_fld_4070 with h | h
        · exact absurd hw h.ne
        · obtain ⟨d', hd'⟩ := h_step_hyp_31850 s x val_fld_4070 hem d hd.ne'
          have hneg : IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d') (b s)) < 0 := by
            by_contra hc; have := not_lt.mp hc; nlinarith
          obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := h_step_hyp_6826 s x d' (h_step_hyp_47996 s x val_fld_4070 d') hneg
          obtain ⟨matrix_linear_eq_lem_1488, -, mvpoly_poly_ideal_exists_lem_42, hNe, hXe⟩ := core_arithmetic_exists_lem_630 s x e'.1 d' e'.2 matrix_linear_eq_zero_lem_1192
          exact IH e'.1 (OrderDual.toDual_lt_toDual.mpr (mvpoly_poly_ideal_exists_lem_42 hneg))
            ⟨e'.2, by rw [matrix_linear_eq_lem_1488]; omega, hNe (h_step_hyp_47996 s x val_fld_4070 d'), hXe (h d')⟩
            (combinatorics_graph_lt_lem_176 (h2 e'.1 x ▸ hlt) (mvpoly_poly_ideal_exists_lem_42 hneg).le)
      · have := (h_step_hyp_41494 s x d hem val_fld_4070 hN).1
        exact lt_irrefl _ (this ▸ hlt)
    · by_cases h_cont_hyp_126 : ConvexMeasureNs1152 (C.S x) a
      · exact absurd hw (h_exp_hyp_36 s x h_cont_hyp_126).ne
      · have := h_not_hyp_184 s x h_cont_hyp_126 hem d
        omega
  have artin_galois_eq_lem_6832 : ∀ s y, ¬ H.core y → IsCoreArithmeticEqPred (C.S y).polynomial_rings_lt_lem_158 (b s) < 1 → IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S y).w (H.up y)) (b s)) < 0 →
      MatrixLinearExpansionNs ((C.S y).w (H.up y)) (b s) → ∃ r, ¬ H.core r ∧ H.height r ≤ H.height y ∧
      IsCoreArithmeticEqPred (C.S r).polynomial_rings_lt_lem_158 (b s) < 1 ∧ ¬ MatrixLinearExpansionNs (C.S r).polynomial_rings_lt_lem_158 (b s) ∧ ∃ d0, MatrixLinearExpansionNs ((C.S r).w d0) (b s) := by
    intro s
    refine combinatorics_graph_prop_lem_88 H.height _ ?_
    intro y IH hc hem hu h_le_hyp_1094
    by_cases val_fld_4070 : MatrixLinearExpansionNs (C.S y).polynomial_rings_lt_lem_158 (b s)
    · obtain ⟨d, hd⟩ := h_step_hyp_31850 s y val_fld_4070 hem (H.up y) hu.ne
      have hpos : 0 < IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S y).w d) (b s)) := by
        by_contra h; have := not_lt.mp h; nlinarith
      obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := h_eq_hyp_7536 s y d hpos
      rcases H.side _ _ matrix_linear_eq_zero_lem_1192 with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨h_mem_hyp_4048, -⟩
      · obtain ⟨matrix_linear_eq_lem_1488, hdn, -, hNe, -⟩ := core_arithmetic_exists_lem_630 s y e'.1 d e'.2 matrix_linear_eq_zero_lem_1192
        rw [hu'] at matrix_linear_eq_lem_1488 hNe
        obtain ⟨r, hr1, norm_le_lem_480, h_le_hyp_5428⟩ := IH e'.1 hh hc' ((hdn hpos).trans hem) (by rw [matrix_linear_eq_lem_1488]; omega)
          (hNe (h_step_hyp_47996 s y val_fld_4070 d))
        exact ⟨r, hr1, norm_le_lem_480.trans hh.le, h_le_hyp_5428⟩
      · have h_step_hyp_27074 : d = H.up y := hdu
        rw [h_step_hyp_27074] at hpos; omega
      · exact absurd h_mem_hyp_4048 hc
    · exact ⟨y, hc, le_rfl, hem, val_fld_4070, _, h_le_hyp_1094⟩
  have matrix_linear_eq_lem_5466 : ∀ s y, ¬ H.core y → 0 < IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S y).w (H.up y)) (b s)) →
      MatrixLinearExpansionNs ((C.S y).w (H.up y)) (b s) →
      X < (C.S y).polynomial_rings_lt_lem_158 2 * IsCoreArithmeticEqPred (C.S y).polynomial_rings_lt_lem_158 (b s) ^ 4 * L ^ 2 →
      ∃ m, ¬ H.core m ∧ H.height m ≤ H.height y ∧ ConvexMeasureNs1152 (C.S m) a := by
    intro s
    refine combinatorics_graph_prop_lem_88 H.height _ ?_
    intro y IH hc hu h_le_hyp_1094 hlt
    rcases (hle s y).lt_or_eq with hem | hem
    · by_cases val_fld_4070 : MatrixLinearExpansionNs (C.S y).polynomial_rings_lt_lem_158 (b s)
      · obtain ⟨d, hd⟩ := h_step_hyp_31850 s y val_fld_4070 hem (H.up y) hu.ne'
        have hneg : IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S y).w d) (b s)) < 0 := by
          by_contra h; have := not_lt.mp h; nlinarith
        obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := h_step_hyp_6826 s y d (h_step_hyp_47996 s y val_fld_4070 d) hneg
        rcases H.side _ _ matrix_linear_eq_zero_lem_1192 with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨h_mem_hyp_4048, -⟩
        · obtain ⟨matrix_linear_eq_lem_1488, -, mvpoly_poly_ideal_exists_lem_42, hNe, -⟩ := core_arithmetic_exists_lem_630 s y e'.1 d e'.2 matrix_linear_eq_zero_lem_1192
          rw [hu'] at matrix_linear_eq_lem_1488 hNe
          obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508, prop_fld_212⟩ := IH e'.1 hh hc' (by rw [matrix_linear_eq_lem_1488]; omega) (hNe (h_step_hyp_47996 s y val_fld_4070 d))
            (combinatorics_graph_lt_lem_176 (h2 e'.1 y ▸ hlt) (mvpoly_poly_ideal_exists_lem_42 hneg).le)
          exact ⟨m, hm1, matrix_linear_eq_zero_lem_508.trans hh.le, prop_fld_212⟩
        · have h_step_hyp_27074 : d = H.up y := hdu
          rw [h_step_hyp_27074] at hneg; omega
        · exact absurd h_mem_hyp_4048 hc
      · have := (h_step_hyp_41494 s y _ hem val_fld_4070 h_le_hyp_1094).1
        exact absurd (this ▸ hlt) (lt_irrefl _)
    · by_cases h_cont_hyp_126 : ConvexMeasureNs1152 (C.S y) a
      · exact ⟨y, hc, le_rfl, h_cont_hyp_126⟩
      · have := h_not_hyp_184 s y h_cont_hyp_126 hem (H.up y)
        omega
  have h_step_hyp_13824 : ∀ s r d0, IsCoreArithmeticEqPred (C.S r).polynomial_rings_lt_lem_158 (b s) < 1 → ¬ MatrixLinearExpansionNs (C.S r).polynomial_rings_lt_lem_158 (b s) →
      MatrixLinearExpansionNs ((C.S r).w d0) (b s) →
      X = (C.S r).polynomial_rings_lt_lem_158 2 * IsCoreArithmeticEqPred (C.S r).polynomial_rings_lt_lem_158 (b s) ^ 4 * L ^ 2 ∧
      ∃ d d', d ≠ d' ∧ (MatrixLinearExpansionNs ((C.S r).w d) (b s) ∧ IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S r).w d) (b s)) < 0) ∧
        (MatrixLinearExpansionNs ((C.S r).w d') (b s) ∧ IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S r).w d') (b s)) < 0) := by
    intro s r d0 hem val_fld_4070 hN
    obtain ⟨hXe, h | h⟩ := h_step_hyp_41494 s r d0 hem val_fld_4070 hN
    · obtain ⟨d, ⟨h_tot_deg_le_hyp_6, hneg⟩, h_mem_hyp_2866⟩ := h
      obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := h_step_hyp_6826 s r d h_tot_deg_le_hyp_6 hneg
      obtain ⟨matrix_linear_eq_lem_1488, -, mvpoly_poly_ideal_exists_lem_42, hNe, h_step_hyp_9596⟩ := core_arithmetic_exists_lem_630 s r e'.1 d e'.2 matrix_linear_eq_zero_lem_1192
      exact (deriv_sum_eq_of_diff_lem_2 s e'.1 ⟨e'.2, by rw [matrix_linear_eq_lem_1488]; omega, hNe h_tot_deg_le_hyp_6, h_step_hyp_9596 h_mem_hyp_2866⟩
        (h2 e'.1 r ▸ combinatorics_graph_lt_lem_316 hX hXe (mvpoly_poly_ideal_exists_lem_42 hneg))).elim
    · exact ⟨hXe, h⟩
  have h_finrank_le_hyp_142 : ∀ s r (d : (C.S r).Dir) (e' : Σ x, (C.S x).Dir),
      X = (C.S r).polynomial_rings_lt_lem_158 2 * IsCoreArithmeticEqPred (C.S r).polynomial_rings_lt_lem_158 (b s) ^ 4 * L ^ 2 → MatrixLinearExpansionNs ((C.S r).w d) (b s) →
      IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S r).w d) (b s)) < 0 → C.Edge ⟨r, d⟩ e' → ¬ H.core e'.1 → e'.2 = H.up e'.1 →
      ∃ m, ¬ H.core m ∧ H.height m ≤ H.height e'.1 ∧ ConvexMeasureNs1152 (C.S m) a := by
    intro s r d e' hXe h_tot_deg_le_hyp_6 hneg matrix_linear_eq_zero_lem_1192 hc' hu'
    obtain ⟨matrix_linear_eq_lem_1488, -, mvpoly_poly_ideal_exists_lem_42, hNe, -⟩ := core_arithmetic_exists_lem_630 s r e'.1 d e'.2 matrix_linear_eq_zero_lem_1192
    rw [hu'] at matrix_linear_eq_lem_1488 hNe
    exact matrix_linear_eq_lem_5466 s e'.1 hc' (by rw [matrix_linear_eq_lem_1488]; omega) (hNe h_tot_deg_le_hyp_6)
      (h2 e'.1 r ▸ combinatorics_graph_lt_lem_316 hX hXe (mvpoly_poly_ideal_exists_lem_42 hneg))
  have hrd : ∀ s r d0, ¬ H.core r → IsCoreArithmeticEqPred (C.S r).polynomial_rings_lt_lem_158 (b s) < 1 → ¬ MatrixLinearExpansionNs (C.S r).polynomial_rings_lt_lem_158 (b s) →
      MatrixLinearExpansionNs ((C.S r).w d0) (b s) → ∃ m, ¬ H.core m ∧ H.height m < H.height r ∧ ConvexMeasureNs1152 (C.S m) a := by
    intro s r d0 hc hem val_fld_4070 hN
    obtain ⟨hXe, d, d', h_diff_on_diff_hyp_6, ⟨h_tot_deg_le_hyp_6, hd⟩, ⟨h_dvd_hyp_80, hd'⟩⟩ := h_step_hyp_13824 s r d0 hem val_fld_4070 hN
    have key : ∀ mvpoly_poly_det_exists_lem_2 : (C.S r).Dir, mvpoly_poly_det_exists_lem_2 ≠ H.up r → MatrixLinearExpansionNs ((C.S r).w mvpoly_poly_det_exists_lem_2) (b s) →
        IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S r).w mvpoly_poly_det_exists_lem_2) (b s)) < 0 →
        ∃ m, ¬ H.core m ∧ H.height m < H.height r ∧ ConvexMeasureNs1152 (C.S m) a := by
      intro mvpoly_poly_det_exists_lem_2 coeff_ne_zero_of_val_lem h_le_hyp_12796 hn
      obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := h_step_hyp_6826 s r mvpoly_poly_det_exists_lem_2 h_le_hyp_12796 hn
      rcases H.side _ _ matrix_linear_eq_zero_lem_1192 with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨h_mem_hyp_4048, -⟩
      · obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508, prop_fld_212⟩ := h_finrank_le_hyp_142 s r mvpoly_poly_det_exists_lem_2 e' hXe h_le_hyp_12796 hn matrix_linear_eq_zero_lem_1192 hc' hu'
        exact ⟨m, hm1, lt_of_le_of_lt matrix_linear_eq_zero_lem_508 hh, prop_fld_212⟩
      · exact absurd hdu coeff_ne_zero_of_val_lem
      · exact absurd h_mem_hyp_4048 hc
    by_cases h : d = H.up r
    · exact key d' (fun h' => h_diff_on_diff_hyp_6 (h.trans h'.symm)) h_dvd_hyp_80 hd'
    · exact key d h h_tot_deg_le_hyp_6 hd
  have hno : ∀ x, ¬ H.core x → ¬ ConvexMeasureNs1152 (C.S x) a := by
    refine combinatorics_graph_prop_lem_88 H.height _ ?_
    intro x IH hc h_cont_hyp_126
    obtain ⟨d1, d2, h_diff_on_diff_hyp_6, hp1, hp2, hN⟩ := hsplit x h_cont_hyp_126
    have key : ∀ s (d : (C.S x).Dir), d ≠ H.up x → 0 < IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d) (b s)) → False := by
      intro s d coeff_ne_zero_of_val_lem hpos
      obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := h_eq_hyp_7536 s x d hpos
      rcases H.side _ _ matrix_linear_eq_zero_lem_1192 with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨h_mem_hyp_4048, -⟩
      · obtain ⟨matrix_linear_eq_lem_1488, hdn, -, hNe, -⟩ := core_arithmetic_exists_lem_630 s x e'.1 d e'.2 matrix_linear_eq_zero_lem_1192
        rw [hu'] at matrix_linear_eq_lem_1488 hNe
        obtain ⟨r, hr1, norm_le_lem_480, h_le_hyp_5428, h_step_hyp_51420, d0, h_eq_hyp_5682⟩ :=
          artin_galois_eq_lem_6832 s e'.1 hc' (lt_of_lt_of_le (hdn hpos) (hle s x))
          (by rw [matrix_linear_eq_lem_1488]; omega) (hNe (h_step_hyp_47996 s x (hN s) d))
        obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508, prop_fld_212⟩ := hrd s r d0 hr1 h_le_hyp_5428 h_step_hyp_51420 h_eq_hyp_5682
        exact IH m ((lt_of_lt_of_le matrix_linear_eq_zero_lem_508 norm_le_lem_480).trans hh) hm1 prop_fld_212
      · exact coeff_ne_zero_of_val_lem hdu
      · exact hc h_mem_hyp_4048
    by_cases h : d1 = H.up x
    · exact key true d2 (fun h' => h_diff_on_diff_hyp_6 (h.trans h'.symm)) hp2
    · exact key false d1 h hp1
  have hrc : ∀ s r d0, IsCoreArithmeticEqPred (C.S r).polynomial_rings_lt_lem_158 (b s) < 1 → ¬ MatrixLinearExpansionNs (C.S r).polynomial_rings_lt_lem_158 (b s) →
      MatrixLinearExpansionNs ((C.S r).w d0) (b s) →
      H.core r := by
    intro s r d0 hem val_fld_4070 hN
    by_contra hc
    obtain ⟨m, hm1, -, prop_fld_212⟩ := hrd s r d0 hc hem val_fld_4070 hN
    exact hno m hm1 prop_fld_212
  have matrix_eq_lem_1888 : ∀ s x (d : (C.S x).Dir), H.core x → 0 < IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d) (b s)) →
      MatrixLinearExpansionNs ((C.S x).w d) (b s) → IsCoreArithmeticEqPred (C.S x).polynomial_rings_lt_lem_158 (b s) ≤ 1 → ∃ y, H.core y ∧
      IsCoreArithmeticEqPred (C.S y).polynomial_rings_lt_lem_158 (b s) < IsCoreArithmeticEqPred (C.S x).polynomial_rings_lt_lem_158 (b s) ∧ ∃ d', IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S y).w d') (b s)) < 0 ∧
      MatrixLinearExpansionNs ((C.S y).w d') (b s) := by
    intro s x d hcx hpos h_tot_deg_le_hyp_6 h_val_hyp_138
    obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := h_eq_hyp_7536 s x d hpos
    obtain ⟨matrix_linear_eq_lem_1488, hdn, -, hNe, -⟩ := core_arithmetic_exists_lem_630 s x e'.1 d e'.2 matrix_linear_eq_zero_lem_1192
    rcases H.side _ _ matrix_linear_eq_zero_lem_1192 with ⟨hc', hu', hh⟩ | ⟨h_eq_hyp_8606, -⟩ | ⟨-, h_mem_hyp_4048, -⟩
    · rw [hu'] at matrix_linear_eq_lem_1488 hNe
      obtain ⟨r, hr1, -, h_le_hyp_5428, h_step_hyp_51420, d0, h_eq_hyp_5682⟩ := artin_galois_eq_lem_6832 s e'.1 hc' (lt_of_lt_of_le (hdn hpos) h_val_hyp_138)
        (by rw [matrix_linear_eq_lem_1488]; omega) (hNe h_tot_deg_le_hyp_6)
      exact absurd (hrc s r d0 h_le_hyp_5428 h_step_hyp_51420 h_eq_hyp_5682) hr1
    · exact absurd hcx h_eq_hyp_8606
    · exact ⟨e'.1, h_mem_hyp_4048, hdn hpos, e'.2, by rw [matrix_linear_eq_lem_1488]; omega, hNe h_tot_deg_le_hyp_6⟩
  have hcf : ∀ s x, H.core x → IsCoreArithmeticEqPred (C.S x).polynomial_rings_lt_lem_158 (b s) < 1 → (∃ d', IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d') (b s)) < 0 ∧
      MatrixLinearExpansionNs ((C.S x).w d') (b s)) → ∃ y, ∃ d0 : (C.S y).Dir, IsCoreArithmeticEqPred (C.S y).polynomial_rings_lt_lem_158 (b s) < 1 ∧
      ¬ MatrixLinearExpansionNs (C.S y).polynomial_rings_lt_lem_158 (b s) ∧ MatrixLinearExpansionNs ((C.S y).w d0) (b s) ∧
      ∀ d, IsArtinGaloisLtPred44 (C.S y) (b s) d → TensorRestricts (C.S y) d := by
    intro s
    refine combinatorics_graph_prop_lem_88 (fun x => IsCoreArithmeticEqPred (C.S x).polynomial_rings_lt_lem_158 (b s)) _ ?_
    rintro x IH hcx hem ⟨d', hd', h_dvd_hyp_80⟩
    by_cases val_fld_4070 : MatrixLinearExpansionNs (C.S x).polynomial_rings_lt_lem_158 (b s)
    · obtain ⟨d, hd⟩ := h_step_hyp_31850 s x val_fld_4070 hem d' hd'.ne
      have hpos : 0 < IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d) (b s)) := by
        by_contra h; have := not_lt.mp h; nlinarith
      obtain ⟨y, h_mem_hyp_4048, hlt, hy⟩ := matrix_eq_lem_1888 s x d hcx hpos (h_step_hyp_47996 s x val_fld_4070 d) hem.le
      exact IH y hlt h_mem_hyp_4048 (hlt.trans hem) hy
    · refine ⟨x, d', hem, val_fld_4070, h_dvd_hyp_80, fun d hg => ?_⟩
      have hg' : MatrixLinearExpansionNs ((C.S x).w d) (b s) ∧ IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred ((C.S x).w d) (b s)) < 0 := hg
      obtain ⟨hXe, -⟩ := h_step_hyp_13824 s x d' hem val_fld_4070 h_dvd_hyp_80
      obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := h_step_hyp_6826 s x d hg'.1 hg'.2
      rcases H.side _ _ matrix_linear_eq_zero_lem_1192 with ⟨hc', hu', -⟩ | ⟨h_eq_hyp_8606, -⟩ | ⟨-, -, hres, -⟩
      · obtain ⟨m, hm1, -, prop_fld_212⟩ := h_finrank_le_hyp_142 s x d e' hXe hg'.1 hg'.2 matrix_linear_eq_zero_lem_1192 hc' hu'
        exact absurd prop_fld_212 (hno m hm1)
      · exact absurd hcx h_eq_hyp_8606
      · exact hres
  obtain ⟨x0, hx0⟩ := h_step_hyp_9872
  have hc0 : H.core x0 := by_contra fun h => hno x0 h hx0
  obtain ⟨d1, -, -, hp1, -, hN⟩ := hsplit x0 hx0
  obtain ⟨y, h_mem_hyp_4048, hlt, hy⟩ := matrix_eq_lem_1888 false x0 d1 hc0 hp1 (h_step_hyp_47996 false x0 (hN false) d1) (hle false x0)
  obtain ⟨r, hr⟩ := hcf false y h_mem_hyp_4048 (lt_of_lt_of_le hlt (hle false x0)) hy
  exact ⟨r, false, hr⟩

theorem combinatorics_graph_prop_lem_434 (hC : Choice) (hF : IsWittSubspaceLePred176) (hE : IsWittSubspaceNeZeroPred48) (hM : IsWittSubspaceIffPred4) (hL : IsArtinGaloisExistsPred340)
    (hI : ArtinGaloisDegreeNs) (hS : IsCoreArithmeticExistsPred20) (hR : ArtinGaloisStruct442) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => sum_eq_lem_2612 D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a)
    (hm : IsArtinGaloisNePred2 K a) (hB : ArtinGaloisStruct12 D a ⊆ B) (H : Core C) (X L : Γ) (i : Fin 3)
    (h_mem_hyp_3848 : ∀ x s, Flat (C.S x) (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) X ∧
      IsArtinGaloisExistsPred454 (C.S x) (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) L)
    (hlt : ∀ x, X < (C.S x).polynomial_rings_lt_lem_158 2 * L ^ 2)
    (h_step_hyp_6826 : ∀ x s (d : (C.S x).Dir), IsArtinGaloisLtPred44 (C.S x) (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) d →
      ∃ e', C.Edge ⟨x, d⟩ e')
    (h_cont_hyp_126 : ∀ x s, ConvexMeasureNs1152 (C.S x) a → ConvexMeasureNs1152 (C.S x) (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) ∧
      matrix_linear_eq_of_mvpoly_poly_lem_4 (C.S x).polynomial_rings_lt_lem_158 (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) = 1) :
    ∃ x s, ∃ d0 : (C.S x).Dir, IsCoreArithmeticEqPred (C.S x).polynomial_rings_lt_lem_158 (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) < 1 ∧
      ¬ MatrixLinearExpansionNs (C.S x).polynomial_rings_lt_lem_158 (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) ∧
      MatrixLinearExpansionNs ((C.S x).w d0) (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) ∧
      ∀ d, IsArtinGaloisLtPred44 (C.S x) (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) d → TensorRestricts (C.S x) d := by
  have h_le_hyp_11242 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_exists_hyp_20 : ∀ s, CoreArithmeticOneNs D (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) := fun s =>
    ((hC K F D (C.S C.root).polynomial_rings_lt_lem_158 (C.S C.root).δ0 a (algebraMap K F z)
      (by simpa using (C.S C.root).small) (C.S C.root).matrix_linear_eq_lem_1908 h_le_hyp_11242 ha) (i, s)).1
  have hX : X ≠ 0 := (h_mem_hyp_3848 C.root false).1.1
  have matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 X = 0 := (h_mem_hyp_3848 C.root false).1.2.1
  have hIn := fun x s => hI K F D (C.S x) _ z X hz (h_exists_hyp_20 s) L (h_mem_hyp_3848 x s).1 (h_mem_hyp_3848 x s).2
  obtain ⟨h_step_hyp_9872, -⟩ := hL K F D a z B C hz ha hm hB H
  refine combinatorics_graph_prop_lem_220 C H a (fun s => fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) X L hX
    (fun x y => (combinatorics_graph_eq_lem_282 a _ B C x).trans (combinatorics_graph_eq_lem_282 a _ B C y).symm)
    (fun s x y d d' he => combinatorics_graph_prop_lem_784 hM D a _ h_le_hyp_11242 ha B C X hX matrix_linear_eq_lem_1488
      (D.map_algebraMap z) (i, s) (h_exists_hyp_20 s) he)
    (fun s x d hd => combinatorics_graph_exists_lem_346 hF hE D a z B C hz ha hm hB x (i, s) d hd.ne')
    (fun s x d h1 h2 => h_step_hyp_6826 x s d ⟨h1, h2⟩)
    (fun s x h d => combinatorics_graph_prop_lem_656 (C.S x) _ (h_exists_hyp_20 s).ne h d)
    (fun s x hN hem d hd => combinatorics_graph_exists_lem_256 (C.S x) _ (h_exists_hyp_20 s) hN hem d hd)
    (fun s x h_cont_hyp_126 h1 d => combinatorics_graph_eq_zero_lem_528 (C.S x) a z hz ha i s h_cont_hyp_126 h1 d)
    (fun s x => combinatorics_graph_le_lem_1526 _ _) ?_
    (fun s x hN => (hIn x s).1 hN)
    (fun s x h => (((hIn x s).2 (hlt x) (h_cont_hyp_126 x s h).2).2 (h_cont_hyp_126 x s h).1).1)
    (fun s x d h => combinatorics_graph_eq_lem_4574 (C.S x) _ X hX matrix_linear_eq_lem_1488 d h)
    (fun x h => combinatorics_graph_prop_lem_1344 hI (C.S x) a z hz i X L h_exists_hyp_20 (h_mem_hyp_3848 x) (hlt x)
      (fun s => h_cont_hyp_126 x s h)) h_step_hyp_9872
  intro s x d0 hem hN val_fld_4070
  obtain ⟨h1, h2 | ⟨h3, -⟩⟩ := hR K F D (C.S x) _ z X hz (h_exists_hyp_20 s) L d0 (h_mem_hyp_3848 x s).1 (h_mem_hyp_3848 x s).2 hem
    hN val_fld_4070
  · exact ⟨h1, Or.inl h2⟩
  · exact ⟨h1, Or.inr h3⟩

end CombinatoricsGraphNs872

open CombinatoricsGraphNs872 in
theorem combinatorics_graph_eq_lem_5120 : IsCoreArithmeticEqPred2944 := by
  intro hC hF hE hM hL hI hS hR K F _ _ _ _ _ D a z B C hz ha hm hB H X i L h_mem_hyp_3848 x
  have h_le_hyp_11242 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_exists_hyp_20 : ∀ s, CoreArithmeticOneNs D (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) := fun s =>
    ((hC K F D (C.S C.root).polynomial_rings_lt_lem_158 (C.S C.root).δ0 a (algebraMap K F z)
      (by simpa using (C.S C.root).small) (C.S C.root).matrix_linear_eq_lem_1908 h_le_hyp_11242 ha) (i, s)).1
  have h_step_hyp_61624 : ∀ y s, Flat (C.S y) (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) X ∧
      IsArtinGaloisExistsPred454 (C.S y) (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) L := by
    intro y s
    cases s
    · simpa [fourCycleEndpoints] using h_mem_hyp_3848 y
    · have h0 : CoreArithmeticOneNs D (lin_indep_exists_lem (algebraMap K F z) i a) := by simpa [fourCycleEndpoints] using h_exists_hyp_20 false
      simpa [fourCycleEndpoints] using hS K F D (C.S y) (lin_indep_exists_lem (algebraMap K F z) i a) z X hz h0 L (h_mem_hyp_3848 y).1 (h_mem_hyp_3848 y).2
  by_contra hx
  have hlt : ∀ y, X < (C.S y).polynomial_rings_lt_lem_158 2 * L ^ 2 := by
    intro y
    rw [combinatorics_graph_eq_lem_282 a _ B C y, ← combinatorics_graph_eq_lem_282 a _ B C x]
    exact not_le.mp hx
  obtain ⟨y, s, d0, hem, hN, val_fld_4070, hres⟩ := combinatorics_graph_prop_lem_434 hC hF hE hM hL hI hS hR D a z B C hz ha hm
    hB H X L i h_step_hyp_61624 hlt (fun y s d hd => combinatorics_graph_exists_lem_346 hF hE D a z B C hz ha hm hB y (i, s) d hd.2.ne)
    (fun y s h_cont_hyp_126 => combinatorics_graph_eq_lem_1976 (C.S y) a z hz ha (i, s) h_cont_hyp_126)
  obtain ⟨h_fin_place_prod_eq_hyp_2, h_step_hyp_47926⟩ := hR K F D (C.S y) _ z X hz (h_exists_hyp_20 s) L d0 (h_step_hyp_61624 y s).1 (h_step_hyp_61624 y s).2 hem hN val_fld_4070
  obtain ⟨matrix_linear_le_lem_662, h2, h3, hp⟩ := combinatorics_graph_le_lem_200 (C.S y) _ X L (h_exists_hyp_20 s) (h_step_hyp_61624 y s).1 (h_step_hyp_61624 y s).2 hem hN h_fin_place_prod_eq_hyp_2
  obtain ⟨κ, hl, hg⟩ := combinatorics_graph_prop_lem_1332 (C.S y) _ L (h_exists_hyp_20 s) (h_step_hyp_61624 y s).2 hem hN matrix_linear_le_lem_662 h2 h3 hp
  have matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 X = 0 := (h_step_hyp_61624 y s).1.2.1
  rcases h_step_hyp_47926 with ⟨d, hgd, hd⟩ | ⟨⟨d, -, -, hgd, -⟩, hnb⟩
  · exact combinatorics_graph_prop_lem_1306 (C.S y) _ X d κ (h_exists_hyp_20 s) matrix_linear_eq_lem_1488 hem (h2.trans h3.symm) hl hg (hres d hgd) (Or.inl hd)
  · exact combinatorics_graph_prop_lem_1306 (C.S y) _ X d κ (h_exists_hyp_20 s) matrix_linear_eq_lem_1488 hem (h2.trans h3.symm) hl hg (hres d hgd)
      (Or.inr (hnb d))

end Arithmetic2.ArtinGaloisNs1284
