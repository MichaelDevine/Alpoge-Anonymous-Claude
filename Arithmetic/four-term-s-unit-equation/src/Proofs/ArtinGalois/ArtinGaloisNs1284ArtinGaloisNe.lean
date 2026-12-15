import Proofs.ArtinGalois.ArtinGaloisNs1284AbsSumNe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1284

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 IntermediateField


namespace ArtinGaloisNs3208

def IsArtinGaloisNeZeroPred38 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  (c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3)) ^ 2 * (c 0 + c 1) ^ 2 / c 3 ^ 6

theorem artin_galois_le_lem_1462 {γ γ' : Γ} (h0 : γ ≠ 0) (h1 : γ' ≠ 0) (hl : matrixLinearDef_900 γ = matrixLinearDef_900 γ')
    (hle : γ ≤ γ') : IsPolynomialRingsIffPred48 γ' ≤ IsPolynomialRingsIffPred48 γ := by
  unfold matrixLinearDef_900 at hl
  unfold IsPolynomialRingsIffPred48
  rw [dif_neg h0] at hl ⊢
  rw [dif_neg h1] at hl ⊢
  have h := (WithZero.unzero_le_unzero h0 h1).2 hle
  have h' : Multiplicative.toAdd (WithZero.unzero h0) ≤
      Multiplicative.toAdd (WithZero.unzero h1) := Multiplicative.toAdd_le.2 h
  rcases Prod.Lex.le_iff.1 h' with h2 | ⟨_, h2⟩
  · exact absurd hl (ne_of_lt h2)
  · linarith

theorem artin_galois_eq_lem_10034 {γ γ' : Γ} (h0 : γ ≠ 0) (h1 : γ' ≠ 0) (hl : matrixLinearDef_900 γ = matrixLinearDef_900 γ')
    (ho : IsPolynomialRingsIffPred48 γ = IsPolynomialRingsIffPred48 γ') : γ = γ' := by
  unfold matrixLinearDef_900 at hl
  unfold IsPolynomialRingsIffPred48 at ho
  rw [dif_neg h0, dif_neg h1] at hl ho
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_unzero h1]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by linarith)

theorem artin_galois_eq_lem_780 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (g : F) (h : ∀ d, S.w d g ≤ S.polynomial_rings_lt_lem_158 g) : ∀ d, S.w d g = S.polynomial_rings_lt_lem_158 g := by
  intro d
  by_cases hg : g = 0
  · subst hg
    simp
  have hn : ∀ e, S.w e g ≠ 0 := fun e => (Valuation.ne_zero_iff _).2 hg
  have core_arithmetic_le_lem_1142 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hpos : ∀ e, 0 ≤ IsPolynomialRingsIffPred48 (S.w e g) := by
    intro e
    have := artin_galois_le_lem_1462 (hn e) core_arithmetic_le_lem_1142 (S.size e g) (h e)
    rw [S.prop_fld_810 g] at this
    exact this
  have hfin : Function.HasFiniteSupport fun e => IsPolynomialRingsIffPred48 (S.w e g) := S.fin g
  have witt_subspace_eq_zero_lem_174 : IsPolynomialRingsIffPred48 (S.w d g) = 0 := by
    have h1 := single_le_finsum d hfin hpos
    rw [S.sum g] at h1
    exact le_antisymm h1 (hpos d)
  exact artin_galois_eq_lem_10034 (hn d) core_arithmetic_le_lem_1142 (S.size d g) (by rw [witt_subspace_eq_zero_lem_174, S.prop_fld_810 g])

theorem artin_galois_ne_zero_lem_752 {γ : Γ} (h : matrixLinearDef_900 γ < 0) : γ < 1 := by
  have h0 : γ ≠ 0 := by
    rintro rfl
    simp [matrixLinearDef_900] at h
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : matrixLinearDef_900 (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 := by
    simp [matrixLinearDef_900, h0]
  rw [hl] at h
  rw [WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff]
  left
  simpa using h

theorem artin_galois_lt_lem_744 {γ : Γ} (h0 : γ ≠ 0) (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 γ = 0) (h : γ < 1) : matrixLinearDef_900 γ < 0 := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : matrixLinearDef_900 (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 := by
    simp [matrixLinearDef_900, h0]
  have ho : (ofLex (Multiplicative.toAdd m)).2 = 0 := by
    have e : IsPolynomialRingsIffPred48 (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
      simp [IsPolynomialRingsIffPred48, h0]
    rw [e] at matrix_linear_eq_lem_1488
    exact neg_eq_zero.mp matrix_linear_eq_lem_1488
  rw [hl]
  rw [WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨-, h⟩
  · simpa using h
  · simp [ho] at h

theorem artin_galois_lt_lem_262 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {x y : F} (h : S.polynomial_rings_lt_lem_158 x < S.polynomial_rings_lt_lem_158 y) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have hy0 : 0 < S.polynomial_rings_lt_lem_158 y := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  have h_step_hyp_37684 : 0 < S.w d y := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  by_cases hx : x = 0
  · simpa [hx] using h_step_hyp_37684
  have hg : S.polynomial_rings_lt_lem_158 (x / y) < 1 := by
    rw [Valuation.map_div]
    exact (div_lt_one₀ hy0).mpr h
  have hg0 : S.polynomial_rings_lt_lem_158 (x / y) ≠ 0 := (Valuation.ne_zero_iff _).mpr (div_ne_zero hx hy)
  have hlg := artin_galois_lt_lem_744 hg0 (S.prop_fld_810 _) hg
  rw [← S.size d] at hlg
  have hd := artin_galois_ne_zero_lem_752 hlg
  rw [Valuation.map_div] at hd
  exact (div_lt_one₀ h_step_hyp_37684).mp hd

theorem artin_galois_eq_lem_4628 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_le_lem w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold norm_le_lem
  refine le_antisymm (Finset.sup_le fun k _ => ?_) ?_
  · fin_cases k <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem artin_galois_lt_lem_460 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c < 1) :
    IsCoreArithmeticEqPred (S.w d) c < 1 ∧ IsCoreArithmeticEqPred (S.w d) (core_arithmetic_prop_lem_170 c) = 1 := by
  have val_fld_4070 : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    rw [artin_galois_eq_lem_4628]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0)))
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have matrix_linear_le_lem_662 : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) < max (S.polynomial_rings_lt_lem_158 (c 2)) (S.polynomial_rings_lt_lem_158 (c 3)) := by
    have h : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) < norm_le_lem S.polynomial_rings_lt_lem_158 c := (div_lt_one₀ val_fld_4070).mp hem
    rw [artin_galois_eq_lem_4628] at h
    by_contra h'
    rw [max_eq_left (not_lt.mp h')] at h
    exact lt_irrefl _ h
  obtain ⟨j, hj, h_le_hyp_950⟩ : ∃ j, S.polynomial_rings_lt_lem_158 (c j) = max (S.polynomial_rings_lt_lem_158 (c 2)) (S.polynomial_rings_lt_lem_158 (c 3)) ∧
      ∀ v : Valuation F Γ, v (c j) ≤ max (v (c 2)) (v (c 3)) := by
    rcases le_total (S.polynomial_rings_lt_lem_158 (c 2)) (S.polynomial_rings_lt_lem_158 (c 3)) with h | h
    · exact ⟨3, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨2, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  have core_arithmetic_exists_lem_828 := artin_galois_lt_lem_262 S d (x := c 0) (y := c j)
    (by rw [hj]; exact lt_of_le_of_lt (le_max_left _ _) matrix_linear_le_lem_662)
  have core_arithmetic_eq_lem_3242 := artin_galois_lt_lem_262 S d (x := c 1) (y := c j)
    (by rw [hj]; exact lt_of_le_of_lt (le_max_right _ _) matrix_linear_le_lem_662)
  have hlt : max (S.w d (c 0)) (S.w d (c 1)) < max (S.w d (c 2)) (S.w d (c 3)) :=
    lt_of_lt_of_le (max_lt core_arithmetic_exists_lem_828 core_arithmetic_eq_lem_3242) (h_le_hyp_950 _)
  have h_tot_deg_le_hyp_6 : norm_le_lem (S.w d) c = max (S.w d (c 2)) (S.w d (c 3)) := by
    rw [artin_galois_eq_lem_4628, max_eq_right hlt.le]
  have hpos : 0 < max (S.w d (c 2)) (S.w d (c 3)) := lt_of_le_of_lt zero_le hlt
  constructor
  · unfold IsCoreArithmeticEqPred
    rw [h_tot_deg_le_hyp_6]
    exact (div_lt_one₀ hpos).mpr hlt
  · have h_step_hyp_34094 : norm_le_lem (S.w d) (core_arithmetic_prop_lem_170 c) = norm_le_lem (S.w d) c := by
      rw [artin_galois_eq_lem_4628, artin_galois_eq_lem_4628 (S.w d) c, max_comm]
      simp [core_arithmetic_prop_lem_170]
    unfold IsCoreArithmeticEqPred
    rw [h_step_hyp_34094, h_tot_deg_le_hyp_6]
    simp only [core_arithmetic_prop_lem_170]
    exact div_self hpos.ne'


theorem artin_galois_exists_lem_990 (hC : Choice) (hT : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a) (i : Fin 3) (s : Bool)
    (hs : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a))) (d : S.Dir) :
    S.w d 2 < 1 ∧ ∃ s', CombinatoricsGraphNs72 D (S.w d) (S.δ d) (fourCycleEndpoints s' (lin_indep_exists_lem (algebraMap K F z) i a)) ∧
      IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z) =
        IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (fourCycleEndpoints s' (lin_indep_exists_lem (algebraMap K F z) i a)) ∧
      matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z) =
        IsCoreArithmeticLePred184 D (S.w d) (S.δ d) (fourCycleEndpoints s' (lin_indep_exists_lem (algebraMap K F z) i a)) ∧
      (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) < 1 → s' = s) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw0 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have hw : S.w d 2 < 1 := by
    have h := artin_galois_lt_lem_262 S d (x := 2) (y := 1) (by simpa using S.small)
    simpa using h
  obtain ⟨s', hs'⟩ := ((hT K F D S a z 1 hz ha).2 d).2.2 i ⟨s, hs⟩
  obtain ⟨hxi, abs_exists_lem_488, -⟩ :=
    (hC K F D (S.w d) (S.δ d) a (algebraMap K F z) hw (S.ap d) hζ ha (i, s')).2 hs'
  refine ⟨hw, s', hs', hxi, abs_exists_lem_488, fun hem => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  have hacc : ∀ b : Fin 4 → F, core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 b) = b := by
    intro b
    funext j
    fin_cases j <;> rfl
  have h_step_hyp_4914 : fourCycleEndpoints s' (lin_indep_exists_lem (algebraMap K F z) i a) =
      core_arithmetic_prop_lem_170 (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) := by
    cases s <;> cases s' <;> simp [fourCycleEndpoints, hacc] at coeff_ne_zero_of_val_lem ⊢
  have h_exists_hyp_20 := (hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) hw0 S.matrix_linear_eq_lem_1908 hζ ha (i, s)).1
  obtain ⟨hlt, heq⟩ := artin_galois_lt_lem_460 S d (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) h_exists_hyp_20.ne hem
  have hR : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a))) := by
    rw [← h_step_hyp_4914]; exact hs'
  unfold CombinatoricsGraphNs72 at hR
  split_ifs at hR with h
  · rw [heq] at h
    exact lt_irrefl _ h
  · rw [hacc] at hR
    rw [hR.1] at hlt
    exact lt_irrefl _ hlt

theorem artin_galois_eq_lem_10344 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    matrixLinearDef_900 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  unfold matrixLinearDef_900; simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]

theorem artin_galois_eq_lem_5250 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    IsPolynomialRingsIffPred48 (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  unfold IsPolynomialRingsIffPred48; simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]

theorem artin_galois_lt_lem_160 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : matrixLinearDef_900 x < matrixLinearDef_900 y) : x < y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [artin_galois_eq_lem_10344, artin_galois_eq_lem_10344] at h
  rw [WithZero.coe_lt_coe]
  show Multiplicative.toAdd u < Multiplicative.toAdd v
  exact Prod.Lex.lt_iff.2 (Or.inl h)

theorem artin_galois_le_lem_236 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : matrixLinearDef_900 x ≤ matrixLinearDef_900 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [artin_galois_eq_lem_10344, artin_galois_eq_lem_10344]
  rw [WithZero.coe_le_coe] at h
  change Multiplicative.toAdd u ≤ Multiplicative.toAdd v at h
  rcases Prod.Lex.le_iff.1 h with h' | h'
  · exact h'.le
  · exact h'.1.le

theorem artin_galois_lt_lem_300 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : IsPolynomialRingsIffPred48 x = IsPolynomialRingsIffPred48 y) (h : x < y) :
    matrixLinearDef_900 x < matrixLinearDef_900 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [artin_galois_eq_lem_10344, artin_galois_eq_lem_10344]
  rw [artin_galois_eq_lem_5250, artin_galois_eq_lem_5250, neg_inj] at ho
  rw [WithZero.coe_lt_coe] at h
  change Multiplicative.toAdd u < Multiplicative.toAdd v at h
  rcases Prod.Lex.lt_iff.1 h with h' | h'
  · exact h'
  · exact absurd h'.2 (by rw [ho]; exact lt_irrefl _)

theorem artin_galois_eq_lem_538 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, artin_galois_eq_lem_10344, artin_galois_eq_lem_10344, artin_galois_eq_lem_10344,
    toAdd_mul, ofLex_add, Prod.fst_add]

theorem abs_ne_zero_lem_240 {x : Γ} (hx : x ≠ 0) (n : ℕ) : matrixLinearDef_900 (x ^ n) = n * matrixLinearDef_900 x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← WithZero.coe_one, artin_galois_eq_lem_10344]
    rfl
  | succ n ih =>
    rw [pow_succ, artin_galois_eq_lem_538 (pow_ne_zero n hx) hx, ih]
    push_cast; ring

theorem artin_galois_eq_lem_5314 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    matrixLinearDef_900 (max x y) = max (matrixLinearDef_900 x) (matrixLinearDef_900 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (artin_galois_le_lem_236 hx hy h)]
  · rw [max_eq_left h, max_eq_left (artin_galois_le_lem_236 hy hx h)]

theorem artin_galois_eq_lem_7692 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    matrixLinearDef_900 (min x y) = min (matrixLinearDef_900 x) (matrixLinearDef_900 y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (artin_galois_le_lem_236 hx hy h)]
  · rw [min_eq_right h, min_eq_right (artin_galois_le_lem_236 hy hx h)]

theorem artin_galois_lt_lem_866 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, b j ≠ 0) :
    0 < min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) :=
  lt_min (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w).2 (hb 0))) (le_max_left _ _))
    (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w).2 (hb 2))) (le_max_left _ _))

theorem artin_galois_iff_lem_424 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, b j ≠ 0) :
    absDef w b < matrix_linear_eq_of_mvpoly_poly_lem_4 w b ^ 8 ↔
      w (artinGaloisDef_44 b) < min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) ^ 8 := by
  have hA : 0 < norm_le_lem w b :=
    lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w).2 (hb 0)))
      (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  unfold absDef matrix_linear_eq_of_mvpoly_poly_lem_4
  rw [div_pow]
  exact div_lt_div_iff_of_pos_right (pow_pos hA 8)

theorem artin_galois_eq_lem_7422 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, b j ≠ 0) :
    matrixLinearDef_900 (min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3)))) =
      min (max (matrixLinearDef_900 (w (b 0))) (matrixLinearDef_900 (w (b 1)))) (max (matrixLinearDef_900 (w (b 2))) (matrixLinearDef_900 (w (b 3)))) := by
  have h : ∀ j, w (b j) ≠ 0 := fun j => (map_ne_zero w).2 (hb j)
  rw [artin_galois_eq_lem_7692, artin_galois_eq_lem_5314 (h 0) (h 1), artin_galois_eq_lem_5314 (h 2) (h 3)]
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 0)) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 2)) (le_max_left _ _))

theorem artin_galois_lt_lem_228 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (b : Fin 4 → F) (hb : ∀ j, b j ≠ 0) (h : absDef S.polynomial_rings_lt_lem_158 b < matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 b ^ 8)
    (d : S.Dir) : absDef (S.w d) b < matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) b ^ 8 := by
  have hM : ∀ w : Valuation F Γ,
      min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) ^ 8 ≠ 0 :=
    fun w => pow_ne_zero 8 (ne_of_gt (artin_galois_lt_lem_866 w b hb))
  rw [artin_galois_iff_lem_424 _ b hb] at h ⊢
  by_cases hbe : artinGaloisDef_44 b = 0
  · rw [hbe, map_zero]
    exact zero_lt_iff.2 (hM _)
  have h0 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 b) ≠ 0 := (map_ne_zero _).2 hbe
  have hd : S.w d (artinGaloisDef_44 b) ≠ 0 := (map_ne_zero _).2 hbe
  obtain ⟨i, hi⟩ : ∃ i, min (max (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1))) (max (S.polynomial_rings_lt_lem_158 (b 2)) (S.polynomial_rings_lt_lem_158 (b 3))) =
      S.polynomial_rings_lt_lem_158 (b i) := by
    rcases max_choice (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1)) with h1 | h1 <;>
    rcases max_choice (S.polynomial_rings_lt_lem_158 (b 2)) (S.polynomial_rings_lt_lem_158 (b 3)) with h2 | h2 <;>
    rcases min_choice (max (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1))) (max (S.polynomial_rings_lt_lem_158 (b 2)) (S.polynomial_rings_lt_lem_158 (b 3))) with
      h3 | h3 <;> rw [h3] <;>
    first | exact ⟨0, h1⟩ | exact ⟨1, h1⟩ | exact ⟨2, h2⟩ | exact ⟨3, h2⟩
  have ho : IsPolynomialRingsIffPred48 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 b)) =
      IsPolynomialRingsIffPred48 (min (max (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1))) (max (S.polynomial_rings_lt_lem_158 (b 2)) (S.polynomial_rings_lt_lem_158 (b 3))) ^ 8) := by
    rw [hi, ← map_pow, S.prop_fld_810, S.prop_fld_810]
  have prop_fld_1538 : ∀ w : Valuation F Γ,
      min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) ≠ 0 :=
    fun w => ne_of_gt (artin_galois_lt_lem_866 w b hb)
  have hl := artin_galois_lt_lem_300 h0 (hM _) ho h
  apply artin_galois_lt_lem_160 hd (hM _)
  rw [abs_ne_zero_lem_240 (prop_fld_1538 _), artin_galois_eq_lem_7422 _ b hb] at hl ⊢
  simp only [S.size]
  exact hl

theorem artin_galois_lt_lem_132 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ < matrixLinearDef_900 γ') :
    γ < γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [matrixLinearDef_900, matrixLinearDef_900, dif_neg h, dif_neg h', WithZero.unzero_coe, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl hl

theorem artin_galois_lt_lem_312 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : IsPolynomialRingsIffPred48 γ = IsPolynomialRingsIffPred48 γ')
    (hlt : γ < γ') : matrixLinearDef_900 γ < matrixLinearDef_900 γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [IsPolynomialRingsIffPred48, IsPolynomialRingsIffPred48, dif_neg h, dif_neg h', WithZero.unzero_coe, WithZero.unzero_coe] at ho
  rw [matrixLinearDef_900, matrixLinearDef_900, dif_neg h, dif_neg h', WithZero.unzero_coe, WithZero.unzero_coe]
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at hlt
  rcases hlt with hlt | ⟨-, hlt⟩
  · exact hlt
  · exact absurd (neg_injective ho) hlt.ne

theorem artin_galois_lt_lem_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : S.polynomial_rings_lt_lem_158 x < S.polynomial_rings_lt_lem_158 y) (d : S.Dir) : S.w d x < S.w d y := by
  apply artin_galois_lt_lem_132 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy)
  rw [S.size, S.size]
  exact artin_galois_lt_lem_312 (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr hx) (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr hy)
    ((S.prop_fld_810 x).trans (S.prop_fld_810 y).symm) h

theorem artin_galois_eq_lem_5258 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : v (c 0) < max (v (c 2)) (v (c 3)))
    (h1 : v (c 1) < max (v (c 2)) (v (c 3))) : v (c 2) = v (c 3) := by
  have key : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
  have hb : v (c 2 ^ 8 - c 3 ^ 8) < max (v (c 2)) (v (c 3)) ^ 8 := by
    rw [key]
    calc v (c 0 ^ 8 - c 1 ^ 8) ≤ max (v (c 0 ^ 8)) (v (c 1 ^ 8)) := v.map_sub _ _
      _ < _ := by
        rw [v.map_pow, v.map_pow]
        exact max_lt (pow_lt_pow_left₀ h0 zero_le' (by norm_num))
          (pow_lt_pow_left₀ h1 zero_le' (by norm_num))
  rcases lt_trichotomy (v (c 2)) (v (c 3)) with h | h | h
  · exfalso
    have h_dvd_hyp_98 : v (c 2 ^ 8) < v (c 3 ^ 8) := by
      rw [v.map_pow, v.map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [v.map_sub_eq_of_lt_right h_dvd_hyp_98, v.map_pow, max_eq_right h.le] at hb
    exact lt_irrefl _ hb
  · exact h
  · exfalso
    have h_dvd_hyp_98 : v (c 3 ^ 8) < v (c 2 ^ 8) := by
      rw [v.map_pow, v.map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [v.map_sub_eq_of_lt_left h_dvd_hyp_98, v.map_pow, max_eq_left h.le] at hb
    exact lt_irrefl _ hb

theorem artin_galois_eq_lem_9870 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c < 1) (d : S.Dir) :
    S.w d (c 3) = norm_le_lem (S.w d) c ∧ S.w d (c 2) = S.w d (c 3) := by
  have hx : ∀ j, S.polynomial_rings_lt_lem_158 (c j) ≠ 0 := fun j => S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (hc j)
  have hnA : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 c := lt_of_lt_of_le (zero_lt_iff.mpr (hx 3))
    (Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (c i)) (Finset.mem_univ 3))
  have hm : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) < norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    have h := hem
    rw [IsCoreArithmeticEqPred] at h
    exact lt_of_not_ge fun h' => (not_le.mpr h) ((one_le_div₀ hnA).mpr h')
  have hsup : norm_le_lem S.polynomial_rings_lt_lem_158 c ≤
      max (max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1))) (max (S.polynomial_rings_lt_lem_158 (c 2)) (S.polynomial_rings_lt_lem_158 (c 3))) := by
    unfold norm_le_lem
    apply Finset.sup_le
    intro j _
    fin_cases j <;> simp
  have h23 : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) < max (S.polynomial_rings_lt_lem_158 (c 2)) (S.polynomial_rings_lt_lem_158 (c 3)) := by
    have h := lt_of_lt_of_le hm hsup
    rcases le_total (max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1))) (max (S.polynomial_rings_lt_lem_158 (c 2)) (S.polynomial_rings_lt_lem_158 (c 3))) with h' | h'
    · rwa [max_eq_right h'] at h
    · rw [max_eq_left h'] at h
      exact absurd h (lt_irrefl _)
  have e0 := artin_galois_eq_lem_5258 S.polynomial_rings_lt_lem_158 c heq (lt_of_le_of_lt (le_max_left _ _) h23)
    (lt_of_le_of_lt (le_max_right _ _) h23)
  rw [e0, max_self] at h23
  have convexMeasureDef_642 : S.w d (c 0) < S.w d (c 3) :=
    artin_galois_lt_lem_8 S (hc 0) (hc 3) (lt_of_le_of_lt (le_max_left _ _) h23) d
  have l1 : S.w d (c 1) < S.w d (c 3) :=
    artin_galois_lt_lem_8 S (hc 1) (hc 3) (lt_of_le_of_lt (le_max_right _ _) h23) d
  have e := artin_galois_eq_lem_5258 (S.w d) c heq (lt_of_lt_of_le convexMeasureDef_642 (le_max_right _ _))
    (lt_of_lt_of_le l1 (le_max_right _ _))
  refine ⟨le_antisymm (Finset.le_sup (f := fun i => S.w d (c i)) (Finset.mem_univ 3)) ?_, e⟩
  apply Finset.sup_le
  intro j _
  fin_cases j
  · exact convexMeasureDef_642.le
  · exact l1.le
  · exact e.le
  · exact le_rfl

theorem artin_galois_eq_lem_1362 {γ : Γ} (h : γ ≠ 0) : ∃ u : Multiplicative (ℝ ×ₗ ℤ), γ = u := by
  obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨u, hu.symm⟩

theorem artin_galois_eq_lem_9234 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    matrixLinearDef_900 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  unfold matrixLinearDef_900
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem artin_galois_eq_lem_7052 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    IsPolynomialRingsIffPred48 (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  unfold IsPolynomialRingsIffPred48
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem artin_galois_eq_lem_3824 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    matrixLinearDef_900 (γ * γ') = matrixLinearDef_900 γ + matrixLinearDef_900 γ' := by
  obtain ⟨u, rfl⟩ := artin_galois_eq_lem_1362 h
  obtain ⟨v, rfl⟩ := artin_galois_eq_lem_1362 h'
  rw [← WithZero.coe_mul, artin_galois_eq_lem_9234, artin_galois_eq_lem_9234, artin_galois_eq_lem_9234,
    toAdd_mul, ofLex_add, Prod.fst_add]

theorem artin_galois_eq_lem_358 {γ : Γ} (h : γ ≠ 0) : matrixLinearDef_900 γ⁻¹ = -matrixLinearDef_900 γ := by
  obtain ⟨u, rfl⟩ := artin_galois_eq_lem_1362 h
  rw [← WithZero.coe_inv, artin_galois_eq_lem_9234, artin_galois_eq_lem_9234, toAdd_inv, ofLex_neg,
    Prod.fst_neg]

theorem artin_galois_eq_lem_618 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    matrixLinearDef_900 (γ / γ') = matrixLinearDef_900 γ - matrixLinearDef_900 γ' := by
  rw [div_eq_mul_inv, artin_galois_eq_lem_3824 h (inv_ne_zero h'), artin_galois_eq_lem_358 h',
    sub_eq_add_neg]

theorem abs_ne_zero_lem_160 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : matrixLinearDef_900 (γ ^ n) = n * matrixLinearDef_900 γ := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rw [← WithZero.coe_one, artin_galois_eq_lem_9234]
    rfl
  | succ n ih =>
    rw [pow_succ, artin_galois_eq_lem_3824 (pow_ne_zero n h) h, ih]
    push_cast
    ring

theorem artin_galois_le_lem_1854 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : γ ≤ γ') :
    matrixLinearDef_900 γ ≤ matrixLinearDef_900 γ' := by
  obtain ⟨u, rfl⟩ := artin_galois_eq_lem_1362 h
  obtain ⟨v, rfl⟩ := artin_galois_eq_lem_1362 h'
  rw [artin_galois_eq_lem_9234, artin_galois_eq_lem_9234]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at hl
  rcases hl with hl | hl
  · exact hl.le
  · exact hl.1.le

theorem artin_galois_lt_lem_446 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ < matrixLinearDef_900 γ') :
    γ < γ' := by
  obtain ⟨u, rfl⟩ := artin_galois_eq_lem_1362 h
  obtain ⟨v, rfl⟩ := artin_galois_eq_lem_1362 h'
  rw [artin_galois_eq_lem_9234, artin_galois_eq_lem_9234] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl hl

theorem artin_galois_lt_lem_164 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : IsPolynomialRingsIffPred48 γ = IsPolynomialRingsIffPred48 γ')
    (hl : γ < γ') : matrixLinearDef_900 γ < matrixLinearDef_900 γ' := by
  obtain ⟨u, rfl⟩ := artin_galois_eq_lem_1362 h
  obtain ⟨v, rfl⟩ := artin_galois_eq_lem_1362 h'
  rw [artin_galois_eq_lem_9234, artin_galois_eq_lem_9234]
  rw [artin_galois_eq_lem_7052, artin_galois_eq_lem_7052, neg_inj] at ho
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at hl
  rcases hl with hl | hl
  · exact hl
  · exact absurd ho (ne_of_lt hl.2)

theorem artin_galois_eq_lem_9328 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    matrixLinearDef_900 (max γ γ') = max (matrixLinearDef_900 γ) (matrixLinearDef_900 γ') := by
  rcases le_total γ γ' with hl | hl
  · rw [max_eq_right hl, max_eq_right (artin_galois_le_lem_1854 h h' hl)]
  · rw [max_eq_left hl, max_eq_left (artin_galois_le_lem_1854 h' h hl)]

theorem artin_galois_eq_lem_466 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    matrixLinearDef_900 (min γ γ') = min (matrixLinearDef_900 γ) (matrixLinearDef_900 γ') := by
  rcases le_total γ γ' with hl | hl
  · rw [min_eq_left hl, min_eq_left (artin_galois_le_lem_1854 h h' hl)]
  · rw [min_eq_right hl, min_eq_right (artin_galois_le_lem_1854 h' h hl)]

theorem artin_galois_eq_zero_lem_716 : matrixLinearDef_900 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, artin_galois_eq_lem_9234]
  rfl

theorem artin_galois_ne_zero_lem_854 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, artin_galois_eq_lem_7052]
  rfl

theorem artin_galois_eq_lem_10284 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    IsPolynomialRingsIffPred48 (γ * γ') = IsPolynomialRingsIffPred48 γ + IsPolynomialRingsIffPred48 γ' := by
  obtain ⟨u, rfl⟩ := artin_galois_eq_lem_1362 h
  obtain ⟨v, rfl⟩ := artin_galois_eq_lem_1362 h'
  rw [← WithZero.coe_mul, artin_galois_eq_lem_7052, artin_galois_eq_lem_7052, artin_galois_eq_lem_7052,
    toAdd_mul, ofLex_add, Prod.snd_add, neg_add]

theorem artin_galois_eq_lem_3598 {γ : Γ} (h : γ ≠ 0) : IsPolynomialRingsIffPred48 γ⁻¹ = -IsPolynomialRingsIffPred48 γ := by
  obtain ⟨u, rfl⟩ := artin_galois_eq_lem_1362 h
  rw [← WithZero.coe_inv, artin_galois_eq_lem_7052, artin_galois_eq_lem_7052, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem artin_galois_eq_zero_lem_980 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : IsPolynomialRingsIffPred48 γ = 0)
    (ho' : IsPolynomialRingsIffPred48 γ' = 0) : IsPolynomialRingsIffPred48 (γ / γ') = 0 := by
  rw [div_eq_mul_inv, artin_galois_eq_lem_10284 h (inv_ne_zero h'), artin_galois_eq_lem_3598 h', ho, ho']
  rfl

theorem abs_eq_zero_lem_92 {γ : Γ} (h : γ ≠ 0) (ho : IsPolynomialRingsIffPred48 γ = 0) (n : ℕ) : IsPolynomialRingsIffPred48 (γ ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero, artin_galois_ne_zero_lem_854]
  | succ n ih => rw [pow_succ, artin_galois_eq_lem_10284 (pow_ne_zero n h) h, ih, ho]; rfl

theorem artin_galois_eq_zero_lem_298 {γ γ' : Γ} (ho : IsPolynomialRingsIffPred48 γ = 0) (ho' : IsPolynomialRingsIffPred48 γ' = 0) :
    IsPolynomialRingsIffPred48 (max γ γ') = 0 := by
  rcases max_choice γ γ' with h | h <;> rw [h] <;> assumption

theorem artin_galois_eq_zero_lem_318 {γ γ' : Γ} (ho : IsPolynomialRingsIffPred48 γ = 0) (ho' : IsPolynomialRingsIffPred48 γ' = 0) :
    IsPolynomialRingsIffPred48 (min γ γ') = 0 := by
  rcases min_choice γ γ' with h | h <;> rw [h] <;> assumption

theorem artin_galois_ne_zero_lem_258 {γ γ' : Γ} (h : γ ≠ 0) : max γ γ' ≠ 0 := by
  intro h'
  have := le_max_left γ γ'
  rw [h'] at this
  exact h (le_antisymm this zero_le)

theorem abs_ne_zero_lem_192 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) : min γ γ' ≠ 0 := by
  rcases min_choice γ γ' with e | e <;> rw [e] <;> assumption

theorem artin_galois_eq_lem_3416 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : matrixLinearDef_900 (w (x * y)) = matrixLinearDef_900 (w x) + matrixLinearDef_900 (w y) := by
  rw [map_mul, artin_galois_eq_lem_3824 ((Valuation.ne_zero_iff w).2 hx)
    ((Valuation.ne_zero_iff w).2 hy)]

theorem artin_galois_eq_lem_3978 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : matrixLinearDef_900 (w (x / y)) = matrixLinearDef_900 (w x) - matrixLinearDef_900 (w y) := by
  rw [map_div₀, artin_galois_eq_lem_618 ((Valuation.ne_zero_iff w).2 hx)
    ((Valuation.ne_zero_iff w).2 hy)]

theorem artin_galois_eq_lem_9860 {F : Type} [Field F] (w : Valuation F Γ) {x : F} (hx : x ≠ 0)
    (n : ℕ) : matrixLinearDef_900 (w (x ^ n)) = n * matrixLinearDef_900 (w x) := by
  rw [map_pow, abs_ne_zero_lem_160 ((Valuation.ne_zero_iff w).2 hx)]

theorem artin_galois_eq_lem_2624 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_le_lem w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold norm_le_lem
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp only [Finset.sup_insert, Finset.sup_singleton]
  rw [max_assoc]
  try rfl

theorem artin_galois_eq_lem_6150 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_le_lem w (core_arithmetic_prop_lem_170 c) = norm_le_lem w c := by
  rw [artin_galois_eq_lem_2624, artin_galois_eq_lem_2624]
  exact max_comm _ _

theorem artin_galois_eq_lem_9772 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : D (x ^ 8) = 8 * x ^ 7 * D x := by
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  simp only [Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
  try ring

theorem artin_galois_eq_lem_6434 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  unfold lam mvpoly_poly_coeff_ne_zero_lem
  field_simp
  try ring

theorem artin_galois_eq_lem_3836 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0)
    (hbe : c 0 ^ 8 - c 1 ^ 8 ≠ 0) :
    D (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8) =
      2 ^ 3 * (c 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 1 0 / (c 1 * artinGaloisDef_44 c)) + 2 ^ 3 * (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / (c 1 * c 3)) := by
  unfold artinGaloisDef_44
  rw [Derivation.leibniz_div, map_sub, artin_galois_eq_lem_9772, artin_galois_eq_lem_9772,
    artin_galois_eq_lem_9772]
  simp only [smul_eq_mul]
  unfold mvpoly_poly_coeff_ne_zero_lem
  field_simp
  try ring

theorem artin_galois_eq_lem_7406 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h3 : c 3 ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hbe : artinGaloisDef_44 c ≠ 0) :
    D (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8) = 2 ^ 3 * c 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 3 2 / (c 3 * artinGaloisDef_44 c) := by
  have e : artinGaloisDef_44 c = c 2 ^ 8 - c 3 ^ 8 := by unfold artinGaloisDef_44; linear_combination heq
  rw [e] at hbe ⊢
  rw [Derivation.leibniz_div, map_sub, artin_galois_eq_lem_9772, artin_galois_eq_lem_9772]
  simp only [smul_eq_mul]
  unfold mvpoly_poly_coeff_ne_zero_lem
  field_simp
  try ring

theorem artin_galois_eq_lem_10558 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ' g h - symbol D δ g h =
      (δ' g - δ g - φ * D g) / g * (D h / h) - (δ' h - δ h - φ * D h) / h * (D g / g) := by
  unfold symbol
  field_simp
  try ring

theorem artin_galois_le_lem_1254 {F : Type} [Field F] (w : Valuation F Γ) (P ex x Z : F) (hx : x ≠ 0)
    (he : w ex ≤ w 2 * w x) : w (P * (ex / x * Z)) ≤ w (P * 2 * Z) := by
  have hx' : w x ≠ 0 := (Valuation.ne_zero_iff w).2 hx
  have h1 : w ex / w x ≤ w 2 := by
    calc w ex / w x ≤ w 2 * w x / w x := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' he le_rfl
      _ = w 2 := by rw [mul_div_assoc, div_self hx', mul_one]
  rw [map_mul, map_mul, map_div₀, map_mul, map_mul]
  calc w P * (w ex / w x * w Z) ≤ w P * (w 2 * w Z) :=
        mul_le_mul' le_rfl (mul_le_mul' h1 le_rfl)
    _ = w P * w 2 * w Z := by rw [mul_assoc]

theorem artin_galois_ne_zero_lem_68 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (matrix_linear_eq_lem_1488 : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0) (h2 : (2 : F) ≠ 0) (core_arithmetic_exists_lem_718 : w 2 < 1) (hc : ∀ j, c j ≠ 0)
    (hbe : artinGaloisDef_44 c ≠ 0) (hp : mvpoly_poly_coeff_ne_zero_lem D c 0 1 ≠ 0) (hp' : mvpoly_poly_coeff_ne_zero_lem D c 2 3 ≠ 0) (hX : X ≠ 0)
    (hR : CombinatoricsGraphNs72 D w δ c) (hz : IsCoreArithmeticLtPred20 D w δ c = X ^ 2) (hI : absDef w c < matrix_linear_eq_of_mvpoly_poly_lem_4 w c ^ 8) :
    ∃ E : Γ, E ≠ 0 ∧ (∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ E) ∧
      max (matrixLinearDef_900 (w (mvpoly_poly_coeff_ne_zero_lem D c 0 1))) (matrixLinearDef_900 (w (mvpoly_poly_coeff_ne_zero_lem D c 2 3))) + matrixLinearDef_900 E - 4 * matrixLinearDef_900 (norm_le_lem w c) ≤ matrixLinearDef_900 X ∧
      2 * matrixLinearDef_900 E + matrixLinearDef_900 (w (artinGaloisDef_44 c)) - 6 * matrixLinearDef_900 (norm_le_lem w c) -
        6 * min (max (matrixLinearDef_900 (w (c 0))) (matrixLinearDef_900 (w (c 1)))) (max (matrixLinearDef_900 (w (c 2))) (matrixLinearDef_900 (w (c 3)))) <
        matrixLinearDef_900 X ∧
      matrixLinearDef_900 (w (artinGaloisDef_44 c)) <
        8 * min (max (matrixLinearDef_900 (w (c 0))) (matrixLinearDef_900 (w (c 1)))) (max (matrixLinearDef_900 (w (c 2))) (matrixLinearDef_900 (w (c 3)))) := by
  have core_arithmetic_eq_lem_15176 : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff w).2 hx
  obtain ⟨E, hE⟩ : ∃ E, E = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2) :=
    ⟨_, rfl⟩
  have h_le_hyp_8260 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ E := fun i j => by
    rw [hE]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have h_step_hyp_4904 : E ≠ 0 := by
    intro h
    have := h_le_hyp_8260 0 1
    rw [h] at this
    exact core_arithmetic_eq_lem_15176 hp (le_antisymm this zero_le)
  have prop_fld_1538 : max (w (c 0)) (w (c 1)) ≠ 0 := artin_galois_ne_zero_lem_258 (core_arithmetic_eq_lem_15176 (hc 0))
  have val_fld_4070 : max (w (c 2)) (w (c 3)) ≠ 0 := artin_galois_ne_zero_lem_258 (core_arithmetic_eq_lem_15176 (hc 2))
  have h_step_hyp_37022 : matrixLinearDef_900 (max (w (c 0)) (w (c 1))) = max (matrixLinearDef_900 (w (c 0))) (matrixLinearDef_900 (w (c 1))) :=
    artin_galois_eq_lem_9328 (core_arithmetic_eq_lem_15176 (hc 0)) (core_arithmetic_eq_lem_15176 (hc 1))
  have h_step_hyp_34390 : matrixLinearDef_900 (max (w (c 2)) (w (c 3))) = max (matrixLinearDef_900 (w (c 2))) (matrixLinearDef_900 (w (c 3))) :=
    artin_galois_eq_lem_9328 (core_arithmetic_eq_lem_15176 (hc 2)) (core_arithmetic_eq_lem_15176 (hc 3))
  have h_step_hyp_568 : IsPolynomialRingsIffPred48 (max (w (c 0)) (w (c 1))) = 0 := artin_galois_eq_zero_lem_298 (matrix_linear_eq_lem_1488 _) (matrix_linear_eq_lem_1488 _)
  have h_step_hyp_12358 : IsPolynomialRingsIffPred48 (max (w (c 2)) (w (c 3))) = 0 := artin_galois_eq_zero_lem_298 (matrix_linear_eq_lem_1488 _) (matrix_linear_eq_lem_1488 _)
  have hT : norm_le_lem w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) :=
    artin_galois_eq_lem_2624 w c
  have val_fld_2864 : norm_le_lem w c ≠ 0 := by rw [hT]; exact artin_galois_ne_zero_lem_258 prop_fld_1538
  have h_coeff_sum_eq_hyp : IsPolynomialRingsIffPred48 (norm_le_lem w c) = 0 := by rw [hT]; exact artin_galois_eq_zero_lem_298 h_step_hyp_568 h_step_hyp_12358
  have h_step_hyp_13660 : matrixLinearDef_900 (norm_le_lem w c) = max (max (matrixLinearDef_900 (w (c 0))) (matrixLinearDef_900 (w (c 1))))
      (max (matrixLinearDef_900 (w (c 2))) (matrixLinearDef_900 (w (c 3)))) := by
    rw [hT, artin_galois_eq_lem_9328 prop_fld_1538 val_fld_4070, h_step_hyp_37022, h_step_hyp_34390]
  have h_lt_hyp_838 : tensor_liouville_eq_lem D w c ≠ 0 := by
    unfold tensor_liouville_eq_lem; rw [← hE]; exact div_ne_zero h_step_hyp_4904 (pow_ne_zero _ val_fld_2864)
  have hep : matrixLinearDef_900 (tensor_liouville_eq_lem D w c) = matrixLinearDef_900 E - 2 * matrixLinearDef_900 (norm_le_lem w c) := by
    unfold tensor_liouville_eq_lem
    rw [← hE, artin_galois_eq_lem_618 h_step_hyp_4904 (pow_ne_zero _ val_fld_2864), abs_ne_zero_lem_160 val_fld_2864]
    push_cast; ring
  have h_ne_zero_hyp_352 : polynomial_rings_eq_lem_2 D w c ≠ 0 := by
    unfold polynomial_rings_eq_lem_2; exact div_ne_zero (artin_galois_ne_zero_lem_258 (core_arithmetic_eq_lem_15176 hp)) (pow_ne_zero _ val_fld_2864)
  have hnn : matrixLinearDef_900 (polynomial_rings_eq_lem_2 D w c) =
      max (matrixLinearDef_900 (w (mvpoly_poly_coeff_ne_zero_lem D c 0 1))) (matrixLinearDef_900 (w (mvpoly_poly_coeff_ne_zero_lem D c 2 3))) - 2 * matrixLinearDef_900 (norm_le_lem w c) := by
    unfold polynomial_rings_eq_lem_2
    rw [artin_galois_eq_lem_618 (artin_galois_ne_zero_lem_258 (core_arithmetic_eq_lem_15176 hp)) (pow_ne_zero _ val_fld_2864),
      artin_galois_eq_lem_9328 (core_arithmetic_eq_lem_15176 hp) (core_arithmetic_eq_lem_15176 hp'), abs_ne_zero_lem_160 val_fld_2864]
    push_cast; ring
  have h_ne_zero_hyp_1982 : absDef w c ≠ 0 := by unfold absDef; exact div_ne_zero (core_arithmetic_eq_lem_15176 hbe) (pow_ne_zero _ val_fld_2864)
  have hnb : matrixLinearDef_900 (absDef w c) = matrixLinearDef_900 (w (artinGaloisDef_44 c)) - 8 * matrixLinearDef_900 (norm_le_lem w c) := by
    unfold absDef
    rw [artin_galois_eq_lem_618 (core_arithmetic_eq_lem_15176 hbe) (pow_ne_zero _ val_fld_2864), abs_ne_zero_lem_160 val_fld_2864]
    push_cast; ring
  have h_step_hyp_34866 : IsPolynomialRingsIffPred48 (absDef w c) = 0 := by
    unfold absDef
    exact artin_galois_eq_zero_lem_980 (core_arithmetic_eq_lem_15176 hbe) (pow_ne_zero _ val_fld_2864) (matrix_linear_eq_lem_1488 _)
      (abs_eq_zero_lem_92 val_fld_2864 h_coeff_sum_eq_hyp _)
  have h_ne_zero_hyp_1824 : matrix_linear_eq_of_mvpoly_poly_lem_4 w c ≠ 0 := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4; exact div_ne_zero (abs_ne_zero_lem_192 prop_fld_1538 val_fld_4070) val_fld_2864
  have h_step_hyp_1934 : IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 w c) = 0 := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    exact artin_galois_eq_zero_lem_980 (abs_ne_zero_lem_192 prop_fld_1538 val_fld_4070) val_fld_2864
      (artin_galois_eq_zero_lem_318 h_step_hyp_568 h_step_hyp_12358) h_coeff_sum_eq_hyp
  have mvpoly_poly_supp_mem_lem_114 : matrixLinearDef_900 (matrix_linear_eq_of_mvpoly_poly_lem_4 w c) = min (max (matrixLinearDef_900 (w (c 0))) (matrixLinearDef_900 (w (c 1))))
      (max (matrixLinearDef_900 (w (c 2))) (matrixLinearDef_900 (w (c 3)))) - matrixLinearDef_900 (norm_le_lem w c) := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [artin_galois_eq_lem_618 (abs_ne_zero_lem_192 prop_fld_1538 val_fld_4070) val_fld_2864,
      artin_galois_eq_lem_466 prop_fld_1538 val_fld_4070, h_step_hyp_37022, h_step_hyp_34390]
  have h_ne_zero_hyp_598 : IsCoreArithmeticEqPred w c ≠ 0 := by unfold IsCoreArithmeticEqPred; exact div_ne_zero prop_fld_1538 val_fld_2864
  have h_step_hyp_63216 : IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred w c) = 0 := by unfold IsCoreArithmeticEqPred; exact artin_galois_eq_zero_lem_980 prop_fld_1538 val_fld_2864 h_step_hyp_568 h_coeff_sum_eq_hyp
  have h_step_hyp_53742 : matrixLinearDef_900 (IsCoreArithmeticEqPred w c) = max (matrixLinearDef_900 (w (c 0))) (matrixLinearDef_900 (w (c 1))) - matrixLinearDef_900 (norm_le_lem w c) := by
    unfold IsCoreArithmeticEqPred; rw [artin_galois_eq_lem_618 prop_fld_1538 val_fld_2864, h_step_hyp_37022]
  have hem : matrixLinearDef_900 (IsCoreArithmeticEqPred w c) = matrixLinearDef_900 (matrix_linear_eq_of_mvpoly_poly_lem_4 w c) := by
    unfold CombinatoricsGraphNs72 at hR
    split_ifs at hR with h
    · have h1 := artin_galois_lt_lem_164 h_ne_zero_hyp_598 one_ne_zero (by rw [h_step_hyp_63216, artin_galois_ne_zero_lem_854]) h
      rw [artin_galois_eq_zero_lem_716, h_step_hyp_53742, h_step_hyp_13660] at h1
      rw [h_step_hyp_53742, mvpoly_poly_supp_mem_lem_114, h_step_hyp_13660]
      rcases le_total (max (matrixLinearDef_900 (w (c 0))) (matrixLinearDef_900 (w (c 1))))
        (max (matrixLinearDef_900 (w (c 2))) (matrixLinearDef_900 (w (c 3)))) with hh | hh
      · rw [min_eq_left hh]
      · rw [max_eq_left hh] at h1; linarith
    · have h1 : 1 ≤ IsCoreArithmeticEqPred w c := not_lt.1 h
      have h_eq_hyp_8490 := artin_galois_le_lem_1854 one_ne_zero h_ne_zero_hyp_598 h1
      rw [artin_galois_eq_zero_lem_716, h_step_hyp_53742, h_step_hyp_13660] at h_eq_hyp_8490
      have h_dvd_hyp_70 : IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 c) = max (w (c 2)) (w (c 3)) / norm_le_lem w c := by
        unfold IsCoreArithmeticEqPred; rw [artin_galois_eq_lem_6150]; rfl
      have h3 := congrArg matrixLinearDef_900 (hR.1)
      rw [h_dvd_hyp_70, artin_galois_eq_zero_lem_716, artin_galois_eq_lem_618 val_fld_4070 val_fld_2864, h_step_hyp_34390, h_step_hyp_13660] at h3
      rw [h_step_hyp_53742, mvpoly_poly_supp_mem_lem_114, h_step_hyp_13660]
      have hAB : max (matrixLinearDef_900 (w (c 0))) (matrixLinearDef_900 (w (c 1))) ≤ max (matrixLinearDef_900 (w (c 2))) (matrixLinearDef_900 (w (c 3))) := by
        have := le_max_left (max (matrixLinearDef_900 (w (c 0))) (matrixLinearDef_900 (w (c 1))))
          (max (matrixLinearDef_900 (w (c 2))) (matrixLinearDef_900 (w (c 3))))
        linarith
      rw [min_eq_left hAB]
  have h_step_hyp_61424 : X ^ 2 ≠ 0 := pow_ne_zero _ hX
  have h_val_hyp_138 : (polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2 ≤ X ^ 2 := by
    rw [← hz]; unfold IsCoreArithmeticLtPred20; exact le_max_of_le_left (le_max_left _ _)
  have h_sum_hyp_116 : coreArithmeticDef D w c ≤ X ^ 2 := by
    rw [← hz]; unfold IsCoreArithmeticLtPred20; exact le_max_of_le_left (le_max_right _ _)
  have core_arithmetic_le_lem_4728 := artin_galois_le_lem_1854 (pow_ne_zero 2 (mul_ne_zero h_ne_zero_hyp_352 h_lt_hyp_838)) h_step_hyp_61424 h_val_hyp_138
  rw [abs_ne_zero_lem_160 (mul_ne_zero h_ne_zero_hyp_352 h_lt_hyp_838), abs_ne_zero_lem_160 hX,
    artin_galois_eq_lem_3824 h_ne_zero_hyp_352 h_lt_hyp_838, hnn, hep] at core_arithmetic_le_lem_4728
  have h_step_hyp_21354 : w 4 ≠ 0 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num]; exact core_arithmetic_eq_lem_15176 (pow_ne_zero _ h2)
  have h_step_hyp_56532 : matrixLinearDef_900 (w 2) < 0 := by
    have := artin_galois_lt_lem_164 (core_arithmetic_eq_lem_15176 h2) one_ne_zero (by rw [matrix_linear_eq_lem_1488, artin_galois_ne_zero_lem_854]) core_arithmetic_exists_lem_718
    rwa [artin_galois_eq_zero_lem_716] at this
  have h_step_hyp_29568 : matrixLinearDef_900 (w 4) = 2 * matrixLinearDef_900 (w 2) := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, artin_galois_eq_lem_9860 w h2]; push_cast; ring
  have polynomial_rings_eq_lem_1442 : w 4 * IsCoreArithmeticEqPred w c ^ 8 ≠ 0 := mul_ne_zero h_step_hyp_21354 (pow_ne_zero _ h_ne_zero_hyp_598)
  have hI' := artin_galois_lt_lem_164 h_ne_zero_hyp_1982 (pow_ne_zero 8 h_ne_zero_hyp_1824)
    (by rw [h_step_hyp_34866, abs_eq_zero_lem_92 h_ne_zero_hyp_1824 h_step_hyp_1934]) hI
  rw [abs_ne_zero_lem_160 h_ne_zero_hyp_1824] at hI'
  push_cast at hI'
  have h_step_hyp_62116 : matrixLinearDef_900 (max (absDef w c) (w 4 * IsCoreArithmeticEqPred w c ^ 8)) < 8 * matrixLinearDef_900 (matrix_linear_eq_of_mvpoly_poly_lem_4 w c) := by
    rw [artin_galois_eq_lem_9328 h_ne_zero_hyp_1982 polynomial_rings_eq_lem_1442, artin_galois_eq_lem_3824 h_step_hyp_21354 (pow_ne_zero _ h_ne_zero_hyp_598),
      abs_ne_zero_lem_160 h_ne_zero_hyp_598, hem, h_step_hyp_29568]
    push_cast
    exact max_lt hI' (by linarith)
  have hp0 : coreArithmeticDef D w c ≠ 0 := by
    unfold coreArithmeticDef
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ h_lt_hyp_838) (pow_ne_zero _ h_ne_zero_hyp_1982))
      (mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_598) (artin_galois_ne_zero_lem_258 h_ne_zero_hyp_1982))
  have core_arithmetic_le_lem_2850 := artin_galois_le_lem_1854 hp0 h_step_hyp_61424 h_sum_hyp_116
  unfold coreArithmeticDef at core_arithmetic_le_lem_2850
  rw [artin_galois_eq_lem_618 (mul_ne_zero (pow_ne_zero _ h_lt_hyp_838) (pow_ne_zero _ h_ne_zero_hyp_1982))
      (mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_598) (artin_galois_ne_zero_lem_258 h_ne_zero_hyp_1982)),
    artin_galois_eq_lem_3824 (pow_ne_zero _ h_lt_hyp_838) (pow_ne_zero _ h_ne_zero_hyp_1982),
    artin_galois_eq_lem_3824 (pow_ne_zero _ h_ne_zero_hyp_598) (artin_galois_ne_zero_lem_258 h_ne_zero_hyp_1982),
    abs_ne_zero_lem_160 h_lt_hyp_838, abs_ne_zero_lem_160 h_ne_zero_hyp_1982, abs_ne_zero_lem_160 h_ne_zero_hyp_598,
    abs_ne_zero_lem_160 hX, hem, hep, hnb] at core_arithmetic_le_lem_2850
  rw [mvpoly_poly_supp_mem_lem_114] at h_step_hyp_62116 hI'
  rw [mvpoly_poly_supp_mem_lem_114] at core_arithmetic_le_lem_2850
  rw [hnb] at hI'
  push_cast at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850
  refine ⟨E, h_step_hyp_4904, h_le_hyp_8260, by linarith, by linarith, by linarith⟩

theorem artin_galois_lt_lem_794 (hR : MatrixLinearNs100) (hC : Choice) (hT : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = lin_indep_exists_lem (algebraMap K F z) i a) (h_step_hyp_31388 : Full D S.polynomial_rings_lt_lem_158 S.δ0 b X)
    (hI : absDef S.polynomial_rings_lt_lem_158 b < matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 b ^ 8) (d : S.Dir) :
    S.w d (coreArithmeticDef_576 D (S.δ d) b - coreArithmeticDef_576 D S.δ0 b) < X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_step_hyp_55496 : CoreArithmeticOneNs D b := by
    rw [hb]; exact (hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) core_arithmetic_exists_lem_718 S.matrix_linear_eq_lem_1908 hz' ha (i, false)).1
  obtain ⟨heq, coeff_ne_zero_of_val_lem, hoff, h_step_hyp_9872⟩ := h_step_hyp_55496
  have hbe : artinGaloisDef_44 b ≠ 0 := sub_ne_zero.mpr hoff.1
  have h2 : (2 : F) ≠ 0 := by
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    exact two_ne_zero
  have hX : X ≠ 0 := htop.1.1
  have h_le_hyp_14208 : IsPolynomialRingsIffPred48 X = 0 := htop.1.2.1
  have core_arithmetic_eq_lem_15176 : ∀ {x : F}, x ≠ 0 → S.polynomial_rings_lt_lem_158 x ≠ 0 := fun hx => (Valuation.ne_zero_iff _).2 hx
  have matrix_linear_eq_lem_1488 := S.prop_fld_810
  have h_step_hyp_56532 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) < 0 := by
    have := artin_galois_lt_lem_164 (core_arithmetic_eq_lem_15176 h2) one_ne_zero (by rw [matrix_linear_eq_lem_1488, artin_galois_ne_zero_lem_854]) core_arithmetic_exists_lem_718
    rwa [artin_galois_eq_zero_lem_716] at this
  have h_step_hyp_57348 : ∃ E : Γ, E ≠ 0 ∧ S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 3 1) ≤ E ∧
      max (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 0 1))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 2 3))) + matrixLinearDef_900 E - 4 * matrixLinearDef_900 (norm_le_lem S.polynomial_rings_lt_lem_158 b) ≤
        matrixLinearDef_900 X ∧
      2 * matrixLinearDef_900 E + matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 b)) - 6 * matrixLinearDef_900 (norm_le_lem S.polynomial_rings_lt_lem_158 b) -
        6 * min (max (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 0))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 1))))
          (max (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 2))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 3)))) < matrixLinearDef_900 X ∧
      matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 b)) < 8 * min (max (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 0))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 1))))
               (max (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 2))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 3)))) := by
    obtain ⟨s, hRs, h_le_hyp_12500, -⟩ := h_step_hyp_31388.1
    cases s
    · obtain ⟨E, h_step_hyp_4904, h_le_hyp_8260, c1, c2, matrix_linear_eq_lem_12938⟩ := artin_galois_ne_zero_lem_68 D S.polynomial_rings_lt_lem_158 S.δ0 b X matrix_linear_eq_lem_1488 h2 core_arithmetic_exists_lem_718 coeff_ne_zero_of_val_lem hbe
        (h_step_hyp_9872 0 1 (by decide)) (h_step_hyp_9872 2 3 (by decide)) hX hRs h_le_hyp_12500 hI
      exact ⟨E, h_step_hyp_4904, h_le_hyp_8260 3 1, c1, c2, matrix_linear_eq_lem_12938⟩
    · have h_step_hyp_29776 : artinGaloisDef_44 (core_arithmetic_prop_lem_170 b) = artinGaloisDef_44 b := by
        show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
        linear_combination (-1 : F) * heq
      have h_step_hyp_3708 : absDef S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 b) = absDef S.polynomial_rings_lt_lem_158 b := by
        unfold absDef; rw [h_step_hyp_29776, artin_galois_eq_lem_6150]
      have h_step_hyp_44444 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 b) = matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 b := by
        unfold matrix_linear_eq_of_mvpoly_poly_lem_4; rw [artin_galois_eq_lem_6150, min_comm]; rfl
      obtain ⟨E, h_step_hyp_4904, h_le_hyp_8260, c1, c2, matrix_linear_eq_lem_12938⟩ := artin_galois_ne_zero_lem_68 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_prop_lem_170 b) X matrix_linear_eq_lem_1488 h2
        core_arithmetic_exists_lem_718 (fun j => by fin_cases j <;> exact coeff_ne_zero_of_val_lem _) (h_step_hyp_29776 ▸ hbe)
        (h_step_hyp_9872 2 3 (by decide)) (h_step_hyp_9872 0 1 (by decide)) hX hRs h_le_hyp_12500
        (by rw [h_step_hyp_3708, h_step_hyp_44444]; exact hI)
      have e1 : max (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 b) 0 1))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 b) 2 3))) =
          max (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 0 1))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 2 3))) := max_comm _ _
      have e2 : min (max (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 b 0))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 b 1))))
          (max (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 b 2))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 b 3)))) =
          min (max (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 0))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 1))))
            (max (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 2))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 3)))) := min_comm _ _
      rw [e1, artin_galois_eq_lem_6150] at c1
      rw [e2, artin_galois_eq_lem_6150, h_step_hyp_29776] at c2
      rw [e2, h_step_hyp_29776] at matrix_linear_eq_lem_12938
      exact ⟨E, h_step_hyp_4904, h_le_hyp_8260 1 3, c1, c2, matrix_linear_eq_lem_12938⟩
  obtain ⟨E, h_step_hyp_4904, h_step_hyp_24020, c1, c2, matrix_linear_eq_lem_12938⟩ := h_step_hyp_57348
  have h_step_hyp_30884 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 0)) = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 1)) := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · have hw : S.polynomial_rings_lt_lem_158 (b 0 ^ 8) < S.polynomial_rings_lt_lem_158 (b 1 ^ 8) :=
        artin_galois_lt_lem_446 (core_arithmetic_eq_lem_15176 (pow_ne_zero _ (coeff_ne_zero_of_val_lem 0))) (core_arithmetic_eq_lem_15176 (pow_ne_zero _ (coeff_ne_zero_of_val_lem 1)))
          (by rw [artin_galois_eq_lem_9860 _ (coeff_ne_zero_of_val_lem 0), artin_galois_eq_lem_9860 _ (coeff_ne_zero_of_val_lem 1)]; push_cast
              linarith)
      have e := congrArg matrixLinearDef_900 (Valuation.map_sub_eq_of_lt_right S.polynomial_rings_lt_lem_158 hw)
      rw [artin_galois_eq_lem_9860 _ (coeff_ne_zero_of_val_lem 1)] at e
      push_cast at e
      have hm := min_le_left (max (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 0))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 1))))
        (max (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 2))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 3))))
      have h_step_hyp_62116 := max_eq_right hlt.le
      have : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 b)) = 8 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 1)) := e
      linarith
    · have hw : S.polynomial_rings_lt_lem_158 (b 1 ^ 8) < S.polynomial_rings_lt_lem_158 (b 0 ^ 8) :=
        artin_galois_lt_lem_446 (core_arithmetic_eq_lem_15176 (pow_ne_zero _ (coeff_ne_zero_of_val_lem 1))) (core_arithmetic_eq_lem_15176 (pow_ne_zero _ (coeff_ne_zero_of_val_lem 0)))
          (by rw [artin_galois_eq_lem_9860 _ (coeff_ne_zero_of_val_lem 0), artin_galois_eq_lem_9860 _ (coeff_ne_zero_of_val_lem 1)]; push_cast
              linarith)
      have e := congrArg matrixLinearDef_900 (Valuation.map_sub_eq_of_lt_left S.polynomial_rings_lt_lem_158 hw)
      rw [artin_galois_eq_lem_9860 _ (coeff_ne_zero_of_val_lem 0)] at e
      push_cast at e
      have hm := min_le_left (max (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 0))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 1))))
        (max (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 2))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 3))))
      have h_step_hyp_62116 := max_eq_left hlt.le
      have : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 b)) = 8 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 0)) := e
      linarith
  have h_step_hyp_49240 : artinGaloisDef_44 b = b 2 ^ 8 - b 3 ^ 8 := by unfold artinGaloisDef_44; linear_combination heq
  have h_step_hyp_37706 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 2)) = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 3)) := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · have hw : S.polynomial_rings_lt_lem_158 (b 2 ^ 8) < S.polynomial_rings_lt_lem_158 (b 3 ^ 8) :=
        artin_galois_lt_lem_446 (core_arithmetic_eq_lem_15176 (pow_ne_zero _ (coeff_ne_zero_of_val_lem 2))) (core_arithmetic_eq_lem_15176 (pow_ne_zero _ (coeff_ne_zero_of_val_lem 3)))
          (by rw [artin_galois_eq_lem_9860 _ (coeff_ne_zero_of_val_lem 2), artin_galois_eq_lem_9860 _ (coeff_ne_zero_of_val_lem 3)]; push_cast
              linarith)
      have e := congrArg matrixLinearDef_900 (Valuation.map_sub_eq_of_lt_right S.polynomial_rings_lt_lem_158 hw)
      rw [artin_galois_eq_lem_9860 _ (coeff_ne_zero_of_val_lem 3), ← h_step_hyp_49240] at e
      push_cast at e
      have hm := min_le_right (max (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 0))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 1))))
        (max (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 2))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 3))))
      have h_step_hyp_62116 := max_eq_right hlt.le
      linarith
    · have hw : S.polynomial_rings_lt_lem_158 (b 3 ^ 8) < S.polynomial_rings_lt_lem_158 (b 2 ^ 8) :=
        artin_galois_lt_lem_446 (core_arithmetic_eq_lem_15176 (pow_ne_zero _ (coeff_ne_zero_of_val_lem 3))) (core_arithmetic_eq_lem_15176 (pow_ne_zero _ (coeff_ne_zero_of_val_lem 2)))
          (by rw [artin_galois_eq_lem_9860 _ (coeff_ne_zero_of_val_lem 2), artin_galois_eq_lem_9860 _ (coeff_ne_zero_of_val_lem 3)]; push_cast
              linarith)
      have e := congrArg matrixLinearDef_900 (Valuation.map_sub_eq_of_lt_left S.polynomial_rings_lt_lem_158 hw)
      rw [artin_galois_eq_lem_9860 _ (coeff_ne_zero_of_val_lem 2), ← h_step_hyp_49240] at e
      push_cast at e
      have hm := min_le_right (max (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 0))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 1))))
        (max (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 2))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 3))))
      have h_step_hyp_62116 := max_eq_left hlt.le
      linarith
  have hτ : matrixLinearDef_900 (norm_le_lem S.polynomial_rings_lt_lem_158 b) = max (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 1))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 3))) := by
    rw [artin_galois_eq_lem_2624, artin_galois_eq_lem_9328 (artin_galois_ne_zero_lem_258 (core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem 0)))
      (artin_galois_ne_zero_lem_258 (core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem 2))), artin_galois_eq_lem_9328 (core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem 0)) (core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem 1)),
      artin_galois_eq_lem_9328 (core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem 2)) (core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem 3)), h_step_hyp_30884, h_step_hyp_37706, max_self, max_self]
  rw [h_step_hyp_30884, h_step_hyp_37706, max_self, max_self] at c2
  rw [hτ] at c1 c2
  have hmm := min_add_max (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 1))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 3)))
  have hε : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 3 1)) ≤ matrixLinearDef_900 E :=
    artin_galois_le_lem_1854 (core_arithmetic_eq_lem_15176 (h_step_hyp_9872 3 1 (by decide))) h_step_hyp_4904 h_step_hyp_24020
  have h_step_hyp_15068 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 3 2)) := by
    rw [show mvpoly_poly_coeff_ne_zero_lem D b 2 3 = -mvpoly_poly_coeff_ne_zero_lem D b 3 2 by unfold mvpoly_poly_coeff_ne_zero_lem; ring, Valuation.map_neg]
  have h_ne_zero_hyp_928 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 1 0)) = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) := by
    rw [show mvpoly_poly_coeff_ne_zero_lem D b 1 0 = -mvpoly_poly_coeff_ne_zero_lem D b 0 1 by unfold mvpoly_poly_coeff_ne_zero_lem; ring, Valuation.map_neg]
  have h_le_hyp_11608 : lam D b ≠ 0 := by
    unfold lam; exact div_ne_zero (h_step_hyp_9872 3 1 (by decide)) (mul_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3))
  have val_fld_4140 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (lam D b)) =
      matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 3 1)) - matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 1)) - matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 3)) := by
    unfold lam
    rw [artin_galois_eq_lem_3978 _ (h_step_hyp_9872 3 1 (by decide)) (mul_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)),
      artin_galois_eq_lem_3416 _ (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)]
    ring
  have hm1 := le_max_left (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 0 1))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 2 3)))
  have matrix_linear_eq_zero_lem_508 := le_max_right (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 0 1))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 2 3)))
  have polynomial_rings_eq_lem_496 := coeff_ne_zero_of_val_lem 0
  have hb1 := coeff_ne_zero_of_val_lem 1
  have hb2 := coeff_ne_zero_of_val_lem 2
  have h_mem_hyp_4052 := coeff_ne_zero_of_val_lem 3
  have h_eq_hyp_4000 := h_step_hyp_9872 3 1 (by decide)
  have h_step_hyp_19664 := h_step_hyp_9872 3 2 (by decide)
  have h_eq_hyp_878 := h_step_hyp_9872 1 0 (by decide)
  obtain ⟨φ, hφ⟩ := S.compat d
  have he : ∀ x, S.polynomial_rings_lt_lem_158 (S.δ d x - S.δ0 x - φ * D x) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 x := fun x => by
    have := hφ x; rwa [Nat.cast_ofNat] at this
  have hg : artinGaloisDef_44 b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ h_mem_hyp_4052)
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero hb1 h_mem_hyp_4052
  have hdiff : coreArithmeticDef_576 D (S.δ d) b - coreArithmeticDef_576 D S.δ0 b =
      artinGaloisDef_44 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
        ((S.δ d (artinGaloisDef_44 b / b 3 ^ 8) - S.δ0 (artinGaloisDef_44 b / b 3 ^ 8) - φ * D (artinGaloisDef_44 b / b 3 ^ 8)) /
          (artinGaloisDef_44 b / b 3 ^ 8) * (D (b 1 / b 3) / (b 1 / b 3))) -
      artinGaloisDef_44 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
        ((S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
          (D (artinGaloisDef_44 b / b 3 ^ 8) / (artinGaloisDef_44 b / b 3 ^ 8))) := by
    have e : coreArithmeticDef_576 D (S.δ d) b - coreArithmeticDef_576 D S.δ0 b = artinGaloisDef_44 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
        (symbol D (S.δ d) (artinGaloisDef_44 b / b 3 ^ 8) (b 1 / b 3) -
          symbol D S.δ0 (artinGaloisDef_44 b / b 3 ^ 8) (b 1 / b 3)) := by
      unfold coreArithmeticDef_576; ring
    rw [e, artin_galois_eq_lem_10558 D S.δ0 (S.δ d) φ _ _ hg hh, mul_sub]
  have h_eq_hyp_1326 : S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D (S.δ d) b - coreArithmeticDef_576 D S.δ0 b) < X := by
    rw [hdiff]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (artin_galois_le_lem_1254 _ _ _ _ _ hg (he _)) ?_
      rw [artin_galois_eq_lem_6434 D b hb1 h_mem_hyp_4052]
      apply artin_galois_lt_lem_446 (core_arithmetic_eq_lem_15176 (by simp [hbe, h_le_hyp_11608, h2, hb1, h_mem_hyp_4052])) hX
      simp (disch := simp [hbe, h_le_hyp_11608, h2, hb1, h_mem_hyp_4052]) only [artin_galois_eq_lem_3416,
        artin_galois_eq_lem_3978, artin_galois_eq_lem_9860]
      push_cast
      linarith
    · rcases le_total (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 3))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 1))) with hle | hle
      · have h_eq_hyp_1214 := max_eq_left hle
        rw [max_eq_left hle] at c1 c2
        rw [artin_galois_eq_lem_7406 D b h_mem_hyp_4052 heq hbe]
        refine lt_of_le_of_lt (artin_galois_le_lem_1254 _ _ _ _ _ hh (he _)) ?_
        apply artin_galois_lt_lem_446 (core_arithmetic_eq_lem_15176 (by simp [hbe, h_le_hyp_11608, h2, hb1, h_mem_hyp_4052, hb2, h_step_hyp_19664])) hX
        simp (disch := simp [hbe, h_le_hyp_11608, h2, hb1, h_mem_hyp_4052, hb2, h_step_hyp_19664]) only [artin_galois_eq_lem_3416,
          artin_galois_eq_lem_3978, artin_galois_eq_lem_9860]
        push_cast
        linarith
      · have h_eq_hyp_1214 := max_eq_right hle
        rw [max_eq_right hle] at c1 c2
        rw [artin_galois_eq_lem_3836 D b hb1 h_mem_hyp_4052 hbe, mul_add, mul_add]
        refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
        · refine lt_of_le_of_lt (artin_galois_le_lem_1254 _ _ _ _ _ hh (he _)) ?_
          apply artin_galois_lt_lem_446 (core_arithmetic_eq_lem_15176 (by simp [hbe, h_le_hyp_11608, h2, hb1, h_mem_hyp_4052, polynomial_rings_eq_lem_496, h_eq_hyp_878])) hX
          simp (disch := simp [hbe, h_le_hyp_11608, h2, hb1, h_mem_hyp_4052, polynomial_rings_eq_lem_496, h_eq_hyp_878]) only
            [artin_galois_eq_lem_3416, artin_galois_eq_lem_3978, artin_galois_eq_lem_9860]
          push_cast
          linarith
        · refine lt_of_le_of_lt (artin_galois_le_lem_1254 _ _ _ _ _ hh (he _)) ?_
          apply artin_galois_lt_lem_446 (core_arithmetic_eq_lem_15176 (by simp [hbe, h_le_hyp_11608, h2, hb1, h_mem_hyp_4052, h_eq_hyp_4000])) hX
          simp (disch := simp [hbe, h_le_hyp_11608, h2, hb1, h_mem_hyp_4052, h_eq_hyp_4000]) only
            [artin_galois_eq_lem_3416, artin_galois_eq_lem_3978, artin_galois_eq_lem_9860]
          push_cast
          linarith
  by_cases core_arithmetic_exists_lem_828 : coreArithmeticDef_576 D (S.δ d) b - coreArithmeticDef_576 D S.δ0 b = 0
  · rw [core_arithmetic_exists_lem_828, map_zero]; exact zero_lt_iff.2 hX
  · apply artin_galois_lt_lem_446 ((Valuation.ne_zero_iff _).2 core_arithmetic_exists_lem_828) hX
    rw [S.size]
    exact artin_galois_lt_lem_164 (core_arithmetic_eq_lem_15176 core_arithmetic_exists_lem_828) hX (by rw [matrix_linear_eq_lem_1488, h_le_hyp_14208]) h_eq_hyp_1326

theorem artin_galois_eq_lem_3852 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    matrixLinearDef_900 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  unfold matrixLinearDef_900
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem artin_galois_eq_lem_268 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    IsPolynomialRingsIffPred48 (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  unfold IsPolynomialRingsIffPred48
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem artin_galois_eq_lem_6866 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, artin_galois_eq_lem_3852, artin_galois_eq_lem_3852, artin_galois_eq_lem_3852, toAdd_mul,
    ofLex_add, Prod.fst_add]

theorem artin_galois_eq_lem_1538 {x : Γ} (hx : x ≠ 0) : matrixLinearDef_900 x⁻¹ = -matrixLinearDef_900 x := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [← WithZero.coe_inv, artin_galois_eq_lem_3852, artin_galois_eq_lem_3852, toAdd_inv, ofLex_neg,
    Prod.fst_neg]

theorem artin_galois_ne_zero_lem_450 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : matrixLinearDef_900 (x / y) = matrixLinearDef_900 x - matrixLinearDef_900 y := by
  rw [div_eq_mul_inv, artin_galois_eq_lem_6866 hx (inv_ne_zero hy), artin_galois_eq_lem_1538 hy]; ring

theorem abs_eq_lem_1130 {x : Γ} (hx : x ≠ 0) (n : ℕ) : matrixLinearDef_900 (x ^ n) = n * matrixLinearDef_900 x := by
  induction n with
  | zero =>
    have : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [pow_zero, this, artin_galois_eq_lem_3852]; simp
  | succ n ih =>
    rw [pow_succ, artin_galois_eq_lem_6866 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem artin_galois_le_lem_790 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : matrixLinearDef_900 x ≤ matrixLinearDef_900 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [artin_galois_eq_lem_3852, artin_galois_eq_lem_3852]
  have h' := Multiplicative.toAdd_le.2 (WithZero.coe_le_coe.1 h)
  rcases Prod.Lex.le_iff.1 h' with h2 | ⟨h2, _⟩
  · exact h2.le
  · exact h2.le

theorem artin_galois_eq_zero_lem_348 {x y : Γ} (hy : y ≠ 0) (h : matrixLinearDef_900 x < matrixLinearDef_900 y) : x < y := by
  by_cases hx : x = 0
  · rw [hx]; exact zero_lt_iff.2 hy
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [artin_galois_eq_lem_3852, artin_galois_eq_lem_3852] at h
  exact WithZero.coe_lt_coe.2 (Multiplicative.toAdd_lt.1 (Prod.Lex.lt_iff.2 (Or.inl h)))

theorem artin_galois_lt_lem_830 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : IsPolynomialRingsIffPred48 x = IsPolynomialRingsIffPred48 y) (h : x < y) :
    matrixLinearDef_900 x < matrixLinearDef_900 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [artin_galois_eq_lem_3852, artin_galois_eq_lem_3852]
  rw [artin_galois_eq_lem_268, artin_galois_eq_lem_268] at ho
  have h' := Multiplicative.toAdd_lt.2 (WithZero.coe_lt_coe.1 h)
  rcases Prod.Lex.lt_iff.1 h' with h2 | ⟨_, h2⟩
  · exact h2
  · omega

theorem artin_galois_le_lem_1706 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ap : ConvexMeasureNs14 2 w δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h = (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp; ring
  have hw : 0 < w (g * h) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 (mul_ne_zero hg hh)
  rw [e, map_div₀, div_le_iff₀ hw, map_mul]
  exact ap.mul g h

theorem artin_galois_le_lem_3250 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ap : ConvexMeasureNs14 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := ap.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -(δ 1) := by rw [mul_one]; ring
  rw [e, Valuation.map_neg, map_one, mul_one, mul_one] at h
  exact h

theorem artin_galois_le_lem_1116 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ap : ConvexMeasureNs14 2 w δ) {h : F} (hh : h ≠ 0) (n : ℕ) :
    w (δ (h ^ n) / h ^ n - n * (δ h / h)) ≤ w 2 := by
  induction n with
  | zero => simpa using artin_galois_le_lem_3250 ap
  | succ n ih =>
    have e : δ (h ^ (n + 1)) / h ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ h / h) =
        (δ (h ^ n * h) / (h ^ n * h) - δ (h ^ n) / h ^ n - δ h / h) +
          (δ (h ^ n) / h ^ n - n * (δ h / h)) := by
      rw [pow_succ]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _ (artin_galois_le_lem_1706 ap (pow_ne_zero _ hh) hh) ih

theorem artin_galois_eq_lem_776 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g1 h1 h2 : F} (hg : g1 ≠ 0) (h_mem_hyp_3100 : h1 ≠ 0) (h2n : h2 ≠ 0) (hm : h2 * h1 = 1) :
    symbol D δ (g1 * h2 ^ 8) h2 + symbol D δ g1 h1 =
      D h1 / h1 * (δ g1 / g1 - δ (g1 * h2 ^ 8) / (g1 * h2 ^ 8) + 8 * (δ h2 / h2)) -
        D g1 / g1 * (δ h1 / h1 + δ h2 / h2) := by
  have e1 : D h2 = -h2 ^ 2 * D h1 := by
    rw [Derivation.leibniz_of_mul_eq_one D hm, smul_eq_mul]
  have e2 : D (g1 * h2 ^ 8) = g1 * (8 * h2 ^ 7 * D h2) + h2 ^ 8 * D g1 := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]; push_cast; ring
  have h_step_hyp_19634 : h1 = 1 / h2 := by field_simp; linear_combination hm
  unfold symbol
  rw [e2, e1]
  subst h_step_hyp_19634
  field_simp
  ring

theorem artin_galois_le_lem_1276 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : ConvexMeasureNs14 2 w δ) (b : Fin 4 → F) (hb : ∀ j, b j ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hbe : artinGaloisDef_44 b ≠ 0) (htwo : (2 : F) ≠ 0) :
    w (coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 b) - coreArithmeticDef_576 D δ b) ≤
      max (w (artinGaloisDef_44 b * lam D b * (D (b 1 / b 3) / (b 1 / b 3)) / (b 1 ^ 4 * b 3 ^ 4)))
        (w (artinGaloisDef_44 b * lam D b * (D (artinGaloisDef_44 b / b 3 ^ 8) / (artinGaloisDef_44 b / b 3 ^ 8)) / (b 1 ^ 4 * b 3 ^ 4))) := by
  have mvpoly_poly_eq_lem_1986 := hb 1
  have polynomial_rings_eq_lem_3516 := hb 3
  have h_step_hyp_30908 : artinGaloisDef_44 (core_arithmetic_prop_lem_170 b) = artinGaloisDef_44 b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination (-1 : F) * heq
  have h_le_hyp_1944 : lam D (core_arithmetic_prop_lem_170 b) = -lam D b := by
    show (b 1 * D (b 3) - b 3 * D (b 1)) / (b 3 * b 1) =
      -((b 3 * D (b 1) - b 1 * D (b 3)) / (b 1 * b 3))
    field_simp; ring
  have hg1 : artinGaloisDef_44 b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ polynomial_rings_eq_lem_3516)
  have h_mem_hyp_3100 : b 1 / b 3 ≠ 0 := div_ne_zero mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516
  have h2n : b 3 / b 1 ≠ 0 := div_ne_zero polynomial_rings_eq_lem_3516 mvpoly_poly_eq_lem_1986
  have hm : b 3 / b 1 * (b 1 / b 3) = 1 := by field_simp
  have hg2 : artinGaloisDef_44 b / b 1 ^ 8 = artinGaloisDef_44 b / b 3 ^ 8 * (b 3 / b 1) ^ 8 := by field_simp
  have eA : coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 b) = artinGaloisDef_44 b * (-lam D b) *
      symbol D δ (artinGaloisDef_44 b / b 3 ^ 8 * (b 3 / b 1) ^ 8) (b 3 / b 1) / (2 * b 3 ^ 4 * b 1 ^ 4) := by
    show artinGaloisDef_44 (core_arithmetic_prop_lem_170 b) * lam D (core_arithmetic_prop_lem_170 b) * symbol D δ (artinGaloisDef_44 (core_arithmetic_prop_lem_170 b) / b 1 ^ 8) (b 3 / b 1) /
      (2 * b 3 ^ 4 * b 1 ^ 4) = _
    rw [h_step_hyp_30908, h_le_hyp_1944, hg2]
  have eB : coreArithmeticDef_576 D δ b = artinGaloisDef_44 b * lam D b * symbol D δ (artinGaloisDef_44 b / b 3 ^ 8) (b 1 / b 3) /
      (2 * b 1 ^ 4 * b 3 ^ 4) := rfl
  have key : coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 b) - coreArithmeticDef_576 D δ b = -(artinGaloisDef_44 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4)) *
      (symbol D δ (artinGaloisDef_44 b / b 3 ^ 8 * (b 3 / b 1) ^ 8) (b 3 / b 1) +
        symbol D δ (artinGaloisDef_44 b / b 3 ^ 8) (b 1 / b 3)) := by
    rw [eA, eB]; ring
  rw [key, artin_galois_eq_lem_776 D δ hg1 h_mem_hyp_3100 h2n hm]
  set g1 := artinGaloisDef_44 b / b 3 ^ 8
  set h1 := b 1 / b 3
  set h2 := b 3 / b 1
  set e1 := δ h1 / h1 + δ h2 / h2
  set e2 := δ g1 / g1 - δ (g1 * h2 ^ 8) / (g1 * h2 ^ 8) + 8 * (δ h2 / h2)
  set T1 := artinGaloisDef_44 b * lam D b * (D h1 / h1) / (b 1 ^ 4 * b 3 ^ 4)
  set MatrixLinearNs352 := artinGaloisDef_44 b * lam D b * (D g1 / g1) / (b 1 ^ 4 * b 3 ^ 4)
  have he1 : w e1 ≤ w 2 := by
    have e : e1 = -(δ (h2 * h1) / (h2 * h1) - δ h2 / h2 - δ h1 / h1) + δ 1 := by
      rw [hm]; simp only [div_one, e1]; ring
    rw [e]
    exact Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact artin_galois_le_lem_1706 ap h2n h_mem_hyp_3100)
      (artin_galois_le_lem_3250 ap)
  have matrix_linear_eq_lem_6442 : w e2 ≤ w 2 := by
    have e : e2 = -(δ (g1 * h2 ^ 8) / (g1 * h2 ^ 8) - δ g1 / g1 - δ (h2 ^ 8) / h2 ^ 8) +
        -(δ (h2 ^ 8) / h2 ^ 8 - ((8 : ℕ) : F) * (δ h2 / h2)) := by
      simp only [e2]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _
      (by rw [Valuation.map_neg]; exact artin_galois_le_lem_1706 ap hg1 (pow_ne_zero _ h2n))
      (by rw [Valuation.map_neg]; exact artin_galois_le_lem_1116 ap h2n 8)
  have core_arithmetic_exists_lem_718 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).2 htwo
  have e : -(artinGaloisDef_44 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4)) * (D h1 / h1 * e2 - D g1 / g1 * e1) =
      -(T1 * (e2 / 2) - MatrixLinearNs352 * (e1 / 2)) := by
    simp only [T1, MatrixLinearNs352]; field_simp
  have hq : ∀ e : F, w e ≤ w 2 → w (e / 2) ≤ 1 := by
    intro e he
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 core_arithmetic_exists_lem_718), one_mul]; exact he
  rw [e, Valuation.map_neg]
  refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul]; exact mul_le_of_le_one_right' (hq _ matrix_linear_eq_lem_6442)
  · rw [map_mul]; exact mul_le_of_le_one_right' (hq _ he1)

theorem artin_galois_eq_lem_2946 {F : Type} [Field F] (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : artinGaloisDef_44 (core_arithmetic_prop_lem_170 b) = artinGaloisDef_44 b := by
  show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
  linear_combination (-1 : F) * heq

theorem artin_galois_eq_zero_lem_532 : matrixLinearDef_900 (1 : Γ) = 0 := by
  have : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [this, artin_galois_eq_lem_3852]; simp

theorem artin_galois_eq_lem_568 {F : Type} [Field F] (w : Valuation F Γ) {g h : F} (hg : g ≠ 0)
    (hh : h ≠ 0) : matrixLinearDef_900 (w (g * h)) = matrixLinearDef_900 (w g) + matrixLinearDef_900 (w h) := by
  rw [map_mul]
  exact artin_galois_eq_lem_6866 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)

theorem artin_galois_eq_lem_7788 {F : Type} [Field F] (w : Valuation F Γ) {g h : F} (hg : g ≠ 0)
    (hh : h ≠ 0) : matrixLinearDef_900 (w (g / h)) = matrixLinearDef_900 (w g) - matrixLinearDef_900 (w h) := by
  rw [map_div₀]
  exact artin_galois_ne_zero_lem_450 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)

theorem artin_galois_eq_lem_8390 {F : Type} [Field F] (w : Valuation F Γ) {g : F} (hg : g ≠ 0)
    (n : ℕ) : matrixLinearDef_900 (w (g ^ n)) = n * matrixLinearDef_900 (w g) := by
  rw [map_pow]
  exact abs_eq_lem_1130 ((Valuation.ne_zero_iff _).2 hg) n

theorem artin_galois_eq_lem_8556 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_le_lem w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold norm_le_lem
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from by decide]
  simp [Finset.sup_insert, max_assoc]

theorem artin_galois_lt_lem_470 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hlt : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) : S.w d g < S.w d h :=
  artin_galois_eq_zero_lem_348 ((Valuation.ne_zero_iff _).2 hh) (by
    rw [S.size, S.size]
    exact artin_galois_lt_lem_830 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
      (by rw [S.prop_fld_810, S.prop_fld_810]) hlt)

theorem artin_galois_le_lem_3028 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : c 0 ≠ 0) :
    (max (w (c 0)) (w (c 1)) < max (w (c 2)) (w (c 3)) → IsCoreArithmeticEqPred w c < 1) ∧
    (max (w (c 2)) (w (c 3)) ≤ max (w (c 0)) (w (c 1)) → IsCoreArithmeticEqPred w c = 1) := by
  have h0 : max (w (c 0)) (w (c 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)) (le_max_left _ _))
  unfold IsCoreArithmeticEqPred
  rw [artin_galois_eq_lem_8556]
  constructor
  · intro h
    rw [max_eq_right h.le, div_lt_one₀ (lt_of_le_of_lt zero_le h)]
    exact h
  · intro h
    rw [max_eq_left h, div_self h0]

theorem artin_galois_prop_lem_1060 (hR : MatrixLinearNs100) (hC : Choice) (hT : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = lin_indep_exists_lem (algebraMap K F z) i a) (h_step_hyp_31388 : Full D S.polynomial_rings_lt_lem_158 S.δ0 b X)
    (hI : absDef S.polynomial_rings_lt_lem_158 b < matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 b ^ 8) (d : S.Dir) (hd : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 b)) :
    S.w d (coreArithmeticDef_576 D (S.δ d) (core_arithmetic_prop_lem_170 b) - coreArithmeticDef_576 D (S.δ d) b) < X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_exists_hyp_20 : CoreArithmeticOneNs D b := by
    have h := (hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) S.small S.matrix_linear_eq_lem_1908 hz' ha (i, false)).1
    rw [hb]; simpa [complex_analytic_eq_lem_4, fourCycleEndpoints] using h
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have htwo : (2 : F) ≠ 0 := two_ne_zero
  have core_arithmetic_prop_lem_3428 := h_exists_hyp_20.ne
  have heq := h_exists_hyp_20.eq
  have hbe : artinGaloisDef_44 b ≠ 0 := sub_ne_zero.2 h_exists_hyp_20.off.1
  have h_step_hyp_61424 : X ≠ 0 := htop.1.1
  have coeff_ne_zero_of_val_lem : ∀ {v : Valuation F Γ} {g : F}, g ≠ 0 → v g ≠ 0 :=
    fun h => (Valuation.ne_zero_iff _).2 h
  have h_ne_zero_hyp_1932 : core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 b) = b := by funext j; fin_cases j <;> rfl
  by_cases hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b < 1
  · exfalso
    have h1 : max (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1)) < max (S.polynomial_rings_lt_lem_158 (b 2)) (S.polynomial_rings_lt_lem_158 (b 3)) := by
      by_contra hc
      rw [(artin_galois_le_lem_3028 S.polynomial_rings_lt_lem_158 b (core_arithmetic_prop_lem_3428 0)).2 (not_lt.1 hc)] at hem
      exact lt_irrefl _ hem
    have core_arithmetic_eq_lem_3242 : max (S.w d (b 0)) (S.w d (b 1)) < max (S.w d (b 2)) (S.w d (b 3)) := by
      rcases le_total (S.polynomial_rings_lt_lem_158 (b 2)) (S.polynomial_rings_lt_lem_158 (b 3)) with h23 | h23
      · rw [max_eq_right h23] at h1
        exact lt_of_lt_of_le (max_lt
          (artin_galois_lt_lem_470 S d (core_arithmetic_prop_lem_3428 0) (core_arithmetic_prop_lem_3428 3) (lt_of_le_of_lt (le_max_left _ _) h1))
          (artin_galois_lt_lem_470 S d (core_arithmetic_prop_lem_3428 1) (core_arithmetic_prop_lem_3428 3) (lt_of_le_of_lt (le_max_right _ _) h1)))
          (le_max_right _ _)
      · rw [max_eq_left h23] at h1
        exact lt_of_lt_of_le (max_lt
          (artin_galois_lt_lem_470 S d (core_arithmetic_prop_lem_3428 0) (core_arithmetic_prop_lem_3428 2) (lt_of_le_of_lt (le_max_left _ _) h1))
          (artin_galois_lt_lem_470 S d (core_arithmetic_prop_lem_3428 1) (core_arithmetic_prop_lem_3428 2) (lt_of_le_of_lt (le_max_right _ _) h1)))
          (le_max_left _ _)
    have hA : IsCoreArithmeticEqPred (S.w d) (core_arithmetic_prop_lem_170 b) = 1 := (artin_galois_le_lem_3028 (S.w d) (core_arithmetic_prop_lem_170 b) (core_arithmetic_prop_lem_3428 2)).2 core_arithmetic_eq_lem_3242.le
    have hB : IsCoreArithmeticEqPred (S.w d) b < 1 := (artin_galois_le_lem_3028 (S.w d) b (core_arithmetic_prop_lem_3428 0)).1 core_arithmetic_eq_lem_3242
    unfold CombinatoricsGraphNs72 at hd
    rw [if_neg (by rw [hA]; exact lt_irrefl 1), h_ne_zero_hyp_1932] at hd
    rw [hd.1] at hB
    exact lt_irrefl _ hB

  have h_step_hyp_32844 : ∀ {γ : Γ}, γ ≠ 0 → γ ^ 2 ≤ X ^ 2 → matrixLinearDef_900 γ ≤ matrixLinearDef_900 X := by
    intro γ hγ h
    have h' := artin_galois_le_lem_790 (pow_ne_zero 2 hγ) (pow_ne_zero 2 h_step_hyp_61424) h
    rw [abs_eq_lem_1130 hγ, abs_eq_lem_1130 h_step_hyp_61424] at h'
    push_cast at h'; linarith
  have h_step_hyp_61074 : max (S.polynomial_rings_lt_lem_158 (b 2)) (S.polynomial_rings_lt_lem_158 (b 3)) ≤ max (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1)) := by
    by_contra hc; exact hem ((artin_galois_le_lem_3028 S.polynomial_rings_lt_lem_158 b (core_arithmetic_prop_lem_3428 0)).1 (not_le.1 hc))
  have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 b = max (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1)) := by
    rw [artin_galois_eq_lem_8556, max_eq_left h_step_hyp_61074]
  have h_lt_hyp_920 : 0 < max (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1)) :=
    lt_of_lt_of_le (zero_lt_iff.2 (coeff_ne_zero_of_val_lem (core_arithmetic_prop_lem_3428 0))) (le_max_left _ _)
  have h_step_hyp_10764 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 b) < max (S.polynomial_rings_lt_lem_158 (b 2)) (S.polynomial_rings_lt_lem_158 (b 3)) ^ 8 := by
    have h := hI
    unfold absDef matrix_linear_eq_of_mvpoly_poly_lem_4 at h
    rw [hnA, min_eq_right h_step_hyp_61074, div_pow, div_lt_div_iff_of_pos_right (pow_pos h_lt_hyp_920 8)] at h
    exact h
  have h_step_hyp_49240 : artinGaloisDef_44 b = b 2 ^ 8 - b 3 ^ 8 := by unfold artinGaloisDef_44; linear_combination heq
  have h23 : S.polynomial_rings_lt_lem_158 (b 2) = S.polynomial_rings_lt_lem_158 (b 3) := by
    rcases lt_trichotomy (S.polynomial_rings_lt_lem_158 (b 2)) (S.polynomial_rings_lt_lem_158 (b 3)) with h | h | h
    · exfalso
      have e : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 b) = S.polynomial_rings_lt_lem_158 (b 3) ^ 8 := by
        rw [h_step_hyp_49240, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_right h.le] at h_step_hyp_10764; exact lt_irrefl _ h_step_hyp_10764
    · exact h
    · exfalso
      have e : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 b) = S.polynomial_rings_lt_lem_158 (b 2) ^ 8 := by
        rw [h_step_hyp_49240, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_left h.le] at h_step_hyp_10764; exact lt_irrefl _ h_step_hyp_10764
  have matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (b 0) = S.polynomial_rings_lt_lem_158 (b 1) := by
    have IsSumExistsPred28 : max (S.polynomial_rings_lt_lem_158 (b 2)) (S.polynomial_rings_lt_lem_158 (b 3)) ^ 8 ≤ max (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1)) ^ 8 :=
      pow_le_pow_left₀ zero_le h_step_hyp_61074 8
    rcases lt_trichotomy (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1)) with h | h | h
    · exfalso
      have e : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 b) = S.polynomial_rings_lt_lem_158 (b 1) ^ 8 := by
        unfold artinGaloisDef_44
        rw [Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_right h.le, ← e] at IsSumExistsPred28; exact lt_irrefl _ (lt_of_lt_of_le h_step_hyp_10764 IsSumExistsPred28)
    · exact h
    · exfalso
      have e : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 b) = S.polynomial_rings_lt_lem_158 (b 0) ^ 8 := by
        unfold artinGaloisDef_44
        rw [Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_left h.le, ← e] at IsSumExistsPred28; exact lt_irrefl _ (lt_of_lt_of_le h_step_hyp_10764 IsSumExistsPred28)
  rw [matrix_linear_le_lem_662, max_self] at hnA h_step_hyp_61074
  rw [h23, max_self] at h_step_hyp_61074 h_step_hyp_10764
  have h_ne_zero_hyp_1534 : mvpoly_poly_coeff_ne_zero_lem D b 3 1 ≠ 0 := h_exists_hyp_20.core_arithmetic_exists_lem_1016 3 1 (by decide)
  have h_ne_zero_hyp_316 : mvpoly_poly_coeff_ne_zero_lem D b 2 3 ≠ 0 := h_exists_hyp_20.core_arithmetic_exists_lem_1016 2 3 (by decide)
  have h_ne_zero_hyp_310 : mvpoly_poly_coeff_ne_zero_lem D b 3 2 ≠ 0 := h_exists_hyp_20.core_arithmetic_exists_lem_1016 3 2 (by decide)
  have hm : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 3)) ≤ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 1)) :=
    artin_galois_le_lem_790 (coeff_ne_zero_of_val_lem (core_arithmetic_prop_lem_3428 3)) (coeff_ne_zero_of_val_lem (core_arithmetic_prop_lem_3428 1)) h_step_hyp_61074
  have hβ : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 b)) < 8 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 3)) := by
    rw [← map_pow] at h_step_hyp_10764
    have h := artin_galois_lt_lem_830 (coeff_ne_zero_of_val_lem hbe) (coeff_ne_zero_of_val_lem (pow_ne_zero 8 (core_arithmetic_prop_lem_3428 3)))
      (by rw [S.prop_fld_810, S.prop_fld_810]) h_step_hyp_10764
    rw [artin_galois_eq_lem_8390 _ (core_arithmetic_prop_lem_3428 3)] at h
    push_cast at h; exact h
  have h_step_hyp_47216 : ∀ n : ℕ, n ≠ 0 → matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (2 ^ n)) < 0 := by
    intro n hn
    have h : S.polynomial_rings_lt_lem_158 (2 ^ n) < S.polynomial_rings_lt_lem_158 1 := by
      rw [map_pow, map_one]; exact pow_lt_one₀ zero_le S.small hn
    have h' := artin_galois_lt_lem_830 (coeff_ne_zero_of_val_lem (pow_ne_zero n htwo)) (coeff_ne_zero_of_val_lem one_ne_zero)
      (by rw [S.prop_fld_810, S.prop_fld_810]) h
    rwa [map_one, artin_galois_eq_zero_lem_532] at h'
  have core_arithmetic_le_lem_2090 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 4) < 0 := by have := h_step_hyp_47216 2 (by norm_num); norm_num at this; exact this
  have h_dvd_hyp_108 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 8) < 0 := by have := h_step_hyp_47216 3 (by norm_num); norm_num at this; exact this

  obtain ⟨s, hs, hz2, -⟩ := h_step_hyp_31388.1
  have hN : S.polynomial_rings_lt_lem_158 (b 1) ≠ 0 := coeff_ne_zero_of_val_lem (core_arithmetic_prop_lem_3428 1)
  have hM : S.polynomial_rings_lt_lem_158 (b 3) ≠ 0 := coeff_ne_zero_of_val_lem (core_arithmetic_prop_lem_3428 3)
  have h_step_hyp_57970 : norm_le_lem S.polynomial_rings_lt_lem_158 (fourCycleEndpoints s b) = S.polynomial_rings_lt_lem_158 (b 1) ∧
      IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (fourCycleEndpoints s b) = S.polynomial_rings_lt_lem_158 (b 3) / S.polynomial_rings_lt_lem_158 (b 1) ∧
      absDef S.polynomial_rings_lt_lem_158 (fourCycleEndpoints s b) = S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 b) / S.polynomial_rings_lt_lem_158 (b 1) ^ 8 ∧
      S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 3 1) ≤
        Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D (fourCycleEndpoints s b) q.1 q.2)) ∧
      S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 2 3) ≤ max (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D (fourCycleEndpoints s b) 0 1)) (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D (fourCycleEndpoints s b) 2 3)) := by
    cases s
    · rw [show fourCycleEndpoints false b = b from rfl] at hs ⊢
      have hMN : S.polynomial_rings_lt_lem_158 (b 3) = S.polynomial_rings_lt_lem_158 (b 1) := by
        unfold CombinatoricsGraphNs72 at hs
        rw [if_neg hem] at hs
        have h := hs.1
        unfold IsCoreArithmeticEqPred at h
        rw [artin_galois_eq_lem_8556] at h
        change max (S.polynomial_rings_lt_lem_158 (b 2)) (S.polynomial_rings_lt_lem_158 (b 3)) / max (max (S.polynomial_rings_lt_lem_158 (b 2)) (S.polynomial_rings_lt_lem_158 (b 3)))
          (max (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1))) = 1 at h
        rw [h23, matrix_linear_le_lem_662, max_self, max_self, max_eq_right h_step_hyp_61074] at h
        exact (div_eq_one_iff_eq hN).1 h
      refine ⟨hnA, ?_, ?_, Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
        (Finset.mem_univ (3, 1)), le_max_right _ _⟩
      · unfold IsCoreArithmeticEqPred; rw [hnA, matrix_linear_le_lem_662, max_self, hMN]
      · unfold absDef; rw [hnA]
    · rw [show fourCycleEndpoints true b = core_arithmetic_prop_lem_170 b from rfl] at hs ⊢
      have hA : norm_le_lem S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 b) = S.polynomial_rings_lt_lem_158 (b 1) := by
        rw [artin_galois_eq_lem_8556]
        change max (max (S.polynomial_rings_lt_lem_158 (b 2)) (S.polynomial_rings_lt_lem_158 (b 3))) (max (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1))) = _
        rw [h23, matrix_linear_le_lem_662, max_self, max_self, max_eq_right h_step_hyp_61074]
      refine ⟨hA, ?_, ?_,
        Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 b) q.1 q.2))
        (Finset.mem_univ (1, 3)), le_max_left _ _⟩
      · unfold IsCoreArithmeticEqPred; rw [hA]
        change max (S.polynomial_rings_lt_lem_158 (b 2)) (S.polynomial_rings_lt_lem_158 (b 3)) / _ = _
        rw [h23, max_self]
      · unfold absDef; rw [hA, artin_galois_eq_lem_2946 b heq]
  obtain ⟨h_step_hyp_61688, h_step_hyp_26636, h_step_hyp_16528, h_step_hyp_45888, h_sum_le_hyp_64⟩ := h_step_hyp_57970
  set c := fourCycleEndpoints s b
  set h_eq_hyp_2002 := Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
  set PolynomialRingsNs1822 := max (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3))
  have h_ne_zero_hyp_1146 : h_eq_hyp_2002 ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (coeff_ne_zero_of_val_lem h_ne_zero_hyp_1534)) h_step_hyp_45888)
  have hNN : PolynomialRingsNs1822 ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (coeff_ne_zero_of_val_lem h_ne_zero_hyp_316)) h_sum_le_hyp_64)
  have hep : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c = h_eq_hyp_2002 / S.polynomial_rings_lt_lem_158 (b 1) ^ 2 := by unfold tensor_liouville_eq_lem; rw [h_step_hyp_61688]
  have hnn : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c = PolynomialRingsNs1822 / S.polynomial_rings_lt_lem_158 (b 1) ^ 2 := by unfold polynomial_rings_eq_lem_2; rw [h_step_hyp_61688]
  have h_step_hyp_44658 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 3 1)) ≤ matrixLinearDef_900 h_eq_hyp_2002 := artin_galois_le_lem_790 (coeff_ne_zero_of_val_lem h_ne_zero_hyp_1534) h_ne_zero_hyp_1146 h_step_hyp_45888
  have h_step_hyp_21322 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) ≤ matrixLinearDef_900 PolynomialRingsNs1822 := artin_galois_le_lem_790 (coeff_ne_zero_of_val_lem h_ne_zero_hyp_316) hNN h_sum_le_hyp_64
  have h_lt_hyp_838 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ≠ 0 := by rw [hep]; exact div_ne_zero h_ne_zero_hyp_1146 (pow_ne_zero _ hN)
  have h_ne_zero_hyp_352 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c ≠ 0 := by rw [hnn]; exact div_ne_zero hNN (pow_ne_zero _ hN)
  have h_ne_zero_hyp_1982 : absDef S.polynomial_rings_lt_lem_158 c ≠ 0 := by rw [h_step_hyp_16528]; exact div_ne_zero (coeff_ne_zero_of_val_lem hbe) (pow_ne_zero _ hN)
  have h_ne_zero_hyp_598 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ≠ 0 := by rw [h_step_hyp_26636]; exact div_ne_zero hM hN
  have matrix_linear_exists_lem_740 : matrixLinearDef_900 (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) = matrixLinearDef_900 h_eq_hyp_2002 - 2 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 1)) := by
    rw [hep, artin_galois_ne_zero_lem_450 h_ne_zero_hyp_1146 (pow_ne_zero _ hN), abs_eq_lem_1130 hN]; push_cast; ring
  have h_step_hyp_32454 : matrixLinearDef_900 (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c) = matrixLinearDef_900 PolynomialRingsNs1822 - 2 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 1)) := by
    rw [hnn, artin_galois_ne_zero_lem_450 hNN (pow_ne_zero _ hN), abs_eq_lem_1130 hN]; push_cast; ring
  have h_le_hyp_5312 : matrixLinearDef_900 (absDef S.polynomial_rings_lt_lem_158 c) = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 b)) - 8 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 1)) := by
    rw [h_step_hyp_16528, artin_galois_ne_zero_lem_450 (coeff_ne_zero_of_val_lem hbe) (pow_ne_zero _ hN), abs_eq_lem_1130 hN]
    push_cast; ring
  have lem : matrixLinearDef_900 (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c) = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 3)) - matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 1)) := by
    rw [h_step_hyp_26636, artin_galois_ne_zero_lem_450 hM hN]
  have h_le_hyp_11478 : max (absDef S.polynomial_rings_lt_lem_158 c) (S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 8) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h_ne_zero_hyp_1982) (le_max_left _ _))
  have h_step_hyp_10116 : matrixLinearDef_900 (max (absDef S.polynomial_rings_lt_lem_158 c) (S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 8)) <
      8 * (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 3)) - matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 1))) := by
    rcases max_choice (absDef S.polynomial_rings_lt_lem_158 c) (S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 8) with h | h <;> rw [h]
    · rw [h_le_hyp_5312]; linarith
    · have h4 : S.polynomial_rings_lt_lem_158 4 ≠ 0 := coeff_ne_zero_of_val_lem (by norm_num)
      rw [artin_galois_eq_lem_6866 h4 (pow_ne_zero _ h_ne_zero_hyp_598), abs_eq_lem_1130 h_ne_zero_hyp_598, lem]
      push_cast; linarith
  have hpos : coreArithmeticDef D S.polynomial_rings_lt_lem_158 c ≤ X ^ 2 := by
    rw [← hz2]; unfold IsCoreArithmeticLtPred20; exact le_max_of_le_left (le_max_right _ _)
  have h_le_hyp_3698 : (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2 ≤ X ^ 2 := by
    rw [← hz2]; unfold IsCoreArithmeticLtPred20; exact le_max_of_le_left (le_max_left _ _)
  have hp1 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 4 * absDef S.polynomial_rings_lt_lem_158 c ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h_lt_hyp_838) (pow_ne_zero _ h_ne_zero_hyp_1982)
  have hp2 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 4 * max (absDef S.polynomial_rings_lt_lem_158 c) (S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 8) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_598) h_le_hyp_11478
  have h_step_hyp_66 : matrixLinearDef_900 (coreArithmeticDef D S.polynomial_rings_lt_lem_158 c) ≤ 2 * matrixLinearDef_900 X := by
    have hp0 : coreArithmeticDef D S.polynomial_rings_lt_lem_158 c ≠ 0 := by unfold coreArithmeticDef; exact div_ne_zero hp1 hp2
    have h := artin_galois_le_lem_790 hp0 (pow_ne_zero 2 h_step_hyp_61424) hpos
    rw [abs_eq_lem_1130 h_step_hyp_61424] at h; push_cast at h; exact h
  have h_step_hyp_16264 : matrixLinearDef_900 (coreArithmeticDef D S.polynomial_rings_lt_lem_158 c) = 4 * matrixLinearDef_900 (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) + 2 * matrixLinearDef_900 (absDef S.polynomial_rings_lt_lem_158 c) -
      (4 * matrixLinearDef_900 (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c) + matrixLinearDef_900 (max (absDef S.polynomial_rings_lt_lem_158 c) (S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 8))) := by
    unfold coreArithmeticDef
    rw [artin_galois_ne_zero_lem_450 hp1 hp2,
      artin_galois_eq_lem_6866 (pow_ne_zero _ h_lt_hyp_838) (pow_ne_zero _ h_ne_zero_hyp_1982),
      artin_galois_eq_lem_6866 (pow_ne_zero _ h_ne_zero_hyp_598) h_le_hyp_11478, abs_eq_lem_1130 h_lt_hyp_838,
      abs_eq_lem_1130 h_ne_zero_hyp_1982, abs_eq_lem_1130 h_ne_zero_hyp_598]
    push_cast; ring
  have h_step_hyp_3194 : matrixLinearDef_900 (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c) + matrixLinearDef_900 (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ≤ matrixLinearDef_900 X := by
    have h := h_step_hyp_32844 (mul_ne_zero h_ne_zero_hyp_352 h_lt_hyp_838) h_le_hyp_3698
    rwa [artin_galois_eq_lem_6866 h_ne_zero_hyp_352 h_lt_hyp_838] at h
  have h_step_hyp_63284 : artinGaloisDef_44 b * lam D b * (D (b 1 / b 3) / (b 1 / b 3)) / (b 1 ^ 4 * b 3 ^ 4) =
      artinGaloisDef_44 b * mvpoly_poly_coeff_ne_zero_lem D b 3 1 ^ 2 / (b 1 ^ 6 * b 3 ^ 6) := by
    have mvpoly_poly_eq_lem_1986 := core_arithmetic_prop_lem_3428 1
    have polynomial_rings_eq_lem_3516 := core_arithmetic_prop_lem_3428 3
    rw [Derivation.leibniz_div]
    unfold lam mvpoly_poly_coeff_ne_zero_lem
    simp only [smul_eq_mul]
    field_simp
  have h_step_hyp_6274 : artinGaloisDef_44 b * lam D b * (D (artinGaloisDef_44 b / b 3 ^ 8) / (artinGaloisDef_44 b / b 3 ^ 8)) / (b 1 ^ 4 * b 3 ^ 4) =
      8 * mvpoly_poly_coeff_ne_zero_lem D b 3 1 * b 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 3 2 / (b 1 ^ 5 * b 3 ^ 6) := by
    have mvpoly_poly_eq_lem_1986 := core_arithmetic_prop_lem_3428 1
    have polynomial_rings_eq_lem_4406 := core_arithmetic_prop_lem_3428 2
    have polynomial_rings_eq_lem_3516 := core_arithmetic_prop_lem_3428 3
    have h_step_hyp_46502 : b 2 ^ 8 - b 3 ^ 8 ≠ 0 := h_step_hyp_49240 ▸ hbe
    rw [h_step_hyp_49240, Derivation.leibniz_div, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
    unfold lam mvpoly_poly_coeff_ne_zero_lem
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have h_step_hyp_6624 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 b * mvpoly_poly_coeff_ne_zero_lem D b 3 1 ^ 2 / (b 1 ^ 6 * b 3 ^ 6))) = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 b)) +
      2 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 3 1)) - (6 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 1)) + 6 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 3))) := by
    rw [artin_galois_eq_lem_7788 _ (mul_ne_zero hbe (pow_ne_zero _ h_ne_zero_hyp_1534))
        (mul_ne_zero (pow_ne_zero _ (core_arithmetic_prop_lem_3428 1)) (pow_ne_zero _ (core_arithmetic_prop_lem_3428 3))),
      artin_galois_eq_lem_568 _ hbe (pow_ne_zero _ h_ne_zero_hyp_1534),
      artin_galois_eq_lem_568 _ (pow_ne_zero _ (core_arithmetic_prop_lem_3428 1)) (pow_ne_zero _ (core_arithmetic_prop_lem_3428 3)),
      artin_galois_eq_lem_8390 _ h_ne_zero_hyp_1534, artin_galois_eq_lem_8390 _ (core_arithmetic_prop_lem_3428 1), artin_galois_eq_lem_8390 _ (core_arithmetic_prop_lem_3428 3)]
    push_cast; ring
  have h_dvd_hyp_98 : (8 : F) ≠ 0 := by norm_num
  have h_step_hyp_60228 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (8 * mvpoly_poly_coeff_ne_zero_lem D b 3 1 * b 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 3 2 / (b 1 ^ 5 * b 3 ^ 6))) =
      matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 8) + matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 3 1)) + 7 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 2)) + matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 3 2)) -
        (5 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 1)) + 6 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 3))) := by
    rw [artin_galois_eq_lem_7788 _
        (mul_ne_zero (mul_ne_zero (mul_ne_zero h_dvd_hyp_98 h_ne_zero_hyp_1534) (pow_ne_zero _ (core_arithmetic_prop_lem_3428 2))) h_ne_zero_hyp_310)
        (mul_ne_zero (pow_ne_zero _ (core_arithmetic_prop_lem_3428 1)) (pow_ne_zero _ (core_arithmetic_prop_lem_3428 3))),
      artin_galois_eq_lem_568 _ (mul_ne_zero (mul_ne_zero h_dvd_hyp_98 h_ne_zero_hyp_1534) (pow_ne_zero _ (core_arithmetic_prop_lem_3428 2))) h_ne_zero_hyp_310,
      artin_galois_eq_lem_568 _ (mul_ne_zero h_dvd_hyp_98 h_ne_zero_hyp_1534) (pow_ne_zero _ (core_arithmetic_prop_lem_3428 2)),
      artin_galois_eq_lem_568 _ h_dvd_hyp_98 h_ne_zero_hyp_1534,
      artin_galois_eq_lem_568 _ (pow_ne_zero _ (core_arithmetic_prop_lem_3428 1)) (pow_ne_zero _ (core_arithmetic_prop_lem_3428 3)),
      artin_galois_eq_lem_8390 _ (core_arithmetic_prop_lem_3428 2), artin_galois_eq_lem_8390 _ (core_arithmetic_prop_lem_3428 1), artin_galois_eq_lem_8390 _ (core_arithmetic_prop_lem_3428 3)]
    push_cast; ring
  have h_step_hyp_37706 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 3 2)) = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) := by
    rw [show mvpoly_poly_coeff_ne_zero_lem D b 3 2 = -(mvpoly_poly_coeff_ne_zero_lem D b 2 3) by unfold mvpoly_poly_coeff_ne_zero_lem; ring, Valuation.map_neg]
  refine lt_of_le_of_lt (artin_galois_le_lem_1276 D (S.ap d) b core_arithmetic_prop_lem_3428 heq hbe htwo) (max_lt ?_ ?_)
  · refine artin_galois_eq_zero_lem_348 h_step_hyp_61424 ?_
    rw [S.size, h_step_hyp_63284, h_step_hyp_6624]
    rw [h_step_hyp_16264, matrix_linear_exists_lem_740, h_le_hyp_5312, lem] at h_step_hyp_66
    linarith
  · refine artin_galois_eq_zero_lem_348 h_step_hyp_61424 ?_
    rw [S.size, h_step_hyp_6274, h_step_hyp_60228, h23, h_step_hyp_37706]
    rw [h_step_hyp_32454, matrix_linear_exists_lem_740] at h_step_hyp_3194
    linarith

theorem artin_galois_eq_lem_334 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_le_lem w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  have : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  simp only [norm_le_lem, this, Finset.sup_insert, Finset.sup_singleton]
  exact (max_assoc _ _ _).symm

theorem artin_galois_eq_lem_3692 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    absDef w (core_arithmetic_prop_lem_170 c) = absDef w c ∧ matrix_linear_eq_of_mvpoly_poly_lem_4 w (core_arithmetic_prop_lem_170 c) = matrix_linear_eq_of_mvpoly_poly_lem_4 w c := by
  have hA : norm_le_lem w (core_arithmetic_prop_lem_170 c) = norm_le_lem w c := by
    rw [artin_galois_eq_lem_334, artin_galois_eq_lem_334]
    simp only [core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    exact max_comm _ _
  have hbe : artinGaloisDef_44 (core_arithmetic_prop_lem_170 c) = artinGaloisDef_44 c := by
    simp only [artinGaloisDef_44, core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -heq
  refine ⟨by rw [absDef, absDef, hA, hbe], ?_⟩
  rw [matrix_linear_eq_of_mvpoly_poly_lem_4, matrix_linear_eq_of_mvpoly_poly_lem_4, hA]
  simp only [core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [min_comm]

theorem artin_galois_eq_lem_3664 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (h : CombinatoricsGraphNs72 D w δ c) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 w c = IsCoreArithmeticEqPred w c := by
  have hA := artin_galois_eq_lem_334 w c
  have h0 : norm_le_lem w c ≠ 0 := by
    intro h0
    have h1 : w (c 0) ≤ norm_le_lem w c := by rw [hA]; exact le_max_of_le_left (le_max_left _ _)
    rw [h0] at h1
    exact hc 0 ((Valuation.zero_iff w).1 (le_antisymm h1 zero_le))
  suffices hle : max (w (c 0)) (w (c 1)) ≤ max (w (c 2)) (w (c 3)) by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_4, IsCoreArithmeticEqPred, min_eq_left hle]
  unfold CombinatoricsGraphNs72 at h
  split_ifs at h with hem
  · by_contra hlt
    push_neg at hlt
    have e1 : norm_le_lem w c = max (w (c 0)) (w (c 1)) := by rw [hA, max_eq_left hlt.le]
    have : IsCoreArithmeticEqPred w c = 1 := by rw [IsCoreArithmeticEqPred, ← e1, div_self h0]
    exact absurd hem (by rw [this]; exact lt_irrefl _)
  · have h1 := h.1
    have hA' : norm_le_lem w (core_arithmetic_prop_lem_170 c) = norm_le_lem w c := by
      rw [artin_galois_eq_lem_334, hA]
      simp only [core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      exact max_comm _ _
    rw [IsCoreArithmeticEqPred, hA'] at h1
    simp only [core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    rw [div_eq_one_iff_eq h0] at h1
    rw [h1, hA]
    exact le_max_left _ _

theorem artin_galois_ne_zero_lem_614 {F : Type} [Field F] (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (s : Bool) :
    ∀ j, fourCycleEndpoints s c j ≠ 0 := by
  intro j
  cases s
  · simpa [fourCycleEndpoints] using hc j
  · fin_cases j <;> simp [fourCycleEndpoints, core_arithmetic_prop_lem_170, hc]

theorem artin_galois_eq_lem_6836 (hR : MatrixLinearNs100) (hC : Choice) (hT : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = lin_indep_exists_lem (algebraMap K F z) i a) (h_step_hyp_31388 : Full D S.polynomial_rings_lt_lem_158 S.δ0 b X)
    (hI : absDef S.polynomial_rings_lt_lem_158 b < matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 b ^ 8) :
    ∀ d, IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 ∧ S.w d (coreArithmeticDef_576 D (S.δ d) b) = X := by
  subst hb
  set b := lin_indep_exists_lem (algebraMap K F z) i a with h_step_hyp_54758
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_exists_hyp_20 : CoreArithmeticOneNs D b := by
    have := (hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) (by simpa using S.small) S.matrix_linear_eq_lem_1908 hz' ha
      (i, false)).1
    simpa [complex_analytic_eq_lem_4, fourCycleEndpoints] using this
  have h_eq_hyp_1600 := h_step_hyp_31388
  obtain ⟨⟨s, hs, -, -⟩, matrix_eq_of_mvpoly_poly_lem_14⟩ := h_step_hyp_31388
  have h0 : S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 b) = X := matrix_eq_of_mvpoly_poly_lem_14.resolve_left (ne_of_lt hI)
  have step : ∀ d, ∃ s', CombinatoricsGraphNs72 D (S.w d) (S.δ d) (fourCycleEndpoints s' b) ∧
      IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z) = IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (fourCycleEndpoints s' b) ∧
      S.w d (coreArithmeticDef_576 D (S.δ d) (fourCycleEndpoints s' b)) ^ 2 ≤ IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (fourCycleEndpoints s' b) ∧
      (s' = true → S.w d (coreArithmeticDef_576 D (S.δ d) (core_arithmetic_prop_lem_170 b) - coreArithmeticDef_576 D (S.δ d) b) < X) := by
    intro d
    obtain ⟨-, s', hs', hxi, -, -⟩ := artin_galois_exists_lem_990 hC hT S a z hz ha i s hs d
    refine ⟨s', hs', hxi, ?_, ?_⟩
    · have mvpoly_poly_supp_mem_lem_114 := artin_galois_eq_lem_3664 D (S.w d) (S.δ d) _ (artin_galois_ne_zero_lem_614 b h_exists_hyp_20.ne s') hs'
      have hC' := artin_galois_lt_lem_228 S b h_exists_hyp_20.ne hI d
      have hns : absDef (S.w d) (fourCycleEndpoints s' b) = absDef (S.w d) b ∧
          matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) (fourCycleEndpoints s' b) = matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) b := by
        cases s'
        · simp [fourCycleEndpoints]
        · simpa [fourCycleEndpoints] using artin_galois_eq_lem_3692 (S.w d) b h_exists_hyp_20.eq
      have hlt : absDef (S.w d) (fourCycleEndpoints s' b) < IsCoreArithmeticEqPred (S.w d) (fourCycleEndpoints s' b) ^ 8 := by
        rw [← mvpoly_poly_supp_mem_lem_114, hns.1, hns.2]; exact hC'
      unfold IsCoreArithmeticLtPred20
      rw [if_pos hlt]
      exact le_max_right _ _
    · intro ht
      subst ht
      exact artin_galois_prop_lem_1060 hR hC hT S a z X hz ha htop i b rfl h_eq_hyp_1600 hI d
        (by simpa [fourCycleEndpoints] using hs')
  have hle : ∀ d, S.w d (coreArithmeticDef_576 D S.δ0 b) ≤ S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 b) := by
    intro d
    rw [h0]
    obtain ⟨s', -, hxi, hsq, hF⟩ := step d
    have h_eq_hyp_6500 : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (fourCycleEndpoints s' b) ≤ X ^ 2 := by
      rw [← hxi]; exact htop.1.2.2.2 d
    have hX : S.w d (coreArithmeticDef_576 D (S.δ d) (fourCycleEndpoints s' b)) ≤ X :=
      (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 (hsq.trans h_eq_hyp_6500)
    have h_le_hyp_12828 : S.w d (coreArithmeticDef_576 D (S.δ d) b) ≤ X := by
      cases s'
      · simpa [fourCycleEndpoints] using hX
      · have e := hF rfl
        have hX' : S.w d (coreArithmeticDef_576 D (S.δ d) (core_arithmetic_prop_lem_170 b)) ≤ X := by simpa [fourCycleEndpoints] using hX
        have : coreArithmeticDef_576 D (S.δ d) b =
            coreArithmeticDef_576 D (S.δ d) (core_arithmetic_prop_lem_170 b) - (coreArithmeticDef_576 D (S.δ d) (core_arithmetic_prop_lem_170 b) - coreArithmeticDef_576 D (S.δ d) b) := by ring
        rw [this]
        exact Valuation.map_sub_le _ hX' e.le
    have hE := artin_galois_lt_lem_794 hR hC hT S a z X hz ha htop i b rfl h_eq_hyp_1600 hI d
    have : coreArithmeticDef_576 D S.δ0 b = coreArithmeticDef_576 D (S.δ d) b - (coreArithmeticDef_576 D (S.δ d) b - coreArithmeticDef_576 D S.δ0 b) := by ring
    rw [this]
    exact Valuation.map_sub_le _ h_le_hyp_12828 hE.le
  have core_arithmetic_eq_lem_7230 := artin_galois_eq_lem_780 S (coreArithmeticDef_576 D S.δ0 b) hle
  intro d
  have core_arithmetic_exists_lem_828 : S.w d (coreArithmeticDef_576 D S.δ0 b) = X := (core_arithmetic_eq_lem_7230 d).trans h0
  have hE := artin_galois_lt_lem_794 hR hC hT S a z X hz ha htop i b rfl h_eq_hyp_1600 hI d
  have hb' : S.w d (coreArithmeticDef_576 D (S.δ d) b) = X := by
    have : coreArithmeticDef_576 D (S.δ d) b = (coreArithmeticDef_576 D (S.δ d) b - coreArithmeticDef_576 D S.δ0 b) + coreArithmeticDef_576 D S.δ0 b := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [core_arithmetic_exists_lem_828]; exact hE)]
    exact core_arithmetic_exists_lem_828
  refine ⟨?_, hb'⟩
  obtain ⟨s', -, hxi, hsq, hF⟩ := step d
  have hc' : S.w d (coreArithmeticDef_576 D (S.δ d) (fourCycleEndpoints s' b)) = X := by
    cases s'
    · simpa [fourCycleEndpoints] using hb'
    · have e := hF rfl
      have : coreArithmeticDef_576 D (S.δ d) (core_arithmetic_prop_lem_170 b) =
          (coreArithmeticDef_576 D (S.δ d) (core_arithmetic_prop_lem_170 b) - coreArithmeticDef_576 D (S.δ d) b) + coreArithmeticDef_576 D (S.δ d) b := by ring
      simp only [fourCycleEndpoints, if_true]
      rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [hb']; exact e)]
      exact hb'
  apply le_antisymm (htop.1.2.2.2 d)
  rw [hxi, ← hc']
  exact hsq

theorem artin_galois_eq_lem_5780 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    norm_le_lem w x = max (max (w (x 0)) (w (x 1))) (max (w (x 2)) (w (x 3))) := by
  simp [norm_le_lem, Fin.univ_succ, Finset.sup_insert, max_assoc]

theorem artin_galois_eq_lem_7658 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    norm_le_lem w (core_arithmetic_prop_lem_170 x) = norm_le_lem w x := by
  rw [artin_galois_eq_lem_5780, artin_galois_eq_lem_5780]
  simp [core_arithmetic_prop_lem_170]
  exact max_comm _ _

theorem artin_galois_le_lem_328 {F : Type} (x : Fin 4 → F) : core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 x) = x := by
  funext i; fin_cases i <;> rfl

theorem artin_galois_eq_lem_4948 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (y : Fin 4 → F) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 y) q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D y q.1 q.2) := by
  have hy : ∀ i : Fin 4, core_arithmetic_prop_lem_170 y i = y (i + 2) := by
    intro i; fin_cases i <;> rfl
  refine Finset.sup_le fun q _ => ?_
  refine Finset.le_sup_of_le (Finset.mem_univ (q.1 + 2, q.2 + 2)) (le_of_eq ?_)
  simp only [mvpoly_poly_coeff_ne_zero_lem, hy]

theorem artin_galois_eq_lem_4310 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (x : Fin 4 → F) :
    tensor_liouville_eq_lem D w (core_arithmetic_prop_lem_170 x) = tensor_liouville_eq_lem D w x := by
  unfold tensor_liouville_eq_lem
  rw [artin_galois_eq_lem_7658]
  congr 1
  refine le_antisymm (artin_galois_eq_lem_4948 D w x) ?_
  have h := artin_galois_eq_lem_4948 D w (core_arithmetic_prop_lem_170 x)
  rwa [artin_galois_le_lem_328] at h

theorem artin_galois_eq_lem_10280 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (x : Fin 4 → F) :
    polynomial_rings_eq_lem_2 D w (core_arithmetic_prop_lem_170 x) = polynomial_rings_eq_lem_2 D w x := by
  unfold polynomial_rings_eq_lem_2
  rw [artin_galois_eq_lem_7658]
  simp [mvpoly_poly_coeff_ne_zero_lem, core_arithmetic_prop_lem_170, max_comm]

theorem artin_galois_eq_lem_6650 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 w (core_arithmetic_prop_lem_170 x) = matrix_linear_eq_of_mvpoly_poly_lem_4 w x := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  rw [artin_galois_eq_lem_7658]
  simp [core_arithmetic_prop_lem_170, min_comm]

theorem artin_galois_eq_lem_6536 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F)
    (heq : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) : absDef w (core_arithmetic_prop_lem_170 x) = absDef w x := by
  unfold absDef
  rw [artin_galois_eq_lem_7658]
  congr 2
  simp only [artinGaloisDef_44, core_arithmetic_prop_lem_170]
  simp
  linear_combination -heq

theorem artin_galois_le_lem_1522 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (N M Q B : Γ)
    (h2 : w (a 2) = N) (h3 : w (a 3) = N) (hN : N ≠ 0) (h0 : w (a 0) ≤ M)
    (hbe : w (artinGaloisDef_44 a) ≤ M ^ 8) (h13 : w (mvpoly_poly_coeff_ne_zero_lem D a 1 3) ≤ Q) (hB : N * w (coreArithmeticDef_1270 D δ a) ≤ B) :
    w (mvpoly_poly_coeff_ne_zero_lem D a 1 3) * N ^ 9 * w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) ≤
      max (B * N ^ 13) (max (M ^ 7 * w (polynomial_rings_eq_lem D δ a 2) ^ 2) (M ^ 9 * Q ^ 2)) := by
  have matrix_linear_eq_lem_2406 : a 2 ≠ 0 := by
    intro h; rw [h, map_zero] at h2; exact hN h2.symm
  have key : mvpoly_poly_coeff_ne_zero_lem D a 1 3 * (a 2 ^ 8 * a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 1) =
      coreArithmeticDef_1270 D δ a * a 2 ^ 14 - (a 0 ^ 7 * polynomial_rings_eq_lem D δ a 2 ^ 2 + artinGaloisDef_44 a * a 0 * mvpoly_poly_coeff_ne_zero_lem D a 1 3 ^ 2) := by
    unfold coreArithmeticDef_1270; field_simp; ring
  have e1 : w (mvpoly_poly_coeff_ne_zero_lem D a 1 3 * (a 2 ^ 8 * a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 1)) =
      w (mvpoly_poly_coeff_ne_zero_lem D a 1 3) * N ^ 9 * w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) := by
    simp only [map_mul, map_pow, h2, h3]
    simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  rw [← e1, key]
  refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul, map_pow, h2]
    calc w (coreArithmeticDef_1270 D δ a) * N ^ 14 = N * w (coreArithmeticDef_1270 D δ a) * N ^ 13 := by
           simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
      _ ≤ B * N ^ 13 := mul_le_mul_of_nonneg_right hB zero_le
  · refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul, map_pow, map_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le h0 7) zero_le
    · rw [map_mul, map_mul, map_pow]
      calc w (artinGaloisDef_44 a) * w (a 0) * w (mvpoly_poly_coeff_ne_zero_lem D a 1 3) ^ 2 ≤ M ^ 8 * M * Q ^ 2 :=
            mul_le_mul' (mul_le_mul' hbe h0) (pow_le_pow_left₀ zero_le h13 2)
        _ = M ^ 9 * Q ^ 2 := by simp only [pow_succ, pow_zero, one_mul]

theorem artin_galois_le_lem_318 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (N B : Γ)
    (h0 : w (a 0) = N) (hN : N ≠ 0) (hB : N * w (coreArithmeticDef_394 D δ a) ≤ B) :
    w (polynomial_rings_eq_lem D δ a 0) ^ 2 ≤ max (B * N ^ 6)
      (w (a 1) * w (a 2) * w (mvpoly_poly_coeff_ne_zero_lem D a 1 3) * w (mvpoly_poly_coeff_ne_zero_lem D a 2 3)) := by
  have ha0 : a 0 ≠ 0 := by
    intro h; rw [h, map_zero] at h0; exact hN h0.symm
  have key : polynomial_rings_eq_lem D δ a 0 ^ 2 = coreArithmeticDef_394 D δ a * a 0 ^ 7 - a 1 * a 2 * mvpoly_poly_coeff_ne_zero_lem D a 1 3 * mvpoly_poly_coeff_ne_zero_lem D a 2 3 := by
    unfold coreArithmeticDef_394; field_simp; ring
  rw [← map_pow, key]
  refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ (le_of_eq (by simp only [map_mul])))
  rw [map_mul, map_pow, h0]
  calc w (coreArithmeticDef_394 D δ a) * N ^ 7 = N * w (coreArithmeticDef_394 D δ a) * N ^ 6 := by
         simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ B * N ^ 6 := mul_le_mul_of_nonneg_right hB zero_le

theorem artin_galois_eq_lem_8648 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) :
    c 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 3 = c 0 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 + c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 2 := by
  simp only [mvpoly_poly_coeff_ne_zero_lem]; ring

theorem artin_galois_eq_lem_8040 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) :
    c 3 * mvpoly_poly_coeff_ne_zero_lem D c 1 2 = c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 - c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 := by
  simp only [mvpoly_poly_coeff_ne_zero_lem]; ring

theorem artin_galois_eq_lem_2702 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h_dvd_hyp_98 : (8 : F) ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
  have hD := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  apply mul_left_cancel₀ h_dvd_hyp_98
  push_cast at hD
  linear_combination hD

theorem artin_galois_eq_lem_8096 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h_dvd_hyp_98 : (8 : F) ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 2 ^ 7 * c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 = c 0 ^ 7 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 + artinGaloisDef_44 c * mvpoly_poly_coeff_ne_zero_lem D c 1 3 := by
  have hD := artin_galois_eq_lem_2702 D c h_dvd_hyp_98 heq
  simp only [mvpoly_poly_coeff_ne_zero_lem, artinGaloisDef_44]
  linear_combination (-(c 1 * D (c 3))) * heq + (c 1 * c 3) * hD

theorem artin_galois_eq_lem_254 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h_dvd_hyp_98 : (8 : F) ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 3 ^ 7 * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 3 2 = c 1 ^ 7 * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * mvpoly_poly_coeff_ne_zero_lem D c 0 2 := by
  have hD := artin_galois_eq_lem_2702 D c h_dvd_hyp_98 heq
  simp only [mvpoly_poly_coeff_ne_zero_lem]
  linear_combination (c 0 * D (c 2)) * heq - (c 0 * c 2) * hD

theorem artin_galois_eq_lem_9046 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    norm_le_lem w (coreArithmeticDef_182 1 x) = norm_le_lem w x := by
  rw [artin_galois_eq_lem_5780, artin_galois_eq_lem_5780]
  simp only [coreArithmeticDef_182]
  simp
  rw [max_comm (w (x 1)), max_comm (w (x 3))]

theorem artin_galois_eq_lem_4614 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    norm_le_lem w (coreArithmeticDef_182 3 x) = norm_le_lem w x := by
  rw [artin_galois_eq_lem_5780, artin_galois_eq_lem_5780]
  simp only [coreArithmeticDef_182]
  simp
  rw [max_comm (max (w (x 3)) _), max_comm (w (x 1)), max_comm (w (x 3))]

theorem artin_galois_eq_lem_8046 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x : Fin 4 → F) :
    polynomial_rings_eq_lem D δ (coreArithmeticDef_182 1 x) 2 ^ 2 = polynomial_rings_eq_lem D δ (coreArithmeticDef_182 3 x) 0 ^ 2 := by
  simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, coreArithmeticDef_182, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem artin_galois_eq_lem_3500 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (h0 : w (a 0) ≠ norm_le_lem w a) (h2 : w (a 2) = norm_le_lem w a) :
    derivDef_100 D w δ a = norm_le_lem w a * w (coreArithmeticDef_1270 D δ a) := by
  simp [derivDef_100, h0, h2]

theorem artin_galois_eq_lem_2970 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (h0 : w (a 0) = norm_le_lem w a) :
    derivDef_100 D w δ a = norm_le_lem w a * w (coreArithmeticDef_394 D δ a) := by
  simp [derivDef_100, h0]

theorem artin_galois_lt_lem_432 (N M Q q X : Γ) (h_le_hyp_3390 : M < N) (h_lt_hyp_2154 : 0 < M) (h_norm_lt_hyp_42 : 0 < X)
    (h_le_hyp_1950 : 0 < N) (hqb : N ^ 7 * M * q ≤ M ^ 8 * Q) (hY : (M * Q) ^ 2 ≤ X * N ^ 6) :
    q * Q < X * N ^ 4 := by
  rw [← not_le]
  intro hcon
  have h1 : N ^ 5 * (M * X * N ^ 6) ≤ M ^ 5 * (M * X * N ^ 6) := calc
    N ^ 5 * (M * X * N ^ 6) = N ^ 7 * M * (X * N ^ 4) := by
        simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ N ^ 7 * M * (q * Q) := mul_le_mul_of_nonneg_left hcon zero_le
    _ = (N ^ 7 * M * q) * Q := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ (M ^ 8 * Q) * Q := mul_le_mul_of_nonneg_right hqb zero_le
    _ = M ^ 6 * (M * Q) ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ M ^ 6 * (X * N ^ 6) := mul_le_mul_of_nonneg_left hY zero_le
    _ = M ^ 5 * (M * X * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  have h2 := le_of_mul_le_mul_right h1 (mul_pos (mul_pos h_lt_hyp_2154 h_norm_lt_hyp_42) (pow_pos h_le_hyp_1950 6))
  exact absurd h2 (not_le.2 (pow_lt_pow_left₀ h_le_hyp_3390 zero_le (by norm_num)))

theorem artin_galois_le_lem_1702 (N M Q p X m : Γ) (h_le_hyp_3390 : M < N) (h_norm_lt_hyp_42 : 0 < X) (h_le_hyp_1950 : 0 < N)
    (hm : m ≤ (M * Q) ^ 2) (hY : (M * Q) ^ 2 ≤ X * N ^ 6) :
    X * N ^ 13 ≤ Q * N ^ 9 * p → M ^ 7 * m < Q * N ^ 9 * p := by
  intro hL
  calc M ^ 7 * m ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul_of_nonneg_left (hm.trans hY) zero_le
    _ < N ^ 7 * (X * N ^ 6) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_le_hyp_3390 zero_le (by norm_num))
        (mul_pos h_norm_lt_hyp_42 (pow_pos h_le_hyp_1950 6))
    _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ Q * N ^ 9 * p := hL

theorem artin_galois_le_lem_586 (N M Q p X t m : Γ) (h_le_hyp_3390 : M < N) (h_norm_lt_hyp_42 : 0 < X) (h_le_hyp_1950 : 0 < N)
    (h_lt_hyp_742 : 0 < Q) (h_lt_hyp_1192 : 0 < p) (ht : t < 1) (hm : m ≤ max (t * X * N ^ 6) (N * M * Q * p)) :
    X * N ^ 13 ≤ Q * N ^ 9 * p → M ^ 7 * m < Q * N ^ 9 * p := by
  intro hL
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm zero_le) ?_
  rcases max_choice (t * X * N ^ 6) (N * M * Q * p) with e | e <;> rw [e]
  · calc M ^ 7 * (t * X * N ^ 6) ≤ N ^ 7 * (t * X * N ^ 6) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le h_le_hyp_3390.le 7) zero_le
      _ = t * (X * N ^ 13) := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
      _ < X * N ^ 13 := mul_lt_of_lt_one_left (mul_pos h_norm_lt_hyp_42 (pow_pos h_le_hyp_1950 13)) ht
      _ ≤ Q * N ^ 9 * p := hL
  · calc M ^ 7 * (N * M * Q * p) = M ^ 8 * (N * Q * p) := by
           simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
      _ < N ^ 8 * (N * Q * p) :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_le_hyp_3390 zero_le (by norm_num))
          (mul_pos (mul_pos h_le_hyp_1950 h_lt_hyp_742) h_lt_hyp_1192)
      _ = Q * N ^ 9 * p := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl

theorem artin_galois_lt_lem_840 (N M Q p X t a m : Γ) (h_le_hyp_3390 : M < N) (h_le_hyp_1950 : 0 < N)
    (h_norm_lt_hyp_42 : 0 < X) (ht : t < 1) (hY : (M * Q) ^ 2 ≤ X * N ^ 6) (hQa : Q ≤ a)
    (hC : a * N ^ 9 * p ≤ max (t * X * N ^ 13) (max (M ^ 7 * m) (M ^ 9 * Q ^ 2)))
    (hm : X * N ^ 13 ≤ Q * N ^ 9 * p → M ^ 7 * m < Q * N ^ 9 * p) :
    p * Q < X * N ^ 4 := by
  rw [← not_le]
  intro hcon
  have hL : X * N ^ 13 ≤ Q * N ^ 9 * p := calc
    X * N ^ 13 = (X * N ^ 4) * N ^ 9 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ (p * Q) * N ^ 9 := mul_le_mul_of_nonneg_right hcon zero_le
    _ = Q * N ^ 9 * p := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  have val_fld_6406 : t * X * N ^ 13 < X * N ^ 13 := by
    rw [mul_assoc]; exact mul_lt_of_lt_one_left (mul_pos h_norm_lt_hyp_42 (pow_pos h_le_hyp_1950 13)) ht
  have val_fld_5644 : M ^ 9 * Q ^ 2 < X * N ^ 13 := calc
    M ^ 9 * Q ^ 2 = M ^ 7 * (M * Q) ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul_of_nonneg_left hY zero_le
    _ < N ^ 7 * (X * N ^ 6) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_le_hyp_3390 zero_le (by norm_num))
        (mul_pos h_norm_lt_hyp_42 (pow_pos h_le_hyp_1950 6))
    _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  have hL' : Q * N ^ 9 * p ≤ a * N ^ 9 * p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQa zero_le) zero_le
  exact lt_irrefl _ (lt_of_le_of_lt (hL'.trans hC)
    (max_lt (val_fld_6406.trans_le hL) (max_lt (hm hL) (val_fld_5644.trans_le hL))))

theorem artin_galois_prop_lem_2984 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ) (h_le_hyp_1950 : 0 < N)
    (hc0 : w (c 0) ≤ N) (hc1 : w (c 1) ≤ N) (norm_le_lem_26 : w (c 2) = N) (hc3 : w (c 3) = N)
    (matrix_linear_le_lem_662 : w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
    (h23 : w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) ≤ w (mvpoly_poly_coeff_ne_zero_lem D c 0 2) ∨
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) ≤ w (mvpoly_poly_coeff_ne_zero_lem D c 1 3) := by
  generalize hQ : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) = Q at matrix_linear_le_lem_662 h23 ⊢
  have h_lt_hyp_742 : 0 < Q := lt_of_le_of_lt zero_le matrix_linear_le_lem_662
  rcases le_or_gt Q (w (mvpoly_poly_coeff_ne_zero_lem D c 0 2)) with h_ne_hyp_266 | h_ne_hyp_266
  · exact Or.inl h_ne_hyp_266
  rcases le_or_gt Q (w (mvpoly_poly_coeff_ne_zero_lem D c 1 3)) with h13 | h13
  · exact Or.inr h13
  exfalso
  have hsym : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c j i) = w (mvpoly_poly_coeff_ne_zero_lem D c i j) := fun i j => by
    rw [show mvpoly_poly_coeff_ne_zero_lem D c j i = -mvpoly_poly_coeff_ne_zero_lem D c i j by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring, Valuation.map_neg]
  have hdiag : ∀ i, w (mvpoly_poly_coeff_ne_zero_lem D c i i) < Q := fun i => by
    rw [show mvpoly_poly_coeff_ne_zero_lem D c i i = 0 by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring, map_zero]; exact h_lt_hyp_742
  have h_ne_zero_hyp_410 : w (mvpoly_poly_coeff_ne_zero_lem D c 0 3) < Q := by
    have e := congrArg w (artin_galois_eq_lem_8648 D c)
    rw [map_mul, norm_le_lem_26] at e
    have h : N * w (mvpoly_poly_coeff_ne_zero_lem D c 0 3) < N * Q := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc w (c 0) * w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) ≤ N * w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) :=
              mul_le_mul_of_nonneg_right hc0 zero_le
          _ < N * Q := mul_lt_mul_of_pos_left h23 h_le_hyp_1950
      · rw [map_mul, hc3]; exact mul_lt_mul_of_pos_left h_ne_hyp_266 h_le_hyp_1950
    exact lt_of_mul_lt_mul_left h zero_le
  have h12 : w (mvpoly_poly_coeff_ne_zero_lem D c 1 2) < Q := by
    have e := congrArg w (artin_galois_eq_lem_8040 D c)
    rw [map_mul, hc3] at e
    have h : N * w (mvpoly_poly_coeff_ne_zero_lem D c 1 2) < N * Q := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, norm_le_lem_26]; exact mul_lt_mul_of_pos_left h13 h_le_hyp_1950
      · rw [map_mul]
        calc w (c 1) * w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) ≤ N * w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) :=
              mul_le_mul_of_nonneg_right hc1 zero_le
          _ < N * Q := mul_lt_mul_of_pos_left h23 h_le_hyp_1950
    exact lt_of_mul_lt_mul_left h zero_le
  have core_arithmetic_eq_lem_7230 : ∀ r ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), w (mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2) < Q := by
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _
      | assumption
      | (rw [hsym]; assumption)
  have hlt := (Finset.sup_lt_iff (lt_of_le_of_lt bot_le h_lt_hyp_742)).2 core_arithmetic_eq_lem_7230
  rw [hQ] at hlt
  exact lt_irrefl Q hlt

theorem artin_galois_prop_lem_162 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (h_dvd_hyp_98 : (8 : F) ≠ 0) (hc : ∀ j, c j ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h_cont_hyp_126 : mvpoly_poly_coeff_ne_zero_lem D c 0 1 ≠ 0) (hw : w 2 < 1) (hX : X ≠ 0) (h_integral_hyp_2 : CombinatoricsGraphNs72 D w δ c)
    (hz2 : IsCoreArithmeticLtPred20 D w δ c = X ^ 2) (h_le_hyp_13008 : IsCoreArithmeticLePred184 D w δ c ≤ w 2 * X)
    (mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w c ^ 8 ≤ absDef w c) :
    polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c < X := by
  have core_arithmetic_eq_lem_15176 : ∀ j, 0 < w (c j) := fun j => zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hc j))
  have hNe := artin_galois_eq_lem_5780 w c
  have h_eq_hyp_4050 := artin_galois_eq_lem_7658 w c
  have h_eq_hyp_6542 := artin_galois_eq_lem_9046 w c
  have h_eq_hyp_6286 := artin_galois_eq_lem_4614 w c
  set N := norm_le_lem w c with hN
  set M := max (w (c 0)) (w (c 1)) with hM
  set M' := max (w (c 2)) (w (c 3)) with hM'
  set Q := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2) with hQ
  set p := w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) with hp
  set q := w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) with hq
  have h_norm_lt_hyp_42 : 0 < X := zero_lt_iff.2 hX
  have hMN : M ≤ N := hNe ▸ le_max_left _ _
  have h_le_hyp_14540 : M' ≤ N := hNe ▸ le_max_right _ _
  have h_lt_hyp_2154 : 0 < M := lt_of_lt_of_le (core_arithmetic_eq_lem_15176 0) (le_max_left _ _)
  have h_le_hyp_1950 : 0 < N := lt_of_lt_of_le h_lt_hyp_2154 hMN
  have h_lt_hyp_1192 : 0 < p := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h_cont_hyp_126)
  have hle : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ Q := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hpQ : p ≤ Q := hle 0 1
  have h_lt_hyp_742 : 0 < Q := lt_of_lt_of_le h_lt_hyp_1192 hpQ
  have h_step_hyp_60314 : IsCoreArithmeticEqPred w c = M / N := rfl
  have h_step_hyp_45882 : tensor_liouville_eq_lem D w c = Q / N ^ 2 := rfl
  have h_step_hyp_59496 : IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c = M * Q / N ^ 3 := by
    rw [h_step_hyp_60314, h_step_hyp_45882, div_mul_div_comm, ← pow_succ']
  by_cases hem : IsCoreArithmeticEqPred w c < 1
  swap
  · exfalso
    unfold CombinatoricsGraphNs72 at h_integral_hyp_2
    simp only [hem, ↓reduceIte] at h_integral_hyp_2
    obtain ⟨hA, hnb, -, -⟩ := h_integral_hyp_2
    have h1 : M = N := by
      refine le_antisymm hMN (not_lt.1 fun h => hem ?_)
      rw [h_step_hyp_60314]; exact (div_lt_one₀ h_le_hyp_1950).2 h
    have h2 : M' = N := by
      have e : IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 c) = M' / N := by
        unfold IsCoreArithmeticEqPred; rw [h_eq_hyp_4050]; simp [core_arithmetic_prop_lem_170, hM']
      rw [e, div_eq_one_iff_eq h_le_hyp_1950.ne'] at hA
      exact hA
    have h_step_hyp_51922 : matrix_linear_eq_of_mvpoly_poly_lem_4 w c = 1 := by
      have e : matrix_linear_eq_of_mvpoly_poly_lem_4 w c = min M M' / N := rfl
      rw [e, h1, h2, min_self]; exact div_self h_le_hyp_1950.ne'
    rw [h_step_hyp_51922, one_pow] at mvpoly_poly_supp_mem_lem_114
    exact absurd hnb (not_lt.2 mvpoly_poly_supp_mem_lem_114)
  have h_le_hyp_3390 : M < N := (div_lt_one₀ h_le_hyp_1950).1 (h_step_hyp_60314 ▸ hem)
  have h_eq_hyp_2980 := h_integral_hyp_2
  unfold CombinatoricsGraphNs72 at h_eq_hyp_2980
  simp only [hem, ↓reduceIte] at h_eq_hyp_2980
  obtain ⟨hpn, hmn⟩ := h_eq_hyp_2980
  have hR1 : p * N < M * Q := by
    have h : p / N ^ 2 < M * Q / N ^ 3 := h_step_hyp_59496 ▸ hpn
    rw [div_lt_div_iff₀ (pow_pos h_le_hyp_1950 2) (pow_pos h_le_hyp_1950 3)] at h
    have e2 : p * N ^ 3 = p * N * N ^ 2 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    rw [e2] at h
    exact lt_of_mul_lt_mul_right h zero_le
  have h_le_hyp_668 : w (polynomial_rings_eq_lem D δ c 2) < M * Q := by
    have h : w (polynomial_rings_eq_lem D δ c 2) / N ^ 3 < M * Q / N ^ 3 := h_step_hyp_59496 ▸ hmn
    rw [div_lt_div_iff₀ (pow_pos h_le_hyp_1950 3) (pow_pos h_le_hyp_1950 3)] at h
    exact lt_of_mul_lt_mul_right h zero_le
  have h_step_hyp_28914 : M' = N := by
    refine le_antisymm h_le_hyp_14540 (not_lt.1 fun h => ?_)
    have h3 := max_lt h_le_hyp_3390 h
    rw [← hNe] at h3
    exact lt_irrefl _ h3
  have h_step_hyp_36310 : w (artinGaloisDef_44 c) ≤ M ^ 8 := by
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [map_pow]
    · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 8
    · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 8
  have h_le_hyp_4780 : M ^ 8 ≤ w (artinGaloisDef_44 c) := by
    have e : matrix_linear_eq_of_mvpoly_poly_lem_4 w c = M / N := by
      have e' : matrix_linear_eq_of_mvpoly_poly_lem_4 w c = min M M' / N := rfl
      rw [e', h_step_hyp_28914, min_eq_left hMN]
    rw [e, div_pow] at mvpoly_poly_supp_mem_lem_114
    have h := (div_le_div_iff₀ (pow_pos h_le_hyp_1950 8) (pow_pos h_le_hyp_1950 8)).1 mvpoly_poly_supp_mem_lem_114
    exact le_of_mul_le_mul_right h (pow_pos h_le_hyp_1950 8)
  have h_step_hyp_9888 : w (artinGaloisDef_44 c) = M ^ 8 := le_antisymm h_step_hyp_36310 h_le_hyp_4780
  have h_step_hyp_1680 : artinGaloisDef_44 c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold artinGaloisDef_44; linear_combination heq
  have h23 : w (c 2) = w (c 3) := by
    by_contra coeff_ne_zero_of_val_lem
    have hlt : w (artinGaloisDef_44 c) < N ^ 8 := h_step_hyp_9888 ▸ pow_lt_pow_left₀ h_le_hyp_3390 zero_le (by norm_num)
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
    · have hm : M' = w (c 3) := max_eq_right h.le
      have e : w (artinGaloisDef_44 c) = w (c 3 ^ 8) := by
        rw [h_step_hyp_1680]
        exact Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num))
      rw [e, map_pow, ← hm, h_step_hyp_28914] at hlt
      exact lt_irrefl _ hlt
    · have hm : M' = w (c 2) := max_eq_left h.le
      have e : w (artinGaloisDef_44 c) = w (c 2 ^ 8) := by
        rw [h_step_hyp_1680]
        exact Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num))
      rw [e, map_pow, ← hm, h_step_hyp_28914] at hlt
      exact lt_irrefl _ hlt
  have norm_le_lem_26 : w (c 2) = N := by
    rw [← h_step_hyp_28914, hM', h23, max_self]
  have hc3 : w (c 3) = N := h23 ▸ norm_le_lem_26
  have hc0 : w (c 0) ≤ M := le_max_left _ _
  have hc1 : w (c 1) ≤ M := le_max_right _ _
  have h_step_hyp_21354 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' hw.le hw.le
  have h_ne_zero_hyp_1924 : IsCoreArithmeticEqPred w c ≠ 0 := by
    rw [h_step_hyp_60314]; exact div_ne_zero h_lt_hyp_2154.ne' h_le_hyp_1950.ne'
  have hnb : absDef w c = IsCoreArithmeticEqPred w c ^ 8 := by
    have e : absDef w c = w (artinGaloisDef_44 c) / N ^ 8 := rfl
    rw [e, h_step_hyp_9888, h_step_hyp_60314, div_pow]
  have h_lt_hyp_114 : coreArithmeticDef D w c = (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 4 := by
    unfold coreArithmeticDef
    rw [hnb, max_eq_left (mul_le_of_le_one_left zero_le h_step_hyp_21354)]
    field_simp
  have hY : (M * Q) ^ 2 ≤ X * N ^ 6 := by
    have h1 : coreArithmeticDef D w c ≤ X ^ 2 := hz2 ▸ le_max_of_le_left (le_max_right _ _)
    rw [h_lt_hyp_114, h_step_hyp_59496] at h1
    have h2 : ((M * Q / N ^ 3) ^ 2) ^ 2 ≤ X ^ 2 := by rw [← pow_mul]; exact h1
    have h3 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (2 : ℕ) ≠ 0)).1 h2
    rw [div_pow, div_le_iff₀ (pow_pos (pow_pos h_le_hyp_1950 3) 2), ← pow_mul] at h3
    exact h3
  have hgoal : polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c = max p q * Q / N ^ 4 := by
    have e : polynomial_rings_eq_lem_2 D w c = max p q / N ^ 2 := rfl
    rw [e, h_step_hyp_45882, div_mul_div_comm, ← pow_add]
  have hqb : N ^ 7 * M * q ≤ M ^ 8 * Q := by
    have h_step_hyp_47216 : M ^ 7 * N * p < M ^ 8 * Q := by
      calc M ^ 7 * N * p = M ^ 7 * (p * N) := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
        _ < M ^ 7 * (M * Q) := mul_lt_mul_of_pos_left hR1 (pow_pos h_lt_hyp_2154 7)
        _ = M ^ 8 * Q := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    rcases le_total (w (c 0)) (w (c 1)) with matrix_linear_le_lem_662 | matrix_linear_le_lem_662
    · have hm : M = w (c 1) := max_eq_right matrix_linear_le_lem_662
      have e := congrArg w (artin_galois_eq_lem_8096 D c h_dvd_hyp_98 heq)
      rw [map_mul, map_mul, map_pow, norm_le_lem_26, ← hm] at e
      rw [e]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_mul, map_pow, hc3]
        calc w (c 0) ^ 7 * N * p ≤ M ^ 7 * N * p :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ zero_le hc0 7) zero_le) zero_le
          _ ≤ M ^ 8 * Q := h_step_hyp_47216.le
      · rw [map_mul]; exact mul_le_mul' h_step_hyp_36310 (hle 1 3)
    · have hm : M = w (c 0) := max_eq_left matrix_linear_le_lem_662
      have e := congrArg w (artin_galois_eq_lem_254 D c h_dvd_hyp_98 heq)
      have h_step_hyp_46748 : w (mvpoly_poly_coeff_ne_zero_lem D c 3 2) = q := by
        rw [hq, show mvpoly_poly_coeff_ne_zero_lem D c 3 2 = -mvpoly_poly_coeff_ne_zero_lem D c 2 3 by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring, Valuation.map_neg]
      rw [map_mul, map_mul, map_pow, hc3, ← hm, h_step_hyp_46748] at e
      rw [e]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · have h_step_hyp_11040 : w (mvpoly_poly_coeff_ne_zero_lem D c 1 0) = p := by
          rw [hp, show mvpoly_poly_coeff_ne_zero_lem D c 1 0 = -mvpoly_poly_coeff_ne_zero_lem D c 0 1 by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring, Valuation.map_neg]
        rw [map_mul, map_mul, map_pow, norm_le_lem_26, h_step_hyp_11040]
        calc w (c 1) ^ 7 * N * p ≤ M ^ 7 * N * p :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ zero_le hc1 7) zero_le) zero_le
          _ ≤ M ^ 8 * Q := h_step_hyp_47216.le
      · rw [map_mul]
        refine mul_le_mul' ?_ (hle 0 2)
        rw [Valuation.map_sub_swap]; exact h_step_hyp_36310

  rw [hgoal, div_lt_iff₀ (pow_pos h_le_hyp_1950 4)]
  unfold IsCoreArithmeticLePred184 at h_le_hyp_13008
  split_ifs at h_le_hyp_13008 with h_step_hyp_47216
  · have h := lt_of_le_of_lt h_le_hyp_13008 (mul_lt_of_lt_one_left h_norm_lt_hyp_42 hw)
    rw [hgoal, div_lt_iff₀ (pow_pos h_le_hyp_1950 4)] at h
    exact h
  have h_le_hyp_9430 : ∀ k, derivDef_100 D w δ (coreArithmeticDef_182 k c) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => derivDef_100 D w δ (coreArithmeticDef_182 k c)) (Finset.mem_univ k)) h_le_hyp_13008
  have h_step_hyp_3252 : w (c 0) ≠ N := (lt_of_le_of_lt hc0 h_le_hyp_3390).ne
  have h_step_hyp_22198 : w (c 1) ≠ N := (lt_of_le_of_lt hc1 h_le_hyp_3390).ne
  have hB0 : N * w (coreArithmeticDef_1270 D δ c) ≤ w 2 * X := by
    have h := h_le_hyp_9430 0
    rw [show coreArithmeticDef_182 0 c = c from rfl, artin_galois_eq_lem_3500 D w δ c h_step_hyp_3252 norm_le_lem_26] at h
    exact h
  have hB1 : N * w (coreArithmeticDef_1270 D δ (coreArithmeticDef_182 1 c)) ≤ w 2 * X := by
    have h := h_le_hyp_9430 1
    rw [artin_galois_eq_lem_3500 D w δ (coreArithmeticDef_182 1 c) (h_eq_hyp_6542 ▸ h_step_hyp_22198) (h_eq_hyp_6542 ▸ hc3), h_eq_hyp_6542] at h
    exact h
  have val_fld_5392 : N * w (coreArithmeticDef_394 D δ (coreArithmeticDef_182 3 c)) ≤ w 2 * X := by
    have h := h_le_hyp_9430 3
    rw [artin_galois_eq_lem_2970 D w δ (coreArithmeticDef_182 3 c) (h_eq_hyp_6286 ▸ hc3), h_eq_hyp_6286] at h
    exact h
  have val_fld_5594 := artin_galois_le_lem_1522 D w δ c N M Q (w 2 * X) norm_le_lem_26 hc3 h_le_hyp_1950.ne' hc0 h_step_hyp_36310
    (hle 1 3) hB0
  have val_fld_5610 := artin_galois_le_lem_1522 D w δ (coreArithmeticDef_182 1 c) N M Q (w 2 * X) hc3 norm_le_lem_26 h_le_hyp_1950.ne' hc1
    (by show w (c 1 ^ 8 - c 0 ^ 8) ≤ M ^ 8; rw [Valuation.map_sub_swap]; exact h_step_hyp_36310)
    (hle 0 2) hB1
  have val_fld_1626 := artin_galois_le_lem_318 D w δ (coreArithmeticDef_182 3 c) N (w 2 * X) hc3 h_le_hyp_1950.ne' val_fld_5392
  have hp1 : w (mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 1 c) 0 1) = p := by
    rw [hp, show mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 1 c) 0 1 = -mvpoly_poly_coeff_ne_zero_lem D c 0 1 by simp only [mvpoly_poly_coeff_ne_zero_lem, coreArithmeticDef_182]; simp,
      Valuation.map_neg]
  have h13 : w (mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 1 c) 1 3) = w (mvpoly_poly_coeff_ne_zero_lem D c 0 2) := rfl
  rw [hp1, h13, ← map_pow, artin_galois_eq_lem_8046, map_pow] at val_fld_5610
  have prop_fld_212 : w (polynomial_rings_eq_lem D δ (coreArithmeticDef_182 3 c) 0) ^ 2 ≤ max (w 2 * X * N ^ 6) (N * M * Q * p) := by
    refine val_fld_1626.trans (max_le_max le_rfl ?_)
    have e1 : w (coreArithmeticDef_182 3 c 1) = N := norm_le_lem_26
    have matrix_linear_eq_lem_9940 : w (mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 3 c) 2 3) = p := by
      rw [hp, show mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 3 c) 2 3 = -mvpoly_poly_coeff_ne_zero_lem D c 0 1 by simp only [mvpoly_poly_coeff_ne_zero_lem, coreArithmeticDef_182]; simp,
        Valuation.map_neg]
    have matrix_linear_eq_lem_662 : w (mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 3 c) 1 3) ≤ Q := by
      rw [show mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 3 c) 1 3 = -mvpoly_poly_coeff_ne_zero_lem D c 0 2 by simp only [mvpoly_poly_coeff_ne_zero_lem, coreArithmeticDef_182]; simp,
        Valuation.map_neg]
      exact hle 0 2
    rw [e1, matrix_linear_eq_lem_9940]
    exact mul_le_mul_of_nonneg_right (mul_le_mul' (mul_le_mul_of_nonneg_left hc1 zero_le) matrix_linear_eq_lem_662)
      zero_le

  have h_lt_hyp_1126 : p < Q := by
    have h : N * p < N * Q := by
      calc N * p = p * N := mul_comm _ _
        _ < M * Q := hR1
        _ ≤ N * Q := mul_le_mul_of_nonneg_right hMN zero_le
    exact lt_of_mul_lt_mul_left h zero_le
  have h_step_hyp_4534 : q < Q := by
    have h : N ^ 7 * M * q < N ^ 7 * M * Q := by
      calc N ^ 7 * M * q ≤ M ^ 8 * Q := hqb
        _ = M ^ 7 * (M * Q) := by rw [pow_succ, mul_assoc]
        _ < N ^ 7 * (M * Q) :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_le_hyp_3390 zero_le (by norm_num))
            (mul_pos h_lt_hyp_2154 h_lt_hyp_742)
        _ = N ^ 7 * M * Q := (mul_assoc _ _ _).symm
    exact lt_of_mul_lt_mul_left h zero_le
  have h_eq_hyp_2288 := artin_galois_prop_lem_2984 D w c N h_le_hyp_1950 (hc0.trans hMN) (hc1.trans hMN) norm_le_lem_26 hc3
    h_lt_hyp_1126 h_step_hyp_4534
  have h_eq_hyp_4206 := artin_galois_lt_lem_432 N M Q q X h_le_hyp_3390 h_lt_hyp_2154 h_norm_lt_hyp_42 h_le_hyp_1950 hqb hY
  have h_lt_hyp_70 : p * Q < X * N ^ 4 := by
    rcases h_eq_hyp_2288 with h_ne_hyp_266 | h13
    · exact artin_galois_lt_lem_840 N M Q p X (w 2) _ _ h_le_hyp_3390 h_le_hyp_1950 h_norm_lt_hyp_42 hw hY h_ne_hyp_266 val_fld_5610
        (artin_galois_le_lem_586 N M Q p X (w 2) _ h_le_hyp_3390 h_norm_lt_hyp_42 h_le_hyp_1950 h_lt_hyp_742 h_lt_hyp_1192 hw prop_fld_212)
    · exact artin_galois_lt_lem_840 N M Q p X (w 2) _ _ h_le_hyp_3390 h_le_hyp_1950 h_norm_lt_hyp_42 hw hY h13 val_fld_5594
        (artin_galois_le_lem_1702 N M Q p X _ h_le_hyp_3390 h_norm_lt_hyp_42 h_le_hyp_1950
          (pow_le_pow_left₀ zero_le h_le_hyp_668.le 2) hY)
  rcases max_choice p q with e | e <;> rw [e]
  · exact h_lt_hyp_70
  · exact h_eq_hyp_4206

theorem artin_galois_lt_lem_718 (hR : MatrixLinearNs100) (hC : Choice) (hT : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = lin_indep_exists_lem (algebraMap K F z) i a) (h_step_hyp_31388 : Full D S.polynomial_rings_lt_lem_158 S.δ0 b X)
    (h_step_hyp_47430 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 b ^ 8 ≤ absDef S.polynomial_rings_lt_lem_158 b) :
    polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b < X := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_dvd_hyp_98 : (8 : F) ≠ 0 := by
    have e : (8 : F) = algebraMap K F 8 := (map_ofNat (algebraMap K F) 8).symm
    rw [e]; exact (map_ne_zero _).2 (by norm_num)
  have h_step_hyp_47216 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have hX : X ≠ 0 := htop.1.1
  obtain ⟨⟨s, hs, hz2, h_le_hyp_13008⟩, -⟩ := h_step_hyp_31388
  have h_eq_hyp_7424 : CoreArithmeticOneNs D b := by
    have h := (hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) h_step_hyp_47216 S.matrix_linear_eq_lem_1908 hζ ha (i, false)).1
    rw [hb]; exact h
  cases s
  · exact artin_galois_prop_lem_162 D S.polynomial_rings_lt_lem_158 S.δ0 b X h_dvd_hyp_98 h_eq_hyp_7424.ne h_eq_hyp_7424.eq
      (h_eq_hyp_7424.core_arithmetic_exists_lem_1016 0 1 (by decide)) h_step_hyp_47216 hX hs hz2 h_le_hyp_13008 h_step_hyp_47430
  · have h_step_hyp_38078 : CoreArithmeticOneNs D (core_arithmetic_prop_lem_170 b) := by
      have h := (hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) h_step_hyp_47216 S.matrix_linear_eq_lem_1908 hζ ha (i, true)).1
      rw [hb]; exact h
    have key := artin_galois_prop_lem_162 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_prop_lem_170 b) X h_dvd_hyp_98 h_step_hyp_38078.ne h_step_hyp_38078.eq
      (h_step_hyp_38078.core_arithmetic_exists_lem_1016 0 1 (by decide)) h_step_hyp_47216 hX hs hz2 h_le_hyp_13008
      (by rw [artin_galois_eq_lem_6650, artin_galois_eq_lem_6536 _ _ h_eq_hyp_7424.eq]; exact h_step_hyp_47430)
    rwa [artin_galois_eq_lem_10280, artin_galois_eq_lem_4310] at key

theorem artin_galois_eq_lem_9232 {F : Type} (b : Fin 4 → F) (i : Fin 4) :
    core_arithmetic_prop_lem_170 b i = b (i + 2) := by
  fin_cases i <;> rfl

theorem artin_galois_lt_lem_142 (i : Fin 4) : i + 2 + 2 = i := by
  fin_cases i <;> rfl

theorem artin_galois_eq_lem_6366 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    norm_le_lem w (core_arithmetic_prop_lem_170 b) = norm_le_lem w b := by
  unfold norm_le_lem
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    show w (core_arithmetic_prop_lem_170 b i) ≤ _
    rw [artin_galois_eq_lem_9232]
    exact Finset.le_sup (f := fun j => w (b j)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    show w (b i) ≤ _
    calc w (b i) = w (core_arithmetic_prop_lem_170 b (i + 2)) := by
          rw [artin_galois_eq_lem_9232, artin_galois_lt_lem_142]
      _ ≤ _ := Finset.le_sup (f := fun j => w (core_arithmetic_prop_lem_170 b j)) (Finset.mem_univ _)

theorem artin_galois_eq_lem_10214 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (i j : Fin 4) :
    mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 b) i j = mvpoly_poly_coeff_ne_zero_lem D b (i + 2) (j + 2) := by
  simp only [mvpoly_poly_coeff_ne_zero_lem, artin_galois_eq_lem_9232]

theorem artin_galois_eq_lem_4114 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    tensor_liouville_eq_lem D w (core_arithmetic_prop_lem_170 b) = tensor_liouville_eq_lem D w b := by
  unfold tensor_liouville_eq_lem
  rw [artin_galois_eq_lem_6366]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    show w (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 b) q.1 q.2) ≤ _
    rw [artin_galois_eq_lem_10214]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · refine Finset.sup_le fun q _ => ?_
    show w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2) ≤ _
    calc w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2) = w (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 b) (q.1 + 2) (q.2 + 2)) := by
          rw [artin_galois_eq_lem_10214, artin_galois_lt_lem_142, artin_galois_lt_lem_142]
      _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 b) q.1 q.2))
          (Finset.mem_univ (q.1 + 2, q.2 + 2))

theorem artin_galois_eq_lem_7794 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    polynomial_rings_eq_lem_2 D w (core_arithmetic_prop_lem_170 b) = polynomial_rings_eq_lem_2 D w b := by
  unfold polynomial_rings_eq_lem_2
  rw [artin_galois_eq_lem_6366, artin_galois_eq_lem_10214, artin_galois_eq_lem_10214, max_comm]
  rfl

theorem artin_galois_eq_lem_8940 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 w (core_arithmetic_prop_lem_170 b) = matrix_linear_eq_of_mvpoly_poly_lem_4 w b := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  rw [artin_galois_eq_lem_6366, min_comm]
  rfl

theorem artin_galois_eq_lem_1810 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : absDef w (core_arithmetic_prop_lem_170 b) = absDef w b := by
  unfold absDef
  rw [artin_galois_eq_lem_6366]
  congr 2
  show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
  linear_combination (-1 : F) * heq
theorem artin_galois_eq_lem_3914 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hc : ∀ j, c j ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hw : w 2 < 1)
    (h_step_hyp_47430 : matrix_linear_eq_of_mvpoly_poly_lem_4 w c ^ 8 ≤ absDef w c) (hG : polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c < X) (hs : CombinatoricsGraphNs72 D w δ c)
    (hz2 : IsCoreArithmeticLtPred20 D w δ c = X ^ 2) : w (IsArtinGaloisNeZeroPred38 D c) = X := by
  have hle : ∀ j, w (c j) ≤ norm_le_lem w c := fun j =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  have hpos : ∀ j, 0 < w (c j) := fun j => (Valuation.pos_iff w).2 (hc j)
  have val_fld_4070 : 0 < norm_le_lem w c := lt_of_lt_of_le (hpos 0) (hle 0)
  have hm0 : 0 < max (w (c 0)) (w (c 1)) := lt_of_lt_of_le (hpos 0) (le_max_left _ _)
  have hmN : max (w (c 0)) (w (c 1)) ≤ norm_le_lem w c := max_le (hle 0) (hle 1)
  have h_step_hyp_8088 : norm_le_lem w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
    apply le_antisymm
    · refine Finset.sup_le fun j _ => ?_
      show w (c j) ≤ _
      fin_cases j <;> simp
    · exact max_le hmN (max_le (hle 2) (hle 3))
  have hem : IsCoreArithmeticEqPred w c < 1 := by
    by_contra hcon
    unfold CombinatoricsGraphNs72 at hs
    rw [if_neg hcon] at hs
    obtain ⟨h1, h2, -, -⟩ := hs
    have h_eq_hyp_6362 : max (w (c 0)) (w (c 1)) = norm_le_lem w c :=
      le_antisymm hmN (not_lt.1 fun h => hcon ((div_lt_one₀ val_fld_4070).2 h))
    have h23 : max (w (c 2)) (w (c 3)) = norm_le_lem w c := by
      have : IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 c) = max (w (c 2)) (w (c 3)) / norm_le_lem w c := by
        unfold IsCoreArithmeticEqPred; rw [artin_galois_eq_lem_6366]; rfl
      rw [this, div_eq_one_iff_eq val_fld_4070.ne'] at h1
      exact h1
    have h_step_hyp_51922 : matrix_linear_eq_of_mvpoly_poly_lem_4 w c = 1 := by
      unfold matrix_linear_eq_of_mvpoly_poly_lem_4; rw [h_eq_hyp_6362, h23, min_self, div_self val_fld_4070.ne']
    rw [h_step_hyp_51922, one_pow] at h_step_hyp_47430
    exact absurd (lt_of_le_of_lt h_step_hyp_47430 h2) (lt_irrefl _)
  have h_lt_hyp_2150 : max (w (c 0)) (w (c 1)) < norm_le_lem w c := (div_lt_one₀ val_fld_4070).1 hem
  have h23 : max (w (c 2)) (w (c 3)) = norm_le_lem w c := by
    rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
    · rw [h_step_hyp_8088, max_eq_right h]
    · exfalso; rw [h_step_hyp_8088, max_eq_left h] at h_lt_hyp_2150; exact lt_irrefl _ h_lt_hyp_2150
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w c = IsCoreArithmeticEqPred w c := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4 IsCoreArithmeticEqPred; rw [h23, min_eq_left hmN]
  have h_ne_zero_hyp_598 : IsCoreArithmeticEqPred w c ≠ 0 := div_ne_zero hm0.ne' val_fld_4070.ne'
  have hmem : max (w (c 0)) (w (c 1)) = IsCoreArithmeticEqPred w c * norm_le_lem w c :=
    (div_mul_cancel₀ _ val_fld_4070.ne').symm
  have h_step_hyp_36458 : w (artinGaloisDef_44 c) ≤ max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold artinGaloisDef_44
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_) <;> rw [Valuation.map_pow]
    · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 8
    · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 8
  have hnb : absDef w c = IsCoreArithmeticEqPred w c ^ 8 := by
    apply le_antisymm
    · unfold absDef IsCoreArithmeticEqPred
      rw [div_pow, div_le_iff₀ (pow_pos val_fld_4070 8), div_mul_cancel₀ _ (pow_ne_zero 8 val_fld_4070.ne')]
      exact h_step_hyp_36458
    · rw [← mvpoly_poly_supp_mem_lem_114]; exact h_step_hyp_47430
  have hbe : w (artinGaloisDef_44 c) = max (w (c 0)) (w (c 1)) ^ 8 := by
    have := hnb
    unfold absDef IsCoreArithmeticEqPred at this
    rw [div_pow, div_left_inj' (pow_ne_zero 8 val_fld_4070.ne')] at this
    exact this
  have hc3 : w (c 3) = norm_le_lem w c := by
    by_contra h3
    have h_eq_hyp_9622 : w (c 3) < norm_le_lem w c := lt_of_le_of_ne (hle 3) h3
    have h2 : w (c 2) = norm_le_lem w c := by
      rcases le_total (w (c 2)) (w (c 3)) with h | h
      · rw [max_eq_right h] at h23; exact absurd h23 h3
      · rw [max_eq_left h] at h23; exact h23
    have hdiff : artinGaloisDef_44 c = c 2 ^ 8 - c 3 ^ 8 := by unfold artinGaloisDef_44; linear_combination heq
    have core_arithmetic_eq_lem_15176 : w (c 2 ^ 8 - c 3 ^ 8) = norm_le_lem w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_left, Valuation.map_pow, h2]
      rw [Valuation.map_pow, Valuation.map_pow, h2]
      exact pow_lt_pow_left₀ h_eq_hyp_9622 zero_le (by norm_num)
    rw [← hdiff, hbe] at core_arithmetic_eq_lem_15176
    exact absurd core_arithmetic_eq_lem_15176 (pow_lt_pow_left₀ h_lt_hyp_2150 zero_le (by norm_num)).ne
  have hsum : w (c 0 + c 1) = max (w (c 0)) (w (c 1)) := by
    have hfac : artinGaloisDef_44 c =
        (c 0 + c 1) * ((c 0 - c 1) * ((c 0 ^ 2 + c 1 ^ 2) * (c 0 ^ 4 + c 1 ^ 4))) := by
      unfold artinGaloisDef_44; ring
    have det_eq_lem_132 : w (c 0 ^ 2 + c 1 ^ 2) ≤ max (w (c 0)) (w (c 1)) ^ 2 := by
      refine le_trans (Valuation.map_add w _ _) (max_le ?_ ?_) <;> rw [Valuation.map_pow]
      · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 2
      · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 2
    have h_le_hyp_1842 : w (c 0 ^ 4 + c 1 ^ 4) ≤ max (w (c 0)) (w (c 1)) ^ 4 := by
      refine le_trans (Valuation.map_add w _ _) (max_le ?_ ?_) <;> rw [Valuation.map_pow]
      · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 4
      · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 4
    have h_prod_mem_hyp_4 : w ((c 0 - c 1) * ((c 0 ^ 2 + c 1 ^ 2) * (c 0 ^ 4 + c 1 ^ 4))) ≤
        max (w (c 0)) (w (c 1)) ^ 7 := by
      rw [Valuation.map_mul, Valuation.map_mul]
      calc _ ≤ max (w (c 0)) (w (c 1)) *
            (max (w (c 0)) (w (c 1)) ^ 2 * max (w (c 0)) (w (c 1)) ^ 4) :=
            mul_le_mul' (Valuation.map_sub w _ _) (mul_le_mul' det_eq_lem_132 h_le_hyp_1842)
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    refine le_antisymm (Valuation.map_add w _ _) (not_lt.1 fun hlt => ?_)
    have h_step_hyp_9564 : w (artinGaloisDef_44 c) < max (w (c 0)) (w (c 1)) ^ 8 := by
      rw [hfac, Valuation.map_mul]
      calc _ ≤ w (c 0 + c 1) * max (w (c 0)) (w (c 1)) ^ 7 := mul_le_mul' le_rfl h_prod_mem_hyp_4
        _ < max (w (c 0)) (w (c 1)) * max (w (c 0)) (w (c 1)) ^ 7 :=
            mul_lt_mul_of_pos_right hlt (pow_pos hm0 7)
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    exact absurd hbe h_step_hyp_9564.ne
  have h_step_hyp_21354 : w 4 ≤ 1 := by
    have h4 : (4 : F) = 2 * 2 := by norm_num
    rw [h4, Valuation.map_mul]; exact mul_le_one' hw.le hw.le
  have h_lt_hyp_114 : coreArithmeticDef D w c = (tensor_liouville_eq_lem D w c * IsCoreArithmeticEqPred w c) ^ 4 := by
    unfold coreArithmeticDef
    rw [hnb, max_eq_left (mul_le_of_le_one_left' h_step_hyp_21354),
      div_eq_iff (mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_598) (pow_ne_zero _ h_ne_zero_hyp_598))]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_le_hyp_11024 : IsCoreArithmeticLtPred20 D w δ c = max ((polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2) ((tensor_liouville_eq_lem D w c * IsCoreArithmeticEqPred w c) ^ 4) := by
    unfold IsCoreArithmeticLtPred20
    rw [if_neg (by rw [hnb]; exact lt_irrefl _), h_lt_hyp_114, max_eq_left zero_le]
  have hX : X = (tensor_liouville_eq_lem D w c * IsCoreArithmeticEqPred w c) ^ 2 := by
    have hlt : (polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2 < X ^ 2 := pow_lt_pow_left₀ hG zero_le two_ne_zero
    rw [hz2] at h_le_hyp_11024
    have h4 : X ^ 2 = ((tensor_liouville_eq_lem D w c * IsCoreArithmeticEqPred w c) ^ 2) ^ 2 := by
      rcases le_total ((polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2) ((tensor_liouville_eq_lem D w c * IsCoreArithmeticEqPred w c) ^ 4) with h | h
      · calc X ^ 2 = _ := h_le_hyp_11024
          _ = (tensor_liouville_eq_lem D w c * IsCoreArithmeticEqPred w c) ^ 4 := max_eq_right h
          _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · rw [max_eq_left h] at h_le_hyp_11024; exact absurd h_le_hyp_11024 hlt.ne'
    rcases lt_trichotomy X ((tensor_liouville_eq_lem D w c * IsCoreArithmeticEqPred w c) ^ 2) with h | h | h
    · exact absurd h4 (pow_lt_pow_left₀ h zero_le two_ne_zero).ne
    · exact h
    · exact absurd h4 (pow_lt_pow_left₀ h zero_le two_ne_zero).ne'
  have h_step_hyp_4904 : 0 < tensor_liouville_eq_lem D w c := by
    by_contra h
    have h0 : tensor_liouville_eq_lem D w c = 0 := le_antisymm (not_lt.1 h) zero_le
    rw [h0, zero_mul, zero_pow two_ne_zero] at hX
    rw [hX] at hG
    exact not_lt.2 zero_le hG
  have hnn : polynomial_rings_eq_lem_2 D w c < tensor_liouville_eq_lem D w c * IsCoreArithmeticEqPred w c ^ 2 := by
    refine lt_of_mul_lt_mul_right (a := tensor_liouville_eq_lem D w c) ?_ zero_le
    calc polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c < X := hG
      _ = tensor_liouville_eq_lem D w c * IsCoreArithmeticEqPred w c ^ 2 * tensor_liouville_eq_lem D w c := by
        rw [hX]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hP : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
    intro i j
    unfold tensor_liouville_eq_lem
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hswap : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c j i) = w (mvpoly_poly_coeff_ne_zero_lem D c i j) := by
    intro i j; unfold mvpoly_poly_coeff_ne_zero_lem; exact Valuation.map_sub_swap w _ _
  have h_lt_hyp_200 : 0 < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := mul_pos h_step_hyp_4904 (pow_pos val_fld_4070 2)
  have h_step_hyp_31214 := hs
  unfold CombinatoricsGraphNs72 at h_step_hyp_31214
  rw [if_pos hem] at h_step_hyp_31214
  have h_step_hyp_24054 : w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) < IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 :=
    (div_lt_iff₀ (pow_pos val_fld_4070 2)).1 h_step_hyp_31214.1
  have h_step_hyp_5156 : w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 :=
    lt_of_lt_of_le h_step_hyp_24054 (mul_le_mul' (mul_le_of_le_one_left' hem.le) le_rfl)
  have h_ne_zero_hyp_316 : w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
    calc w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) := le_max_right _ _
      _ = polynomial_rings_eq_lem_2 D w c * norm_le_lem w c ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070.ne')).symm
      _ < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := mul_lt_mul_of_pos_right
          (lt_of_lt_of_le hnn (mul_le_of_le_one_right' (pow_le_one' hem.le 2))) (pow_pos val_fld_4070 2)
  have hQ : max (w (mvpoly_poly_coeff_ne_zero_lem D c 3 0)) (w (mvpoly_poly_coeff_ne_zero_lem D c 3 1)) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
    refine le_antisymm (max_le (hP 3 0) (hP 3 1)) (not_lt.1 fun hlt => ?_)
    have h_le_hyp_10858 := lt_of_le_of_lt (le_max_left _ _) hlt
    have h31 := lt_of_le_of_lt (le_max_right _ _) hlt
    have h_le_hyp_2840 : ∀ k, w (mvpoly_poly_coeff_ne_zero_lem D c 3 k) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 →
        w (mvpoly_poly_coeff_ne_zero_lem D c 2 k) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
      intro k hk
      have coreArithmeticDef_2274 : c 3 * mvpoly_poly_coeff_ne_zero_lem D c 2 k = c 2 * mvpoly_poly_coeff_ne_zero_lem D c 3 k + c k * mvpoly_poly_coeff_ne_zero_lem D c 2 3 := by unfold mvpoly_poly_coeff_ne_zero_lem; ring
      refine lt_of_mul_lt_mul_left (a := norm_le_lem w c) ?_ zero_le
      calc norm_le_lem w c * w (mvpoly_poly_coeff_ne_zero_lem D c 2 k) = w (c 3 * mvpoly_poly_coeff_ne_zero_lem D c 2 k) := by rw [Valuation.map_mul, hc3]
        _ = w (c 2 * mvpoly_poly_coeff_ne_zero_lem D c 3 k + c k * mvpoly_poly_coeff_ne_zero_lem D c 2 3) := by rw [coreArithmeticDef_2274]
        _ ≤ max (w (c 2 * mvpoly_poly_coeff_ne_zero_lem D c 3 k)) (w (c k * mvpoly_poly_coeff_ne_zero_lem D c 2 3)) :=      Valuation.map_add w _ _
        _ < norm_le_lem w c * (tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) := by
          rw [Valuation.map_mul, Valuation.map_mul]
          refine max_lt ?_ ?_
          · calc w (c 2) * w (mvpoly_poly_coeff_ne_zero_lem D c 3 k) ≤ norm_le_lem w c * w (mvpoly_poly_coeff_ne_zero_lem D c 3 k) := mul_le_mul' (hle 2) le_rfl
              _ < _ := mul_lt_mul_of_pos_left hk val_fld_4070
          · calc w (c k) * w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) ≤ norm_le_lem w c * w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) := mul_le_mul' (hle k) le_rfl
              _ < _ := mul_lt_mul_of_pos_left h_ne_zero_hyp_316 val_fld_4070
    have hii : ∀ i, w (mvpoly_poly_coeff_ne_zero_lem D c i i) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := fun i => by
      unfold mvpoly_poly_coeff_ne_zero_lem; rw [sub_self, Valuation.map_zero]; exact h_lt_hyp_200
    have h_le_hyp_11598 := h_le_hyp_2840 0 h_le_hyp_10858
    have h21 := h_le_hyp_2840 1 h31
    have h_ne_hyp_266 : w (mvpoly_poly_coeff_ne_zero_lem D c 0 2) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by rw [hswap]; exact h_le_hyp_11598
    have h12 : w (mvpoly_poly_coeff_ne_zero_lem D c 1 2) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by rw [hswap]; exact h21
    have h_ne_zero_hyp_410 : w (mvpoly_poly_coeff_ne_zero_lem D c 0 3) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by rw [hswap]; exact h_le_hyp_10858
    have h13 : w (mvpoly_poly_coeff_ne_zero_lem D c 1 3) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by rw [hswap]; exact h31
    have h_step_hyp_48100 : w (mvpoly_poly_coeff_ne_zero_lem D c 1 0) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by rw [hswap]; exact h_step_hyp_5156
    have h32 : w (mvpoly_poly_coeff_ne_zero_lem D c 3 2) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by rw [hswap]; exact h_ne_zero_hyp_316
    have core_arithmetic_eq_lem_7230 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        first
          | exact hii _ | exact h_step_hyp_5156 | exact h_ne_hyp_266 | exact h_ne_zero_hyp_410 | exact h_step_hyp_48100 | exact h12
          | exact h13 | exact h_le_hyp_11598 | exact h21 | exact h_ne_zero_hyp_316 | exact h_le_hyp_10858 | exact h31
          | exact h32
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
    have hsup : tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 = w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2) := by
      rw [← hq]; unfold tensor_liouville_eq_lem; exact div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070.ne')
    exact lt_irrefl _ (hsup ▸ core_arithmetic_eq_lem_7230 q.1 q.2)
  have he : mvpoly_poly_coeff_ne_zero_lem D c 3 0 * c 1 - mvpoly_poly_coeff_ne_zero_lem D c 3 1 * c 0 = c 3 * mvpoly_poly_coeff_ne_zero_lem D c 1 0 := by unfold mvpoly_poly_coeff_ne_zero_lem; ring
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : w (c 3 * mvpoly_poly_coeff_ne_zero_lem D c 1 0) < max (w (c 0)) (w (c 1)) * (tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) := by
    rw [Valuation.map_mul, hc3, hswap, hmem]
    calc norm_le_lem w c * w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) < norm_le_lem w c * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) :=
          mul_lt_mul_of_pos_left h_step_hyp_24054 val_fld_4070
      _ = IsCoreArithmeticEqPred w c * norm_le_lem w c * (tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_eq_hyp_322 : w (mvpoly_poly_coeff_ne_zero_lem D c 3 0 + mvpoly_poly_coeff_ne_zero_lem D c 3 1) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
    rcases le_total (w (c 1)) (w (c 0)) with matrix_linear_le_lem_662 | matrix_linear_le_lem_662
    · rw [max_eq_left matrix_linear_le_lem_662] at matrix_linear_eq_of_mvpoly_poly_lem_12 hsum
      have hu : w (mvpoly_poly_coeff_ne_zero_lem D c 3 0) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
        by_contra hu
        have hu' := lt_of_le_of_ne (hP 3 0) hu
        have core_arithmetic_eq_lem_15176 : w (mvpoly_poly_coeff_ne_zero_lem D c 3 1) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
          rcases le_total (w (mvpoly_poly_coeff_ne_zero_lem D c 3 0)) (w (mvpoly_poly_coeff_ne_zero_lem D c 3 1)) with h | h
          · rw [max_eq_right h] at hQ; exact hQ
          · rw [max_eq_left h] at hQ; exact absurd hQ hu
        have h1 : w (mvpoly_poly_coeff_ne_zero_lem D c 3 0 * c 1) = w (mvpoly_poly_coeff_ne_zero_lem D c 3 1) * w (c 0) := by
          rw [show mvpoly_poly_coeff_ne_zero_lem D c 3 0 * c 1 = mvpoly_poly_coeff_ne_zero_lem D c 3 1 * c 0 + c 3 * mvpoly_poly_coeff_ne_zero_lem D c 1 0 by rw [← he]; ring]
          rw [Valuation.map_add_eq_of_lt_left, Valuation.map_mul]
          simp only [Valuation.map_mul] at matrix_linear_eq_of_mvpoly_poly_lem_12 ⊢; rw [core_arithmetic_eq_lem_15176]; exact matrix_linear_eq_of_mvpoly_poly_lem_12.trans_eq (mul_comm _ _)
        have h2 : w (mvpoly_poly_coeff_ne_zero_lem D c 3 0 * c 1) < w (mvpoly_poly_coeff_ne_zero_lem D c 3 1) * w (c 0) := by
          rw [Valuation.map_mul, core_arithmetic_eq_lem_15176]
          calc w (mvpoly_poly_coeff_ne_zero_lem D c 3 0) * w (c 1) ≤ w (mvpoly_poly_coeff_ne_zero_lem D c 3 0) * w (c 0) := mul_le_mul' le_rfl matrix_linear_le_lem_662
            _ < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 * w (c 0) := mul_lt_mul_of_pos_right hu' (hpos 0)
        exact absurd h1 h2.ne
      have h3 : (mvpoly_poly_coeff_ne_zero_lem D c 3 0 + mvpoly_poly_coeff_ne_zero_lem D c 3 1) * c 0 = mvpoly_poly_coeff_ne_zero_lem D c 3 0 * (c 0 + c 1) - c 3 * mvpoly_poly_coeff_ne_zero_lem D c 1 0 := by
        rw [← he]; ring
      have h4 : w ((mvpoly_poly_coeff_ne_zero_lem D c 3 0 + mvpoly_poly_coeff_ne_zero_lem D c 3 1) * c 0) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 * w (c 0) := by
        rw [h3, Valuation.map_sub_eq_of_lt_left, Valuation.map_mul, hu, hsum]
        simp only [Valuation.map_mul] at matrix_linear_eq_of_mvpoly_poly_lem_12 ⊢; rw [hu, hsum]
        exact matrix_linear_eq_of_mvpoly_poly_lem_12.trans_eq (mul_comm _ _)
      rw [Valuation.map_mul] at h4
      exact mul_right_cancel₀ (hpos 0).ne' h4
    · rw [max_eq_right matrix_linear_le_lem_662] at matrix_linear_eq_of_mvpoly_poly_lem_12 hsum
      have core_arithmetic_eq_lem_15176 : w (mvpoly_poly_coeff_ne_zero_lem D c 3 1) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
        by_contra core_arithmetic_eq_lem_15176
        have hv' := lt_of_le_of_ne (hP 3 1) core_arithmetic_eq_lem_15176
        have hu : w (mvpoly_poly_coeff_ne_zero_lem D c 3 0) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
          rcases le_total (w (mvpoly_poly_coeff_ne_zero_lem D c 3 0)) (w (mvpoly_poly_coeff_ne_zero_lem D c 3 1)) with h | h
          · rw [max_eq_right h] at hQ; exact absurd hQ core_arithmetic_eq_lem_15176
          · rw [max_eq_left h] at hQ; exact hQ
        have h1 : w (mvpoly_poly_coeff_ne_zero_lem D c 3 0 * c 1) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 * w (c 1) := by
          rw [Valuation.map_mul, hu]
        have h2 : w (mvpoly_poly_coeff_ne_zero_lem D c 3 0 * c 1) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 * w (c 1) := by
          rw [show mvpoly_poly_coeff_ne_zero_lem D c 3 0 * c 1 = mvpoly_poly_coeff_ne_zero_lem D c 3 1 * c 0 + c 3 * mvpoly_poly_coeff_ne_zero_lem D c 1 0 by rw [← he]; ring]
          refine lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt ?_ ?_)
          · rw [Valuation.map_mul]
            calc w (mvpoly_poly_coeff_ne_zero_lem D c 3 1) * w (c 0) ≤ w (mvpoly_poly_coeff_ne_zero_lem D c 3 1) * w (c 1) := mul_le_mul' le_rfl matrix_linear_le_lem_662
              _ < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 * w (c 1) := mul_lt_mul_of_pos_right hv' (hpos 1)
          · exact matrix_linear_eq_of_mvpoly_poly_lem_12.trans_eq (mul_comm _ _)
        exact absurd h1 h2.ne
      have h3 : (mvpoly_poly_coeff_ne_zero_lem D c 3 0 + mvpoly_poly_coeff_ne_zero_lem D c 3 1) * c 1 = mvpoly_poly_coeff_ne_zero_lem D c 3 1 * (c 0 + c 1) + c 3 * mvpoly_poly_coeff_ne_zero_lem D c 1 0 := by
        rw [← he]; ring
      have h4 : w ((mvpoly_poly_coeff_ne_zero_lem D c 3 0 + mvpoly_poly_coeff_ne_zero_lem D c 3 1) * c 1) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 * w (c 1) := by
        rw [h3, Valuation.map_add_eq_of_lt_left, Valuation.map_mul, core_arithmetic_eq_lem_15176, hsum]
        simp only [Valuation.map_mul] at matrix_linear_eq_of_mvpoly_poly_lem_12 ⊢; rw [core_arithmetic_eq_lem_15176, hsum]
        exact matrix_linear_eq_of_mvpoly_poly_lem_12.trans_eq (mul_comm _ _)
      rw [Valuation.map_mul] at h4
      exact mul_right_cancel₀ (hpos 1).ne' h4
  have htop : IsArtinGaloisNeZeroPred38 D c = (mvpoly_poly_coeff_ne_zero_lem D c 3 0 + mvpoly_poly_coeff_ne_zero_lem D c 3 1) ^ 2 * (c 0 + c 1) ^ 2 / c 3 ^ 6 := by
    unfold IsArtinGaloisNeZeroPred38 mvpoly_poly_coeff_ne_zero_lem; rw [map_add]; ring
  rw [htop, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
    Valuation.map_pow, h_eq_hyp_322, hsum, hc3, hX, hmem, div_eq_iff (pow_ne_zero 6 val_fld_4070.ne')]
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem artin_galois_prop_lem_886 (hR : MatrixLinearNs100) (hC : Choice) (hT : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = lin_indep_exists_lem (algebraMap K F z) i a) (h_step_hyp_31388 : Full D S.polynomial_rings_lt_lem_158 S.δ0 b X)
    (h_step_hyp_47430 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 b ^ 8 ≤ absDef S.polynomial_rings_lt_lem_158 b) (hG : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b < X) (s : Bool)
    (hs : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (fourCycleEndpoints s b)) (hz2 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (fourCycleEndpoints s b) = X ^ 2) :
    S.polynomial_rings_lt_lem_158 (IsArtinGaloisNeZeroPred38 D (fourCycleEndpoints s b)) = X := by
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_eq_hyp_1284 := (hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) core_arithmetic_exists_lem_718 S.matrix_linear_eq_lem_1908 hz' ha (i, s)).1
  have h_eq_hyp_1044 := (hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) core_arithmetic_exists_lem_718 S.matrix_linear_eq_lem_1908 hz' ha (i, false)).1
  subst hb
  refine artin_galois_eq_lem_3914 D S.polynomial_rings_lt_lem_158 S.δ0 (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) X h_eq_hyp_1284.ne
    h_eq_hyp_1284.eq core_arithmetic_exists_lem_718 ?_ ?_ hs hz2
  · cases s
    · exact h_step_hyp_47430
    · show matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 _) ^ 8 ≤ absDef S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 _)
      rw [artin_galois_eq_lem_8940,
        artin_galois_eq_lem_1810 _ (lin_indep_exists_lem (algebraMap K F z) i a) h_eq_hyp_1044.eq]
      exact h_step_hyp_47430
  · cases s
    · exact hG
    · show polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 _) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 _) < X
      rw [artin_galois_eq_lem_7794, artin_galois_eq_lem_4114]
      exact hG

theorem artin_galois_le_lem_2478 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (hw : w 2 < 1)
    (h3 : w (c 3) = norm_le_lem w c) (hnb : absDef w c = IsCoreArithmeticEqPred w c ^ 8) :
    w (IsArtinGaloisNeZeroPred38 D c) ^ 2 ≤ coreArithmeticDef D w c := by
  have val_fld_4070 : norm_le_lem w c ≠ 0 := by rw [← h3]; exact (map_ne_zero w).2 (hc 3)
  have hc0 : w (c 0) ≠ 0 := (map_ne_zero w).2 (hc 0)
  have h_step_hyp_21354 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' hw.le hw.le
  have h_ne_zero_hyp_598 : IsCoreArithmeticEqPred w c ≠ 0 := by
    rw [IsCoreArithmeticEqPred]
    exact div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hc0) (le_max_left _ _))) val_fld_4070
  have hpos : coreArithmeticDef D w c = tensor_liouville_eq_lem D w c ^ 4 * IsCoreArithmeticEqPred w c ^ 4 := by
    rw [coreArithmeticDef, hnb, max_eq_left (mul_le_of_le_one_left' h_step_hyp_21354)]
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 4 h_ne_zero_hyp_598) (pow_ne_zero 8 h_ne_zero_hyp_598))]
    simp only [← pow_mul, mul_assoc, ← pow_add]
  have hS : w (c 0 + c 1) ≤ IsCoreArithmeticEqPred w c * norm_le_lem w c := by
    rw [IsCoreArithmeticEqPred, div_mul_cancel₀ _ val_fld_4070]; exact Valuation.map_add w _ _
  have hP : w (c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3)) ≤ tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
    have e : c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3) = mvpoly_poly_coeff_ne_zero_lem D c 3 0 + mvpoly_poly_coeff_ne_zero_lem D c 3 1 := by
      simp only [mvpoly_poly_coeff_ne_zero_lem, map_add]; ring
    rw [e, tensor_liouville_eq_lem, div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070)]
    refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
    · exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
        (Finset.mem_univ (3, 0))
    · exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
        (Finset.mem_univ (3, 1))
  have hT : w (IsArtinGaloisNeZeroPred38 D c) ≤ tensor_liouville_eq_lem D w c ^ 2 * IsCoreArithmeticEqPred w c ^ 2 := by
    rw [IsArtinGaloisNeZeroPred38, map_div₀, map_mul, map_pow, map_pow, map_pow, h3,
      div_le_iff₀ (pow_pos (zero_lt_iff.2 val_fld_4070) 6)]
    calc w (c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3)) ^ 2 * w (c 0 + c 1) ^ 2
        ≤ (tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) ^ 2 * (IsCoreArithmeticEqPred w c * norm_le_lem w c) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' hP 2) (pow_le_pow_left' hS 2)
      _ = tensor_liouville_eq_lem D w c ^ 2 * IsCoreArithmeticEqPred w c ^ 2 * norm_le_lem w c ^ 6 := by
          simp only [mul_pow, ← pow_mul, mul_assoc]
          rw [mul_left_comm (norm_le_lem w c ^ (2 * 2)), ← pow_add]
  rw [hpos]
  calc w (IsArtinGaloisNeZeroPred38 D c) ^ 2 ≤ (tensor_liouville_eq_lem D w c ^ 2 * IsCoreArithmeticEqPred w c ^ 2) ^ 2 := pow_le_pow_left' hT 2
    _ = tensor_liouville_eq_lem D w c ^ 4 * IsCoreArithmeticEqPred w c ^ 4 := by simp only [mul_pow, ← pow_mul]

theorem artin_galois_eq_lem_456 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : matrixLinearDef_900 x = matrixLinearDef_900 y)
    (ho : IsPolynomialRingsIffPred48 x = IsPolynomialRingsIffPred48 y) : x = y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe]
    at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by omega)

theorem artin_galois_lt_lem_856 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : S.w d 2 = S.polynomial_rings_lt_lem_158 2 ∧ S.polynomial_rings_lt_lem_158 2 < 1 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have coeff_ne_zero_of_val_lem : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  have hs := S.small
  push_cast at hs
  refine ⟨artin_galois_eq_lem_456 ((Valuation.ne_zero_iff _).mpr coeff_ne_zero_of_val_lem)
    ((Valuation.ne_zero_iff _).mpr coeff_ne_zero_of_val_lem) (S.size d 2) ?_, hs⟩
  rw [S.prop_fld_810, h2]; exact S.const d 2

theorem artin_galois_eq_lem_3748 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_le_lem w c = w (c 0) ⊔ (w (c 1) ⊔ (w (c 2) ⊔ w (c 3))) := by
  rw [norm_le_lem, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp only [Finset.sup_insert, Finset.sup_singleton]

theorem artin_galois_eq_lem_10346 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    norm_le_lem w (core_arithmetic_prop_lem_170 c) = norm_le_lem w c ∧ absDef w (core_arithmetic_prop_lem_170 c) = absDef w c ∧ matrix_linear_eq_of_mvpoly_poly_lem_4 w (core_arithmetic_prop_lem_170 c) = matrix_linear_eq_of_mvpoly_poly_lem_4 w c := by
  have hA : norm_le_lem w (core_arithmetic_prop_lem_170 c) = norm_le_lem w c := by
    rw [artin_galois_eq_lem_3748, artin_galois_eq_lem_3748]
    simp only [core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ac_rfl
  refine ⟨hA, ?_, ?_⟩
  · have hbe : artinGaloisDef_44 (core_arithmetic_prop_lem_170 c) = artinGaloisDef_44 c := by
      simp only [artinGaloisDef_44, core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -heq
    rw [absDef, absDef, hA, hbe]
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_4, matrix_linear_eq_of_mvpoly_poly_lem_4, hA]
    simp only [core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, min_comm]

theorem artin_galois_eq_lem_1576 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (s : Bool) :
    absDef w (fourCycleEndpoints s c) = absDef w c ∧ matrix_linear_eq_of_mvpoly_poly_lem_4 w (fourCycleEndpoints s c) = matrix_linear_eq_of_mvpoly_poly_lem_4 w c := by
  cases s
  · simp [fourCycleEndpoints]
  · simp only [fourCycleEndpoints, ↓reduceIte]
    exact (artin_galois_eq_lem_10346 w c heq).2

theorem artin_galois_lt_lem_64 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ j, b j ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h_step_hyp_47430 : matrix_linear_eq_of_mvpoly_poly_lem_4 w b ^ 8 ≤ absDef w b) (s : Bool)
    (hs : CombinatoricsGraphNs72 D w δ (fourCycleEndpoints s b)) : IsCoreArithmeticEqPred w (fourCycleEndpoints s b) < 1 := by
  have artin_galois_eq_lem_3870 := artin_galois_eq_lem_1576 w b heq s
  have hne' : ∀ j, fourCycleEndpoints s b j ≠ 0 := by
    intro j; cases s
    · simpa [fourCycleEndpoints] using coeff_ne_zero_of_val_lem j
    · fin_cases j <;> simp [fourCycleEndpoints, core_arithmetic_prop_lem_170, coeff_ne_zero_of_val_lem]
  have hpos : 0 < norm_le_lem w (fourCycleEndpoints s b) := by
    rw [artin_galois_eq_lem_3748]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hne' 0))) le_sup_left
  unfold CombinatoricsGraphNs72 at hs
  split_ifs at hs with h
  · exact h
  · exfalso
    obtain ⟨h1, h2, -, -⟩ := hs
    have hA := (artin_galois_eq_lem_10346 w (fourCycleEndpoints s b) (by
      cases s
      · simpa [fourCycleEndpoints] using heq
      · simp only [fourCycleEndpoints, ↓reduceIte, core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        linear_combination -heq)).1
    rw [not_lt, IsCoreArithmeticEqPred, le_div_iff₀ hpos, one_mul] at h
    rw [IsCoreArithmeticEqPred, hA, div_eq_one_iff_eq hpos.ne'] at h1
    simp only [core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have mvpoly_poly_supp_mem_lem_114 : 1 ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w (fourCycleEndpoints s b) := by
      rw [matrix_linear_eq_of_mvpoly_poly_lem_4, le_div_iff₀ hpos, one_mul]
      exact le_min h h1.ge
    rw [artin_galois_eq_lem_3870.1, artin_galois_eq_lem_3870.2] at *
    have := one_le_pow₀ (n := 8) mvpoly_poly_supp_mem_lem_114
    exact absurd (lt_of_lt_of_le h2 (this.trans h_step_hyp_47430)) (lt_irrefl _)

theorem artin_galois_prop_lem_1778 (hC : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a) (i : Fin 3) :
    CoreArithmeticOneNs D (lin_indep_exists_lem (algebraMap K F z) i a) := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hs := S.small
  push_cast at hs
  have := (hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) hs S.matrix_linear_eq_lem_1908 hz' ha (i, false)).1
  simpa [complex_analytic_eq_lem_4, fourCycleEndpoints] using this

theorem artin_galois_lt_lem_832 (hC : Choice) (hT : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = lin_indep_exists_lem (algebraMap K F z) i a) (h_step_hyp_47430 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 b ^ 8 ≤ absDef S.polynomial_rings_lt_lem_158 b) (s : Bool)
    (hs : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (fourCycleEndpoints s b)) (d : S.Dir) :
    IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (fourCycleEndpoints s b) < 1 ∧ CombinatoricsGraphNs72 D (S.w d) (S.δ d) (fourCycleEndpoints s b) := by
  subst hb
  have h_exists_hyp_20 := artin_galois_prop_lem_1778 hC S a z hz ha i
  have hem := artin_galois_lt_lem_64 D S.polynomial_rings_lt_lem_158 S.δ0 _ h_exists_hyp_20.ne h_exists_hyp_20.eq h_step_hyp_47430 s hs
  obtain ⟨-, s', hs', -, -, himp⟩ := artin_galois_exists_lem_990 hC hT S a z hz ha i s hs d
  obtain rfl := himp hem
  exact ⟨hem, hs'⟩

theorem artin_galois_prop_lem_894 (hC : Choice) (hT : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a)
    (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = lin_indep_exists_lem (algebraMap K F z) i a) (h_step_hyp_47430 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 b ^ 8 ≤ absDef S.polynomial_rings_lt_lem_158 b) (s : Bool)
    (hs : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (fourCycleEndpoints s b)) (d : S.Dir) (h_step_hyp_35236 : absDef (S.w d) b < matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) b ^ 8) :
    IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (fourCycleEndpoints s b) ≤ X ^ 2 ∧ absDef (S.w d) (fourCycleEndpoints s b) < IsCoreArithmeticEqPred (S.w d) (fourCycleEndpoints s b) ^ 8 ∧
      S.w d (coreArithmeticDef_576 D (S.δ d) (fourCycleEndpoints s b)) ≤ X := by
  have h_integral_hyp_2 := (artin_galois_lt_lem_832 hC hT S a z hz ha i b hb h_step_hyp_47430 s hs d).2
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_exists_hyp_20 := artin_galois_prop_lem_1778 hC S a z hz ha i
  rw [← hb] at h_exists_hyp_20
  have hch := (hC K F D (S.w d) (S.δ d) a (algebraMap K F z) ((artin_galois_lt_lem_856 S d).1 ▸
    (artin_galois_lt_lem_856 S d).2) (S.ap d) hz' ha (i, s)).2
  have h_eq_hyp_3726 : complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s) = fourCycleEndpoints s b := by simp [complex_analytic_eq_lem_4, hb]
  rw [h_eq_hyp_3726] at hch
  have hz2 : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (fourCycleEndpoints s b) ≤ X ^ 2 := (hch h_integral_hyp_2).1 ▸ htop.1.2.2.2 d
  have artin_galois_eq_lem_3870 := artin_galois_eq_lem_1576 (S.w d) b h_exists_hyp_20.eq s
  have hlt : absDef (S.w d) (fourCycleEndpoints s b) < IsCoreArithmeticEqPred (S.w d) (fourCycleEndpoints s b) ^ 8 := by
    rw [artin_galois_eq_lem_3870.1]
    refine lt_of_lt_of_le h_step_hyp_35236 ?_
    rw [← artin_galois_eq_lem_3870.2]
    refine pow_le_pow_left₀ zero_le ?_ 8
    rw [matrix_linear_eq_of_mvpoly_poly_lem_4, IsCoreArithmeticEqPred]
    exact div_le_div_of_nonneg_right (min_le_left _ _) zero_le
  refine ⟨hz2, hlt, ?_⟩
  have IsSumExistsPred28 : S.w d (coreArithmeticDef_576 D (S.δ d) (fourCycleEndpoints s b)) ^ 2 ≤ IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (fourCycleEndpoints s b) := by
    rw [IsCoreArithmeticLtPred20, ite_eq_left hlt]
    exact le_max_right _ _
  exact le_of_pow_le_pow_left₀ two_ne_zero zero_le (IsSumExistsPred28.trans hz2)

theorem abs_lt_lem_510 {x y : Γ} (hy : y ≠ 0) (h : x = 0 ∨ matrixLinearDef_900 x < matrixLinearDef_900 y) : x < y := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_lt_iff.mpr hy
  rcases h with h | h
  · exact absurd h hx
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, ← toLex_ofLex (Multiplicative.toAdd x),
    ← toLex_ofLex (Multiplicative.toAdd y), Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem artin_galois_ne_zero_lem_156 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : matrixLinearDef_900 x ≤ matrixLinearDef_900 y := by
  by_contra hc
  exact absurd h (not_le.mpr (abs_lt_lem_510 hx (Or.inr (not_le.mp hc))))

theorem artin_galois_eq_lem_8214 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem artin_galois_eq_lem_9298 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem artin_galois_lt_lem_396 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h1 : c 1 ≠ 0) (core_arithmetic_exists_lem_718 : w 2 < 1)
    (h : w (c 0 ^ 8 - c 1 ^ 8) < max (w (c 0)) (w (c 1)) ^ 8) :
    w (c 0) = w (c 1) ∧ w (c 0 / c 1 - 1) < 1 := by
  have heq : w (c 0) = w (c 1) := by
    by_contra coeff_ne_zero_of_val_lem
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hl | hl
    · have : w (c 0 ^ 8) < w (c 1 ^ 8) := by
        rw [w.map_pow, w.map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
      rw [w.map_sub_eq_of_lt_right this, w.map_pow, max_eq_right hl.le] at h
      exact lt_irrefl _ h
    · have : w (c 1 ^ 8) < w (c 0 ^ 8) := by
        rw [w.map_pow, w.map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
      rw [w.map_sub_eq_of_lt_left this, w.map_pow, max_eq_left hl.le] at h
      exact lt_irrefl _ h
  refine ⟨heq, ?_⟩
  have hc1 : 0 < w (c 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h1)
  set A := c 0 / c 1 with h_step_hyp_60346
  have hA : w A = 1 := by rw [h_step_hyp_60346, w.map_div, heq, div_self hc1.ne']
  have h_step_hyp_51472 : w (A ^ 8 - 1) < 1 := by
    have : A ^ 8 - 1 = (c 0 ^ 8 - c 1 ^ 8) / c 1 ^ 8 := by
      rw [h_step_hyp_60346]; field_simp
    rw [this, w.map_div, w.map_pow, div_lt_one₀ (pow_pos hc1 8)]
    rwa [heq, max_self] at h
  by_contra hn
  have hu : w (A - 1) = 1 :=
    le_antisymm (w.map_sub_le hA.le w.map_one.le) (not_lt.mp hn)
  have step : ∀ x : F, w x = 1 → w (x + 2) = 1 := fun x hx => by
    rw [w.map_add_eq_of_lt_left (hx ▸ core_arithmetic_exists_lem_718)]; exact hx
  have e1 : w (A + 1) = 1 := by
    have := step _ hu; rwa [show A - 1 + 2 = A + 1 by ring] at this
  have e2 : w (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, w.map_mul, hu, e1, one_mul]
  have matrix_linear_eq_lem_9940 : w (A ^ 4 - 1) = 1 := by
    have := step _ e2
    rw [show A ^ 2 - 1 + 2 = A ^ 2 + 1 by ring] at this
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, w.map_mul, e2, this, one_mul]
  have matrix_linear_eq_lem_662 : w (A ^ 8 - 1) = 1 := by
    have := step _ matrix_linear_eq_lem_9940
    rw [show A ^ 4 - 1 + 2 = A ^ 4 + 1 by ring] at this
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, w.map_mul, matrix_linear_eq_lem_9940, this, one_mul]
  exact absurd h_step_hyp_51472 (by rw [matrix_linear_eq_lem_662]; exact lt_irrefl _)

theorem artin_galois_eq_lem_6158 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h0 : c 0 ≠ 0) (hem : IsCoreArithmeticEqPred w c < 1) (h_step_hyp_47430 : matrix_linear_eq_of_mvpoly_poly_lem_4 w c ^ 8 ≤ absDef w c) :
    absDef w c = IsCoreArithmeticEqPred w c ^ 8 ∧ matrix_linear_eq_of_mvpoly_poly_lem_4 w c = IsCoreArithmeticEqPred w c := by
  have hpos : 0 < norm_le_lem w c := by
    rw [artin_galois_eq_lem_3748]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h0)) le_sup_left
  have hm : max (w (c 0)) (w (c 1)) < norm_le_lem w c := by rwa [IsCoreArithmeticEqPred, div_lt_one₀ hpos] at hem
  have h23 : max (w (c 2)) (w (c 3)) = norm_le_lem w c := by
    have e := artin_galois_eq_lem_3748 w c
    rw [← sup_assoc] at e
    rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with hl | hl
    · rw [e]; exact (sup_eq_right.mpr hl).symm
    · exfalso; rw [e, sup_eq_left.mpr hl] at hm; exact lt_irrefl _ hm
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w c = IsCoreArithmeticEqPred w c := by rw [matrix_linear_eq_of_mvpoly_poly_lem_4, IsCoreArithmeticEqPred, h23, min_eq_left hm.le]
  refine ⟨le_antisymm ?_ (mvpoly_poly_supp_mem_lem_114 ▸ h_step_hyp_47430), mvpoly_poly_supp_mem_lem_114⟩
  rw [absDef, IsCoreArithmeticEqPred, div_pow]
  refine div_le_div_of_nonneg_right ?_ zero_le
  refine (w.map_sub _ _).trans ?_
  rw [w.map_pow, w.map_pow]
  exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
    (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)

theorem artin_galois_eq_lem_6608 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (h_step_hyp_21354 : w 4 ≤ 1) (h0 : c 0 ≠ 0)
    (hnb : absDef w c = IsCoreArithmeticEqPred w c ^ 8) (hG : polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c < X)
    (hz2 : IsCoreArithmeticLtPred20 D w δ c = X ^ 2) : X = tensor_liouville_eq_lem D w c ^ 2 * IsCoreArithmeticEqPred w c ^ 2 := by
  have hpos : 0 < norm_le_lem w c := by
    rw [artin_galois_eq_lem_3748]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h0)) le_sup_left
  have h_ne_zero_hyp_598 : IsCoreArithmeticEqPred w c ≠ 0 := by
    rw [IsCoreArithmeticEqPred]
    refine div_ne_zero ?_ hpos.ne'
    exact ((lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h0))
      (le_max_left _ _))).ne'
  have h_step_hyp_62116 : max (absDef w c) (w 4 * IsCoreArithmeticEqPred w c ^ 8) = IsCoreArithmeticEqPred w c ^ 8 := by
    rw [hnb]; exact max_eq_left (mul_le_of_le_one_left zero_le h_step_hyp_21354)
  have hp : coreArithmeticDef D w c = (tensor_liouville_eq_lem D w c ^ 2 * IsCoreArithmeticEqPred w c ^ 2) ^ 2 := by
    rw [coreArithmeticDef, h_step_hyp_62116, hnb]
    field_simp
  have hz : IsCoreArithmeticLtPred20 D w δ c = max ((polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2) (coreArithmeticDef D w c) := by
    rw [IsCoreArithmeticLtPred20, ite_eq_right_iff.mpr (fun h => absurd h (by rw [hnb]; exact lt_irrefl _))]
    exact max_eq_left zero_le
  rw [hz] at hz2
  have hlt : (polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2 < X ^ 2 := pow_lt_pow_left₀ hG zero_le two_ne_zero
  rcases le_total ((polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2) (coreArithmeticDef D w c) with hl | hl
  · rw [max_eq_right hl, hp] at hz2
    exact (le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le hz2.le)
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le hz2.ge)).symm
  · rw [max_eq_left hl] at hz2
    exact absurd hz2 hlt.ne

theorem artin_galois_eq_lem_8652 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (s : Bool) :
    polynomial_rings_eq_lem_2 D w (fourCycleEndpoints s c) = polynomial_rings_eq_lem_2 D w c ∧ tensor_liouville_eq_lem D w (fourCycleEndpoints s c) = tensor_liouville_eq_lem D w c := by
  cases s
  · simp [fourCycleEndpoints]
  simp only [fourCycleEndpoints, ↓reduceIte]
  have hA := (artin_galois_eq_lem_10346 w c heq).1
  have hτ : ∀ i, core_arithmetic_prop_lem_170 c i = c (![2, 3, 0, 1] i) := by
    intro i; fin_cases i <;> rfl
  have hτ' : ∀ i, c i = core_arithmetic_prop_lem_170 c (![2, 3, 0, 1] i) := by
    intro i; fin_cases i <;> rfl
  refine ⟨?_, ?_⟩
  · rw [polynomial_rings_eq_lem_2, polynomial_rings_eq_lem_2, hA]
    simp only [mvpoly_poly_coeff_ne_zero_lem, core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [max_comm]
  · rw [tensor_liouville_eq_lem, tensor_liouville_eq_lem, hA]
    congr 1
    apply le_antisymm
    · refine Finset.sup_le fun q _ => ?_
      have : mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) q.1 q.2 = mvpoly_poly_coeff_ne_zero_lem D c (![2, 3, 0, 1] q.1) (![2, 3, 0, 1] q.2) := by
        simp only [mvpoly_poly_coeff_ne_zero_lem, hτ]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
        (Finset.mem_univ (![2, 3, 0, 1] q.1, ![2, 3, 0, 1] q.2))
    · refine Finset.sup_le fun q _ => ?_
      have : mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2 = mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) (![2, 3, 0, 1] q.1) (![2, 3, 0, 1] q.2) := by
        simp only [mvpoly_poly_coeff_ne_zero_lem]; rw [hτ' q.1, hτ' q.2]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) q.1 q.2))
        (Finset.mem_univ (![2, 3, 0, 1] q.1, ![2, 3, 0, 1] q.2))

theorem artin_galois_prop_lem_746 (hC : Choice) (hT : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a)
    (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = lin_indep_exists_lem (algebraMap K F z) i a) (h_step_hyp_47430 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 b ^ 8 ≤ absDef S.polynomial_rings_lt_lem_158 b)
    (hG : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b < X) (s : Bool) (hs : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (fourCycleEndpoints s b))
    (hz2 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (fourCycleEndpoints s b) = X ^ 2) (d : S.Dir)
    (h_step_hyp_35236 : absDef (S.w d) b < matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) b ^ 8) :
    (∀ j, fourCycleEndpoints s b j ≠ 0) ∧ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (fourCycleEndpoints s b) < 1 ∧ absDef S.polynomial_rings_lt_lem_158 (fourCycleEndpoints s b) = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (fourCycleEndpoints s b) ^ 8 ∧
      X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (fourCycleEndpoints s b) ^ 2 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (fourCycleEndpoints s b) ^ 2 ∧
      CombinatoricsGraphNs72 D (S.w d) (S.δ d) (fourCycleEndpoints s b) ∧ IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (fourCycleEndpoints s b) ≤ X ^ 2 ∧
      S.w d (coreArithmeticDef_576 D (S.δ d) (fourCycleEndpoints s b)) ≤ X ∧
      S.w d (fourCycleEndpoints s b 0) = S.w d (fourCycleEndpoints s b 1) ∧
      S.w d (fourCycleEndpoints s b 0 / fourCycleEndpoints s b 1 - 1) < 1 := by
  have h_exists_hyp_20 := artin_galois_prop_lem_1778 hC S a z hz ha i
  rw [← hb] at h_exists_hyp_20
  have coeff_ne_zero_of_val_lem : ∀ j, fourCycleEndpoints s b j ≠ 0 := by
    intro j; cases s
    · simpa [fourCycleEndpoints] using h_exists_hyp_20.ne j
    · fin_cases j <;> simp [fourCycleEndpoints, core_arithmetic_prop_lem_170, h_exists_hyp_20.ne]
  obtain ⟨hem, h_integral_hyp_2⟩ := artin_galois_lt_lem_832 hC hT S a z hz ha i b hb h_step_hyp_47430 s hs d
  have artin_galois_eq_lem_3870 := artin_galois_eq_lem_1576 S.polynomial_rings_lt_lem_158 b h_exists_hyp_20.eq s
  have hne' := artin_galois_eq_lem_8652 D S.polynomial_rings_lt_lem_158 b h_exists_hyp_20.eq s
  have h_step_hyp_432 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 (fourCycleEndpoints s b) ^ 8 ≤ absDef S.polynomial_rings_lt_lem_158 (fourCycleEndpoints s b) := by rwa [artin_galois_eq_lem_3870.1, artin_galois_eq_lem_3870.2]
  have hnb := (artin_galois_eq_lem_6158 S.polynomial_rings_lt_lem_158 (fourCycleEndpoints s b) (coeff_ne_zero_of_val_lem 0) hem h_step_hyp_432).1
  have core_arithmetic_exists_lem_718 := S.small
  push_cast at core_arithmetic_exists_lem_718
  have h_step_hyp_21354 : S.polynomial_rings_lt_lem_158 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, S.polynomial_rings_lt_lem_158.map_mul]
    exact mul_le_one' core_arithmetic_exists_lem_718.le core_arithmetic_exists_lem_718.le
  have hX := artin_galois_eq_lem_6608 D S.polynomial_rings_lt_lem_158 S.δ0 (fourCycleEndpoints s b) X h_step_hyp_21354 (coeff_ne_zero_of_val_lem 0) hnb
    (by rwa [hne'.1, hne'.2]) hz2
  obtain ⟨h_step_hyp_30868, hlt, h_step_hyp_22772⟩ :=
    artin_galois_prop_lem_894 hC hT S a z X hz ha htop i b hb h_step_hyp_47430 s hs d h_step_hyp_35236
  have hpos : 0 < norm_le_lem (S.w d) (fourCycleEndpoints s b) := by
    rw [artin_galois_eq_lem_3748]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem 0))) le_sup_left
  have hlt' : S.w d (fourCycleEndpoints s b 0 ^ 8 - fourCycleEndpoints s b 1 ^ 8) <
      max (S.w d (fourCycleEndpoints s b 0)) (S.w d (fourCycleEndpoints s b 1)) ^ 8 := by
    rw [absDef, IsCoreArithmeticEqPred, div_pow, div_lt_div_iff_of_pos_right (pow_pos hpos 8)] at hlt
    exact hlt
  have h_step_hyp_34496 : S.w d 2 < 1 := (artin_galois_lt_lem_856 S d).1 ▸ core_arithmetic_exists_lem_718
  obtain ⟨matrix_linear_le_lem_662, hA⟩ := artin_galois_lt_lem_396 (S.w d) (fourCycleEndpoints s b) (coeff_ne_zero_of_val_lem 1) h_step_hyp_34496 hlt'
  exact ⟨coeff_ne_zero_of_val_lem, hem, hnb, hX, h_integral_hyp_2, h_step_hyp_30868, h_step_hyp_22772, matrix_linear_le_lem_662, hA⟩

theorem artin_galois_le_lem_1886 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (h : F) (n : ℕ) :
    w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) ≤ w 2 * w h ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul h (h ^ (n + 1))
    push_cast at hm
    have key : δ (h ^ (n + 1 + 1)) - (((n + 1 : ℕ) : F) + 1) * h ^ (n + 1) * δ h =
        (δ (h * h ^ (n + 1)) - h * δ (h ^ (n + 1)) - h ^ (n + 1) * δ h) +
          h * (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) := by
      rw [← pow_succ']
      push_cast
      ring
    rw [key]
    apply Valuation.map_add_le
    · exact hm.trans_eq (by rw [map_pow, pow_succ' (w h) (n + 1)])
    · rw [map_mul]
      calc w h * w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h)
          ≤ w h * (w 2 * w h ^ (n + 1)) := by gcongr
        _ = w 2 * w h ^ (n + 1 + 1) := by rw [pow_succ' (w h) (n + 1)]; exact mul_left_comm _ _ _

theorem artin_galois_le_lem_2036 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (h u : F) :
    w (δ (h ^ 8 * u) - h ^ 8 * δ u - 8 * h ^ 7 * u * δ h) ≤ w 2 * (w h ^ 8 * w u) := by
  have h_dvd_hyp_98 : w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
    have := artin_galois_le_lem_1886 w δ hap h 7
    norm_num at this
    exact this
  have hm := hap.mul (h ^ 8) u
  push_cast at hm
  have key : δ (h ^ 8 * u) - h ^ 8 * δ u - 8 * h ^ 7 * u * δ h =
      (δ (h ^ 8 * u) - h ^ 8 * δ u - u * δ (h ^ 8)) + u * (δ (h ^ 8) - 8 * h ^ 7 * δ h) := by
    ring
  rw [key]
  apply Valuation.map_add_le
  · exact hm.trans_eq (by rw [map_pow])
  · rw [map_mul]
    calc w u * w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w u * (w 2 * w h ^ 8) := by gcongr
      _ = w 2 * (w h ^ 8 * w u) := by rw [mul_left_comm, mul_comm (w u)]

theorem artin_galois_prop_lem_758 {F : Type} [Field F] (h A polynomialRingsDef_188 dA sh coreArithmeticDef_2880 mvpoly_poly_ideal_mem_lem_34 E : F) (hh : h ≠ 0)
    (hu : A ^ 8 - 1 ≠ 0) (h2 : (2 : F) ≠ 0) :
    h ^ 4 * (A ^ 8 - 1) * (polynomialRingsDef_188 / h) *
        (((E + h ^ 8 * mvpoly_poly_ideal_mem_lem_34 + 8 * h ^ 7 * (A ^ 8 - 1) * sh) * polynomialRingsDef_188 -
          sh * (8 * h ^ 7 * (A ^ 8 - 1) * polynomialRingsDef_188 + h ^ 8 * (8 * A ^ 7 * dA))) /
          (h ^ 8 * (A ^ 8 - 1) * h)) / 2 -
      h ^ 4 * (polynomialRingsDef_188 / h) ^ 2 * (A ^ 4 - 1) -
      h ^ 4 * (polynomialRingsDef_188 / h) * A ^ 8 * 4 * ((coreArithmeticDef_2880 * polynomialRingsDef_188 - sh * dA) / (A * h)) =
      h ^ 4 * (polynomialRingsDef_188 / h) ^ 2 * ((mvpoly_poly_ideal_mem_lem_34 / 2 - 4 * A ^ 7 * coreArithmeticDef_2880 - (A ^ 4 - 1)) + E / (2 * h ^ 8)) := by
  field_simp
  ring

theorem artin_galois_le_lem_1530 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (hbe : artinGaloisDef_44 c ≠ 0)
    (hA : w (c 0 / c 1 - 1) < 1) :
    w (coreArithmeticDef_576 D δ c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1) -
        (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      w ((c 1 / c 3) ^ 4 * lam D c ^ 2) *
        max (w (2 * ((c 0 / c 1) ^ 2 - 1))) (max (w 4) (w ((c 0 / c 1) ^ 8 - 1))) := by
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    apply two_ne_zero (α := K)
    apply (algebraMap K F).injective
    rw [map_ofNat, map_zero]
    exact h0
  have hc0 := hc 0
  have hc1 := hc 1
  have hc3 := hc 3
  have hrel := (hR K F w δ hw hap).2 (c 0 / c 1) hA
  have hKA := artin_galois_le_lem_2036 w δ hap (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1)
  have infPlaceFinPlaceDiscrDef : c 1 / c 3 ≠ 0 := div_ne_zero (hc 1) (hc 3)
  have hu0 : (c 0 / c 1) ^ 8 - 1 ≠ 0 := by
    intro h0
    apply hbe
    have h1 : c 0 ^ 8 = c 1 ^ 8 := by
      have := h0
      rw [div_pow, sub_eq_zero, div_eq_one_iff_eq (pow_ne_zero _ (hc 1))] at this
      exact this
    simp [artinGaloisDef_44, h1]
  have h_step_hyp_9888 : artinGaloisDef_44 c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    simp only [artinGaloisDef_44]
    field_simp
  have hla : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    simp only [lam, mvpoly_poly_coeff_ne_zero_lem, Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have h_step_hyp_36800 : D ((c 0 / c 1) ^ 8 - 1) = 8 * (c 0 / c 1) ^ 7 * D (c 0 / c 1) := by
    rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have h_eq_hyp_986 : D ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) =
      8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * D (c 1 / c 3) +
        (c 1 / c 3) ^ 8 * (8 * (c 0 / c 1) ^ 7 * D (c 0 / c 1)) := by
    rw [Derivation.leibniz, h_step_hyp_36800, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    push_cast
    ring
  have h_step_hyp_22772 : coreArithmeticDef_576 D δ c = (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) * lam D c *
      symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) / 2 := by
    rw [coreArithmeticDef_576, ← h_step_hyp_9888]
    generalize symbol D δ (artinGaloisDef_44 c / c 3 ^ 8) (c 1 / c 3) = S
    generalize lam D c = L
    simp only [artinGaloisDef_44]
    field_simp
  have hsym : δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) =
      (δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) - (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) -
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3)) +
      (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) +
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3) := by ring
  have key := artin_galois_prop_lem_758 (c 1 / c 3) (c 0 / c 1) (D (c 1 / c 3)) (D (c 0 / c 1))
    (δ (c 1 / c 3)) (δ (c 0 / c 1)) (δ ((c 0 / c 1) ^ 8 - 1))
    (δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) - (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) -
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3)) infPlaceFinPlaceDiscrDef hu0 h2
  rw [← hsym, ← h_eq_hyp_986, ← hla] at key
  rw [h_step_hyp_22772]
  simp only [symbol] at key ⊢
  rw [key, Valuation.map_mul]
  gcongr
  apply Valuation.map_add_le _ hrel
  rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow]
  have hpos : 0 < w 2 * w (c 1 / c 3) ^ 8 := by
    apply mul_pos
    · exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h2)
    · exact pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr infPlaceFinPlaceDiscrDef)) 8
  rw [div_le_iff₀ hpos]
  calc _ ≤ w 2 * (w (c 1 / c 3) ^ 8 * w ((c 0 / c 1) ^ 8 - 1)) := hKA
    _ = w ((c 0 / c 1) ^ 8 - 1) * (w 2 * w (c 1 / c 3) ^ 8) := by ac_rfl
    _ ≤ _ := by
      gcongr
      exact le_max_of_le_right (le_max_right _ _)

theorem artin_galois_eq_lem_192 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hy : y ≠ 0) : D (x / y) = (y * D x - x * D y) / y ^ 2 := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem artin_galois_eq_lem_7508 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    mvpolyPolyMvpolyDef D c (δ ∘ c) 2 = δ (c 0) * (c 1 * D (c 3) - c 3 * D (c 1)) +
      δ (c 1) * (c 3 * D (c 0) - c 0 * D (c 3)) + δ (c 3) * (c 0 * D (c 1) - c 1 * D (c 0)) := by
  have h0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have h1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have h2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  simp only [mvpolyPolyMvpolyDef, Matrix.det_fin_three, Matrix.of_apply, h0, h1, h2, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

theorem artin_galois_eq_lem_1606 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    4 * symbol D δ (c 0 / c 1) (c 1 / c 3) + polynomial_rings_eq_lem D δ c 2 / (c 0 * c 1 * c 3) =
      4 * ((δ (c 1 / c 3 * c 3) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 0 / c 1) / (c 0 / c 1)) -
        (δ (c 0 / c 1 * c 1) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) / c 0 *
          (D (c 1 / c 3) / (c 1 / c 3))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  rw [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h3, polynomial_rings_eq_lem, artin_galois_eq_lem_7508, symbol,
    artin_galois_eq_lem_192 D _ _ h1, artin_galois_eq_lem_192 D _ _ h3]
  field_simp
  ring

theorem artin_galois_le_lem_3094 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3) + polynomial_rings_eq_lem D δ c 2 / (c 0 * c 1 * c 3)) ≤
      w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  have pos : ∀ j, 0 < w (c j) := fun j => zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc j))
  have e1 := hap.mul (c 0 / c 1) (c 1)
  have e2 := hap.mul (c 1 / c 3) (c 3)
  rw [← map_mul, div_mul_cancel₀ _ h1] at e1
  rw [← map_mul, div_mul_cancel₀ _ h3] at e2
  rw [artin_galois_eq_lem_1606 D δ c hc, map_mul]
  have artin_galois_ne_zero_lem_80 : w 8 = w 4 * w 2 := by rw [← map_mul]; norm_num
  rw [artin_galois_ne_zero_lem_80, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_div₀]
    have : w (δ (c 1 / c 3 * c 3) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / w (c 1) ≤ w 2 :=
      (div_le_iff₀ (pos 1)).mpr (by rw [div_mul_cancel₀ _ h3]; exact e2)
    exact mul_le_mul' this (le_max_right _ _)
  · rw [map_mul, map_div₀]
    have : w (δ (c 0 / c 1 * c 1) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) / w (c 0) ≤ w 2 :=
      (div_le_iff₀ (pos 0)).mpr (by rw [div_mul_cancel₀ _ h1]; exact e1)
    exact mul_le_mul' this (le_max_left _ _)

theorem artin_galois_le_lem_1350 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (hφ : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g)
    (A h : F) (hA : A ≠ 0) (hh : h ≠ 0) :
    w (symbol D δ' A h - symbol D δ A h) ≤ w 2 * max (w (D h / h)) (w (D A / A)) := by
  have h_step_hyp_3576 : w A ≠ 0 := (Valuation.ne_zero_iff w).mpr hA
  have h_step_hyp_18508 : w h ≠ 0 := (Valuation.ne_zero_iff w).mpr hh
  have key : symbol D δ' A h - symbol D δ A h =
      (δ' A - δ A - φ * D A) / A * (D h / h) - (δ' h - δ h - φ * D h) / h * (D A / A) := by
    simp only [symbol]
    field_simp
    ring
  have h_step_hyp_44916 : w ((δ' A - δ A - φ * D A) / A) ≤ w 2 := by
    rw [map_div₀, div_eq_mul_inv]
    calc w (δ' A - δ A - φ * D A) * (w A)⁻¹ ≤ w 2 * w A * (w A)⁻¹ :=
          mul_le_mul_left (hφ A) _
      _ = w 2 := by rw [mul_inv_cancel_right₀ h_step_hyp_3576]
  have h_step_hyp_53952 : w ((δ' h - δ h - φ * D h) / h) ≤ w 2 := by
    rw [map_div₀, div_eq_mul_inv]
    calc w (δ' h - δ h - φ * D h) * (w h)⁻¹ ≤ w 2 * w h * (w h)⁻¹ :=
          mul_le_mul_left (hφ h) _
      _ = w 2 := by rw [mul_inv_cancel_right₀ h_step_hyp_18508]
  rw [key]
  apply Valuation.map_sub_le
  · rw [map_mul]
    exact le_trans (mul_le_mul_left h_step_hyp_44916 _) (mul_le_mul_right (le_max_left _ _) _)
  · rw [map_mul]
    exact le_trans (mul_le_mul_left h_step_hyp_53952 _) (mul_le_mul_right (le_max_right _ _) _)

theorem artin_galois_lt_lem_874 {F : Type} [Field F] (w : Valuation F Γ) (x y z : F) (N : Γ)
    (hx : w x < N) (hy : w y < N) (hz : w z < N) : w (x ^ 8 + y ^ 8 - z ^ 8) < N ^ 8 := by
  have p : ∀ t : F, w t < N → w (t ^ 8) < N ^ 8 := fun t ht => by
    rw [w.map_pow]; exact pow_lt_pow_left₀ ht zero_le (by norm_num)
  exact lt_of_le_of_lt (w.map_sub _ _)
    (max_lt (lt_of_le_of_lt (w.map_add _ _) (max_lt (p x hx) (p y hy))) (p z hz))

theorem artin_galois_eq_lem_8170 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ j, c j ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : IsCoreArithmeticEqPred w c < 1) :
    w (c 3) = norm_le_lem w c ∧ w (c 2) = norm_le_lem w c := by
  have hpos : 0 < norm_le_lem w c := by
    rw [artin_galois_eq_lem_3748]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hc 0))) le_sup_left
  have hm : max (w (c 0)) (w (c 1)) < norm_le_lem w c := by rwa [IsCoreArithmeticEqPred, div_lt_one₀ hpos] at hem
  have h0 : w (c 0) < norm_le_lem w c := lt_of_le_of_lt (le_max_left _ _) hm
  have h1 : w (c 1) < norm_le_lem w c := lt_of_le_of_lt (le_max_right _ _) hm
  have hle : ∀ j, w (c j) ≤ norm_le_lem w c := fun j =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  have h23 : max (w (c 2)) (w (c 3)) = norm_le_lem w c := by
    have e := artin_galois_eq_lem_3748 w c
    rw [← sup_assoc] at e
    rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with hl | hl
    · rw [e]; exact (sup_eq_right.mpr hl).symm
    · exfalso; rw [e, sup_eq_left.mpr hl] at hm; exact lt_irrefl _ hm
  have h3 : w (c 3) = norm_le_lem w c := by
    by_contra coeff_ne_zero_of_val_lem
    have h_eq_hyp_1388 : w (c 3) < norm_le_lem w c := lt_of_le_of_ne (hle 3) coeff_ne_zero_of_val_lem
    have h2 : w (c 2) = norm_le_lem w c := by
      rcases le_total (w (c 2)) (w (c 3)) with hl | hl
      · rw [max_eq_right hl] at h23; exact absurd h23 coeff_ne_zero_of_val_lem
      · rwa [max_eq_left hl] at h23
    have e : c 2 ^ 8 = c 0 ^ 8 + c 3 ^ 8 - c 1 ^ 8 := by linear_combination -heq
    have := artin_galois_lt_lem_874 w (c 0) (c 3) (c 1) _ h0 h_eq_hyp_1388 h1
    rw [← e, w.map_pow, h2] at this
    exact lt_irrefl _ this
  refine ⟨h3, ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  have h_ne_zero_hyp_236 : w (c 2) < norm_le_lem w c := lt_of_le_of_ne (hle 2) coeff_ne_zero_of_val_lem
  have e : c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8 - c 0 ^ 8 := by linear_combination heq
  have := artin_galois_lt_lem_874 w (c 1) (c 2) (c 0) _ h1 h_ne_zero_hyp_236 h0
  rw [← e, w.map_pow, h3] at this
  exact lt_irrefl _ this

theorem artin_galois_eq_lem_180 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : IsCoreArithmeticEqPred w c < 1) (matrix_linear_le_lem_662 : w (c 0) = w (c 1))
    (hpn : suppCoeffSumDef_2 D w c < IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) (hnn : polynomial_rings_eq_lem_2 D w c < tensor_liouville_eq_lem D w c * IsCoreArithmeticEqPred w c ^ 2) :
    w (c 3) = norm_le_lem w c ∧ w (c 2) = norm_le_lem w c ∧ w (mvpoly_poly_coeff_ne_zero_lem D c 1 3) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
  obtain ⟨h3, h2⟩ := artin_galois_eq_lem_8170 w c hc heq hem
  refine ⟨h3, h2, ?_⟩
  have hpos : 0 < norm_le_lem w c := by
    rw [← h3]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hc 3))
  have hM : 0 < w (c 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hc 1))
  obtain ⟨P, hP⟩ : ∃ P, Finset.univ.sup (fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) = P :=
    ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, norm_le_lem w c = N := ⟨_, rfl⟩
  have hn2 : N ^ 2 ≠ 0 := pow_ne_zero 2 (hN ▸ hpos.ne')
  have h_step_hyp_8160 : IsCoreArithmeticEqPred w c * N = w (c 1) := by
    rw [IsCoreArithmeticEqPred, matrix_linear_le_lem_662, max_self, hN, div_mul_cancel₀ _ (hN ▸ hpos.ne')]
  have h_step_hyp_40108 : suppCoeffSumDef_2 D w c * N ^ 2 = w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) := by rw [suppCoeffSumDef_2, hN, div_mul_cancel₀ _ hn2]
  have hnn' : polynomial_rings_eq_lem_2 D w c * N ^ 2 = max (w (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) := by
    rw [polynomial_rings_eq_lem_2, hN, div_mul_cancel₀ _ hn2]
  have h_val_hyp_120 : tensor_liouville_eq_lem D w c * N ^ 2 = P := by rw [tensor_liouville_eq_lem, hP, hN, div_mul_cancel₀ _ hn2]
  rw [hN, h_val_hyp_120]
  rw [hN] at hpos h3 h2
  have hle : w (mvpoly_poly_coeff_ne_zero_lem D c 1 3) ≤ P :=
    hP ▸ Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) (Finset.mem_univ (1, 3))
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have h_lt_hyp_200 : 0 < P := lt_of_le_of_lt zero_le hlt
  have hMN : w (c 1) ≤ N := by
    rw [← h_step_hyp_8160]; exact mul_le_of_le_one_left zero_le hem.le
  have hQ : polynomial_rings_eq_lem_2 D w c * N ^ 2 < P := by
    rw [← h_val_hyp_120]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hnn (pow_pos hpos 2)) ?_
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hem.le)
  have coreArithmeticDef_1294 : w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) < P := lt_of_le_of_lt (hnn' ▸ le_max_left _ _) hQ
  have IsMatrixIffPred2 : w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < P := lt_of_le_of_lt (hnn' ▸ le_max_right _ _) hQ
  have h_step_hyp_28698 : w (c 1) * w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < N * P :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le) (mul_lt_mul_of_pos_left IsMatrixIffPred2 hpos)
  have h_step_hyp_47420 : w (mvpoly_poly_coeff_ne_zero_lem D c 0 3) < P := by
    have e : c 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 3 = c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 + c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
    have h := w.map_add (c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1) (c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 3)
    rw [← e, w.map_mul, w.map_mul, w.map_mul, h3, matrix_linear_le_lem_662] at h
    have linear_recurrence_eq_lem_486 : N * w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) < w (c 1) * P := by
      rw [← h_step_hyp_40108, ← h_step_hyp_8160, ← h_val_hyp_120]
      have := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hpn (pow_pos hpos 2)) hpos
      refine lt_of_lt_of_eq this ?_
      ac_rfl
    have linear_recurrence_eq_lem_500 : w (c 1) * w (mvpoly_poly_coeff_ne_zero_lem D c 1 3) < w (c 1) * P := mul_lt_mul_of_pos_left hlt hM
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h (max_lt linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500)) zero_le
  have matrix_linear_eq_zero_lem_1566 : w (mvpoly_poly_coeff_ne_zero_lem D c 1 2) < P := by
    have e : c 3 * mvpoly_poly_coeff_ne_zero_lem D c 1 2 = c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 - c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
    have h := w.map_sub (c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3) (c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3)
    rw [← e, w.map_mul, w.map_mul, w.map_mul, h3, h2] at h
    exact lt_of_mul_lt_mul_left
      (lt_of_le_of_lt h (max_lt (mul_lt_mul_of_pos_left hlt hpos) h_step_hyp_28698)) zero_le
  have h_step_hyp_56754 : w (mvpoly_poly_coeff_ne_zero_lem D c 0 2) < P := by
    have e : c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 2 = c 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 3 - c 0 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
    have h := w.map_sub (c 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 3) (c 0 * mvpoly_poly_coeff_ne_zero_lem D c 2 3)
    rw [← e, w.map_mul, w.map_mul, w.map_mul, h3, h2, matrix_linear_le_lem_662] at h
    exact lt_of_mul_lt_mul_left
      (lt_of_le_of_lt h (max_lt (mul_lt_mul_of_pos_left h_step_hyp_47420 hpos) h_step_hyp_28698)) zero_le
  have hd : ∀ i, w (mvpoly_poly_coeff_ne_zero_lem D c i i) < P := fun i => by
    simp only [mvpoly_poly_coeff_ne_zero_lem, sub_self, map_zero]; exact h_lt_hyp_200
  have hs : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) < P → w (mvpoly_poly_coeff_ne_zero_lem D c j i) < P := fun i j h => by
    rwa [show mvpoly_poly_coeff_ne_zero_lem D c j i = -mvpoly_poly_coeff_ne_zero_lem D c i j by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring, w.map_neg]
  have core_arithmetic_eq_lem_7230 : ∀ i j : Fin 4, w (mvpoly_poly_coeff_ne_zero_lem D c i j) < P := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hd _ | exact coreArithmeticDef_1294 | exact h_step_hyp_56754 | exact h_step_hyp_47420 | exact matrix_linear_eq_zero_lem_1566 | exact hlt | exact IsMatrixIffPred2
      | exact hs 0 1 coreArithmeticDef_1294 | exact hs 0 2 h_step_hyp_56754 | exact hs 0 3 h_step_hyp_47420 | exact hs 1 2 matrix_linear_eq_zero_lem_1566
      | exact hs 1 3 hlt | exact hs 2 3 IsMatrixIffPred2
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
  rw [hP] at hq
  exact lt_irrefl P (hq ▸ core_arithmetic_eq_lem_7230 q.1 q.2)

theorem artin_galois_eq_lem_7950 {F : Type} [Field F] (h u la A complex_analytic_eq_lem_248 h_step_hyp_51622 h_step_hyp_52356 h_step_hyp_8736 E : F)
    (hh : h ≠ 0) (hu : u ≠ 0) (h2 : (2 : F) ≠ 0) :
    h ^ 4 * u / 2 * (-la) * ((h_step_hyp_51622 * (-h⁻¹ ^ 2 * (la * h)) - h_step_hyp_8736 * (8 * A ^ 7 * complex_analytic_eq_lem_248)) / (u * h⁻¹)) -
        h ^ 4 * u / 2 * la * (((E + h ^ 8 * h_step_hyp_51622 + 8 * h ^ 7 * u * h_step_hyp_52356) * (la * h) -
          h_step_hyp_52356 * (h ^ 8 * (8 * A ^ 7 * complex_analytic_eq_lem_248) + 8 * h ^ 7 * u * (la * h))) / (h ^ 8 * u * h)) =
      h ^ 4 * la * A ^ 7 * complex_analytic_eq_lem_248 * (4 * (h * h_step_hyp_8736 + h⁻¹ * h_step_hyp_52356)) -
        h ^ 4 * la ^ 2 * u * (E / (2 * h ^ 8 * u)) := by
  field_simp
  ring

theorem artin_galois_le_lem_2334 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (h : F) (hh : h ≠ 0) :
    w (h * δ h⁻¹ + h⁻¹ * δ h) ≤ w 2 := by
  have m1 := hap.mul h h⁻¹
  have m0 := hap.mul 1 1
  have hu : w h * w h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hh, map_one]
  rw [hu, mul_one, mul_inv_cancel₀ hh] at m1
  simp only [one_mul, mul_one, map_one] at m0
  simp only [Nat.cast_ofNat] at m0 m1
  have h1 : w (δ 1) ≤ w 2 := by
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at m0
  rw [show h * δ h⁻¹ + h⁻¹ * δ h = δ 1 - (δ 1 - h * δ h⁻¹ - h⁻¹ * δ h) by ring]
  exact (Valuation.map_sub w _ _).trans (max_le h1 m1)

theorem artin_galois_le_lem_3520 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    w (coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c) - coreArithmeticDef_576 D δ c) ≤
      max (w ((c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 8 - 1)))
        (w 8 * w ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1))) := by
  by_cases h2 : (2 : F) = 0
  · have h0 : ∀ b, coreArithmeticDef_576 D δ b = 0 := fun b => by simp [coreArithmeticDef_576, h2]
    rw [h0, h0, sub_self, map_zero]
    exact zero_le
  have hc0 := hc 0
  have hc1 := hc 1
  have hc3 := hc 3
  have h_step_hyp_30908 : artinGaloisDef_44 (core_arithmetic_prop_lem_170 c) = artinGaloisDef_44 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination -heq
  have h_le_hyp_1944 : lam D (core_arithmetic_prop_lem_170 c) = -lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    ring
  by_cases hu : ((c 0 / c 1) ^ 8 - 1) = 0
  · have hbe : artinGaloisDef_44 c = 0 := by
      have e : artinGaloisDef_44 c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
        rw [artinGaloisDef_44]
        field_simp
      rw [e, hu, mul_zero]
    have h0 : ∀ b, artinGaloisDef_44 b = 0 → coreArithmeticDef_576 D δ b = 0 := fun b hb => by simp [coreArithmeticDef_576, hb]
    rw [h0 _ (h_step_hyp_30908 ▸ hbe), h0 _ hbe, sub_self, map_zero]
    exact zero_le
  have infPlaceFinPlaceDiscrDef : (c 1 / c 3) ≠ 0 := div_ne_zero hc1 hc3
  have hbe : artinGaloisDef_44 c / (2 * c 1 ^ 4 * c 3 ^ 4) = (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) / 2 := by
    rw [artinGaloisDef_44]
    field_simp
    try ring
  have h_le_hyp_7734 : artinGaloisDef_44 c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    rw [artinGaloisDef_44]
    field_simp
    try ring
  have h_step_hyp_11106 : artinGaloisDef_44 c / c 1 ^ 8 = ((c 0 / c 1) ^ 8 - 1) := by
    rw [artinGaloisDef_44]
    field_simp
  have e1 : coreArithmeticDef_576 D δ c = (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) / 2 * lam D c *
      symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) := by
    rw [coreArithmeticDef_576, h_le_hyp_7734, ← hbe]
    ring
  have e2 : coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c) =
      (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) / 2 * (-lam D c) *
        symbol D δ ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3)⁻¹ := by
    rw [coreArithmeticDef_576, h_step_hyp_30908, h_le_hyp_1944]
    show artinGaloisDef_44 c * -lam D c * symbol D δ (artinGaloisDef_44 c / c 1 ^ 8) (c 3 / c 1) / (2 * c 3 ^ 4 * c 1 ^ 4) = _
    rw [h_step_hyp_11106, show c 3 / c 1 = (c 1 / c 3)⁻¹ by rw [inv_div], ← hbe]
    ring
  have h_eq_hyp_6942 : D (c 1 / c 3) = lam D c * (c 1 / c 3) := by
    rw [Derivation.leibniz_div]
    simp only [lam, mvpoly_poly_coeff_ne_zero_lem, smul_eq_mul]
    field_simp
    try ring
  have h_step_hyp_13316 : D ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) =
      (c 1 / c 3) ^ 8 * D ((c 0 / c 1) ^ 8 - 1) +
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * D (c 1 / c 3) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
    ring
  have h_step_hyp_36800 : D ((c 0 / c 1) ^ 8 - 1) = 8 * (c 0 / c 1) ^ 7 * D (c 0 / c 1) := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
    ring
  have hKA := artin_galois_le_lem_2036 w δ hap (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1)
  obtain ⟨E, h_step_hyp_46612⟩ : ∃ E, E = δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) -
      (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) -
      8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3) := ⟨_, rfl⟩
  rw [← h_step_hyp_46612] at hKA
  have hδ : δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) = E +
      (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) +
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3) := by
    rw [h_step_hyp_46612]
    ring
  have key := artin_galois_eq_lem_7950 (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1) (lam D c) (c 0 / c 1)
    (D (c 0 / c 1)) (δ ((c 0 / c 1) ^ 8 - 1)) (δ (c 1 / c 3))
    (δ (c 1 / c 3)⁻¹) E infPlaceFinPlaceDiscrDef hu h2
  have hdiff : coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c) - coreArithmeticDef_576 D δ c =
      (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1) *
          (4 * ((c 1 / c 3) * δ (c 1 / c 3)⁻¹ + (c 1 / c 3)⁻¹ * δ (c 1 / c 3))) -
        (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 8 - 1) *
          (E / (2 * (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1))) := by
    rw [e1, e2, ← key]
    simp only [symbol, Derivation.leibniz_inv, h_step_hyp_13316, h_step_hyp_36800, h_eq_hyp_6942, hδ, smul_eq_mul]
    try ring
  have hy := artin_galois_le_lem_2334 w δ hap (c 1 / c 3) infPlaceFinPlaceDiscrDef
  have hE : w (E / (2 * (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1))) ≤ 1 := by
    have IsConvexMeasureExistsPred82 : w (2 * (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) ≠ 0 :=
      (Valuation.ne_zero_iff w).mpr (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 8 infPlaceFinPlaceDiscrDef)) hu)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr IsConvexMeasureExistsPred82)]
    simpa [map_mul, map_pow, mul_assoc] using hKA
  rw [hdiff, max_comm]
  refine (Valuation.map_sub w _ _).trans (max_le_max ?_ ?_)
  · have h4 : w (4 * ((c 1 / c 3) * δ (c 1 / c 3)⁻¹ + (c 1 / c 3)⁻¹ * δ (c 1 / c 3))) ≤ w 8 := by
      rw [map_mul, show (8 : F) = 4 * 2 by norm_num, map_mul]
      exact mul_le_mul_right hy _
    rw [map_mul, mul_comm (w ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1)))]
    exact mul_le_mul_left h4 _
  · rw [map_mul]
    calc _ ≤ w ((c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 8 - 1)) * 1 := mul_le_mul_right hE _
      _ = _ := mul_one _

theorem artin_galois_prop_lem_2718 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h_step_hyp_61424 : X ≠ 0)
    (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c < 1) (hnb : absDef S.polynomial_rings_lt_lem_158 c = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 8)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 2 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 2) (h_integral_hyp_2 : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 c)
    (hG : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c < X) (d : S.Dir) (matrix_linear_le_lem_662 : S.w d (c 0) = S.w d (c 1)) :
    S.polynomial_rings_lt_lem_158 (c 0) = S.polynomial_rings_lt_lem_158 (c 1) ∧ S.polynomial_rings_lt_lem_158 (c 3) = norm_le_lem S.polynomial_rings_lt_lem_158 c ∧ S.polynomial_rings_lt_lem_158 (c 0 / c 1) = 1 ∧
      S.polynomial_rings_lt_lem_158 (c 0 / c 1 - 1) = 1 ∧ S.polynomial_rings_lt_lem_158 ((c 1 / c 3) ^ 4 * lam D c ^ 2) = X ∧
      S.polynomial_rings_lt_lem_158 (D (c 0 / c 1)) < S.polynomial_rings_lt_lem_158 (lam D c) ∧
      S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 c 2 / (c 0 * c 1 * c 3)) < S.polynomial_rings_lt_lem_158 (lam D c) := by
  have h_step_hyp_11710 : ∀ j, S.polynomial_rings_lt_lem_158 (c j) ≠ 0 := fun j => (Valuation.ne_zero_iff _).mpr (hc j)
  have h_step_hyp_50438 : S.polynomial_rings_lt_lem_158 (c 0) = S.polynomial_rings_lt_lem_158 (c 1) := by
    refine artin_galois_eq_lem_456 (h_step_hyp_11710 0) (h_step_hyp_11710 1) ?_ ?_
    · rw [← S.size d (c 0), ← S.size d (c 1), matrix_linear_le_lem_662]
    · rw [S.prop_fld_810, S.prop_fld_810]
  have hr : suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ∧
      mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2 < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c := by
    have h := h_integral_hyp_2
    unfold CombinatoricsGraphNs72 at h
    simpa only [hem, ↓reduceIte] using h
  have hnn : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 2 := by
    by_contra hle
    rw [not_lt] at hle
    have h1 := mul_le_mul_left hle (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c)
    have e : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 2 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c := by
      rw [sq]; ac_rfl
    rw [hX, e] at hG
    exact absurd (lt_of_lt_of_le hG h1) (lt_irrefl _)
  obtain ⟨h3, -, matrix_linear_eq_lem_8968⟩ := artin_galois_eq_lem_180 D S.polynomial_rings_lt_lem_158 c hc heq hem h_step_hyp_50438 hr.1 hnn
  have hN : norm_le_lem S.polynomial_rings_lt_lem_158 c ≠ 0 := h3 ▸ h_step_hyp_11710 3
  have hM : S.polynomial_rings_lt_lem_158 (c 1) ≠ 0 := h_step_hyp_11710 1
  have h_step_hyp_54680 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c = S.polynomial_rings_lt_lem_158 (c 1) / norm_le_lem S.polynomial_rings_lt_lem_158 c := by rw [IsCoreArithmeticEqPred, h_step_hyp_50438, max_self]
  have hA1 : S.polynomial_rings_lt_lem_158 (c 0 / c 1) = 1 := by rw [map_div₀, h_step_hyp_50438, div_self hM]
  have hbe : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) = S.polynomial_rings_lt_lem_158 (c 1) ^ 8 := by
    have h := hnb
    rw [absDef, h_step_hyp_54680, div_pow] at h
    exact (div_left_inj' (pow_ne_zero 8 hN)).mp h
  have h_step_hyp_51472 : S.polynomial_rings_lt_lem_158 ((c 0 / c 1) ^ 8 - 1) = 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = artinGaloisDef_44 c / c 1 ^ 8 := by
      simp only [artinGaloisDef_44]
      field_simp [hc 1]
    rw [e, map_div₀, hbe, map_pow, div_self (pow_ne_zero 8 hM)]
  have h_step_hyp_18100 : S.polynomial_rings_lt_lem_158 (c 0 / c 1 - 1) = 1 := by
    set A := c 0 / c 1 with h_step_hyp_60346
    have hle : S.polynomial_rings_lt_lem_158 (A - 1) ≤ 1 :=
      (S.polynomial_rings_lt_lem_158.map_sub _ _).trans (by rw [hA1, map_one, max_self])
    refine le_antisymm hle (not_lt.mp fun hlt => ?_)
    have hk : ∀ k : ℕ, S.polynomial_rings_lt_lem_158 (A ^ k + 1) ≤ 1 := fun k =>
      (S.polynomial_rings_lt_lem_158.map_add _ _).trans (by rw [map_pow, hA1, one_pow, map_one, max_self])
    have hQ : S.polynomial_rings_lt_lem_158 ((A ^ 1 + 1) * (A ^ 2 + 1) * (A ^ 4 + 1)) ≤ 1 := by
      rw [map_mul, map_mul]
      exact mul_le_one' (mul_le_one' (hk 1) (hk 2)) (hk 4)
    have e : A ^ 8 - 1 = (A - 1) * ((A ^ 1 + 1) * (A ^ 2 + 1) * (A ^ 4 + 1)) := by ring
    have h_dvd_hyp_98 : S.polynomial_rings_lt_lem_158 (A ^ 8 - 1) < 1 := by
      rw [e, map_mul]
      have h2 := mul_le_mul_right hQ (S.polynomial_rings_lt_lem_158 (A - 1))
      rw [mul_one] at h2
      exact lt_of_le_of_lt h2 hlt
    rw [h_step_hyp_51472] at h_dvd_hyp_98
    exact lt_irrefl _ h_dvd_hyp_98
  have h_ne_zero_hyp_1534 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 3 1) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 := by
    rw [show mvpoly_poly_coeff_ne_zero_lem D c 3 1 = -mvpoly_poly_coeff_ne_zero_lem D c 1 3 by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring, Valuation.map_neg, matrix_linear_eq_lem_8968]
  have hla : S.polynomial_rings_lt_lem_158 (lam D c) =
      tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 / (S.polynomial_rings_lt_lem_158 (c 1) * norm_le_lem S.polynomial_rings_lt_lem_158 c) := by
    rw [lam, map_div₀, map_mul, h_ne_zero_hyp_1534, h3]
  have hD : D (c 0 / c 1) = -mvpoly_poly_coeff_ne_zero_lem D c 0 1 / c 1 ^ 2 := by
    rw [Derivation.leibniz_div]
    simp only [mvpoly_poly_coeff_ne_zero_lem, smul_eq_mul]
    field_simp [hc 1]
    ring
  refine ⟨h_step_hyp_50438, h3, hA1, h_step_hyp_18100, ?_, ?_, ?_⟩
  · rw [map_mul, map_pow, map_pow, map_div₀, hla, h3, hX, h_step_hyp_54680]
    field_simp
  · have e1 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) = suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 := by
      rw [suppCoeffSumDef_2, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hpos : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 / S.polynomial_rings_lt_lem_158 (c 1) ^ 2 :=
      zero_lt_iff.mpr (div_ne_zero (pow_ne_zero 2 hN) (pow_ne_zero 2 hM))
    rw [hD, map_div₀, Valuation.map_neg, map_pow, e1, hla]
    calc suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 / S.polynomial_rings_lt_lem_158 (c 1) ^ 2
        = suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c * (norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 / S.polynomial_rings_lt_lem_158 (c 1) ^ 2) := mul_div_assoc _ _ _
      _ < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * (norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 / S.polynomial_rings_lt_lem_158 (c 1) ^ 2) :=
          mul_lt_mul_of_pos_right hr.1 hpos
      _ = _ := by
          rw [h_step_hyp_54680]
          field_simp
  · have e1 : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 c 2) = mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 := by
      rw [mvpolyPolySumDef_62, div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
    have hpos : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 / (S.polynomial_rings_lt_lem_158 (c 1) * S.polynomial_rings_lt_lem_158 (c 1) * norm_le_lem S.polynomial_rings_lt_lem_158 c) :=
      zero_lt_iff.mpr (div_ne_zero (pow_ne_zero 3 hN) (mul_ne_zero (mul_ne_zero hM hM) hN))
    rw [map_div₀, map_mul, map_mul, e1, h_step_hyp_50438, h3, hla]
    calc mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 / (S.polynomial_rings_lt_lem_158 (c 1) * S.polynomial_rings_lt_lem_158 (c 1) * norm_le_lem S.polynomial_rings_lt_lem_158 c)
        = mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2 *
            (norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 / (S.polynomial_rings_lt_lem_158 (c 1) * S.polynomial_rings_lt_lem_158 (c 1) * norm_le_lem S.polynomial_rings_lt_lem_158 c)) := mul_div_assoc _ _ _
      _ < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c *
            (norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 / (S.polynomial_rings_lt_lem_158 (c 1) * S.polynomial_rings_lt_lem_158 (c 1) * norm_le_lem S.polynomial_rings_lt_lem_158 c)) :=
          mul_lt_mul_of_pos_right hr.2 hpos
      _ = _ := by
          rw [h_step_hyp_54680]
          field_simp

theorem artin_galois_eq_lem_840 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
  have h1 := hc 1
  have h3 := hc 3
  rw [lam, mvpoly_poly_coeff_ne_zero_lem, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem artin_galois_lt_lem_592 {x y : Γ} (hx : x ≠ 0) (ho : IsPolynomialRingsIffPred48 x = IsPolynomialRingsIffPred48 y) (h : x < y) :
    matrixLinearDef_900 x < matrixLinearDef_900 y := by
  have hy : y ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  rcases lt_trichotomy (matrixLinearDef_900 x) (matrixLinearDef_900 y) with h1 | h1 | h1
  · exact h1
  · exact absurd (artin_galois_eq_lem_456 hx hy h1 ho) h.ne
  · exact absurd h (not_lt.mpr (abs_lt_lem_510 (x := y) (y := x) hx (Or.inr h1)).le)

theorem artin_galois_lt_lem_702 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (d : S.Dir)
    (h_ne_zero_hyp_586 : lam D c ≠ 0) (hA1 : S.polynomial_rings_lt_lem_158 (c 0 / c 1) = 1)
    (hDA : S.polynomial_rings_lt_lem_158 (D (c 0 / c 1)) < S.polynomial_rings_lt_lem_158 (lam D c))
    (hmi : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 c 2 / (c 0 * c 1 * c 3)) < S.polynomial_rings_lt_lem_158 (lam D c)) :
    S.polynomial_rings_lt_lem_158 (4 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) < S.polynomial_rings_lt_lem_158 (lam D c) := by
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 < 1 := (artin_galois_lt_lem_856 S d).2
  have h_step_hyp_21354 : S.polynomial_rings_lt_lem_158 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, S.polynomial_rings_lt_lem_158.map_mul]
    exact mul_le_one' core_arithmetic_exists_lem_718.le core_arithmetic_exists_lem_718.le
  have h_step_hyp_35968 : S.polynomial_rings_lt_lem_158 8 = S.polynomial_rings_lt_lem_158 4 * S.polynomial_rings_lt_lem_158 2 := by
    rw [← S.polynomial_rings_lt_lem_158.map_mul]; norm_num
  have h_lt_hyp_962 : S.polynomial_rings_lt_lem_158 8 < 1 := by
    rw [h_step_hyp_35968]; exact lt_of_le_of_lt (mul_le_mul_left h_step_hyp_21354 _) (by rw [one_mul]; exact core_arithmetic_exists_lem_718)
  have h_step_hyp_28838 : S.polynomial_rings_lt_lem_158 (lam D c) ≠ 0 := (Valuation.ne_zero_iff _).mpr h_ne_zero_hyp_586
  have h_ne_zero_hyp_666 : c 0 / c 1 ≠ 0 := div_ne_zero (hc 0) (hc 1)
  have h_step_hyp_39132 : c 1 / c 3 ≠ 0 := div_ne_zero (hc 1) (hc 3)
  have hmax : max (S.polynomial_rings_lt_lem_158 (D (c 1 / c 3) / (c 1 / c 3))) (S.polynomial_rings_lt_lem_158 (D (c 0 / c 1) / (c 0 / c 1))) =
      S.polynomial_rings_lt_lem_158 (lam D c) := by
    rw [artin_galois_eq_lem_840 D c hc, S.polynomial_rings_lt_lem_158.map_div (D (c 0 / c 1)), hA1, div_one]
    exact max_eq_left hDA.le
  have h_step_hyp_47216 : S.polynomial_rings_lt_lem_158 8 * S.polynomial_rings_lt_lem_158 (lam D c) < S.polynomial_rings_lt_lem_158 (lam D c) := by
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr h_step_hyp_28838) h_lt_hyp_962
  have hKC := artin_galois_le_lem_3094 D S.polynomial_rings_lt_lem_158 S.δ0 S.matrix_linear_eq_lem_1908 c hc
  rw [hmax] at hKC
  obtain ⟨φ, hφ⟩ := S.compat d
  have h_le_hyp_6564 := artin_galois_le_lem_1350 D S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ
    (by intro g; have := hφ g; push_cast at this; exact this) (c 0 / c 1) (c 1 / c 3) h_ne_zero_hyp_666 h_step_hyp_39132
  rw [hmax] at h_le_hyp_6564
  have hsplit : 4 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) =
      (4 * symbol D S.δ0 (c 0 / c 1) (c 1 / c 3) + polynomial_rings_eq_lem D S.δ0 c 2 / (c 0 * c 1 * c 3)) -
        polynomial_rings_eq_lem D S.δ0 c 2 / (c 0 * c 1 * c 3) +
        4 * (symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
          symbol D S.δ0 (c 0 / c 1) (c 1 / c 3)) := by
    ring
  have h3 : S.polynomial_rings_lt_lem_158 (4 * (symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
      symbol D S.δ0 (c 0 / c 1) (c 1 / c 3))) ≤ S.polynomial_rings_lt_lem_158 8 * S.polynomial_rings_lt_lem_158 (lam D c) := by
    rw [S.polynomial_rings_lt_lem_158.map_mul, h_step_hyp_35968, mul_assoc]
    exact mul_le_mul_right h_le_hyp_6564 _
  rw [hsplit]
  refine lt_of_le_of_lt (S.polynomial_rings_lt_lem_158.map_add _ _) (max_lt ?_ (h3.trans_lt h_step_hyp_47216))
  exact lt_of_le_of_lt (S.polynomial_rings_lt_lem_158.map_sub _ _) (max_lt (hKC.trans_lt h_step_hyp_47216) hmi)


theorem artin_galois_prop_lem_514 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h_step_hyp_61424 : X ≠ 0) (h_le_hyp_14208 : IsPolynomialRingsIffPred48 X = 0)
    (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c < 1) (hnb : absDef S.polynomial_rings_lt_lem_158 c = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 8)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 2 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 2) (h_integral_hyp_2 : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 c)
    (hG : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c < X) (d : S.Dir) (matrix_linear_le_lem_662 : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
      symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) < X := by
  obtain ⟨-, -, hA1, -, hX', hDA, hmi⟩ :=
    artin_galois_prop_lem_2718 S c X hc heq h_step_hyp_61424 hem hnb hX h_integral_hyp_2 hG d matrix_linear_le_lem_662
  have h_ne_zero_hyp_586 : lam D c ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero, map_zero] at hX'
    exact h_step_hyp_61424 hX'.symm
  have h_norm_lt_hyp_26 := artin_galois_lt_lem_702 S c hc d h_ne_zero_hyp_586 hA1 hDA hmi
  have hB : S.polynomial_rings_lt_lem_158 ((c 1 / c 3) ^ 4 * lam D c) ≠ 0 := (Valuation.ne_zero_iff _).mpr
    (mul_ne_zero (pow_ne_zero _ (div_ne_zero (hc 1) (hc 3))) h_ne_zero_hyp_586)
  have h_step_hyp_4904 : S.polynomial_rings_lt_lem_158 ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
      symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) < X := by
    have mvpoly_poly_submodule_exists_lem_6 : S.polynomial_rings_lt_lem_158 ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
        symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) = S.polynomial_rings_lt_lem_158 ((c 1 / c 3) ^ 4 * lam D c) *
          S.polynomial_rings_lt_lem_158 (4 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) := by
      simp only [S.polynomial_rings_lt_lem_158.map_mul, S.polynomial_rings_lt_lem_158.map_pow, hA1, one_pow, mul_one]
      ac_rfl
    have hXs : X = S.polynomial_rings_lt_lem_158 ((c 1 / c 3) ^ 4 * lam D c) * S.polynomial_rings_lt_lem_158 (lam D c) := by
      rw [← hX', ← S.polynomial_rings_lt_lem_158.map_mul]; ring_nf
    rw [mvpoly_poly_submodule_exists_lem_6, hXs]
    exact mul_lt_mul_of_pos_left h_norm_lt_hyp_26 (zero_lt_iff.mpr hB)
  rcases eq_or_ne ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
      symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) 0 with h0 | h0
  · rw [h0, map_zero]; exact zero_lt_iff.mpr h_step_hyp_61424
  have coeff_ne_zero_of_val_lem := (Valuation.ne_zero_iff S.polynomial_rings_lt_lem_158).mpr h0
  have hlg := artin_galois_lt_lem_592 coeff_ne_zero_of_val_lem (by rw [S.prop_fld_810, h_le_hyp_14208]) h_step_hyp_4904
  rw [← S.size d] at hlg
  exact abs_lt_lem_510 h_step_hyp_61424 (Or.inr hlg)

theorem artin_galois_eq_lem_9160 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    IsArtinGaloisNeZeroPred38 D c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1) =
      (c 1 / c 3) ^ 4 * (2 * (lam D c ^ 2 * ((c 0 / c 1 + 1) *
          (2 * (c 0 / c 1) ^ 2 + c 0 / c 1 + 1))) +
        2 * (lam D c * (c 0 / c 1 + 1) ^ 3 * D (c 0 / c 1)) +
        (c 0 / c 1 + 1) ^ 2 * D (c 0 / c 1) ^ 2) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  rw [Derivation.leibniz_div]
  simp only [IsArtinGaloisNeZeroPred38, lam, mvpoly_poly_coeff_ne_zero_lem, map_add, smul_eq_mul]
  field_simp
  ring

theorem artin_galois_lt_lem_246 {x X : Γ} (hx : x ≠ 0) (h_step_hyp_61424 : X ≠ 0) (ho : IsPolynomialRingsIffPred48 x = IsPolynomialRingsIffPred48 X)
    (h : x < X) : matrixLinearDef_900 x < matrixLinearDef_900 X := by
  rcases lt_trichotomy (matrixLinearDef_900 x) (matrixLinearDef_900 X) with hl | hl | hl
  · exact hl
  · exact absurd (artin_galois_eq_lem_456 hx h_step_hyp_61424 hl ho) h.ne
  · exact absurd (abs_lt_lem_510 hx (Or.inr hl)) (not_lt.mpr h.le)


theorem artin_galois_prop_lem_1712 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h_step_hyp_61424 : X ≠ 0) (h_le_hyp_14208 : IsPolynomialRingsIffPred48 X = 0)
    (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c < 1) (hnb : absDef S.polynomial_rings_lt_lem_158 c = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 8)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 2 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 2) (h_integral_hyp_2 : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 c)
    (hG : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c < X) (d : S.Dir) (matrix_linear_le_lem_662 : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d (IsArtinGaloisNeZeroPred38 D c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1)) < X ∧
      S.w d (IsArtinGaloisNeZeroPred38 D c) = S.w d ((c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1)) := by
  have key := artin_galois_eq_lem_9160 D c hc
  obtain ⟨-, -, hA1, h_measurable_hyp_14, hX', hDA, -⟩ :=
    artin_galois_prop_lem_2718 S c X hc heq h_step_hyp_61424 hem hnb hX h_integral_hyp_2 hG d matrix_linear_le_lem_662
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero (hc 1) (hc 3)
  set A := c 0 / c 1 with h_step_hyp_60346
  set h := c 1 / c 3 with h_step_hyp_46598
  set la := lam D c with h_step_hyp_39442
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 < 1 := (artin_galois_lt_lem_856 S d).2
  have step : ∀ x : F, S.polynomial_rings_lt_lem_158 x = 1 → S.polynomial_rings_lt_lem_158 (x + 2) = 1 := fun x hx => by
    rw [S.polynomial_rings_lt_lem_158.map_add_eq_of_lt_left (hx ▸ core_arithmetic_exists_lem_718)]; exact hx
  have e1 : S.polynomial_rings_lt_lem_158 (A + 1) = 1 := by
    have := step _ h_measurable_hyp_14; rwa [show A - 1 + 2 = A + 1 by ring] at this
  have e2 : S.polynomial_rings_lt_lem_158 (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, S.polynomial_rings_lt_lem_158.map_mul, h_measurable_hyp_14, e1, one_mul]
  have matrix_linear_eq_lem_9940 : S.polynomial_rings_lt_lem_158 (A ^ 4 - 1) = 1 := by
    have := step _ e2
    rw [show A ^ 2 - 1 + 2 = A ^ 2 + 1 by ring] at this
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, S.polynomial_rings_lt_lem_158.map_mul, e2, this, one_mul]
  have prop_fld_1538 : S.polynomial_rings_lt_lem_158 (h ^ 4 * la ^ 2 * (A ^ 4 - 1)) = X := by
    rw [S.polynomial_rings_lt_lem_158.map_mul, hX', matrix_linear_eq_lem_9940, mul_one]
  have hu : 0 < S.polynomial_rings_lt_lem_158 la := lt_of_le_of_lt zero_le hDA
  have hH : 0 < S.polynomial_rings_lt_lem_158 (h ^ 4) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 4 hh))
  have hA2 : S.polynomial_rings_lt_lem_158 (2 * A ^ 2 + A + 1) ≤ 1 := by
    refine (S.polynomial_rings_lt_lem_158.map_add _ _).trans (max_le ((S.polynomial_rings_lt_lem_158.map_add _ _).trans (max_le ?_ ?_))
      S.polynomial_rings_lt_lem_158.map_one.le)
    · rw [S.polynomial_rings_lt_lem_158.map_mul, S.polynomial_rings_lt_lem_158.map_pow, hA1, one_pow, mul_one]; exact core_arithmetic_exists_lem_718.le
    · exact hA1.le
  have hu2 : S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 la ^ 2 < S.polynomial_rings_lt_lem_158 la ^ 2 := mul_lt_of_lt_one_left (pow_pos hu 2) core_arithmetic_exists_lem_718
  have hS : S.polynomial_rings_lt_lem_158 (2 * (la ^ 2 * ((A + 1) * (2 * A ^ 2 + A + 1))) +
      2 * (la * (A + 1) ^ 3 * D A) + (A + 1) ^ 2 * D A ^ 2) < S.polynomial_rings_lt_lem_158 la ^ 2 := by
    refine S.polynomial_rings_lt_lem_158.map_add_lt (S.polynomial_rings_lt_lem_158.map_add_lt ?_ ?_) ?_
    · rw [S.polynomial_rings_lt_lem_158.map_mul, S.polynomial_rings_lt_lem_158.map_mul, S.polynomial_rings_lt_lem_158.map_pow, S.polynomial_rings_lt_lem_158.map_mul, e1, one_mul]
      exact lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_right' hA2) _) hu2
    · rw [S.polynomial_rings_lt_lem_158.map_mul, S.polynomial_rings_lt_lem_158.map_mul, S.polynomial_rings_lt_lem_158.map_mul, S.polynomial_rings_lt_lem_158.map_pow, e1, one_pow, mul_one]
      refine lt_of_le_of_lt (mul_le_mul_right (mul_le_mul_right hDA.le _) _) ?_
      rw [← pow_two]; exact hu2
    · rw [S.polynomial_rings_lt_lem_158.map_mul, S.polynomial_rings_lt_lem_158.map_pow, S.polynomial_rings_lt_lem_158.map_pow, e1, one_pow, one_mul]
      exact pow_lt_pow_left₀ hDA zero_le (by norm_num)
  have he0 : S.polynomial_rings_lt_lem_158 (IsArtinGaloisNeZeroPred38 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1)) < X := by
    rw [key, ← hX', S.polynomial_rings_lt_lem_158.map_mul, S.polynomial_rings_lt_lem_158.map_mul (h ^ 4)]
    exact mul_lt_mul_of_pos_left (hS.trans_eq (S.polynomial_rings_lt_lem_158.map_pow la 2).symm) hH
  have h_eq_hyp_9530 : h ^ 4 * la ^ 2 * (A ^ 4 - 1) ≠ 0 := fun h0 => h_step_hyp_61424 (by rw [← prop_fld_1538, h0, map_zero])
  have h_step_hyp_54706 : IsArtinGaloisNeZeroPred38 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1) = 0 ∨
      matrixLinearDef_900 (S.w d (IsArtinGaloisNeZeroPred38 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1))) < matrixLinearDef_900 X := by
    by_cases he : IsArtinGaloisNeZeroPred38 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1) = 0
    · exact Or.inl he
    right
    rw [S.size]
    exact artin_galois_lt_lem_246 ((Valuation.ne_zero_iff _).mpr he) h_step_hyp_61424 (by rw [S.prop_fld_810, h_le_hyp_14208]) he0
  have h_lt_hyp_516 : S.w d (IsArtinGaloisNeZeroPred38 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1)) < X := by
    apply abs_lt_lem_510 h_step_hyp_61424
    rcases h_step_hyp_54706 with he | he
    · left; rw [he, map_zero]
    · exact Or.inr he
  refine ⟨h_lt_hyp_516, ?_⟩
  have h_eq_hyp_4868 : S.w d (IsArtinGaloisNeZeroPred38 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1)) <
      S.w d (h ^ 4 * la ^ 2 * (A ^ 4 - 1)) := by
    apply abs_lt_lem_510 ((Valuation.ne_zero_iff _).mpr h_eq_hyp_9530)
    rcases h_step_hyp_54706 with he | he
    · left; rw [he, map_zero]
    · right; rw [S.size d (h ^ 4 * la ^ 2 * (A ^ 4 - 1)), prop_fld_1538]; exact he
  rw [show IsArtinGaloisNeZeroPred38 D c = h ^ 4 * la ^ 2 * (A ^ 4 - 1) + (IsArtinGaloisNeZeroPred38 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1))
    by ring]
  exact (S.w d).map_add_eq_of_lt_left h_eq_hyp_4868

theorem artin_galois_lt_lem_502 {x : Γ} (hx : x ≠ 0) (ho : IsPolynomialRingsIffPred48 x = 0) (h1 : x < 1) :
    matrixLinearDef_900 x < 0 := by
  have val_fld_1682 : matrixLinearDef_900 (1 : Γ) = 0 := by
    have := artin_galois_eq_lem_8214 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at this; linarith
  have h_le_hyp_1830 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
    have := artin_galois_eq_lem_9298 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at this; omega
  have hle := artin_galois_ne_zero_lem_156 hx h1.le
  rw [val_fld_1682] at hle
  rcases hle.lt_or_eq with h | h
  · exact h
  · exact absurd (artin_galois_eq_lem_456 hx one_ne_zero (by rw [h, val_fld_1682]) (by rw [ho, h_le_hyp_1830]))
      h1.ne

theorem artin_galois_eq_zero_lem_790 : matrixLinearDef_900 (1 : Γ) = 0 := by
  have := artin_galois_eq_lem_8214 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
  rw [one_mul] at this; linarith

theorem artin_galois_prop_lem_1526 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h_step_hyp_61424 : X ≠ 0) (h_le_hyp_14208 : IsPolynomialRingsIffPred48 X = 0)
    (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c < 1) (hnb : absDef S.polynomial_rings_lt_lem_158 c = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 8)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 2 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 2) (h_integral_hyp_2 : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 c)
    (hG : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c < X) (d : S.Dir) (matrix_linear_le_lem_662 : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d ((c 1 / c 3) ^ 4 * lam D c ^ 2) *
        max (S.w d (2 * ((c 0 / c 1) ^ 2 - 1)))
          (max (S.w d 4) (S.w d ((c 0 / c 1) ^ 8 - 1))) <
      max X (S.w d (IsArtinGaloisNeZeroPred38 D c)) := by
  obtain ⟨-, -, -, hA1, hP, -, -⟩ :=
    artin_galois_prop_lem_2718 S c X hc heq h_step_hyp_61424 hem hnb hX h_integral_hyp_2 hG d matrix_linear_le_lem_662
  have hI := (artin_galois_prop_lem_1712 S c X hc heq h_step_hyp_61424 h_le_hyp_14208 hem hnb hX h_integral_hyp_2 hG d matrix_linear_le_lem_662 hA).2
  obtain ⟨h_step_hyp_43548, h_le_hyp_11598⟩ := artin_galois_lt_lem_856 S d
  set A := c 0 / c 1 with h_step_hyp_60346
  set Q := (c 1 / c 3) ^ 4 * lam D c ^ 2 with hQ
  have hne2 : S.polynomial_rings_lt_lem_158 (2 : F) ≠ 0 := by
    intro h; rw [h] at h_le_hyp_11598
    have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
      have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
      rw [this]; exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
    exact h_ne_zero_hyp_556 ((Valuation.zero_iff _).mp h)
  have h_step_hyp_5014 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) < 0 := artin_galois_lt_lem_502 hne2 (S.prop_fld_810 2) h_le_hyp_11598
  have has_deriv_eq_lem_62 : S.w d (2 : F) ≠ 0 := by rw [h_step_hyp_43548]; exact hne2
  have matrix_linear_le_lem_250 : ∀ g : F, S.w d g ≠ 0 → matrixLinearDef_900 (S.w d g) = 0 → S.w d (g + 2) = S.w d g := by
    intro g hg hl
    apply Valuation.map_add_eq_of_lt_left
    exact abs_lt_lem_510 hg (Or.inr (by rw [h_step_hyp_43548, hl]; exact h_step_hyp_5014))
  have hu0 : S.w d (A - 1) ≠ 0 := by
    intro h
    have : A - 1 = 0 := (Valuation.zero_iff _).mp h
    rw [this, map_zero] at hA1; exact zero_ne_one hA1
  have hul : matrixLinearDef_900 (S.w d (A - 1)) = 0 := by
    rw [S.size d, hA1]; exact artin_galois_eq_zero_lem_790
  set u := S.w d (A - 1) with hu
  have h_step_hyp_28922 : S.w d (A + 1) = u := by
    rw [show A + 1 = (A - 1) + 2 by ring]; exact matrix_linear_le_lem_250 _ hu0 hul
  have h_step_hyp_27936 : S.w d (A ^ 2 - 1) = u ^ 2 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, map_mul, h_step_hyp_28922, sq]
  have h_le_hyp_12772 : u ^ 2 ≠ 0 := pow_ne_zero _ hu0
  have h_step_hyp_8920 : matrixLinearDef_900 (u ^ 2) = 0 := by
    rw [sq, artin_galois_eq_lem_8214 hu0 hu0, hul]; simp
  have h_step_hyp_61376 : S.w d (A ^ 2 + 1) = u ^ 2 := by
    rw [show A ^ 2 + 1 = (A ^ 2 - 1) + 2 by ring, matrix_linear_le_lem_250 _ (by rw [h_step_hyp_27936]; exact h_le_hyp_12772)
      (by rw [h_step_hyp_27936]; exact h_step_hyp_8920), h_step_hyp_27936]
  have h_step_hyp_724 : S.w d (A ^ 4 - 1) = u ^ 2 * u ^ 2 := by
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, map_mul, h_step_hyp_27936, h_step_hyp_61376]
  set v := S.w d (A ^ 4 - 1) with core_arithmetic_eq_lem_15176
  have abs_sum_le_lem_246 : v ≠ 0 := by rw [h_step_hyp_724]; exact mul_ne_zero h_le_hyp_12772 h_le_hyp_12772
  have h_step_hyp_914 : matrixLinearDef_900 v = 0 := by rw [h_step_hyp_724, artin_galois_eq_lem_8214 h_le_hyp_12772 h_le_hyp_12772, h_step_hyp_8920]; simp
  have hv1 : v < 1 := by
    rw [h_step_hyp_724]
    have hu1 : u < 1 := hA
    have h_lt_hyp_954 : u ^ 2 < 1 := pow_lt_one₀ zero_le hu1 two_ne_zero
    calc u ^ 2 * u ^ 2 ≤ 1 * u ^ 2 := mul_le_mul_of_nonneg_right h_lt_hyp_954.le zero_le
      _ = u ^ 2 := one_mul _
      _ < 1 := h_lt_hyp_954
  have h_step_hyp_39676 : S.w d (A ^ 4 + 1) = v := by
    rw [show A ^ 4 + 1 = (A ^ 4 - 1) + 2 by ring]; exact matrix_linear_le_lem_250 _ abs_sum_le_lem_246 h_step_hyp_914
  have h_step_hyp_51472 : S.w d (A ^ 8 - 1) = v * v := by
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, map_mul, h_step_hyp_39676]
  have h_ne_zero_hyp_604 : Q ≠ 0 := by
    intro h; rw [h, map_zero] at hP; exact h_step_hyp_61424 hP.symm
  have h_eq_hyp_4996 : S.w d Q ≠ 0 := (Valuation.ne_zero_iff _).mpr h_ne_zero_hyp_604
  have hPl : matrixLinearDef_900 (S.w d Q) = matrixLinearDef_900 X := by rw [S.size d, hP]
  have hT : S.w d (IsArtinGaloisNeZeroPred38 D c) = S.w d Q * v := by rw [hI, map_mul]
  have h1 : S.w d Q * S.w d (2 * (A ^ 2 - 1)) < max X (S.w d (IsArtinGaloisNeZeroPred38 D c)) := by
    refine lt_max_of_lt_left (abs_lt_lem_510 h_step_hyp_61424 (Or.inr ?_))
    rw [map_mul (S.w d) 2 (A ^ 2 - 1), h_step_hyp_27936, artin_galois_eq_lem_8214 h_eq_hyp_4996 (mul_ne_zero has_deriv_eq_lem_62 h_le_hyp_12772),
      artin_galois_eq_lem_8214 has_deriv_eq_lem_62 h_le_hyp_12772, hPl, h_step_hyp_8920, h_step_hyp_43548]
    linarith
  have h2 : S.w d Q * S.w d 4 < max X (S.w d (IsArtinGaloisNeZeroPred38 D c)) := by
    refine lt_max_of_lt_left (abs_lt_lem_510 h_step_hyp_61424 (Or.inr ?_))
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul (S.w d) 2 2,
      artin_galois_eq_lem_8214 h_eq_hyp_4996 (mul_ne_zero has_deriv_eq_lem_62 has_deriv_eq_lem_62), artin_galois_eq_lem_8214 has_deriv_eq_lem_62 has_deriv_eq_lem_62, hPl, h_step_hyp_43548]
    linarith
  have h3 : S.w d Q * S.w d (A ^ 8 - 1) < max X (S.w d (IsArtinGaloisNeZeroPred38 D c)) := by
    refine lt_max_of_lt_right ?_
    rw [hT, h_step_hyp_51472]
    have h_eq_hyp_9068 : v * v < v := by
      calc v * v < 1 * v := mul_lt_mul_of_pos_right hv1 (zero_lt_iff.mpr abs_sum_le_lem_246)
        _ = v := one_mul _
    exact mul_lt_mul_of_pos_left h_eq_hyp_9068 (zero_lt_iff.mpr h_eq_hyp_4996)
  rcases max_choice (S.w d (2 * (A ^ 2 - 1))) (max (S.w d 4) (S.w d (A ^ 8 - 1))) with h | h <;>
    rw [h]
  · exact h1
  · rcases max_choice (S.w d 4) (S.w d (A ^ 8 - 1)) with h' | h' <;> rw [h']
    · exact h2
    · exact h3

theorem artin_galois_lt_lem_674 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (X : Γ) (h_step_hyp_61424 : X ≠ 0)
    (hA1 : S.polynomial_rings_lt_lem_158 (c 0 / c 1) = 1) (hX' : S.polynomial_rings_lt_lem_158 ((c 1 / c 3) ^ 4 * lam D c ^ 2) = X)
    (hDA : S.polynomial_rings_lt_lem_158 (D (c 0 / c 1)) < S.polynomial_rings_lt_lem_158 (lam D c)) (d : S.Dir) :
    S.w d 8 * S.w d ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1)) < X := by
  set g := (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1) with hg
  rcases eq_or_ne g 0 with h0 | h0
  · rw [h0, (S.w d).map_zero, mul_zero]; exact zero_lt_iff.mpr h_step_hyp_61424
  have h_dvd_hyp_98 : (8 : F) ≠ 0 := by
    rw [show (8 : F) = algebraMap K F 8 from (map_ofNat (algebraMap K F) 8).symm]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr (by norm_num)
  have h2 : (2 : F) ≠ 0 := by
    rw [show (2 : F) = algebraMap K F 2 from (map_ofNat (algebraMap K F) 2).symm]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  have h_step_hyp_35968 : S.w d 8 ≠ 0 := (Valuation.ne_zero_iff _).mpr h_dvd_hyp_98
  have h_step_hyp_20044 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have h_ne_zero_hyp_722 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have h_step_hyp_26544 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hw01 : S.polynomial_rings_lt_lem_158 1 ≠ 0 := by rw [S.polynomial_rings_lt_lem_158.map_one]; exact one_ne_zero
  have hs := S.small
  push_cast at hs
  have val_fld_1682 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 1) = 0 := by
    have e := artin_galois_eq_lem_8214 hw01 hw01
    rw [← S.polynomial_rings_lt_lem_158.map_mul, one_mul] at e
    linarith
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) < matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 1) := by
    rcases (artin_galois_ne_zero_lem_156 h_step_hyp_26544 (hs.le.trans_eq S.polynomial_rings_lt_lem_158.map_one.symm)).lt_or_eq with h | h
    · exact h
    · exfalso
      have e := artin_galois_eq_lem_456 h_step_hyp_26544 hw01 h (by rw [S.prop_fld_810, S.prop_fld_810])
      rw [S.polynomial_rings_lt_lem_158.map_one] at e
      exact hs.ne e
  have h_le_hyp_11854 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 8) = 3 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num, S.polynomial_rings_lt_lem_158.map_mul, S.polynomial_rings_lt_lem_158.map_mul,
      artin_galois_eq_lem_8214 (mul_ne_zero h_step_hyp_26544 h_step_hyp_26544) h_step_hyp_26544, artin_galois_eq_lem_8214 h_step_hyp_26544 h_step_hyp_26544]
    ring
  have h_le_hyp_11190 : S.polynomial_rings_lt_lem_158 g ≤ X := by
    rw [← hX', hg]
    simp only [map_mul, map_pow, hA1, one_pow, mul_one]
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_right hDA.le _
  have hlg : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g) ≤ matrixLinearDef_900 X := artin_galois_ne_zero_lem_156 h_ne_zero_hyp_722 h_le_hyp_11190
  refine abs_lt_lem_510 h_step_hyp_61424 (Or.inr ?_)
  rw [artin_galois_eq_lem_8214 h_step_hyp_35968 h_step_hyp_20044, S.size, S.size, h_le_hyp_11854]
  linarith

theorem artin_galois_prop_lem_2196 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h_step_hyp_61424 : X ≠ 0) (h_le_hyp_14208 : IsPolynomialRingsIffPred48 X = 0)
    (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c < 1) (hnb : absDef S.polynomial_rings_lt_lem_158 c = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 8)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 2 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 2) (h_integral_hyp_2 : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 c)
    (hG : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c < X) (d : S.Dir) (matrix_linear_le_lem_662 : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d (coreArithmeticDef_576 D (S.δ d) (core_arithmetic_prop_lem_170 c) - coreArithmeticDef_576 D (S.δ d) c) < max X (S.w d (IsArtinGaloisNeZeroPred38 D c)) := by
  obtain ⟨-, -, hA1, -, hX', hDA, -⟩ :=
    artin_galois_prop_lem_2718 S c X hc heq h_step_hyp_61424 hem hnb hX h_integral_hyp_2 hG d matrix_linear_le_lem_662
  have matrix_eq_zero_lem_168 := artin_galois_prop_lem_1526 S c X hc heq h_step_hyp_61424 h_le_hyp_14208 hem hnb hX h_integral_hyp_2 hG d matrix_linear_le_lem_662 hA
  refine lt_of_le_of_lt (artin_galois_le_lem_3520 D (S.w d) (S.δ d) (S.ap d) c hc heq) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt ?_ matrix_eq_zero_lem_168
    rw [(S.w d).map_mul]
    exact mul_le_mul_right ((le_max_right _ _).trans (le_max_right _ _)) _
  · exact lt_of_lt_of_le (artin_galois_lt_lem_674 S c X h_step_hyp_61424 hA1 hX' hDA d) (le_max_left _ _)

theorem artin_galois_prop_lem_2278 (hR : MatrixLinearNs100) (hC : Choice) (hT : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = lin_indep_exists_lem (algebraMap K F z) i a) (h_step_hyp_31388 : Full D S.polynomial_rings_lt_lem_158 S.δ0 b X)
    (h_step_hyp_47430 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 b ^ 8 ≤ absDef S.polynomial_rings_lt_lem_158 b) (hG : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b < X) (s : Bool)
    (hs : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (fourCycleEndpoints s b)) (hz2 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (fourCycleEndpoints s b) = X ^ 2) (d : S.Dir)
    (h_step_hyp_35236 : absDef (S.w d) b < matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) b ^ 8) :
    S.w d (IsArtinGaloisNeZeroPred38 D (fourCycleEndpoints s b)) ≤ X ∧ (S.w d (IsArtinGaloisNeZeroPred38 D (fourCycleEndpoints s b)) = X →
      S.w d (coreArithmeticDef_576 D (S.δ d) b) = X ∧ S.w d (coreArithmeticDef_576 D (S.δ d) (fourCycleEndpoints s b)) = X) := by
  obtain ⟨coeff_ne_zero_of_val_lem, hem, hnb, hX, -, -, h_step_hyp_22772, matrix_linear_le_lem_662, hA⟩ :=
    artin_galois_prop_lem_746 hC hT S a z X hz ha htop i b hb h_step_hyp_47430 hG s hs hz2 d h_step_hyp_35236
  have h_exists_hyp_20 := artin_galois_prop_lem_1778 hC S a z hz ha i
  rw [← hb] at h_exists_hyp_20
  have h_step_hyp_49358 : fourCycleEndpoints s b 0 ^ 8 + fourCycleEndpoints s b 3 ^ 8 = fourCycleEndpoints s b 1 ^ 8 + fourCycleEndpoints s b 2 ^ 8 := by
    cases s
    · simpa [fourCycleEndpoints] using h_exists_hyp_20.eq
    · simp only [fourCycleEndpoints, ↓reduceIte, core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination -h_exists_hyp_20.eq
  have h_cont_hyp_150 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (fourCycleEndpoints s b) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (fourCycleEndpoints s b) < X := by
    rw [(artin_galois_eq_lem_8652 D S.polynomial_rings_lt_lem_158 b h_exists_hyp_20.eq s).1, (artin_galois_eq_lem_8652 D S.polynomial_rings_lt_lem_158 b h_exists_hyp_20.eq s).2]
    exact hG
  have h_step_hyp_61424 : X ≠ 0 := htop.1.1
  have h_le_hyp_14208 : IsPolynomialRingsIffPred48 X = 0 := htop.1.2.1
  have hbc : b = fourCycleEndpoints s b ∨ b = core_arithmetic_prop_lem_170 (fourCycleEndpoints s b) := by
    cases s
    · left; simp [fourCycleEndpoints]
    · right; funext j; fin_cases j <;> rfl
  generalize fourCycleEndpoints s b = c at coeff_ne_zero_of_val_lem hem hnb hX h_step_hyp_22772 matrix_linear_le_lem_662 hA h_step_hyp_49358 h_cont_hyp_150 hs hbc ⊢
  have hbe : artinGaloisDef_44 c ≠ 0 := by
    intro h0
    have hpos : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 c := by
      rw [artin_galois_eq_lem_3748]
      exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem 0))) le_sup_left
    have h_ne_zero_hyp_598 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ≠ 0 := by
      rw [IsCoreArithmeticEqPred]
      refine div_ne_zero ?_ hpos.ne'
      exact (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem 0)))
        (le_max_left _ _)).ne'
    rw [absDef, h0, map_zero, zero_div] at hnb
    exact h_ne_zero_hyp_598 (pow_eq_zero_iff (n := 8) (by norm_num) |>.mp hnb.symm)
  have two := artin_galois_lt_lem_856 S d
  have core_arithmetic_exists_lem_718 : S.w d 2 < 1 := two.1 ▸ two.2
  have polynomial_rings_eq_lem_418 := artin_galois_le_lem_1530 hR D (S.w d) (S.δ d) core_arithmetic_exists_lem_718 (S.ap d) c coeff_ne_zero_of_val_lem hbe hA
  have polynomialRingsDef_150 := artin_galois_prop_lem_514 S c X coeff_ne_zero_of_val_lem h_step_hyp_49358 h_step_hyp_61424 h_le_hyp_14208 hem hnb hX hs h_cont_hyp_150 d matrix_linear_le_lem_662 hA
  have matrix_eq_lem_622 := artin_galois_prop_lem_1712 S c X coeff_ne_zero_of_val_lem h_step_hyp_49358 h_step_hyp_61424 h_le_hyp_14208 hem hnb hX hs h_cont_hyp_150 d matrix_linear_le_lem_662 hA
  have h_step_hyp_11276 := artin_galois_prop_lem_1526 S c X coeff_ne_zero_of_val_lem h_step_hyp_49358 h_step_hyp_61424 h_le_hyp_14208 hem hnb hX hs h_cont_hyp_150 d matrix_linear_le_lem_662 hA
  have kK := artin_galois_prop_lem_2196 S c X coeff_ne_zero_of_val_lem h_step_hyp_49358 h_step_hyp_61424 h_le_hyp_14208 hem hnb hX hs h_cont_hyp_150 d matrix_linear_le_lem_662 hA
  have hle : X ≤ max X (S.w d (IsArtinGaloisNeZeroPred38 D c)) := le_max_left _ _
  have key : S.w d (coreArithmeticDef_576 D (S.δ d) c - IsArtinGaloisNeZeroPred38 D c) < max X (S.w d (IsArtinGaloisNeZeroPred38 D c)) := by
    have e : coreArithmeticDef_576 D (S.δ d) c - IsArtinGaloisNeZeroPred38 D c =
        (coreArithmeticDef_576 D (S.δ d) c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1) -
          (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
            symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) +
        ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
            symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) +
        -(IsArtinGaloisNeZeroPred38 D c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1)) := by ring
    rw [e]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (lt_of_le_of_lt polynomial_rings_eq_lem_418 h_step_hyp_11276)
      (lt_of_lt_of_le polynomialRingsDef_150 hle)) ?_
    rw [Valuation.map_neg]
    exact lt_of_lt_of_le matrix_eq_lem_622.1 hle
  have hsplit : ∀ y : F, y = IsArtinGaloisNeZeroPred38 D c + (y - IsArtinGaloisNeZeroPred38 D c) := fun y => by ring
  have h_le_hyp_286 : S.w d (IsArtinGaloisNeZeroPred38 D c) ≤ X := by
    by_contra hgt
    rw [not_le] at hgt
    rw [max_eq_right hgt.le] at key
    have : S.w d (coreArithmeticDef_576 D (S.δ d) c) = S.w d (IsArtinGaloisNeZeroPred38 D c) := by
      rw [hsplit (coreArithmeticDef_576 D (S.δ d) c)]
      exact Valuation.map_add_eq_of_lt_left _ key
    exact absurd (this ▸ h_step_hyp_22772) (not_le.mpr hgt)
  refine ⟨h_le_hyp_286, fun hT => ?_⟩
  rw [hT, max_self] at key kK
  have hc : S.w d (coreArithmeticDef_576 D (S.δ d) c) = X := by
    rw [hsplit (coreArithmeticDef_576 D (S.δ d) c), Valuation.map_add_eq_of_lt_left _ (hT ▸ key), hT]
  refine ⟨?_, hc⟩
  rcases hbc with rfl | rfl
  · exact hc
  · have e : coreArithmeticDef_576 D (S.δ d) (core_arithmetic_prop_lem_170 c) =
        coreArithmeticDef_576 D (S.δ d) c + (coreArithmeticDef_576 D (S.δ d) (core_arithmetic_prop_lem_170 c) - coreArithmeticDef_576 D (S.δ d) c) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (hc ▸ kK), hc]

theorem artin_galois_eq_lem_2934 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_le_lem w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold norm_le_lem
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp [Finset.sup_insert, Finset.sup_singleton, max_assoc]

theorem artin_galois_eq_lem_7332 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_le_lem w (core_arithmetic_prop_lem_170 c) = norm_le_lem w c := by
  rw [artin_galois_eq_lem_2934, artin_galois_eq_lem_2934]
  simp [core_arithmetic_prop_lem_170, max_comm]

theorem artin_galois_eq_of_mono_lem_2 (n : Γ) : Monotone fun x : Γ => x / n := by
  intro x y h
  simp only [div_eq_mul_inv]
  exact mul_le_mul_left h _

theorem artin_galois_eq_lem_6476 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 w c = min (IsCoreArithmeticEqPred w c) (IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 c)) := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4 IsCoreArithmeticEqPred
  rw [artin_galois_eq_lem_7332]
  exact (artin_galois_eq_of_mono_lem_2 (norm_le_lem w c)).map_min

theorem artin_galois_le_lem_3692 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) : absDef w c ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w c ^ 8 := by
  have matrix_linear_eq_lem_7668 : ∀ x y : Γ, max (x ^ 8) (y ^ 8) = max x y ^ 8 := fun x y =>
    ((pow_left_mono 8).map_max).symm
  have h1 : w (artinGaloisDef_44 c) ≤ max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold artinGaloisDef_44
    calc w (c 0 ^ 8 - c 1 ^ 8) ≤ max (w (c 0 ^ 8)) (w (c 1 ^ 8)) := Valuation.map_sub _ _ _
      _ = _ := by rw [map_pow, map_pow, matrix_linear_eq_lem_7668]
  have h2 : w (artinGaloisDef_44 c) ≤ max (w (c 2)) (w (c 3)) ^ 8 := by
    have hb : artinGaloisDef_44 c = c 2 ^ 8 - c 3 ^ 8 := by unfold artinGaloisDef_44; linear_combination heq
    rw [hb]
    calc w (c 2 ^ 8 - c 3 ^ 8) ≤ max (w (c 2 ^ 8)) (w (c 3 ^ 8)) := Valuation.map_sub _ _ _
      _ = _ := by rw [map_pow, map_pow, matrix_linear_eq_lem_7668]
  have h3 : w (artinGaloisDef_44 c) ≤ min (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) ^ 8 := by
    rw [(pow_left_mono 8).map_min]
    exact le_min h1 h2
  unfold absDef matrix_linear_eq_of_mvpoly_poly_lem_4
  rw [div_pow]
  exact artin_galois_eq_of_mono_lem_2 _ h3

theorem artin_galois_eq_lem_9430 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (s : Bool) :
    absDef w (fourCycleEndpoints s b) = absDef w b ∧ matrix_linear_eq_of_mvpoly_poly_lem_4 w (fourCycleEndpoints s b) = matrix_linear_eq_of_mvpoly_poly_lem_4 w b := by
  cases s
  · exact ⟨rfl, rfl⟩
  · have hbe : artinGaloisDef_44 (core_arithmetic_prop_lem_170 b) = artinGaloisDef_44 b := by
      simp only [artinGaloisDef_44, core_arithmetic_prop_lem_170]
      simp
      linear_combination -heq
    refine ⟨?_, ?_⟩
    · simp only [fourCycleEndpoints, ite_true]
      unfold absDef
      rw [hbe, artin_galois_eq_lem_7332]
    · simp only [fourCycleEndpoints, ite_true]
      rw [artin_galois_eq_lem_6476, artin_galois_eq_lem_6476 w b, min_comm]
      unfold IsCoreArithmeticEqPred
      rw [artin_galois_eq_lem_7332, artin_galois_eq_lem_7332]
      simp [core_arithmetic_prop_lem_170]

theorem artin_galois_lt_lem_128 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (hr : CombinatoricsGraphNs72 D w δ c) (h : matrix_linear_eq_of_mvpoly_poly_lem_4 w c ^ 8 ≤ absDef w c) : IsCoreArithmeticEqPred w c < 1 := by
  by_contra IsSumExistsPred28
  unfold CombinatoricsGraphNs72 at hr
  rw [if_neg IsSumExistsPred28] at hr
  obtain ⟨hac, hnb, -⟩ := hr
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w c = 1 := by
    rw [artin_galois_eq_lem_6476, hac]
    exact min_eq_right (not_lt.1 IsSumExistsPred28)
  rw [mvpoly_poly_supp_mem_lem_114, one_pow] at h
  exact absurd (lt_of_le_of_lt h hnb) (lt_irrefl _)

theorem artin_galois_eq_lem_2954 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h3 : w (c 3) = norm_le_lem w c) : matrix_linear_eq_of_mvpoly_poly_lem_4 w c = IsCoreArithmeticEqPred w c := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4 IsCoreArithmeticEqPred
  congr 1
  apply min_eq_left
  calc max (w (c 0)) (w (c 1)) ≤ norm_le_lem w c := by rw [artin_galois_eq_lem_2934]; exact le_max_left _ _
    _ = w (c 3) := h3.symm
    _ ≤ _ := le_max_right _ _

theorem artin_galois_eq_lem_2410 (hR : MatrixLinearNs100) (hC : Choice) (hT : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = lin_indep_exists_lem (algebraMap K F z) i a) (h_step_hyp_31388 : Full D S.polynomial_rings_lt_lem_158 S.δ0 b X)
    (h_step_hyp_47430 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 b ^ 8 ≤ absDef S.polynomial_rings_lt_lem_158 b) :
    ∀ d, IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 ∧
      (absDef (S.w d) b = matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) b ^ 8 ∨ S.w d (coreArithmeticDef_576 D (S.δ d) b) = X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  obtain ⟨s, hs, hz2, -⟩ := h_step_hyp_31388.1
  have hG := artin_galois_lt_lem_718 hR hC hT S a z X hz ha htop i b hb h_step_hyp_31388 h_step_hyp_47430
  have hI := artin_galois_prop_lem_886 hR hC hT S a z X hz ha htop i b hb h_step_hyp_31388 h_step_hyp_47430 hG s hs hz2
  have h_eq_hyp_7424 : CoreArithmeticOneNs D b := by
    have := (hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) h2 S.matrix_linear_eq_lem_1908 hζ ha (i, false)).1
    rw [hb]; exact this
  have h_step_hyp_29850 : CoreArithmeticOneNs D (fourCycleEndpoints s b) := by
    have := (hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) h2 S.matrix_linear_eq_lem_1908 hζ ha (i, s)).1
    rw [hb]; exact this
  have h_step_hyp_57970 := fun w => artin_galois_eq_lem_9430 w b h_eq_hyp_7424.eq s
  have h_ne_zero_hyp_598 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (fourCycleEndpoints s b) < 1 :=
    artin_galois_lt_lem_128 D S.polynomial_rings_lt_lem_158 S.δ0 _ hs (by rw [(h_step_hyp_57970 _).1, (h_step_hyp_57970 _).2]; exact h_step_hyp_47430)
  have hdir : ∀ d, S.w d 2 < 1 ∧
      IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z) = IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (fourCycleEndpoints s b) ∧
      S.w d (fourCycleEndpoints s b 3) = norm_le_lem (S.w d) (fourCycleEndpoints s b) ∧ matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) b = IsCoreArithmeticEqPred (S.w d) (fourCycleEndpoints s b) := by
    intro d
    have hsB : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) i a)) := by rw [← hb]; exact hs
    obtain ⟨hw, s', -, hxi, -, hss⟩ := artin_galois_exists_lem_990 hC hT S a z hz ha i s hsB d
    rw [← hb] at hxi hss
    rw [hss h_ne_zero_hyp_598] at hxi
    obtain ⟨h3, -⟩ := artin_galois_eq_lem_9870 S (fourCycleEndpoints s b) h_step_hyp_29850.ne h_step_hyp_29850.eq h_ne_zero_hyp_598 d
    refine ⟨hw, hxi, h3, ?_⟩
    rw [← (h_step_hyp_57970 _).2]
    exact artin_galois_eq_lem_2954 _ _ h3
  have hbound : ∀ d, IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ X ^ 2 := htop.1.2.2.2
  have h_mem_hyp_3830 : ∀ d, ¬ absDef (S.w d) b < matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) b ^ 8 → absDef (S.w d) b = matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) b ^ 8 ∧
      S.w d (IsArtinGaloisNeZeroPred38 D (fourCycleEndpoints s b)) ^ 2 ≤ IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z) := by
    intro d h
    have he : absDef (S.w d) b = matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) b ^ 8 :=
      le_antisymm (artin_galois_le_lem_3692 _ b h_eq_hyp_7424.eq) (not_lt.1 h)
    obtain ⟨hw, hxi, h3, mvpoly_poly_supp_mem_lem_114⟩ := hdir d
    refine ⟨he, ?_⟩
    rw [hxi]
    calc S.w d (IsArtinGaloisNeZeroPred38 D (fourCycleEndpoints s b)) ^ 2 ≤ coreArithmeticDef D (S.w d) (fourCycleEndpoints s b) :=
          artin_galois_le_lem_2478 D (S.w d) _ h_step_hyp_29850.ne hw h3 (by rw [(h_step_hyp_57970 _).1, he, mvpoly_poly_supp_mem_lem_114])
      _ ≤ IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (fourCycleEndpoints s b) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hA := artin_galois_eq_lem_780 S (IsArtinGaloisNeZeroPred38 D (fourCycleEndpoints s b)) (fun d => by
    rw [hI]
    by_cases h : absDef (S.w d) b < matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) b ^ 8
    · exact (artin_galois_prop_lem_2278 hR hC hT S a z X hz ha htop i b hb h_step_hyp_31388 h_step_hyp_47430 hG s hs hz2 d h).1
    · exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1
        ((h_mem_hyp_3830 d h).2.trans (hbound d)))
  rw [hI] at hA
  intro d
  by_cases h : absDef (S.w d) b < matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) b ^ 8
  · obtain ⟨-, hK⟩ := artin_galois_prop_lem_2278 hR hC hT S a z X hz ha htop i b hb h_step_hyp_31388 h_step_hyp_47430 hG s hs hz2 d h
    obtain ⟨he1, matrix_linear_eq_lem_6442⟩ := hK (hA d)
    refine ⟨le_antisymm (hbound d) ?_, Or.inr he1⟩
    obtain ⟨-, hxi, -, mvpoly_poly_supp_mem_lem_114⟩ := hdir d
    rw [hxi]
    have hlt : absDef (S.w d) (fourCycleEndpoints s b) < IsCoreArithmeticEqPred (S.w d) (fourCycleEndpoints s b) ^ 8 := by
      rw [(h_step_hyp_57970 _).1, ← mvpoly_poly_supp_mem_lem_114]; exact h
    unfold IsCoreArithmeticLtPred20
    rw [if_pos hlt, matrix_linear_eq_lem_6442]
    exact le_max_right _ _
  · obtain ⟨he, hle⟩ := h_mem_hyp_3830 d h
    exact ⟨le_antisymm (hbound d) (by rw [← hA d]; exact hle), Or.inl he⟩

end ArtinGaloisNs3208

theorem ArtinGaloisNs3208 : CoreArithmeticNs228 IsArtinGaloisEqPred942 := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz ha htop i h_step_hyp_31388
  refine ⟨htop.1.1, htop.1.2.1, h_step_hyp_31388, fun d => ?_⟩
  obtain ⟨s, hs, -, -⟩ := h_step_hyp_31388.1
  obtain ⟨-, s', hs', hxi, abs_exists_lem_488, -⟩ := ArtinGaloisNs3208.artin_galois_exists_lem_990 hC hT S a z hz ha i s hs d
  have key : IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 ∧
      (absDef (S.w d) (lin_indep_exists_lem (algebraMap K F z) i a) = matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) (lin_indep_exists_lem (algebraMap K F z) i a) ^ 8 ∨
        S.w d (coreArithmeticDef_576 D (S.δ d) (lin_indep_exists_lem (algebraMap K F z) i a)) = X) := by
    rcases lt_or_ge (absDef S.polynomial_rings_lt_lem_158 (lin_indep_exists_lem (algebraMap K F z) i a)) (matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 (lin_indep_exists_lem (algebraMap K F z) i a) ^ 8)
      with h | h
    · have g := ArtinGaloisNs3208.artin_galois_eq_lem_6836 hR hC hT S a z X hz ha htop i _ rfl h_step_hyp_31388 h d
      exact ⟨g.1, Or.inr g.2⟩
    · exact ArtinGaloisNs3208.artin_galois_eq_lem_2410 hR hC hT S a z X hz ha htop i _ rfl h_step_hyp_31388 h d
  refine ⟨⟨s', hs', ?_, ?_⟩, key.2⟩
  · rw [← hxi]; exact key.1
  · rw [← abs_exists_lem_488]; exact htop.2.2.2 d

end Arithmetic2.ArtinGaloisNs1284
