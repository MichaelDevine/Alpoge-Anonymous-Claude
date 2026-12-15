import Proofs.CoreArithmetic.CoreArithmeticNs862SumStruct104

noncomputable section

namespace Arithmetic2.CoreArithmeticNs862

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven
open Equiv

namespace CombinatoricsGraphNs466

theorem core_arithmetic_eq_lem_5866 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ = matrixLinearDef_900 γ') (ho : IsPolynomialRingsIffPred48 γ = IsPolynomialRingsIffPred48 γ') :
    γ = γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem combinatorics_graph_le_lem_2172 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ = matrixLinearDef_900 γ') (hle : γ ≤ γ') :
    IsPolynomialRingsIffPred48 γ' ≤ IsPolynomialRingsIffPred48 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe] at hle
  have := Prod.Lex.le_iff.mp (Multiplicative.toAdd_le.mpr hle)
  rcases this with h1 | ⟨_, h2⟩
  · exact absurd hl (ne_of_lt h1)
  · exact neg_le_neg h2

theorem flat {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 p K F D) (g : F) (hg : g ≠ 0) (hle : ∀ d, S.w d g ≤ S.polynomial_rings_lt_lem_158 g) :
    ∀ d, S.w d g = S.polynomial_rings_lt_lem_158 g := by
  have h0 : ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (S.w d g) := fun d => by
    have := combinatorics_graph_le_lem_2172 ((S.w d).ne_zero_iff.mpr hg) (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr hg) (S.size d g) (hle d)
    rw [S.prop_fld_810] at this
    exact this
  have hz : ∀ d, IsPolynomialRingsIffPred48 (S.w d g) = 0 := by
    intro d
    have hs := S.sum g
    have hfin := S.fin g
    rw [finsum_eq_sum _ hfin] at hs
    by_contra coeff_ne_zero_of_val_lem
    have hmem : d ∈ hfin.toFinset := by simpa using coeff_ne_zero_of_val_lem
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h0 i)).mp hs d hmem
    exact coeff_ne_zero_of_val_lem this
  intro d
  exact core_arithmetic_eq_lem_5866 ((S.w d).ne_zero_iff.mpr hg) (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr hg) (S.size d g)
    (by rw [hz, S.prop_fld_810])

theorem combinatorics_graph_lt_lem_98 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ = matrixLinearDef_900 γ') (hlt : γ < γ') :
    IsPolynomialRingsIffPred48 γ' < IsPolynomialRingsIffPred48 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_lt_coe] at hlt
  have := Prod.Lex.lt_iff.mp (Multiplicative.toAdd_lt.mpr hlt)
  rcases this with h1 | ⟨_, h2⟩
  · exact absurd hl (ne_of_lt h1)
  · exact neg_lt_neg h2

theorem combinatorics_graph_exists_lem_158 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (g : F) (hg1 : S.polynomial_rings_lt_lem_158 g ≤ 1)
    (hc : ∀ c : K, ¬ S.polynomial_rings_lt_lem_158 (g - algebraMap K F c) < 1) :
    (∃ d, IsPolynomialRingsIffPred48 (S.w d g) < 0) ∧ ∃ d, 0 < IsPolynomialRingsIffPred48 (S.w d g) := by
  have hg : g ≠ 0 := by
    rintro rfl
    exact hc 0 (by simp)
  have h_step_hyp_59630 : ∃ d, IsPolynomialRingsIffPred48 (S.w d g) < 0 := by
    by_contra hno
    push Not at hno
    have hreg : ∀ d, S.w d g ≤ 1 := by
      intro d
      by_contra hgt
      push Not at hgt
      have := combinatorics_graph_lt_lem_98 (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr hg) ((S.w d).ne_zero_iff.mpr hg)
        (S.size d g).symm (lt_of_le_of_lt hg1 hgt)
      rw [S.prop_fld_810] at this
      exact absurd (hno d) (not_le.mpr this)
    obtain ⟨c, hc'⟩ := S.regular g hreg
    exact hc c hc'
  refine ⟨h_step_hyp_59630, ?_⟩
  obtain ⟨d0, core_arithmetic_exists_lem_828⟩ := h_step_hyp_59630
  by_contra hno
  push Not at hno
  have hs := S.sum g
  have hfin := S.fin g
  rw [finsum_eq_sum _ hfin] at hs
  have hmem : d0 ∈ hfin.toFinset := by simpa using core_arithmetic_exists_lem_828.ne
  have := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hno i)).mp hs d0 hmem
  exact core_arithmetic_exists_lem_828.ne this

theorem combinatorics_graph_lt_lem_220 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (hb : b ≠ 0)
    (h : w a < w b) : w (a / b) < 1 := by
  rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb))]
  exact h

theorem combinatorics_graph_lt_lem_572 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    {a b : F} (h : w (a + b) < w a) : w (b / a - algebraMap K F (-1)) < 1 := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt_zero h
  have e : b / a - algebraMap K F (-1) = (a + b) / a := by
    rw [map_neg, map_one]
    field_simp
    ring
  rw [e]
  exact combinatorics_graph_lt_lem_220 w ha h

theorem combinatorics_graph_lt_lem_350 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    {a b : F} (ha : a ≠ 0) (h : w b < w a) : w (b / a - algebraMap K F 0) < 1 := by
  rw [map_zero, sub_zero]
  exact combinatorics_graph_lt_lem_220 w ha h

theorem combinatorics_graph_lt_lem_284 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    {a : F} (ha : a ≠ 0) : w (a / a - algebraMap K F 1) < 1 := by
  rw [map_one, div_self ha, sub_self, map_zero]
  exact zero_lt_one

theorem combinatorics_graph_lt_lem_694 {F : Type} [Field F] (w : Valuation F Γ) {a b A B : F} (ha : w a ≤ 1)
    (hb : w b = 1) (hA : w (a - A) < 1) (hB : w (b - B) < 1) : w (a / b - A / B) < 1 := by
  have hB1 : w B = 1 := by
    have h := Valuation.map_sub_eq_of_lt_left w (x := b) (y := b - B) (by rw [hb]; exact hB)
    rwa [sub_sub_cancel, hb] at h
  have hA1 : w A ≤ 1 := by
    have h := Valuation.map_sub w a (a - A)
    rw [sub_sub_cancel] at h
    exact h.trans (max_le ha hA.le)
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by
    rw [← w.ne_zero_iff, hb]
    exact one_ne_zero
  have hB0 : B ≠ 0 := by
    rw [← w.ne_zero_iff, hB1]
    exact one_ne_zero
  have e : a / b - A / B = (B * (a - A) - A * (b - B)) / (b * B) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, hb, hB1, mul_one, div_one]
  apply Valuation.map_sub_lt
  · rw [map_mul, hB1, one_mul]
    exact hA
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hA1) hB

theorem combinatorics_graph_iff_lem_66 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) {L Θ : Γ}
    (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (IsConvexMeasureExistsPred82 : IsCoreArithmeticLePred266 u S Θ) (hT : IsWittSubspaceLePred160 u S Θ) (hM : ConvexMeasureNs1152 u S) :
    S.polynomial_rings_lt_lem_158 (u 1 / u 3) = 1 ∧ (∀ c : K, ¬ S.polynomial_rings_lt_lem_158 ((u 1 / u 3) - algebraMap K F c) < 1) ∧
    ∀ d, (S.w d (u 1) < S.w d (u 3) ↔ S.w d (u 1 / u 3) < 1) ∧ (S.w d (u 3) < S.w d (u 1) ↔ 1 < S.w
      d (u 1 / u 3)) := by
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have h := hu.eq
    rw [Fin.sum_univ_four] at h
    exact h
  have hle : ∀ i, S.polynomial_rings_lt_lem_158 (u i) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 u := fun i =>
    Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (u i)) (Finset.mem_univ i)
  have matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (u 0 + u 1) < norm_le_lem S.polynomial_rings_lt_lem_158 u := hN.2.2.2.2.2.1.2.1
  have h23 : S.polynomial_rings_lt_lem_158 (u 2 + u 3) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    have e : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    rw [e, Valuation.map_neg]
    exact matrix_linear_le_lem_662
  have h_step_hyp_48100 : S.polynomial_rings_lt_lem_158 (u 1 + u 0) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by rw [add_comm]; exact matrix_linear_le_lem_662
  have h32 : S.polynomial_rings_lt_lem_158 (u 3 + u 2) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by rw [add_comm]; exact h23
  have pair : ∀ a b : F, S.polynomial_rings_lt_lem_158 (a + b) < norm_le_lem S.polynomial_rings_lt_lem_158 u → S.polynomial_rings_lt_lem_158 a = norm_le_lem S.polynomial_rings_lt_lem_158 u → S.polynomial_rings_lt_lem_158 b = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    intro a b hab ha
    have h := Valuation.map_sub_eq_of_lt_right S.polynomial_rings_lt_lem_158 (x := a + b) (y := a) (by rw [ha]; exact hab)
    rwa [add_sub_cancel_left, ha] at h
  have h13 : S.polynomial_rings_lt_lem_158 (u 1) = S.polynomial_rings_lt_lem_158 (u 3) := by
    by_contra h_step_hyp_17224
    have H : (S.polynomial_rings_lt_lem_158 (u 0) < norm_le_lem S.polynomial_rings_lt_lem_158 u ∧ S.polynomial_rings_lt_lem_158 (u 1) < norm_le_lem S.polynomial_rings_lt_lem_158 u) ∨
        (S.polynomial_rings_lt_lem_158 (u 2) < norm_le_lem S.polynomial_rings_lt_lem_158 u ∧ S.polynomial_rings_lt_lem_158 (u 3) < norm_le_lem S.polynomial_rings_lt_lem_158 u) := by
      rcases (hle 1).lt_or_eq with h1 | h1
      · left
        refine ⟨?_, h1⟩
        rcases (hle 0).lt_or_eq with h0 | h0
        · exact h0
        · exact absurd (pair _ _ matrix_linear_le_lem_662 h0) h1.ne
      · rcases (hle 3).lt_or_eq with h3 | h3
        · right
          refine ⟨?_, h3⟩
          rcases (hle 2).lt_or_eq with h2 | h2
          · exact h2
          · exact absurd (pair _ _ h23 h2) h3.ne
        · exact absurd (h1.trans h3.symm) h_step_hyp_17224
    obtain ⟨i, j, hi, hj⟩ := hM
    obtain ⟨c, hc⟩ : ∃ c : K, S.polynomial_rings_lt_lem_158 (u j / u i - algebraMap K F c) < 1 := by
      rcases H with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hi (ne_of_lt ha)
        | exact absurd hi (ne_of_lt hb)
        | exact ⟨1, combinatorics_graph_lt_lem_284 S.polynomial_rings_lt_lem_158 (hu.ne _)⟩
        | exact ⟨-1, combinatorics_graph_lt_lem_572 S.polynomial_rings_lt_lem_158 (lt_of_lt_of_eq matrix_linear_le_lem_662 hi.symm)⟩
        | exact ⟨-1, combinatorics_graph_lt_lem_572 S.polynomial_rings_lt_lem_158 (lt_of_lt_of_eq h_step_hyp_48100 hi.symm)⟩
        | exact ⟨-1, combinatorics_graph_lt_lem_572 S.polynomial_rings_lt_lem_158 (lt_of_lt_of_eq h23 hi.symm)⟩
        | exact ⟨-1, combinatorics_graph_lt_lem_572 S.polynomial_rings_lt_lem_158 (lt_of_lt_of_eq h32 hi.symm)⟩
        | exact ⟨0, combinatorics_graph_lt_lem_350 S.polynomial_rings_lt_lem_158 (hu.ne _) (lt_of_lt_of_eq ha hi.symm)⟩
        | exact ⟨0, combinatorics_graph_lt_lem_350 S.polynomial_rings_lt_lem_158 (hu.ne _) (lt_of_lt_of_eq hb hi.symm)⟩
    exact hj c hc
  have hpos : ∀ i, S.polynomial_rings_lt_lem_158 (u i) ≠ 0 := fun i => (S.polynomial_rings_lt_lem_158.ne_zero_iff).mpr (hu.ne i)
  have h1 : S.polynomial_rings_lt_lem_158 (u 1 / u 3) = 1 := by
    rw [map_div₀, h13, div_self (hpos 3)]
  have h_step_hyp_5782 : S.polynomial_rings_lt_lem_158 (u 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    rcases (hle 3).lt_or_eq with h3 | h3
    · exfalso
      have h_eq_hyp_8490 : S.polynomial_rings_lt_lem_158 (u 1) < norm_le_lem S.polynomial_rings_lt_lem_158 u := h13 ▸ h3
      have h0 : S.polynomial_rings_lt_lem_158 (u 0) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by
        rcases (hle 0).lt_or_eq with h0 | h0
        · exact h0
        · exact absurd (pair _ _ matrix_linear_le_lem_662 h0) h_eq_hyp_8490.ne
      have h2 : S.polynomial_rings_lt_lem_158 (u 2) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by
        rcases (hle 2).lt_or_eq with h2 | h2
        · exact h2
        · exact absurd (pair _ _ h23 h2) h3.ne
      obtain ⟨k, -, hk⟩ :=
        Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.polynomial_rings_lt_lem_158 (u i))
      have hk' : norm_le_lem S.polynomial_rings_lt_lem_158 u = S.polynomial_rings_lt_lem_158 (u k) := hk
      fin_cases k
      · exact absurd hk' (ne_of_gt h0)
      · exact absurd hk' (ne_of_gt h_eq_hyp_8490)
      · exact absurd hk' (ne_of_gt h2)
      · exact absurd hk' (ne_of_gt h3)
    · exact h3
  have h_le_hyp_1950 : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    rw [← h_step_hyp_5782]
    exact zero_lt_iff.mpr (hpos 3)
  refine ⟨h1, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, j, hi, hj⟩ := hM
    have e0 : S.polynomial_rings_lt_lem_158 (u 0 / u 3 - algebraMap K F (-c)) < 1 := by
      have e : u 0 / u 3 - algebraMap K F (-c) =
          (u 0 + u 1) / u 3 - (u 1 / u 3 - algebraMap K F c) := by
        rw [map_neg]
        ring
      rw [e]
      exact Valuation.map_sub_lt S.polynomial_rings_lt_lem_158
        (combinatorics_graph_lt_lem_220 S.polynomial_rings_lt_lem_158 (hu.ne 3) (lt_of_lt_of_eq matrix_linear_le_lem_662 h_step_hyp_5782.symm)) hc
    have e2 : S.polynomial_rings_lt_lem_158 (u 2 / u 3 - algebraMap K F (-1)) < 1 :=
      combinatorics_graph_lt_lem_572 S.polynomial_rings_lt_lem_158 (lt_of_lt_of_eq h32 h_step_hyp_5782.symm)
    have matrix_linear_eq_lem_9940 : S.polynomial_rings_lt_lem_158 (u 3 / u 3 - algebraMap K F 1) < 1 := combinatorics_graph_lt_lem_284 S.polynomial_rings_lt_lem_158 (hu.ne 3)
    have hk : ∀ k, ∃ e : K, S.polynomial_rings_lt_lem_158 (u k / u 3 - algebraMap K F e) < 1 := by
      intro k
      fin_cases k
      exacts [⟨-c, e0⟩, ⟨c, hc⟩, ⟨-1, e2⟩, ⟨1, matrix_linear_eq_lem_9940⟩]
    obtain ⟨matrixLinearDef_166, coreArithmeticDef_1336⟩ := hk i
    obtain ⟨coreArithmeticDef_1900, h_step_hyp_62094⟩ := hk j
    have ha : S.polynomial_rings_lt_lem_158 (u j / u 3) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (hpos 3)), h_step_hyp_5782]
      exact hle j
    have hb : S.polynomial_rings_lt_lem_158 (u i / u 3) = 1 := by
      rw [map_div₀, hi, h_step_hyp_5782, div_self h_le_hyp_1950.ne']
    have hq := combinatorics_graph_lt_lem_694 S.polynomial_rings_lt_lem_158 ha hb h_step_hyp_62094 coreArithmeticDef_1336
    apply hj (coreArithmeticDef_1900 / matrixLinearDef_166)
    have e : u j / u i = u j / u 3 / (u i / u 3) := by
      have := hu.ne 3
      have := hu.ne i
      field_simp
    rw [e, map_div₀]
    exact hq
  · intro d
    have hp : 0 < S.w d (u 3) := zero_lt_iff.mpr (((S.w d).ne_zero_iff).mpr (hu.ne 3))
    rw [map_div₀, div_lt_one₀ hp, one_lt_div₀ hp]
    exact ⟨Iff.rfl, Iff.rfl⟩

theorem combinatorics_graph_lt_lem_96 {γ γ' : Γ} (h : γ ≠ 0) (h0 : IsPolynomialRingsIffPred48 γ = 0) (hl : matrixLinearDef_900 γ' = matrixLinearDef_900 γ)
    (hlt : γ < 1) : γ' < 1 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rcases eq_or_ne γ' 0 with rfl | h'
  · exact WithZero.zero_lt_coe 1
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl h0
  rw [← WithZero.coe_one, WithZero.coe_lt_coe] at hlt ⊢
  have ha := Prod.Lex.lt_iff.mp (Multiplicative.toAdd_lt.mpr hlt)
  apply Multiplicative.toAdd_lt.mp
  apply Prod.Lex.lt_iff.mpr
  simp only [toAdd_one] at ha ⊢
  left
  rcases ha with h1 | ⟨h1, h2⟩
  · rw [hl]; exact h1
  · exfalso
    rw [h0] at h2
    exact lt_irrefl _ h2

theorem combinatorics_graph_eq_lem_3258 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (hb : b ≠ 0)
    (h : w ((a + b) / b) < 1) : w a = w b := by
  have hb' : (0 : Γ) < w b := zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb)
  rw [Valuation.map_div, div_lt_one₀ hb'] at h
  have e : a = (a + b) + -b := by ring
  rw [e, Valuation.map_add_eq_of_lt_right w (by rwa [Valuation.map_neg]), Valuation.map_neg]

theorem combinatorics_graph_eq_lem_3386 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (matrix_linear_le_lem_662 : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) : core_arithmetic_eq_lem_22340 w u = u := by
  simp [core_arithmetic_eq_lem_22340, matrix_linear_le_lem_662, h23]

theorem combinatorics_graph_eq_lem_3640 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (matrix_linear_le_lem_662 : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) : norm_le_lem w u = max (w (u 1)) (w (u 3)) := by
  simp only [norm_le_lem]
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by rfl]
  simp [Finset.sup_insert, matrix_linear_le_lem_662, h23]

theorem combinatorics_graph_eq_lem_942 (a b Y m : Γ) (hb : b ≠ 0) (hm : m ≠ 0) :
    a * a * Y ^ 4 / (b * m) ^ 2 * (a / b) ^ 2 * m ^ 2 = (a / b * Y) ^ 4 := by
  field_simp

theorem combinatorics_graph_eq_lem_2124 (b Y m : Γ) (hb : b ≠ 0) (hm : m ≠ 0) :
    b * b * Y ^ 4 / (b * m) ^ 2 * m ^ 2 = Y ^ 4 := by
  field_simp

theorem combinatorics_graph_eq_lem_2930 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (h3 : u 3 ≠ 0)
    (matrix_linear_le_lem_662 : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) :
    wittSubspaceDef_750 D w δ u * w (u 1 / u 3) ^ 2 * max 1 (w (u 1 / u 3)) ^ 2 =
        w (-(u 1 / u 3 * absDef_186 D δ u 0)) ^ 4 ∧
      wittSubspaceDef_750 D w δ (core_arithmetic_prop_lem_170 u) * max 1 (w (u 1 / u 3)) ^ 2 = w (absDef_186 D δ (core_arithmetic_prop_lem_170 u) 0) ^ 4 := by
  have hb : w (u 3) ≠ 0 := w.ne_zero_iff.mpr h3
  have hb' : (0 : Γ) < w (u 3) := zero_lt_iff.mpr hb
  have hn : norm_le_lem w u = w (u 3) * max 1 (w (u 1 / u 3)) := by
    rw [combinatorics_graph_eq_lem_3640 w u matrix_linear_le_lem_662 h23, Valuation.map_div]
    rcases le_total (w (u 1)) (w (u 3)) with h | h
    · rw [max_eq_right h, max_eq_left ((div_le_one₀ hb').mpr h), mul_one]
    · rw [max_eq_left h, max_eq_right ((one_le_div₀ hb').mpr h)]
      field_simp
  have hna : norm_le_lem w (core_arithmetic_prop_lem_170 u) = norm_le_lem w u := by
    rw [combinatorics_graph_eq_lem_3640 w u matrix_linear_le_lem_662 h23,
      combinatorics_graph_eq_lem_3640 w (core_arithmetic_prop_lem_170 u) (by simpa [core_arithmetic_prop_lem_170] using h23) (by simpa [core_arithmetic_prop_lem_170] using matrix_linear_le_lem_662)]
    simp [core_arithmetic_prop_lem_170, max_comm]
  have hs' : core_arithmetic_eq_lem_22340 w (core_arithmetic_prop_lem_170 u) = core_arithmetic_prop_lem_170 u :=
    combinatorics_graph_eq_lem_3386 w (core_arithmetic_prop_lem_170 u) (by simpa [core_arithmetic_prop_lem_170] using h23) (by simpa [core_arithmetic_prop_lem_170] using matrix_linear_le_lem_662)
  have hc : ¬ w (core_arithmetic_prop_lem_170 u 0) < w (core_arithmetic_prop_lem_170 u 1) := by simp [core_arithmetic_prop_lem_170, h23]
  have ha0 : core_arithmetic_prop_lem_170 u 0 = u 2 := rfl
  have polynomial_rings_lt_lem_106 : core_arithmetic_prop_lem_170 u 1 = u 3 := rfl
  generalize h_finrank_le_hyp_74 : max 1 (w (u 1 / u 3)) = m at hn
  have hm : m ≠ 0 := by
    rw [← h_finrank_le_hyp_74]
    exact (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  refine ⟨?_, ?_⟩
  · simp only [wittSubspaceDef_750, IsWittSubspaceLtPred50, combinatorics_graph_eq_lem_3386 w u matrix_linear_le_lem_662 h23, matrix_linear_le_lem_662, lt_irrefl, ite_false, hn]
    simp only [Valuation.map_mul, Valuation.map_pow, Valuation.map_neg, Valuation.map_div, matrix_linear_le_lem_662]
    exact combinatorics_graph_eq_lem_942 _ _ _ _ hb hm
  · simp only [wittSubspaceDef_750, IsWittSubspaceLtPred50, hs', hc, ite_false, hna, hn]
    rw [ha0, polynomial_rings_lt_lem_106]
    simp only [Valuation.map_mul, Valuation.map_pow, h23]
    exact combinatorics_graph_eq_lem_2124 _ _ _ hb hm

theorem combinatorics_graph_eq_lem_4454 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) {L Θ : Γ}
    (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (IsConvexMeasureExistsPred82 : IsCoreArithmeticLePred266 u S Θ) (hT : IsWittSubspaceLePred160 u S Θ) (hM : ConvexMeasureNs1152 u S) :
    wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 u = S.polynomial_rings_lt_lem_158 (-(u 1 / u 3 * absDef_186 D S.δ0 u 0)) ^ 4 ∧ wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_prop_lem_170 u) = S.polynomial_rings_lt_lem_158
      (absDef_186 D S.δ0 (core_arithmetic_prop_lem_170 u) 0) ^ 4 ∧
    ∀ d, wittSubspaceDef_750 D (S.w d) (S.δ d) u * S.w d (u 1 / u 3) ^ 2 * max 1 (S.w d (u 1 / u 3)) ^ 2 = S.w d (-(u
      1 / u 3 * absDef_186 D (S.δ d) u 0)) ^ 4 ∧
      wittSubspaceDef_750 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 u) * max 1 (S.w d (u 1 / u 3)) ^ 2 = S.w d (absDef_186 D (S.δ d) (core_arithmetic_prop_lem_170
        u) 0) ^ 4 := by
  have hA := (combinatorics_graph_iff_lem_66 hu S hN IsConvexMeasureExistsPred82 hT hM).1
  have coeff_ne_zero_of_val_lem := hu.ne
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have h_step_hyp_58708 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination h4
  have hoff : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hlt : S.polynomial_rings_lt_lem_158 (u 0 + u 1) < norm_le_lem S.polynomial_rings_lt_lem_158 u := hN.2.2.2.2.2.1.2.1
  have h13 : S.polynomial_rings_lt_lem_158 (u 1) = S.polynomial_rings_lt_lem_158 (u 3) := by
    rw [Valuation.map_div, div_eq_one_iff_eq (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (coeff_ne_zero_of_val_lem 3))] at hA
    exact hA
  have hc0 : S.polynomial_rings_lt_lem_158 (u 0 + u 1) < S.polynomial_rings_lt_lem_158 (u 1) := by
    by_contra hc
    rw [not_lt] at hc
    have val_fld_1682 : S.polynomial_rings_lt_lem_158 (u 1) < norm_le_lem S.polynomial_rings_lt_lem_158 u := lt_of_le_of_lt hc hlt
    have matrixLinearDef_936 : S.polynomial_rings_lt_lem_158 (u 0) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by
      have e : u 0 = (u 0 + u 1) - u 1 := by ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub S.polynomial_rings_lt_lem_158 _ _) (max_lt hlt val_fld_1682)
    have g2 : S.polynomial_rings_lt_lem_158 (u 2) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by
      have e : u 2 = -(u 0 + u 1) - u 3 := by linear_combination h4
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub S.polynomial_rings_lt_lem_158 _ _)
        (max_lt (by rwa [Valuation.map_neg]) (h13 ▸ val_fld_1682))
    have coreArithmeticDef_2204 : S.polynomial_rings_lt_lem_158 (u 3) < norm_le_lem S.polynomial_rings_lt_lem_158 u := h13 ▸ val_fld_1682
    have core_arithmetic_eq_lem_7230 : ∀ i, S.polynomial_rings_lt_lem_158 (u i) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by
      intro i
      fin_cases i
      · exact matrixLinearDef_936
      · exact val_fld_1682
      · exact g2
      · exact coreArithmeticDef_2204
    exact lt_irrefl _ ((Finset.sup_lt_iff (lt_of_le_of_lt bot_le hlt)).mpr fun i _ => core_arithmetic_eq_lem_7230 i)
  have h_le_hyp_10988 : S.polynomial_rings_lt_lem_158 ((u 0 + u 1) / u 1) < 1 := by
    rw [Valuation.map_div, div_lt_one₀ (zero_lt_iff.mpr (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (coeff_ne_zero_of_val_lem 1)))]
    exact hc0
  have h_le_hyp_11460 : S.polynomial_rings_lt_lem_158 ((u 2 + u 3) / u 3) < 1 := by
    rw [h_step_hyp_58708, Valuation.map_div, Valuation.map_neg,
      div_lt_one₀ (zero_lt_iff.mpr (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (coeff_ne_zero_of_val_lem 3))), ← h13]
    exact hc0
  have hd : ∀ d, S.w d ((u 0 + u 1) / u 1) < 1 ∧ S.w d ((u 2 + u 3) / u 3) < 1 := fun d =>
    ⟨combinatorics_graph_lt_lem_96 (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (div_ne_zero hoff (coeff_ne_zero_of_val_lem 1))) (S.prop_fld_810 _)
        (S.size d _) h_le_hyp_10988,
      combinatorics_graph_lt_lem_96 (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (div_ne_zero (hu.off 2 3 (by decide)) (coeff_ne_zero_of_val_lem 3)))
        (S.prop_fld_810 _) (S.size d _) h_le_hyp_11460⟩
  have e0 := combinatorics_graph_eq_lem_2930 (D := D) S.polynomial_rings_lt_lem_158 S.δ0 u (coeff_ne_zero_of_val_lem 3) (combinatorics_graph_eq_lem_3258 S.polynomial_rings_lt_lem_158 (coeff_ne_zero_of_val_lem 1) h_le_hyp_10988)
    (combinatorics_graph_eq_lem_3258 S.polynomial_rings_lt_lem_158 (coeff_ne_zero_of_val_lem 3) h_le_hyp_11460)
  rw [hA] at e0
  refine ⟨?_, ?_, fun d => combinatorics_graph_eq_lem_2930 (D := D) (S.w d) (S.δ d) u (coeff_ne_zero_of_val_lem 3)
    (combinatorics_graph_eq_lem_3258 _ (coeff_ne_zero_of_val_lem 1) (hd d).1) (combinatorics_graph_eq_lem_3258 _ (coeff_ne_zero_of_val_lem 3) (hd d).2)⟩
  · simpa using e0.1
  · simpa using e0.2

theorem combinatorics_graph_lt_lem_406 {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y z : F}
    (hy : w y ^ 2 < Θ) (hz : w z ^ 2 < Θ) : w (y + z) ^ 2 < Θ := by
  refine lt_of_le_of_lt (pow_le_pow_left₀ zero_le (w.map_add y z) 2) ?_
  rcases max_choice (w y) (w z) with h | h <;> rw [h] <;> assumption

theorem combinatorics_graph_lt_lem_296 {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y z : F}
    (hy : w y ^ 2 < Θ) (hz : w z ^ 2 < Θ) : w (y - z) ^ 2 < Θ := by
  rw [sub_eq_add_neg]
  exact combinatorics_graph_lt_lem_406 w hy (by rwa [Valuation.map_neg])

theorem combinatorics_graph_lt_lem_802 {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y z : F}
    (hy : w y ^ 2 < Θ) (hz : w z ≤ 1) : w (y * z) ^ 2 < Θ := by
  rw [map_mul]
  exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le (mul_le_of_le_one_right zero_le hz) 2) hy

theorem combinatorics_graph_lt_lem_700 {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y : F}
    (hy : w y ^ 2 < Θ) (hΘ : Θ < 1) : w y < 1 :=
  (pow_lt_one_iff_of_nonneg zero_le two_ne_zero).mp (hy.trans hΘ)

theorem combinatorics_graph_lt_lem_40 {x Θ t : Γ} (h_le_hyp_6660 : Θ ≠ 0) (h_le_hyp_10286 : Θ < 1) (ht : t < 1)
    (hx : x ^ 7 ≤ max (t ^ 7 * Θ ^ 4) (Θ ^ 7)) : x ^ 2 < Θ := by
  have hpos : 0 < Θ := zero_lt_iff.mpr h_le_hyp_6660
  by_contra hc
  push Not at hc
  have h1 : Θ ^ 7 ≤ max (t ^ 7 * Θ ^ 4) (Θ ^ 7) ^ 2 := by
    calc Θ ^ 7 ≤ (x ^ 2) ^ 7 := pow_le_pow_left₀ zero_le hc 7
      _ = (x ^ 7) ^ 2 := by rw [← pow_mul, ← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ zero_le hx 2
  rcases max_choice (t ^ 7 * Θ ^ 4) (Θ ^ 7) with h | h <;> rw [h] at h1
  · have h_le_hyp_13384 : t ^ 14 * Θ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right zero_le h_le_hyp_10286.le) (pow_lt_one₀ zero_le ht (by norm_num))
    have e : (t ^ 7 * Θ ^ 4) ^ 2 = (t ^ 14 * Θ) * Θ ^ 7 := by
      rw [mul_assoc, ← pow_succ', mul_pow, ← pow_mul, ← pow_mul]
    rw [e] at h1
    exact absurd h1 (not_le.mpr (mul_lt_of_lt_one_left (pow_pos hpos 7) h_le_hyp_13384))
  · rw [← pow_mul] at h1
    exact absurd h1 (not_le.mpr (pow_lt_pow_right_of_lt_one₀ hpos h_le_hyp_10286 (by norm_num)))

theorem combinatorics_graph_eq_lem_5584 {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} {a c : F}
    (hc : w c ≤ N) (hs : w (a + c) < N) : w a = N → w c = N := by
  intro h
  by_contra hc'
  have hlt : w c < w a := h ▸ lt_of_le_of_ne hc hc'
  rw [w.map_add_eq_of_lt_left hlt, h] at hs
  exact lt_irrefl _ hs

theorem combinatorics_graph_eq_lem_3512 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b x : F) (hx : x ≠ 0) (h_coeff_ne_zero_hyp_14 : D x ≠ 0) (hbx : b - x ≠ 0) :
    D b / (D x / x) = b + D ((b - x) / x) / ((b - x) / x) / (D x / x) * (b - x) := by
  rw [Derivation.leibniz_div, map_sub, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_4026 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b x t : F) (hx : x ≠ 0) (h_coeff_ne_zero_hyp_14 : D x ≠ 0) (hβ : D b / (D x / x) = b + t * (b - x)) :
    D (D b / (D x / x)) / (D x / x) =
      D b / (D x / x) + D t / (D x / x) * (b - x) + t * (D b / (D x / x) - x) := by
  have e : D (D b / (D x / x)) = D (b + t * (b - x)) := by rw [hβ]
  rw [e, map_add, Derivation.leibniz, map_sub, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_lt_lem_140 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) {L Θ : Γ}
    (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (IsConvexMeasureExistsPred82 : IsCoreArithmeticLePred266 u S Θ) (hT : IsWittSubspaceLePred160 u S Θ) (hM : ConvexMeasureNs1152 u S) :
    S.polynomial_rings_lt_lem_158 ((u 0 + u 1) / u 3) ^ 2 < Θ ∧ S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D u) ^ 2 < Θ ∧ S.polynomial_rings_lt_lem_158 (D ((u 0 + u 1) / u 3) / lam D
      u) ^ 2 < Θ ∧
    S.polynomial_rings_lt_lem_158 (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u) ^ 2 < Θ := by
  obtain ⟨hx1, -, -⟩ := combinatorics_graph_iff_lem_66 hu S hN IsConvexMeasureExistsPred82 hT hM
  unfold IsCoreArithmeticNeZeroPred28 at hN
  obtain ⟨h_le_hyp_4022, -, h_le_hyp_6660, -, h_le_hyp_2356, h_step_hyp_19804, -⟩ := hN
  unfold LevelSeven.One at h_step_hyp_19804
  obtain ⟨hL, hlt, hH, -⟩ := h_step_hyp_19804
  have coeff_ne_zero_of_val_lem := hu.ne
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have h_le_hyp_10286 : Θ < 1 := h_le_hyp_2356
  have hpos : 0 < Θ := zero_lt_iff.mpr h_le_hyp_6660
  have hle : ∀ i, S.polynomial_rings_lt_lem_158 (u i) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 u := fun i =>
    Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (u i)) (Finset.mem_univ i)
  have h23 : S.polynomial_rings_lt_lem_158 (u 2 + u 3) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    have hs := hu.eq
    rw [Fin.sum_univ_four] at hs
    have : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hs
    rw [this, Valuation.map_neg]
    exact hlt
  have h_step_hyp_31906 : S.polynomial_rings_lt_lem_158 (u 1) = S.polynomial_rings_lt_lem_158 (u 3) := by
    rw [map_div₀] at hx1
    exact (div_eq_one_iff_eq ((S.polynomial_rings_lt_lem_158.ne_zero_iff).mpr (coeff_ne_zero_of_val_lem 3))).mp hx1
  have linear_recurrence_eq_lem_486 : S.polynomial_rings_lt_lem_158 (u 1) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.polynomial_rings_lt_lem_158 (u i))
    have hk' : S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u := hk.symm
    fin_cases k
    · exact combinatorics_graph_eq_lem_5584 S.polynomial_rings_lt_lem_158 (hle 1) hlt hk'
    · exact hk'
    · exact h_step_hyp_31906.trans (combinatorics_graph_eq_lem_5584 S.polynomial_rings_lt_lem_158 (hle 3) h23 hk')
    · exact h_step_hyp_31906.trans hk'
  have linear_recurrence_eq_lem_476 : S.polynomial_rings_lt_lem_158 (u 0) = norm_le_lem S.polynomial_rings_lt_lem_158 u :=
    combinatorics_graph_eq_lem_5584 S.polynomial_rings_lt_lem_158 (hle 0) (by rwa [add_comm]) linear_recurrence_eq_lem_486
  have linear_recurrence_eq_lem_320 : S.polynomial_rings_lt_lem_158 (u 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u := h_step_hyp_31906.symm.trans linear_recurrence_eq_lem_486
  have linear_recurrence_eq_lem_500 : S.polynomial_rings_lt_lem_158 (u 2) = norm_le_lem S.polynomial_rings_lt_lem_158 u :=
    combinatorics_graph_eq_lem_5584 S.polynomial_rings_lt_lem_158 (hle 2) (by rwa [add_comm]) linear_recurrence_eq_lem_320
  have val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 u ≠ 0 := linear_recurrence_eq_lem_486 ▸ (S.polynomial_rings_lt_lem_158.ne_zero_iff).mpr (coeff_ne_zero_of_val_lem 1)
  have h_eq_hyp_608 : core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u = u := by
    unfold core_arithmetic_eq_lem_22340
    simp [linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320]
  rw [h_eq_hyp_608] at hL hH
  unfold MatrixLinearNs2836 at hH
  obtain ⟨-, h_le_hyp_9744, h_le_hyp_6268, -, -⟩ := hH linear_recurrence_eq_lem_320
  have hb : S.polynomial_rings_lt_lem_158 ((u 0 + u 1) / u 3) ^ 2 < Θ := combinatorics_graph_lt_lem_40 h_le_hyp_6660 h_le_hyp_10286 h2 h_le_hyp_9744
  have h_eq_hyp_6922 : S.polynomial_rings_lt_lem_158 (u 0 / u 1) = 1 := by rw [map_div₀, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, div_self val_fld_4070]
  have htA : S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D u) ^ 2 < Θ := by
    rw [map_mul, h_eq_hyp_6922, one_mul, map_pow, hx1, one_pow, div_one] at h_le_hyp_6268
    exact combinatorics_graph_lt_lem_40 h_le_hyp_6660 h_le_hyp_10286 h2 h_le_hyp_6268
  have val_fld_4140 : lam D u = D (u 1 / u 3) / (u 1 / u 3) := rfl
  have h_step_hyp_61424 : u 1 / u 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have h_le_hyp_11608 : lam D u ≠ 0 := fun h => h_le_hyp_4022 (by rw [← hL, h, map_zero])
  have hDX : D (u 1 / u 3) ≠ 0 := by
    intro h
    apply h_le_hyp_11608
    rw [val_fld_4140, h, zero_div]
  have hb1 : S.polynomial_rings_lt_lem_158 ((u 0 + u 1) / u 3) < 1 := combinatorics_graph_lt_lem_700 S.polynomial_rings_lt_lem_158 hb h_le_hyp_10286
  have h_step_hyp_52056 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D u) < 1 := combinatorics_graph_lt_lem_700 S.polynomial_rings_lt_lem_158 htA h_le_hyp_10286
  have hbx : (u 0 + u 1) / u 3 - u 1 / u 3 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, hx1] at hb1
    exact lt_irrefl _ hb1
  have h_step_hyp_23268 : S.polynomial_rings_lt_lem_158 ((u 0 + u 1) / u 3 - u 1 / u 3) ≤ 1 :=
    (S.polynomial_rings_lt_lem_158.map_sub _ _).trans (max_le hb1.le hx1.le)
  have hq : u 0 / u 1 = ((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3) := by
    field_simp [coeff_ne_zero_of_val_lem 1, coeff_ne_zero_of_val_lem 3]
    ring
  have h_step_hyp_7386 : artinGaloisDef_970 D u = D (((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3)) /
      (((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3)) / (D (u 1 / u 3) / (u 1 / u 3)) := by
    unfold artinGaloisDef_970 artinGaloisDef_26 lam artinGaloisDef_26
    rw [hq]
  have h_le_hyp_5088 : D ((u 0 + u 1) / u 3) / (D (u 1 / u 3) / (u 1 / u 3)) =
      (u 0 + u 1) / u 3 + artinGaloisDef_970 D u * ((u 0 + u 1) / u 3 - u 1 / u 3) := by
    rw [h_step_hyp_7386]
    exact combinatorics_graph_eq_lem_3512 D _ _ h_step_hyp_61424 hDX hbx
  have hβ : S.polynomial_rings_lt_lem_158 (D ((u 0 + u 1) / u 3) / (D (u 1 / u 3) / (u 1 / u 3))) ^ 2 < Θ := by
    rw [h_le_hyp_5088]
    exact combinatorics_graph_lt_lem_406 S.polynomial_rings_lt_lem_158 hb (combinatorics_graph_lt_lem_802 S.polynomial_rings_lt_lem_158 htA h_step_hyp_23268)
  have h_le_hyp_2972 : S.polynomial_rings_lt_lem_158 (D ((u 0 + u 1) / u 3) / (D (u 1 / u 3) / (u 1 / u 3)) - u 1 / u 3) ≤ 1 :=
    (S.polynomial_rings_lt_lem_158.map_sub _ _).trans (max_le (combinatorics_graph_lt_lem_700 S.polynomial_rings_lt_lem_158 hβ h_le_hyp_10286).le hx1.le)
  have deriv_card_coeff_prop_lem : S.polynomial_rings_lt_lem_158 (IsAbsPropPred2 D u 1) ^ 2 < Θ := by
    have hz := IsConvexMeasureExistsPred82.1
    unfold submoduleDef_176 at hz
    rw [if_pos (linear_recurrence_eq_lem_500.trans linear_recurrence_eq_lem_320.symm), h_eq_hyp_608] at hz
    unfold polynomialRingsDef_754 at hz
    rw [if_neg (by rw [linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486]; exact lt_irrefl _)] at hz
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, mul_comm,
      mul_div_assoc, ← pow_three', div_self (pow_ne_zero 3 val_fld_4070), mul_one] at hz
    have hsq : (S.polynomial_rings_lt_lem_158 (IsAbsPropPred2 D u 1) ^ 2) ^ 2 ≤ (S.polynomial_rings_lt_lem_158 2 ^ 2 * Θ) ^ 2 := by
      rw [← pow_mul, mul_pow, ← pow_mul]
      exact hz
    have := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hsq
    exact lt_of_le_of_lt this (mul_lt_of_lt_one_left hpos (pow_lt_one₀ zero_le h2 two_ne_zero))
  have h_step_hyp_26838 : D (artinGaloisDef_970 D u) / (D (u 1 / u 3) / (u 1 / u 3)) = IsAbsPropPred2 D u 1 - artinGaloisDef_970 D u - artinGaloisDef_970 D u ^ 2 := by
    unfold IsAbsPropPred2
    rw [val_fld_4140]
    ring
  have h_step_hyp_34164 : S.polynomial_rings_lt_lem_158 (D (artinGaloisDef_970 D u) / (D (u 1 / u 3) / (u 1 / u 3))) ^ 2 < Θ := by
    rw [h_step_hyp_26838, pow_two (artinGaloisDef_970 D u)]
    exact combinatorics_graph_lt_lem_296 S.polynomial_rings_lt_lem_158 (combinatorics_graph_lt_lem_296 S.polynomial_rings_lt_lem_158 deriv_card_coeff_prop_lem htA) (combinatorics_graph_lt_lem_802 S.polynomial_rings_lt_lem_158 htA h_step_hyp_52056.le)
  rw [val_fld_4140]
  refine ⟨hb, htA, hβ, ?_⟩
  rw [combinatorics_graph_eq_lem_4026 D _ _ _ h_step_hyp_61424 hDX h_le_hyp_5088]
  exact combinatorics_graph_lt_lem_406 S.polynomial_rings_lt_lem_158 (combinatorics_graph_lt_lem_406 S.polynomial_rings_lt_lem_158 hβ (combinatorics_graph_lt_lem_802 S.polynomial_rings_lt_lem_158 h_step_hyp_34164 h_step_hyp_23268))
    (combinatorics_graph_lt_lem_802 S.polynomial_rings_lt_lem_158 htA h_le_hyp_2972)

theorem combinatorics_graph_lt_lem_430 {complexAnalyticDef_38 t m Θ Y : Γ} (core_arithmetic_exists_lem_718 : complexAnalyticDef_38 ≠ 0) (ht : t ≤ complexAnalyticDef_38 * m) (hm : m ^ 2 < Θ)
    (hY : complexAnalyticDef_38 ^ 4 * Θ ^ 2 ≤ Y) : t ^ 4 < Y := by
  calc t ^ 4 ≤ (complexAnalyticDef_38 * m) ^ 4 := pow_le_pow_left₀ zero_le ht 4
    _ = complexAnalyticDef_38 ^ 4 * (m ^ 2) ^ 2 := by rw [mul_pow, ← pow_mul]
    _ < complexAnalyticDef_38 ^ 4 * Θ ^ 2 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hm zero_le two_ne_zero)
          (pow_pos (zero_lt_iff.mpr core_arithmetic_exists_lem_718) 4)
    _ ≤ Y := hY

theorem abs_lt_lem_168 {a c Θ : Γ} (ha : a ^ 2 < Θ) (hc : c ^ 2 < Θ) : max a c ^ 2 < Θ := by
  rcases le_total a c with h | h
  · rw [max_eq_right h]; exact hc
  · rw [max_eq_left h]; exact ha

theorem combinatorics_graph_ne_zero_lem_444 {a Θ : Γ} (ha : a ^ 2 < Θ) (hΘ : Θ < 1) : a < 1 := by
  by_contra hc
  push Not at hc
  exact absurd (lt_of_le_of_lt (one_le_pow₀ hc) (ha.trans hΘ)) (lt_irrefl _)

theorem combinatorics_graph_eq_lem_4094 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b l β : F) (hx : x ≠ 0) (hbx : b - x ≠ 0) (hl : l ≠ 0) (h_coeff_ne_zero_hyp_14 : D x = l * x)
    (h_step_hyp_52604 : D b = l * β) : artinGaloisDef_26 D ((b - x) / x) / l = (β - b) / (b - x) := by
  simp only [artinGaloisDef_26, Derivation.leibniz_div, smul_eq_mul, map_sub, h_coeff_ne_zero_hyp_14, h_step_hyp_52604]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_6190 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b l β y : F) (hbx : b - x ≠ 0) (hl : l ≠ 0) (h_coeff_ne_zero_hyp_14 : D x = l * x) (h_step_hyp_52604 : D b = l * β)
    (h_step_hyp_32568 : D β = l * y) :
    D ((β - b) / (b - x)) / l = ((y - β) * (b - x) - (β - b) * (β - x)) / (b - x) ^ 2 := by
  simp only [Derivation.leibniz_div, smul_eq_mul, map_sub, h_coeff_ne_zero_hyp_14, h_step_hyp_52604, h_step_hyp_32568]
  field_simp

theorem combinatorics_graph_lt_lem_100 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) {L Θ : Γ}
    (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (IsConvexMeasureExistsPred82 : IsCoreArithmeticLePred266 u S Θ) (hT : IsWittSubspaceLePred160 u S Θ) (hM : ConvexMeasureNs1152 u S) :
    ∀ d, S.polynomial_rings_lt_lem_158 ((-(u 1 / u 3 * absDef_186 D (S.δ d) u 0)) - (-(u 1 / u 3 * absDef_186 D S.δ0 u 0))) ^ 4 < polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158
      S.δ0 u ∧
    S.polynomial_rings_lt_lem_158 ((2 * (u 1 * combinatoricsGraphDef_558 D (S.δ d) u / lam D u)) - (2 * (u 1 * combinatoricsGraphDef_558 D S.δ0 u / lam D u))) ^ 4 < polynomialRingsDef_766 D
      S.polynomial_rings_lt_lem_158 S.δ0 u := by
  intro d
  have coeff_ne_zero_of_val_lem := hu.ne
  have h1 : u 1 ≠ 0 := coeff_ne_zero_of_val_lem 1
  have h3 : u 3 ≠ 0 := coeff_ne_zero_of_val_lem 3
  have matrix_linear_le_lem_662 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  obtain ⟨hx1, -, -⟩ := combinatorics_graph_iff_lem_66 hu S hN IsConvexMeasureExistsPred82 hT hM
  obtain ⟨hb, htA, hβ, hy⟩ := combinatorics_graph_lt_lem_140 hu S hN IsConvexMeasureExistsPred82 hT hM
  obtain ⟨φ, hφ⟩ := S.compat d
  have he : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := by
    intro g
    have := hφ g
    simpa using this
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 (2 : F) ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact h_ne_zero_hyp_556
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by
    have := S.small
    simpa using this
  have h_le_hyp_10286 : Θ < 1 := hN.2.2.2.2.1
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have h_coeff_ne_zero_hyp_14 : D (u 1 / u 3) = lam D u * (u 1 / u 3) := by
    rw [lam, artinGaloisDef_26, div_mul_cancel₀ _ hx0]
  have matrix_linear_eq_zero_lem_508 : max (max (S.polynomial_rings_lt_lem_158 ((u 0 + u 1) / u 3)) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D u)))
      (max (S.polynomial_rings_lt_lem_158 (D ((u 0 + u 1) / u 3) / lam D u))
        (S.polynomial_rings_lt_lem_158 (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u))) ^ 2 < Θ :=
    abs_lt_lem_168 (abs_lt_lem_168 hb htA) (abs_lt_lem_168 hβ hy)
  set m := max (max (S.polynomial_rings_lt_lem_158 ((u 0 + u 1) / u 3)) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D u)))
      (max (S.polynomial_rings_lt_lem_158 (D ((u 0 + u 1) / u 3) / lam D u))
        (S.polynomial_rings_lt_lem_158 (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u))) with hm
  have artin_galois_exists_lem_376 : S.polynomial_rings_lt_lem_158 ((u 0 + u 1) / u 3) ≤ m := le_max_of_le_left (le_max_left _ _)
  have htm : S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D u) ≤ m := le_max_of_le_left (le_max_right _ _)
  have h_step_hyp_7330 : S.polynomial_rings_lt_lem_158 (D ((u 0 + u 1) / u 3) / lam D u) ≤ m := le_max_of_le_right (le_max_left _ _)
  have h_step_hyp_56996 : S.polynomial_rings_lt_lem_158 (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u) ≤ m :=
    le_max_of_le_right (le_max_right _ _)
  have hb1 := combinatorics_graph_ne_zero_lem_444 hb h_le_hyp_10286
  have h_le_hyp_2972 := combinatorics_graph_ne_zero_lem_444 hβ h_le_hyp_10286
  have hTm : S.polynomial_rings_lt_lem_158 (D (artinGaloisDef_970 D u) / lam D u) ≤ m := by
    rcases eq_or_ne (lam D u) 0 with hl | hl
    · simp [hl]
    have hbx : S.polynomial_rings_lt_lem_158 ((u 0 + u 1) / u 3 - u 1 / u 3) = 1 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hx1]; exact hb1)]
      exact hx1
    have h_ne_zero_hyp_1722 : (u 0 + u 1) / u 3 - u 1 / u 3 ≠ 0 := by
      intro h
      rw [h, map_zero] at hbx
      exact zero_ne_one hbx
    have h_step_hyp_52604 : D ((u 0 + u 1) / u 3) = lam D u * (D ((u 0 + u 1) / u 3) / lam D u) := by
      rw [mul_div_assoc']
      exact (mul_div_cancel_left₀ _ hl).symm
    have h_step_hyp_32568 : D (D ((u 0 + u 1) / u 3) / lam D u) =
        lam D u * (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u) := by
      field_simp
    have hq : u 0 / u 1 = ((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3) := by
      field_simp
      ring
    have h_step_hyp_22192 : artinGaloisDef_970 D u = (D ((u 0 + u 1) / u 3) / lam D u - (u 0 + u 1) / u 3) /
        ((u 0 + u 1) / u 3 - u 1 / u 3) := by
      rw [artinGaloisDef_970, hq]
      exact combinatorics_graph_eq_lem_4094 D _ _ _ _ hx0 h_ne_zero_hyp_1722 hl h_coeff_ne_zero_hyp_14 h_step_hyp_52604
    rw [h_step_hyp_22192, combinatorics_graph_eq_lem_6190 D _ _ _ _ _ h_ne_zero_hyp_1722 hl h_coeff_ne_zero_hyp_14 h_step_hyp_52604 h_step_hyp_32568, map_div₀, map_pow, hbx, one_pow,
      div_one]
    apply Valuation.map_sub_le
    · rw [map_mul, hbx, mul_one]
      exact Valuation.map_sub_le _ h_step_hyp_56996 h_step_hyp_7330
    · rw [map_mul, ← mul_one m]
      exact mul_le_mul' (Valuation.map_sub_le _ h_step_hyp_7330 artin_galois_exists_lem_376)
        (Valuation.map_sub_le _ h_le_hyp_2972.le hx1.le)
  have hK : φ * D (artinGaloisDef_970 D u) = φ * D (u 1 / u 3) / (u 1 / u 3) * (D (artinGaloisDef_970 D u) / lam D u) := by
    rcases eq_or_ne (lam D u) 0 with hl | hl
    · simp [artinGaloisDef_970, hl]
    · rw [h_coeff_ne_zero_hyp_14]
      field_simp
  refine ⟨combinatorics_graph_lt_lem_430 core_arithmetic_exists_lem_718 ?_ matrix_linear_eq_zero_lem_508 hT.1, combinatorics_graph_lt_lem_430 core_arithmetic_exists_lem_718 ?_ matrix_linear_eq_zero_lem_508 hT.1⟩
  · have coreArithmeticDef_2274 : (-(u 1 / u 3 * absDef_186 D (S.δ d) u 0)) - (-(u 1 / u 3 * absDef_186 D S.δ0 u 0)) =
        -(u 1 / u 3) * ((S.δ d (artinGaloisDef_970 D u) - S.δ0 (artinGaloisDef_970 D u) - φ * D (artinGaloisDef_970 D u)) -
          (S.δ d (u 1 / u 3) - S.δ0 (u 1 / u 3) - φ * D (u 1 / u 3)) / (u 1 / u 3) *
            (D (artinGaloisDef_970 D u) / lam D u)) := by
      simp only [absDef_186, zero_mul, add_zero]
      linear_combination (-(u 1 / u 3)) * hK
    rw [coreArithmeticDef_2274, map_mul, Valuation.map_neg, hx1, one_mul]
    apply Valuation.map_sub_le
    · exact (he _).trans (mul_le_mul' le_rfl htm)
    · rw [map_mul, map_div₀, hx1, div_one]
      exact mul_le_mul' ((he _).trans (by rw [hx1, mul_one])) hTm
  · rcases eq_or_ne (lam D u) 0 with hl | hl
    · simp [hl]
    have coreArithmeticDef_2274 : (2 * (u 1 * combinatoricsGraphDef_558 D (S.δ d) u / lam D u)) - (2 * (u 1 * combinatoricsGraphDef_558 D S.δ0 u / lam D u)) =
        (S.δ d (u 1 / u 3) - S.δ0 (u 1 / u 3) - φ * D (u 1 / u 3)) / (u 1 / u 3) *
          (D ((u 0 + u 1) / u 3) / lam D u) -
        (S.δ d ((u 0 + u 1) / u 3) - S.δ0 ((u 0 + u 1) / u 3) - φ * D ((u 0 + u 1) / u 3)) := by
      simp only [combinatoricsGraphDef_558, combinatoricsGraphDef_306, symbol]
      rw [h_coeff_ne_zero_hyp_14]
      field_simp
      ring
    rw [coreArithmeticDef_2274]
    apply Valuation.map_sub_le
    · rw [map_mul, map_div₀, hx1, div_one]
      exact mul_le_mul' ((he _).trans (by rw [hx1, mul_one])) h_step_hyp_7330
    · exact (he _).trans (mul_le_mul' le_rfl artin_galois_exists_lem_376)

theorem combinatorics_graph_lt_lem_38 {a b : Γ} (h : a ^ 2 < b) : a ^ 4 < b ^ 2 := by
  have h' : (a ^ 2) ^ 2 < b ^ 2 := pow_lt_pow_left₀ h zero_le two_ne_zero
  rwa [← pow_mul] at h'

theorem combinatorics_graph_eq_lem_1942 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (h1 : u 1 ≠ 0) (h3 : u 3 ≠ 0) : lam D (core_arithmetic_prop_lem_170 u) = -lam D u := by
  have he : (core_arithmetic_prop_lem_170 u) 1 / (core_arithmetic_prop_lem_170 u) 3 = (u 1 / u 3)⁻¹ := by
    simp [core_arithmetic_prop_lem_170, inv_div]
  simp only [lam, artinGaloisDef_26, he, Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_3094 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (hb : 1 + (u 0 + u 1) / u 3 ≠ 0) :
    artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u) = -(D ((u 0 + u 1) / u 3) / lam D u) / (1 + (u 0 + u 1) / u 3) := by
  have h3 := hu.ne 3
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : (core_arithmetic_prop_lem_170 u) 0 / (core_arithmetic_prop_lem_170 u) 1 = -(1 + (u 0 + u 1) / u 3) := by
    simp only [core_arithmetic_prop_lem_170]
    simp
    field_simp
    linear_combination hs
  rw [artinGaloisDef_970, h23, combinatorics_graph_eq_lem_1942 (hu.ne 1) h3]
  have hb' : -(1 + (u 0 + u 1) / u 3) ≠ 0 := neg_ne_zero.mpr hb
  simp only [artinGaloisDef_26, map_neg, map_add, Derivation.map_one_eq_zero, zero_add]
  by_cases hl : lam D u = 0
  · simp [hl]
  · field_simp

theorem combinatorics_graph_lt_lem_798 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) {L Θ : Γ}
    (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (IsConvexMeasureExistsPred82 : IsCoreArithmeticLePred266 u S Θ) (hT : IsWittSubspaceLePred160 u S Θ) (hM : ConvexMeasureNs1152 u S) :
    ∀ d, S.polynomial_rings_lt_lem_158 ((absDef_186 D (S.δ d) (core_arithmetic_prop_lem_170 u) 0) - (absDef_186 D S.δ0 (core_arithmetic_prop_lem_170 u) 0)) ^ 4 < polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
  intro d
  obtain ⟨h_le_hyp_1124, -, h_step_hyp_40198, h_step_hyp_41318⟩ := combinatorics_graph_lt_lem_140 hu S hN IsConvexMeasureExistsPred82 hT hM
  obtain ⟨-, -, h_le_hyp_6660, -, h_le_hyp_2356, -⟩ := hN
  have h_step_hyp_19990 := hT.1
  obtain ⟨φ, hφ⟩ := S.compat d
  have h1 := hu.ne 1
  have h3 := hu.ne 3
  have hφ' : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := by
    intro g
    simpa using hφ g
  have h_val_le_hyp_16 : S.polynomial_rings_lt_lem_158 2 ≤ 1 := by
    have := S.polynomial_rings_lt_lem_158.map_add 1 1
    rwa [one_add_one_eq_two, S.polynomial_rings_lt_lem_158.map_one, max_self] at this
  have h_le_hyp_11598 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := by
    rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
    exact two_ne_zero
  have h_le_hyp_10286 : Θ ≤ 1 := h_le_hyp_2356.le
  have h_lt_hyp_516 : ∀ a : Γ, a ^ 2 < Θ → a < 1 := by
    intro a ha
    by_contra hc
    push Not at hc
    exact absurd (ha.trans_le h_le_hyp_10286) (not_lt.mpr (one_le_pow₀ hc))
  have hb1 : S.polynomial_rings_lt_lem_158 (1 + (u 0 + u 1) / u 3) = 1 := Valuation.map_one_add_of_lt _ (h_lt_hyp_516 _ h_le_hyp_1124)
  have polynomial_rings_eq_lem_496 : 1 + (u 0 + u 1) / u 3 ≠ 0 := fun h => by
    rw [h, map_zero] at hb1
    exact zero_ne_one hb1
  have h_step_hyp_23630 := combinatorics_graph_eq_lem_3094 (K := K) (D := D) hu polynomial_rings_eq_lem_496
  have val_fld_4140 := combinatorics_graph_eq_lem_1942 (K := K) (D := D) h1 h3
  set matrix_det_ne_zero_of_lin_indep_lem_4 := (u 0 + u 1) / u 3 with h_ne_zero_hyp_1932
  set β := D matrix_det_ne_zero_of_lin_indep_lem_4 / lam D u with hβ
  set γ := D β / lam D u with hγ
  set matrix_linear_le_lem_412 := artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u) with h_step_hyp_13556
  set x' := (core_arithmetic_prop_lem_170 u) 1 / (core_arithmetic_prop_lem_170 u) 3 with hx'
  have h_log_height_le_hyp_4 : x' ≠ 0 := by simp [x', core_arithmetic_prop_lem_170, h1, h3]
  set h_step_hyp_27040 := lam D (core_arithmetic_prop_lem_170 u) with h_step_hyp_5274
  set E := D matrix_linear_le_lem_412 / h_step_hyp_27040 with hE
  have h_step_hyp_38680 : E = γ / (1 + matrix_det_ne_zero_of_lin_indep_lem_4) - β ^ 2 / (1 + matrix_det_ne_zero_of_lin_indep_lem_4) ^ 2 := by
    rw [hE, h_step_hyp_23630, val_fld_4140]
    by_cases hl : lam D u = 0
    · simp [hβ, hγ, hl]
    · have h_step_hyp_52604 : D matrix_det_ne_zero_of_lin_indep_lem_4 = β * lam D u := by rw [hβ]; field_simp
      have h_step_hyp_32568 : D β = γ * lam D u := by rw     [hγ]; field_simp
      rw [Derivation.leibniz_div, map_neg,          map_add, Derivation.map_one_eq_zero, zero_add, h_step_hyp_52604, h_step_hyp_32568]
      simp only [smul_eq_mul]
      field_simp
      ring
  have key : D matrix_linear_le_lem_412 = h_step_hyp_27040 * E := by
    by_cases hl : h_step_hyp_27040 = 0
    · have : matrix_linear_le_lem_412 = 0 := by
        simp only [matrix_linear_le_lem_412, artinGaloisDef_970]
        rw [show lam D (core_arithmetic_prop_lem_170 u) = 0 from hl, div_zero]
      rw [this, D.map_zero, hl, zero_mul]
    · rw [hE]
      field_simp
  have hyc : absDef_186 D (S.δ d) (core_arithmetic_prop_lem_170 u) 0 - absDef_186 D S.δ0 (core_arithmetic_prop_lem_170 u) 0 =
      (S.δ d matrix_linear_le_lem_412 - S.δ0 matrix_linear_le_lem_412 - φ * D matrix_linear_le_lem_412) - (S.δ d x' - S.δ0 x' - φ * D x') / x' * E +
        φ * (D matrix_linear_le_lem_412 - D x' / x' * E) := by
    show (S.δ d matrix_linear_le_lem_412 - S.δ d x' / x' * D matrix_linear_le_lem_412 / h_step_hyp_27040 + 0 * matrix_linear_le_lem_412 * 2 * mvpolyPolyDef_1070 D (S.δ d) (core_arithmetic_prop_lem_170 u)) -
      (S.δ0 matrix_linear_le_lem_412 - S.δ0 x' / x' * D matrix_linear_le_lem_412 / h_step_hyp_27040 + 0 * matrix_linear_le_lem_412 * 2 * mvpolyPolyDef_1070 D S.δ0 (core_arithmetic_prop_lem_170 u)) = _
    rw [hE]
    ring
  have hz : D matrix_linear_le_lem_412 - D x' / x' * E = 0 := sub_eq_zero.mpr key
  rw [hyc, hz, mul_zero, add_zero]
  set M := max (S.polynomial_rings_lt_lem_158 β) (max (S.polynomial_rings_lt_lem_158 γ) (S.polynomial_rings_lt_lem_158 β ^ 2)) with h_step_hyp_22732
  have h_step_hyp_32326 : S.polynomial_rings_lt_lem_158 matrix_linear_le_lem_412 = S.polynomial_rings_lt_lem_158 β := by
    rw [h_step_hyp_23630, map_div₀, Valuation.map_neg, hb1, div_one]
  have h_val_hyp_36 : S.polynomial_rings_lt_lem_158 E ≤ max (S.polynomial_rings_lt_lem_158 γ) (S.polynomial_rings_lt_lem_158 β ^ 2) := by
    rw [h_step_hyp_38680]
    refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_div₀, hb1, div_one]
    · rw [map_div₀, map_pow, map_pow, hb1, one_pow, div_one]
  have matrix_linear_eq_lem_6442 : S.polynomial_rings_lt_lem_158 ((S.δ d x' - S.δ0 x' - φ * D x') / x') ≤ S.polynomial_rings_lt_lem_158 2 := by
    have hx0 : S.polynomial_rings_lt_lem_158 x' ≠ 0 := (Valuation.ne_zero_iff _).mpr h_log_height_le_hyp_4
    rw [map_div₀]
    calc S.polynomial_rings_lt_lem_158 (S.δ d x' - S.δ0 x' - φ * D x') / S.polynomial_rings_lt_lem_158 x' ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 x' / S.polynomial_rings_lt_lem_158 x' := by
          gcongr <;> first | exact hφ' x' | exact zero_le
      _ = S.polynomial_rings_lt_lem_158 2 := by field_simp
  have hdiff : S.polynomial_rings_lt_lem_158 ((S.δ d matrix_linear_le_lem_412 - S.δ0 matrix_linear_le_lem_412 - φ * D matrix_linear_le_lem_412) -
      (S.δ d x' - S.δ0 x' - φ * D x') / x' * E) ≤ S.polynomial_rings_lt_lem_158 2 * M := by
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · refine (hφ' matrix_linear_le_lem_412).trans ?_
      rw [h_step_hyp_32326]
      gcongr
      exact le_max_left _ _
    · rw [map_mul]
      calc _ ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 E := by gcongr
        _ ≤ S.polynomial_rings_lt_lem_158 2 * M := by
          gcongr
          exact h_val_hyp_36.trans (le_max_right     _ _)
  have hM2 : M ^ 2 < Θ := by
    have h_le_hyp_2972 : S.polynomial_rings_lt_lem_158 β ^ 2 ≤ 1 := (h_step_hyp_40198.trans_le h_le_hyp_10286).le
    have h_lt_hyp_2202 : (S.polynomial_rings_lt_lem_158 β ^ 2) ^ 2 < Θ :=
      lt_of_le_of_lt (pow_le_of_le_one zero_le h_le_hyp_2972 two_ne_zero) h_step_hyp_40198
    rcases max_choice (S.polynomial_rings_lt_lem_158 β) (max (S.polynomial_rings_lt_lem_158 γ) (S.polynomial_rings_lt_lem_158 β ^ 2)) with h | h <;> rw [h_step_hyp_22732, h]
    · exact h_step_hyp_40198
    · rcases max_choice (S.polynomial_rings_lt_lem_158 γ) (S.polynomial_rings_lt_lem_158 β ^ 2) with h' | h' <;> rw [h']
      · exact h_step_hyp_41318
      · exact h_lt_hyp_2202
  calc _ ≤ (S.polynomial_rings_lt_lem_158 2 * M) ^ 4 := pow_le_pow_left₀ zero_le hdiff 4
    _ = S.polynomial_rings_lt_lem_158 2 ^ 4 * M ^ 4 := mul_pow _ _ _
    _ < S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 :=
        mul_lt_mul_of_pos_left (combinatorics_graph_lt_lem_38 hM2) (pow_pos (zero_lt_iff.mpr h_le_hyp_11598) 4)
    _ ≤ _ := h_step_hyp_19990

theorem combinatorics_graph_lt_lem_774 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ < matrixLinearDef_900 γ') :
    γ < γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe]
  exact Multiplicative.toAdd_lt.mp (Prod.Lex.lt_iff.mpr (Or.inl hl))

theorem combinatorics_graph_lt_lem_652 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : IsPolynomialRingsIffPred48 γ = IsPolynomialRingsIffPred48 γ')
    (hlt : γ < γ') : matrixLinearDef_900 γ < matrixLinearDef_900 γ' := by
  rcases lt_trichotomy (matrixLinearDef_900 γ) (matrixLinearDef_900 γ') with hl | hl | hl
  · exact hl
  · exact absurd (core_arithmetic_eq_lem_5866 h h' hl ho) hlt.ne
  · exact absurd (combinatorics_graph_lt_lem_774 h' h hl) (not_lt.mpr hlt.le)

theorem combinatorics_graph_eq_of_sum_lem_2 {F : Type} [Field F] (w : Valuation F Γ) {u : Fin 4 → F}
    (heq : ∑ i, u i = 0) (matrix_linear_le_lem_662 : w (u 0 + u 1) < w (u 1)) (h13 : w (u 1) ≤ w (u 3)) :
    core_arithmetic_eq_lem_22340 w u = u ∧ w (u 3) = norm_le_lem w u := by
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by
    rw [Fin.sum_univ_four] at heq
    linear_combination heq
  have h_step_hyp_51156 : w (u 2 + u 3) = w (u 0 + u 1) := by rw [h23, Valuation.map_neg]
  have h_step_hyp_48100 : ¬ w (u 1) < w (u 0) := by
    intro h
    have := w.map_add_eq_of_lt_left h
    rw [this] at matrix_linear_le_lem_662
    exact absurd (matrix_linear_le_lem_662.trans h) (lt_irrefl _)
  have h32 : ¬ w (u 3) < w (u 2) := by
    intro h
    have := w.map_add_eq_of_lt_left h
    rw [this] at h_step_hyp_51156
    rw [h_step_hyp_51156] at h
    exact absurd ((h.trans matrix_linear_le_lem_662).trans_le h13) (lt_irrefl _)
  have h2' : ¬ w (u 2) < w (u 3) := by
    intro h
    have := w.map_add_eq_of_lt_right h
    rw [this] at h_step_hyp_51156
    rw [← h_step_hyp_51156] at matrix_linear_le_lem_662
    exact absurd (matrix_linear_le_lem_662.trans_le h13) (lt_irrefl _)
  refine ⟨?_, ?_⟩
  · funext i
    simp [core_arithmetic_eq_lem_22340, h_step_hyp_48100, h32]
  · refine le_antisymm (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)) ?_
    refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact (not_lt.mp h_step_hyp_48100).trans h13
    · exact h13
    · exact not_lt.mp h32
    · exact le_rfl

theorem combinatorics_graph_lt_of_sum_lem_2 {F : Type} [Field F] (w : Valuation F Γ) {u : Fin 4 → F}
    (heq : ∑ i, u i = 0) (h13 : w (u 1) = w (u 3)) (hlt : w (u 0 + u 1) < norm_le_lem w u) :
    w (u 0 + u 1) < w (u 1) := by
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by
    rw [Fin.sum_univ_four] at heq
    linear_combination heq
  have h_step_hyp_51156 : w (u 2 + u 3) = w (u 0 + u 1) := by rw [h23, Valuation.map_neg]
  have hle : w (u 1) ≤ norm_le_lem w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 1)
  rcases hle.lt_or_eq with h1 | h1
  · exfalso
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    change norm_le_lem w u = w (u i) at hi
    fin_cases i
    · simp only [Fin.zero_eta] at hi
      rw [hi] at h1 hlt
      rw [w.map_add_eq_of_lt_left h1] at hlt
      exact lt_irrefl _ hlt
    · simp only [Fin.mk_one] at hi
      rw [hi] at h1
      exact lt_irrefl _ h1
    · simp only [Fin.reduceFinMk] at hi
      rw [hi, h13] at h1
      rw [hi, ← h_step_hyp_51156, w.map_add_eq_of_lt_left h1] at hlt
      exact lt_irrefl _ hlt
    · simp only [Fin.reduceFinMk] at hi
      rw [hi, h13] at h1
      exact lt_irrefl _ h1
  · rw [h1]
    exact hlt

theorem combinatorics_graph_le_lem_2094 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) {L Θ : Γ}
    (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (IsConvexMeasureExistsPred82 : IsCoreArithmeticLePred266 u S Θ) (hT : IsWittSubspaceLePred160 u S Θ) (hM : ConvexMeasureNs1152 u S) :
    S.polynomial_rings_lt_lem_158 (2 * (u 1 * combinatoricsGraphDef_558 D S.δ0 u / lam D u)) ^ 4 ≤ polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u ∧ ∀ d, S.w d (u 1 / u 3) < 1 →
    S.w d (2 * (u 1 * combinatoricsGraphDef_558 D (S.δ d) u / lam D u)) ^ 2 = S.polynomial_rings_lt_lem_158 (2 * (u 1 * combinatoricsGraphDef_558 D S.δ0 u / lam D u)) ^
      2 * S.w d (u 1 / u 3) := by
  have h_ne_zero_hyp_740 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := by
    rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
    exact two_ne_zero
  have hx1 : S.polynomial_rings_lt_lem_158 (u 1 / u 3) = 1 := (combinatorics_graph_iff_lem_66 hu S hN IsConvexMeasureExistsPred82 hT hM).1
  have h_eq_hyp_6138 : S.polynomial_rings_lt_lem_158 (u 3) ≠ 0 := (S.polynomial_rings_lt_lem_158.ne_zero_iff).mpr (hu.ne 3)
  have h13 : S.polynomial_rings_lt_lem_158 (u 1) = S.polynomial_rings_lt_lem_158 (u 3) := by
    rw [map_div₀] at hx1
    exact (div_eq_one_iff_eq h_eq_hyp_6138).mp hx1
  obtain ⟨-, h_eq_hyp_2556, h_ne_zero_hyp_280, -⟩ := hN.2.2.2.2.2.1
  have matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (u 0 + u 1) < S.polynomial_rings_lt_lem_158 (u 1) := combinatorics_graph_lt_of_sum_lem_2 S.polynomial_rings_lt_lem_158 hu.eq h13 h_eq_hyp_2556
  obtain ⟨h_step_hyp_57082, core_arithmetic_le_lem_1142⟩ := combinatorics_graph_eq_of_sum_lem_2 S.polynomial_rings_lt_lem_158 hu.eq matrix_linear_le_lem_662 h13.le
  rw [h_step_hyp_57082] at h_ne_zero_hyp_280
  have h_lt_hyp_1466 := (h_ne_zero_hyp_280 core_arithmetic_le_lem_1142).2.2.2.2
  simp only [matrix_linear_le_lem_662, ↓reduceIte, hx1, mul_one] at h_lt_hyp_1466
  refine ⟨?_, ?_⟩
  · rw [map_mul, mul_pow, show S.polynomial_rings_lt_lem_158 (u 1 * combinatoricsGraphDef_558 D S.δ0 u / lam D u) ^ 4 =
      (S.polynomial_rings_lt_lem_158 (u 1 * combinatoricsGraphDef_558 D S.δ0 u / lam D u) ^ 2) ^ 2 by rw [← pow_mul], h_lt_hyp_1466]
    exact hT.1
  · intro d hd
    have h_ne_zero_hyp_1560 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
    have hlg : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (u 0 + u 1)) < matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (u 1)) :=
      combinatorics_graph_lt_lem_652 ((S.polynomial_rings_lt_lem_158.ne_zero_iff).mpr h_ne_zero_hyp_1560) ((S.polynomial_rings_lt_lem_158.ne_zero_iff).mpr (hu.ne 1))
        (by rw [S.prop_fld_810, S.prop_fld_810]) matrix_linear_le_lem_662
    have h_step_hyp_41450 : S.w d (u 0 + u 1) < S.w d (u 1) := by
      apply combinatorics_graph_lt_lem_774 ((S.w d).ne_zero_iff.mpr h_ne_zero_hyp_1560) ((S.w d).ne_zero_iff.mpr (hu.ne 1))
      rw [S.size, S.size]
      exact hlg
    have h_step_hyp_23546 : S.w d (u 3) ≠ 0 := ((S.w d).ne_zero_iff).mpr (hu.ne 3)
    have h_step_hyp_59542 : S.w d (u 1) ≤ S.w d (u 3) := by
      rw [map_div₀] at hd
      have := (div_lt_one₀ (zero_lt_iff.mpr h_step_hyp_23546)).mp hd
      exact this.le
    obtain ⟨-, -, h_step_hyp_52890, -⟩ := hN.2.2.2.2.2.2 d
    obtain ⟨h_step_hyp_18056, hnd⟩ := combinatorics_graph_eq_of_sum_lem_2 (S.w d) hu.eq h_step_hyp_41450 h_step_hyp_59542
    rw [h_step_hyp_18056] at h_step_hyp_52890
    have h_disjoint_hyp_26 := (h_step_hyp_52890 hnd).2.2.2.2
    simp only [h_step_hyp_41450, ↓reduceIte] at h_disjoint_hyp_26
    have h_step_hyp_43548 : S.w d 2 = S.polynomial_rings_lt_lem_158 2 := by
      have h_ne_zero_hyp_150 : S.w d 2 ≠ 0 := by
        rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
        exact two_ne_zero
      refine core_arithmetic_eq_lem_5866 h_ne_zero_hyp_150 h_ne_zero_hyp_740 (S.size d 2) ?_
      rw [S.prop_fld_810, ← map_ofNat (algebraMap K F) 2]
      exact S.const d 2
    rw [map_mul, map_mul, mul_pow, mul_pow, h_disjoint_hyp_26, h_lt_hyp_1466, h_step_hyp_43548]
    exact (mul_assoc _ _ _).symm

theorem combinatorics_graph_eq_lem_3654 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 p K F D) (g h : F) (hle : ∀ d, IsPolynomialRingsIffPred48 (S.w d h) ≤ 2 * IsPolynomialRingsIffPred48 (S.w d g)) :
    ∀ d, IsPolynomialRingsIffPred48 (S.w d h) = 2 * IsPolynomialRingsIffPred48 (S.w d g) := by
  intro d
  classical
  set T : Finset S.Dir := ((S.fin g).union (S.fin h)).toFinset with hT
  have hg : ∑ᶠ e, IsPolynomialRingsIffPred48 (S.w e g) = ∑ e ∈ T, IsPolynomialRingsIffPred48 (S.w e g) := by
    apply finsum_eq_sum_of_support_subset
    intro e he
    simp only [hT, Set.Finite.coe_toFinset]
    exact Or.inl he
  have hh : ∑ᶠ e, IsPolynomialRingsIffPred48 (S.w e h) = ∑ e ∈ T, IsPolynomialRingsIffPred48 (S.w e h) := by
    apply finsum_eq_sum_of_support_subset
    intro e he
    simp only [hT, Set.Finite.coe_toFinset]
    exact Or.inr he
  have hs : ∑ e ∈ T, (2 * IsPolynomialRingsIffPred48 (S.w e g) - IsPolynomialRingsIffPred48 (S.w e h)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hg, ← hh, S.sum g, S.sum h]
    simp
  have hnn : ∀ e, 0 ≤ 2 * IsPolynomialRingsIffPred48 (S.w e g) - IsPolynomialRingsIffPred48 (S.w e h) := fun e => by linarith [hle e]
  by_contra coeff_ne_zero_of_val_lem
  have hmem : d ∈ T := by
    simp only [hT, Set.Finite.mem_toFinset, Set.mem_union]
    by_contra hc
    apply coeff_ne_zero_of_val_lem
    simp only [not_or, Set.mem_ofPred_eq, not_not] at hc
    rw [hc.1, hc.2]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hs d hmem
  omega

theorem combinatorics_graph_lt_lem_66 {F : Type} [Field F] (w : Valuation F Γ) {C : Γ} {a b : F}
    (ha : w a ^ 2 < C) (hb : w b ^ 2 < C) : w (a + b) ^ 2 < C := by
  rcases le_total (w a) (w b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le ((w.map_add a b).trans (max_le h le_rfl)) 2) hb
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le ((w.map_add a b).trans (max_le le_rfl h)) 2) ha

theorem combinatorics_graph_lt_lem_50 {F : Type} [Field F] (w : Valuation F Γ) {C : Γ} {a b : F}
    (ha : w a ^ 2 < C) (hb : w b ^ 2 < C) : w (a - b) ^ 2 < C := by
  rw [sub_eq_add_neg]
  exact combinatorics_graph_lt_lem_66 w ha (by rwa [Valuation.map_neg])

theorem combinatorics_graph_lt_lem_812 {F : Type} [Field F] (w : Valuation F Γ) {e : F} {c m Θ : Γ} (hc : c ≠ 0)
    (he : w e ≤ c * m) (hm : m ^ 2 < Θ) : w e ^ 2 < c ^ 2 * Θ := by
  calc w e ^ 2 ≤ (c * m) ^ 2 := pow_le_pow_left₀ zero_le he 2
    _ = c ^ 2 * m ^ 2 := mul_pow _ _ _
    _ < c ^ 2 * Θ := mul_lt_mul_of_pos_left hm (pow_pos (zero_lt_iff.mpr hc) 2)

theorem abs_eq_zero_lem_436 {a b Θ : Γ} (ha : a ^ 2 < Θ) (hb : b ^ 2 < Θ) : max a b ^ 2 < Θ := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem combinatorics_graph_eq_zero_lem_630 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : ConvexMeasureNs14 2 w δ) : δ 0 = 0 := by
  have h1 := h.add 0 0
  rw [add_zero, map_zero, max_self, mul_zero] at h1
  have h2 := (Valuation.zero_iff w).mp (le_antisymm h1 zero_le)
  linear_combination -h2

theorem combinatorics_graph_le_lem_826 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : ConvexMeasureNs14 2 w δ) (g : F) : w (δ (-g) + δ g) ≤ w 2 * w g := by
  have h1 := h.add g (-g)
  rw [add_neg_cancel, combinatorics_graph_eq_zero_lem_630 h, Valuation.map_neg, max_self, Nat.cast_ofNat] at h1
  have h2 : δ (-g) + δ g = -(0 - δ g - δ (-g)) := by ring
  rwa [h2, Valuation.map_neg]

theorem combinatorics_graph_eq_lem_6116 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x g h : F) :
    (δ (g + h) - δ x * D (g + h) / D x) - (δ g - δ x * D g / D x) - (δ h - δ x * D h / D x) =
      δ (g + h) - δ g - δ h := by
  rw [map_add]; ring

theorem combinatorics_graph_eq_lem_2412 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x g : F) :
    (δ (-g) - δ x * D (-g) / D x) + (δ g - δ x * D g / D x) = δ (-g) + δ g := by
  rw [map_neg]; ring

theorem combinatorics_graph_eq_lem_5656 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x g h : F) :
    (δ (g * h) - δ x * D (g * h) / D x) - g * (δ h - δ x * D h / D x) -
      h * (δ g - δ x * D g / D x) = δ (g * h) - g * δ h - h * δ g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem combinatorics_graph_prop_lem_540 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) {L Θ : Γ}
    (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (IsConvexMeasureExistsPred82 : IsCoreArithmeticLePred266 u S Θ) (hT : IsWittSubspaceLePred160 u S Θ) (hM : ConvexMeasureNs1152 u S) :
    S.polynomial_rings_lt_lem_158 ((-(u 1 / u 3 * absDef_186 D S.δ0 u 0)) - (u 1 / u 3) * ((S.δ0 (D ((u 0 + u 1) / u 3) / lam D u) -
      S.δ0 (u 1 / u 3) * D (D ((u 0 + u 1) / u 3) / lam D u) / D (u 1 / u 3)) - (S.δ0 ((u 0 + u 1) /
      u 3) - S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3))) / ((u 1 / u 3) - ((u 0 + u
      1) / u 3))) ^ 4 < polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
  obtain ⟨hx1, -, -⟩ := combinatorics_graph_iff_lem_66 hu S hN IsConvexMeasureExistsPred82 hT hM
  obtain ⟨hb, htA, hβ, -⟩ := combinatorics_graph_lt_lem_140 hu S hN IsConvexMeasureExistsPred82 hT hM
  have hTop := hT.1
  obtain ⟨-, -, h_le_hyp_6660, -, h_le_hyp_2356, h_step_hyp_19804, -⟩ := hN
  obtain ⟨-, hlt, h_step_hyp_11352, -⟩ := h_step_hyp_19804
  have coeff_ne_zero_of_val_lem := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have h_le_hyp_7358 : S.polynomial_rings_lt_lem_158 (u 3) ≠ 0 := (S.polynomial_rings_lt_lem_158.ne_zero_iff).mpr (coeff_ne_zero_of_val_lem 3)
  have h_step_hyp_40098 : S.polynomial_rings_lt_lem_158 (u 1) = S.polynomial_rings_lt_lem_158 (u 3) := by
    have h := hx1; rwa [map_div₀, div_eq_one_iff_eq h_le_hyp_7358] at h
  have hle : ∀ i, S.polynomial_rings_lt_lem_158 (u i) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 u := fun i =>
    Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (u i)) (Finset.mem_univ i)
  have hM1 : S.polynomial_rings_lt_lem_158 (u 1) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    refine le_antisymm (hle 1) (not_lt.mp fun h => ?_)
    have h3 : S.polynomial_rings_lt_lem_158 (u 3) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by rw [← h_step_hyp_40098]; exact h
    have h23 : S.polynomial_rings_lt_lem_158 (u 2 + u 3) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by
      have e : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
      rw [e, Valuation.map_neg]; exact hlt
    have h0 : S.polynomial_rings_lt_lem_158 (u 0) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by
      have e : u 0 = (u 0 + u 1) - u 1 := by ring
      rw [e]; exact S.polynomial_rings_lt_lem_158.map_sub_lt hlt h
    have h2 : S.polynomial_rings_lt_lem_158 (u 2) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by
      have e : u 2 = (u 2 + u 3) - u 3 := by ring
      rw [e]; exact S.polynomial_rings_lt_lem_158.map_sub_lt h23 h3
    have key : ∀ j, S.polynomial_rings_lt_lem_158 (u j) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by
      intro j; fin_cases j
      exacts [h0, h, h2, h3]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.polynomial_rings_lt_lem_158 (u i))
    exact (key i).ne hi.symm
  have h_step_hyp_41542 : S.polynomial_rings_lt_lem_158 (u 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u := h_step_hyp_40098.symm.trans hM1
  have h_lt_hyp_516 : S.polynomial_rings_lt_lem_158 (u 0 + u 1) < S.polynomial_rings_lt_lem_158 (u 1) := hlt.trans_eq hM1.symm
  have h_eq_hyp_608 : core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u = u := by
    have n1 : ¬ S.polynomial_rings_lt_lem_158 (u 1) < S.polynomial_rings_lt_lem_158 (u 0) := not_lt.mpr ((hle 0).trans hM1.ge)
    have polynomial_rings_not_lem_24 : ¬ S.polynomial_rings_lt_lem_158 (u 3) < S.polynomial_rings_lt_lem_158 (u 2) := not_lt.mpr ((hle 2).trans h_step_hyp_41542.ge)
    unfold core_arithmetic_eq_lem_22340; simp only [n1, polynomial_rings_not_lem_24, ↓reduceIte]; rfl
  rw [h_eq_hyp_608] at h_step_hyp_11352
  have matrix_eq_zero_lem_168 := (h_step_hyp_11352 h_step_hyp_41542).2.2.2.2
  simp only [h_lt_hyp_516, ↓reduceIte] at matrix_eq_zero_lem_168
  rw [hx1, mul_one] at matrix_eq_zero_lem_168
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have polynomial_rings_eq_lem_496 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_step_hyp_11710 := coeff_ne_zero_of_val_lem 0
  have hne1 := coeff_ne_zero_of_val_lem 1
  have h_coeff_ne_zero_hyp_16 := coeff_ne_zero_of_val_lem 3
  have h_coeff_ne_zero_hyp_14 : D (u 1 / u 3) ≠ 0 := by
    intro h0
    have hl : lam D u = 0 := by simp only [lam, artinGaloisDef_26, h0, zero_div]
    rw [hl, div_zero, map_zero, zero_pow two_ne_zero] at matrix_eq_zero_lem_168
    exact h_le_hyp_6660 matrix_eq_zero_lem_168.symm
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (map_ne_zero _).mpr two_ne_zero
  have norm_le_lem_26 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := (S.polynomial_rings_lt_lem_158.ne_zero_iff).mpr h_ne_zero_hyp_556
  have h_lt_hyp_1630 : S.polynomial_rings_lt_lem_158 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_le_hyp_4398 : u 1 * combinatoricsGraphDef_558 D S.δ0 u / lam D u = -(S.δ0 ((u 0 + u 1) / u 3) -
      S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3)) / 2 := by
    simp only [combinatoricsGraphDef_558, combinatoricsGraphDef_306, symbol, lam, artinGaloisDef_26]
    field_simp
    ring
  have h_step_hyp_14288 : S.polynomial_rings_lt_lem_158 (S.δ0 ((u 0 + u 1) / u 3) -
      S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3)) ^ 2 = S.polynomial_rings_lt_lem_158 2 ^ 2 * Θ := by
    rw [h_le_hyp_4398, map_div₀, Valuation.map_neg, div_pow, div_eq_iff (pow_ne_zero 2 norm_le_lem_26)] at matrix_eq_zero_lem_168
    rw [matrix_eq_zero_lem_168, mul_comm]
  have h_step_hyp_42654 : artinGaloisDef_970 D u * ((u 0 + u 1) / u 3 - u 1 / u 3) =
      D ((u 0 + u 1) / u 3) / lam D u - (u 0 + u 1) / u 3 := by
    have hy : u 0 / u 1 * (u 1 / u 3) = (u 0 + u 1) / u 3 - u 1 / u 3 := by
      field_simp; ring
    have h_step_hyp_13630 := congrArg D hy
    rw [Derivation.leibniz, map_sub, smul_eq_mul, smul_eq_mul] at h_step_hyp_13630
    have hY : D (u 0 / u 1) = (D ((u 0 + u 1) / u 3) - D (u 1 / u 3) -
        u 0 / u 1 * D (u 1 / u 3)) / (u 1 / u 3) := by
      rw [eq_div_iff hx0]; linear_combination h_step_hyp_13630
    simp only [artinGaloisDef_970, lam, artinGaloisDef_26]
    rw [hY]
    field_simp
    ring
  have hyc : absDef_186 D S.δ0 u 0 = S.δ0 (artinGaloisDef_970 D u) - S.δ0 (u 1 / u 3) * D (artinGaloisDef_970 D u) / D (u 1 / u 3) := by
    simp only [absDef_186, zero_mul, add_zero]
    rw [show lam D u = D (u 1 / u 3) / (u 1 / u 3) from rfl]
    field_simp
  rw [hyc]
  have h_le_hyp_10286 : Θ < 1 := h_le_hyp_2356
  have h_step_hyp_57098 : ∀ γ : Γ, γ ^ 2 < Θ → γ < 1 := fun γ h =>
    lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [one_pow]; exact h.trans h_le_hyp_10286)
  set x := u 1 / u 3 with hxd
  set b := (u 0 + u 1) / u 3 with supp_coeff_le_of_mvpoly_poly_lem_80
  set t := artinGaloisDef_970 D u with htd
  set β := D b / lam D u with h_eq_hyp_6626
  obtain ⟨N, hN⟩ : ∃ N : F → F, N = fun h => S.δ0 h - S.δ0 x * D h / D x := ⟨_, rfl⟩
  have coreArithmeticDef_782 : ∀ h, S.δ0 h - S.δ0 x * D h / D x = N h := fun h => by rw [hN]
  rw [coreArithmeticDef_782 t, coreArithmeticDef_782 β, coreArithmeticDef_782 b]
  rw [coreArithmeticDef_782 b] at h_step_hyp_14288
  have hb1 : S.polynomial_rings_lt_lem_158 b < 1 := h_step_hyp_57098 _ hb
  have h_step_hyp_12560 : S.polynomial_rings_lt_lem_158 (x - b) = 1 := by rw [S.polynomial_rings_lt_lem_158.map_sub_eq_of_lt_left (hb1.trans_eq hx1.symm), hx1]
  have h_step_hyp_38672 : S.polynomial_rings_lt_lem_158 (b - x) = 1 := by rw [S.polynomial_rings_lt_lem_158.map_sub_swap, h_step_hyp_12560]
  have h_step_hyp_56080 : x - b ≠ 0 := (S.polynomial_rings_lt_lem_158.ne_zero_iff).mp (by rw [h_step_hyp_12560]; exact one_ne_zero)
  have h_step_hyp_12286 : S.polynomial_rings_lt_lem_158 (-x) = 1 := by rw [Valuation.map_neg, hx1]
  have h_abs_le_hyp_118 : N x = 0 := by rw [hN]; simp only; rw [mul_div_assoc, div_self h_coeff_ne_zero_hyp_14, mul_one, sub_self]
  have matrix_linear_le_lem_250 : ∀ g h, S.polynomial_rings_lt_lem_158 (S.δ0 (g + h) - S.δ0 g - S.δ0 h) ≤ S.polynomial_rings_lt_lem_158 2 * max (S.polynomial_rings_lt_lem_158 g) (S.polynomial_rings_lt_lem_158 h) :=
    fun g h => by have := S.matrix_linear_eq_lem_1908.add g h; rwa [Nat.cast_ofNat] at this
  have hmul : ∀ g h, S.polynomial_rings_lt_lem_158 (S.δ0 (g * h) - g * S.δ0 h - h * S.δ0 g) ≤
      S.polynomial_rings_lt_lem_158 2 * (S.polynomial_rings_lt_lem_158 g * S.polynomial_rings_lt_lem_158 h) :=
    fun g h => by have := S.matrix_linear_eq_lem_1908.mul g h; rwa [Nat.cast_ofNat] at this
  have hneg := combinatorics_graph_le_lem_826 S.matrix_linear_eq_lem_1908
  have CoreArithmeticNs3744 : S.polynomial_rings_lt_lem_158 (N (t * (b - x)) - t * N (b - x) - (b - x) * N t) ^ 2 < S.polynomial_rings_lt_lem_158 2 ^ 2 * Θ := by
    have e : N (t * (b - x)) - t * N (b - x) - (b - x) * N t =
        S.δ0 (t * (b - x)) - t * S.δ0 (b - x) - (b - x) * S.δ0 t := by
      rw [hN]; exact combinatorics_graph_eq_lem_5656 D S.δ0 x t (b - x)
    rw [e]
    refine combinatorics_graph_lt_lem_812 S.polynomial_rings_lt_lem_158 norm_le_lem_26 ?_ htA
    have := hmul t (b - x); rwa [h_step_hyp_38672, mul_one] at this
  have E2 : S.polynomial_rings_lt_lem_158 (N (β + -b) - N β - N (-b)) ^ 2 < S.polynomial_rings_lt_lem_158 2 ^ 2 * Θ := by
    have e : N (β + -b) - N β - N (-b) = S.δ0 (β + -b) - S.δ0 β - S.δ0 (-b) := by
      rw [hN]; exact combinatorics_graph_eq_lem_6116 D S.δ0 x β (-b)
    rw [e]
    refine combinatorics_graph_lt_lem_812 S.polynomial_rings_lt_lem_158 norm_le_lem_26 (matrix_linear_le_lem_250 β (-b)) (abs_eq_zero_lem_436 hβ ?_)
    rwa [Valuation.map_neg]
  have PolynomialRingsNs606 : S.polynomial_rings_lt_lem_158 (N (-b) + N b) ^ 2 < S.polynomial_rings_lt_lem_158 2 ^ 2 * Θ := by
    have e : N (-b) + N b = S.δ0 (-b) + S.δ0 b := by
      rw [hN]; exact combinatorics_graph_eq_lem_2412 D S.δ0 x b
    rw [e]
    exact combinatorics_graph_lt_lem_812 S.polynomial_rings_lt_lem_158 norm_le_lem_26 (hneg b) hb
  have CoreArithmeticNs2568 : S.polynomial_rings_lt_lem_158 (t * (N (b + -x) - N b - N (-x))) ^ 2 < S.polynomial_rings_lt_lem_158 2 ^ 2 * Θ := by
    have e : N (b + -x) - N b - N (-x) = S.δ0 (b + -x) - S.δ0 b - S.δ0 (-x) := by
      rw [hN]; exact combinatorics_graph_eq_lem_6116 D S.δ0 x b (-x)
    rw [e]
    refine combinatorics_graph_lt_lem_812 S.polynomial_rings_lt_lem_158 norm_le_lem_26 ?_ htA
    have h1 := matrix_linear_le_lem_250 b (-x)
    rw [h_step_hyp_12286, max_eq_right hb1.le, mul_one] at h1
    rw [map_mul, mul_comm (S.polynomial_rings_lt_lem_158 2)]
    exact mul_le_mul' le_rfl h1
  have ArtinGaloisNs896 : S.polynomial_rings_lt_lem_158 (t * (N (-x) + N x)) ^ 2 < S.polynomial_rings_lt_lem_158 2 ^ 2 * Θ := by
    have e : N (-x) + N x = S.δ0 (-x) + S.δ0 x := by
      rw [hN]; exact combinatorics_graph_eq_lem_2412 D S.δ0 x x
    rw [e]
    refine combinatorics_graph_lt_lem_812 S.polynomial_rings_lt_lem_158 norm_le_lem_26 ?_ htA
    have h1 := hneg x
    rw [hx1, mul_one] at h1
    rw [map_mul, mul_comm (S.polynomial_rings_lt_lem_158 2)]
    exact mul_le_mul' le_rfl h1
  have E6 : S.polynomial_rings_lt_lem_158 (t * N b) ^ 2 < S.polynomial_rings_lt_lem_158 2 ^ 2 * Θ := by
    rw [map_mul, mul_pow, h_step_hyp_14288]
    refine mul_lt_of_lt_one_left ?_ (htA.trans h_le_hyp_10286)
    exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero 2 norm_le_lem_26) h_le_hyp_6660)
  have h1 : N (t * (b - x)) = N (β + -b) := by rw [h_step_hyp_42654, sub_eq_add_neg]
  have h2 : N (b - x) = N (b + -x) := by rw [sub_eq_add_neg]
  have h_eq_hyp_8282 : (b - x) * N t - (N β - N b) =
      (N (β + -b) - N β - N (-b)) + (N (-b) + N b) - t * N b - t * (N (-x) + N x) -
        t * (N (b + -x) - N b - N (-x)) - (N (t * (b - x)) - t * N (b - x) - (b - x) * N t) := by
    linear_combination h1 - t * h2 + t * h_abs_le_hyp_118
  have hR : S.polynomial_rings_lt_lem_158 ((b - x) * N t - (N β - N b)) ^ 2 < S.polynomial_rings_lt_lem_158 2 ^ 2 * Θ := by
    rw [h_eq_hyp_8282]
    exact combinatorics_graph_lt_lem_50 _ (combinatorics_graph_lt_lem_50 _ (combinatorics_graph_lt_lem_50 _ (combinatorics_graph_lt_lem_50 _
      (combinatorics_graph_lt_lem_66 _ E2 PolynomialRingsNs606) E6) ArtinGaloisNs896) CoreArithmeticNs2568) CoreArithmeticNs3744
  have hgoal : -(x * N t) - x * (N β - N b) / (x - b) =
      x / (x - b) * ((b - x) * N t - (N β - N b)) := by
    field_simp; ring
  rw [hgoal, map_mul, map_div₀, hx1, h_step_hyp_12560, div_one, one_mul]
  calc S.polynomial_rings_lt_lem_158 ((b - x) * N t - (N β - N b)) ^ 4
        = (S.polynomial_rings_lt_lem_158 ((b - x) * N t - (N β - N b)) ^ 2) ^ 2 := by rw [← pow_mul]
    _ < (S.polynomial_rings_lt_lem_158 2 ^ 2 * Θ) ^ 2 := pow_lt_pow_left₀ hR zero_le two_ne_zero
    _ = S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 := by rw [mul_pow, ← pow_mul]
    _ ≤ polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u := hTop

theorem combinatorics_graph_lt_lem_702 {F : Type} [Field F] (w : Valuation F Γ) {a c : F} {T : Γ}
    (ha : w a ^ 2 < T) (hc : w c ^ 2 < T) : w (a + c) ^ 2 < T := by
  refine lt_of_le_of_lt (pow_le_pow_left₀ zero_le (w.map_add a c) 2) ?_
  rcases max_choice (w a) (w c) with h | h <;> rw [h] <;> assumption

theorem combinatorics_graph_lt_lem_308 {F : Type} [Field F] (w : Valuation F Γ) {a : F} {e s Θ : Γ}
    (he : e ≠ 0) (ha : w a ≤ e * s) (hs : s ^ 2 < Θ) : w a ^ 2 < e ^ 2 * Θ := by
  calc w a ^ 2 ≤ (e * s) ^ 2 := pow_le_pow_left₀ zero_le ha 2
    _ = e ^ 2 * s ^ 2 := mul_pow e s 2
    _ < e ^ 2 * Θ := mul_lt_mul_of_pos_left hs (zero_lt_iff.mpr (pow_ne_zero 2 he))

theorem combinatorics_graph_le_lem_2208 {F : Type} [Field F] (w : Valuation F Γ) {A B C : F} {e : Γ}
    (h : w (A - B - C) ≤ e) (hA : w A ≤ e) (hB : w B ≤ e) : w C ≤ e := by
  have : C = A - B - (A - B - C) := by ring
  rw [this]
  exact w.map_sub_le (w.map_sub_le hA hB) h

theorem combinatorics_graph_eq_zero_lem_550 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : ConvexMeasureNs14 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
  exact (Valuation.zero_iff w).mp (le_antisymm h zero_le)

theorem combinatorics_graph_le_lem_2044 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : ConvexMeasureNs14 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [one_mul]; ring
  rw [e, Valuation.map_neg, map_one, mul_one, mul_one] at h
  simpa using h

theorem combinatorics_graph_le_lem_2698 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hap : ConvexMeasureNs14 2 w δ) (x : F) (N : F → F)
    (hN : ∀ a, N a = δ a - δ x * D a / D x) (a c : F) :
    w (N (a * c) - a * N c - c * N a) ≤ w 2 * (w a * w c) := by
  have e : N (a * c) - a * N c - c * N a = δ (a * c) - a * δ c - c * δ a := by
    simp only [hN, Derivation.leibniz, smul_eq_mul]; ring
  rw [e]
  simpa using hap.mul a c

theorem combinatorics_graph_le_lem_2802 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hap : ConvexMeasureNs14 2 w δ) (x : F) (N : F → F)
    (hN : ∀ a, N a = δ a - δ x * D a / D x) (a c : F) :
    w (N (a + c) - N a - N c) ≤ w 2 * max (w a) (w c) := by
  have e : N (a + c) - N a - N c = δ (a + c) - δ a - δ c := by
    simp only [hN, map_add]; ring
  rw [e]
  simpa using hap.add a c

theorem combinatorics_graph_eq_lem_84 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b : F) (hx : x ≠ 0) (h_coeff_ne_zero_hyp_14 : D x ≠ 0) (hb : 1 + b ≠ 0) :
    artinGaloisDef_26 D (-(1 + b)) / artinGaloisDef_26 D x⁻¹ = -(D b / artinGaloisDef_26 D x) / (1 + b) := by
  have hb' : -(1 + b) ≠ 0 := neg_ne_zero.mpr hb
  simp only [artinGaloisDef_26, map_neg, map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv,
    smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_1310 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x t j : F) (hx : x ≠ 0) (h_coeff_ne_zero_hyp_14 : D x ≠ 0) :
    δ t - δ x⁻¹ / x⁻¹ * D t / artinGaloisDef_26 D x⁻¹ + 0 * t * 2 * j =
      (δ t - δ x * D t / D x) + (δ x / x + x * δ x⁻¹) * (D t / artinGaloisDef_26 D x) := by
  simp only [artinGaloisDef_26, Derivation.leibniz_inv, smul_eq_mul, zero_mul, add_zero]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_2236 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (β h l : F) (hh : h ≠ 0) (hl : l ≠ 0) (hD : D h = β * l) :
    D (-β / h) / l = -(D β / l) / h + β ^ 2 / h ^ 2 := by
  rw [Derivation.leibniz_div, map_neg, hD]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_lt_lem_790 {F : Type} [Field F] (w : Valuation F Γ) {T : Γ}
    (mvpoly_poly_eq_lem_1152 nb core_arithmetic_le_lem_4218 combinatorics_graph_mem_lem_360 n1 h_step_hyp_6780 matrix_linear_le_lem_412 h E dt : F) (hh : h ≠ 0) (hw : w h = 1)
    (h1 : w (core_arithmetic_le_lem_4218 - matrix_linear_le_lem_412 * combinatorics_graph_mem_lem_360 - h * mvpoly_poly_eq_lem_1152) ^ 2 < T) (h2 : w (nb + core_arithmetic_le_lem_4218) ^ 2 < T)
    (h3 : w (matrix_linear_le_lem_412 * (combinatorics_graph_mem_lem_360 - n1 - h_step_hyp_6780)) ^ 2 < T) (h4 : w (matrix_linear_le_lem_412 * n1) ^ 2 < T)
    (h5 : w (matrix_linear_le_lem_412 * h_step_hyp_6780) ^ 2 < T) (core_arithmetic_eq_lem_23628 : w (E * dt) ^ 2 < T) :
    w (mvpoly_poly_eq_lem_1152 + E * dt + nb / h) ^ 2 < T := by
  have e : mvpoly_poly_eq_lem_1152 + E * dt + nb / h = -(core_arithmetic_le_lem_4218 - matrix_linear_le_lem_412 * combinatorics_graph_mem_lem_360 - h * mvpoly_poly_eq_lem_1152) / h + (nb + core_arithmetic_le_lem_4218) / h +
      -(matrix_linear_le_lem_412 * (combinatorics_graph_mem_lem_360 - n1 - h_step_hyp_6780)) / h + -(matrix_linear_le_lem_412 * n1) / h + -(matrix_linear_le_lem_412 * h_step_hyp_6780) / h + E * dt := by
    field_simp
    ring
  have hd : ∀ a : F, w (-a / h) = w a := fun a => by
    rw [Valuation.map_div, Valuation.map_neg, hw, div_one]
  have hd' : ∀ a : F, w (a / h) = w a := fun a => by
    rw [Valuation.map_div, hw, div_one]
  rw [e]
  refine combinatorics_graph_lt_lem_702 w (combinatorics_graph_lt_lem_702 w (combinatorics_graph_lt_lem_702 w
    (combinatorics_graph_lt_lem_702 w (combinatorics_graph_lt_lem_702 w ?_ ?_) ?_) ?_) ?_) core_arithmetic_eq_lem_23628
  · rwa [hd]
  · rwa [hd']
  · rwa [hd]
  · rwa [hd]
  · rwa [hd]

theorem combinatorics_graph_lt_lem_276 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) {L Θ : Γ}
    (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (IsConvexMeasureExistsPred82 : IsCoreArithmeticLePred266 u S Θ) (hT : IsWittSubspaceLePred160 u S Θ) (hM : ConvexMeasureNs1152 u S) :
    S.polynomial_rings_lt_lem_158 ((absDef_186 D S.δ0 (core_arithmetic_prop_lem_170 u) 0) + (S.δ0 (D ((u 0 + u 1) / u 3) / lam D u) - S.δ0 (u 1 / u 3) * D
      (D ((u 0 + u 1) / u 3) / lam D u) / D (u 1 / u 3)) / (1 + ((u 0 + u 1) / u 3))) ^ 4 < polynomialRingsDef_766 D
      S.polynomial_rings_lt_lem_158 S.δ0 u := by
  obtain ⟨hx1, -, -⟩ := combinatorics_graph_iff_lem_66 hu S hN IsConvexMeasureExistsPred82 hT hM
  obtain ⟨hb2, -, h_le_hyp_1730, h_step_hyp_23026⟩ := combinatorics_graph_lt_lem_140 hu S hN IsConvexMeasureExistsPred82 hT hM
  have h_step_hyp_19990 := hT.1
  obtain ⟨h_le_hyp_4022, -, h_le_hyp_6660, -, h_le_hyp_2356, h_step_hyp_19804, -⟩ := hN
  have ap := S.matrix_linear_eq_lem_1908
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have h_ne_zero_hyp_1936 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := by
    rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
    exact two_ne_zero
  have h_le_hyp_10286 : Θ ≤ 1 := h_le_hyp_2356.le
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h3 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h_le_hyp_7358 : S.polynomial_rings_lt_lem_158 (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr h3
  have hw1 : S.polynomial_rings_lt_lem_158 (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr h1
  have hb1 : S.polynomial_rings_lt_lem_158 ((u 0 + u 1) / u 3) < 1 := by
    by_contra hc
    push Not at hc
    exact absurd (lt_of_lt_of_le hb2 h_le_hyp_10286) (not_lt.mpr (one_le_pow₀ hc))
  have h_step_hyp_32490 : S.polynomial_rings_lt_lem_158 (u 1) = S.polynomial_rings_lt_lem_158 (u 3) := by
    have e := hx1
    rw [Valuation.map_div, div_eq_one_iff_eq h_le_hyp_7358] at e
    exact e
  have h_step_hyp_24016 : S.polynomial_rings_lt_lem_158 (u 0 + u 1) < S.polynomial_rings_lt_lem_158 (u 3) := by
    have e : u 0 + u 1 = (u 0 + u 1) / u 3 * u 3 := (div_mul_cancel₀ _ h3).symm
    rw [e, Valuation.map_mul]
    calc _ < 1 * S.polynomial_rings_lt_lem_158 (u 3) := mul_lt_mul_of_pos_right hb1 (zero_lt_iff.mpr h_le_hyp_7358)
      _ = _ := one_mul _
  have hw0 : S.polynomial_rings_lt_lem_158 (u 0) = S.polynomial_rings_lt_lem_158 (u 1) := by
    have e : u 0 = -u 1 + (u 0 + u 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, h_step_hyp_32490]; exact h_step_hyp_24016),
      Valuation.map_neg]
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 (u 2) = S.polynomial_rings_lt_lem_158 (u 3) := by
    have e : u 2 = -u 3 + -(u 0 + u 1) := by linear_combination hsum
    rw [e, Valuation.map_add_eq_of_lt_left _
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact h_step_hyp_24016), Valuation.map_neg]
  have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 u = S.polynomial_rings_lt_lem_158 (u 3) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact (hw0.trans h_step_hyp_32490).le
      · exact h_step_hyp_32490.le
      · exact core_arithmetic_exists_lem_718.le
      · exact le_rfl
    · exact Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (u i)) (Finset.mem_univ 3)
  have h_eq_hyp_608 : core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u = u := by
    have c1 : ¬ S.polynomial_rings_lt_lem_158 (u 1) < S.polynomial_rings_lt_lem_158 (u 0) := by rw [hw0]; exact lt_irrefl _
    have c2 : ¬ S.polynomial_rings_lt_lem_158 (u 3) < S.polynomial_rings_lt_lem_158 (u 2) := by rw [core_arithmetic_exists_lem_718]; exact lt_irrefl _
    simp only [core_arithmetic_eq_lem_22340, if_neg c1, if_neg c2, Equiv.Perm.coe_one, Function.comp_id]
  obtain ⟨hL, -, h_step_hyp_11352, -⟩ := h_step_hyp_19804
  rw [h_eq_hyp_608] at hL h_step_hyp_11352
  have val_fld_4140 : lam D u ≠ 0 := fun h => h_le_hyp_4022 (by rw [← hL, h, map_zero])
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero h1 h3
  have h_coeff_ne_zero_hyp_14 : D (u 1 / u 3) ≠ 0 := fun h => val_fld_4140 (by simp only [lam, artinGaloisDef_26, h, zero_div])
  have h4 := (h_step_hyp_11352 (by rw [hnA])).2.2.2.1
  have h_step_hyp_46728 : S.polynomial_rings_lt_lem_158 (u 0 / u 1) = 1 := by rw [Valuation.map_div, hw0, div_self hw1]
  rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, h_step_hyp_46728, one_pow, one_mul,
    max_eq_right (pow_le_one₀ zero_le polynomial_rings_eq_of_mvpoly_poly_lem_560.le)] at h4
  have h_inj_hyp_84 : S.polynomial_rings_lt_lem_158 (mvpolyPolyDef_1070 D S.δ0 u) ≤ 1 := by
    by_contra hc
    push Not at hc
    exact absurd h4 (not_le.mpr (one_lt_pow₀ hc (by norm_num)))
  obtain ⟨N, hN⟩ : ∃ N : F → F, ∀ a, N a = S.δ0 a - S.δ0 (u 1 / u 3) * D a / D (u 1 / u 3) :=
    ⟨_, fun a => rfl⟩
  have h_le_hyp_11598 : (2 : F) ≠ 0 := fun h => h_ne_zero_hyp_1936 (by rw [h, map_zero])
  have hg0 : u 0 / u 1 ≠ 0 := div_ne_zero h0 h1
  have h_ne_zero_hyp_1574 : N (u 0 / u 1) = 2 * (u 0 / u 1) * mvpolyPolyDef_1070 D S.δ0 u := by
    rw [hN]
    simp only [mvpolyPolyDef_1070, combinatoricsGraphDef_306, symbol, lam, artinGaloisDef_26]
    field_simp
  have h_step_hyp_19492 : S.polynomial_rings_lt_lem_158 (N (u 0 / u 1)) ≤ S.polynomial_rings_lt_lem_158 2 := by
    rw [h_ne_zero_hyp_1574, Valuation.map_mul, Valuation.map_mul, h_step_hyp_46728, mul_one]
    exact mul_le_of_le_one_right' h_inj_hyp_84
  have hN1 : N 1 = S.δ0 1 := by rw [hN, Derivation.map_one_eq_zero]; simp
  have h_step_hyp_11580 : S.polynomial_rings_lt_lem_158 (N 1) ≤ S.polynomial_rings_lt_lem_158 2 := hN1 ▸ combinatorics_graph_le_lem_2044 ap
  have val_fld_4070 : N 0 = 0 := by rw [hN, combinatorics_graph_eq_zero_lem_550 ap, map_zero]; simp
  have h_abs_le_hyp_118 : N (u 1 / u 3) = 0 := by rw [hN, mul_div_assoc, div_self h_coeff_ne_zero_hyp_14, mul_one, sub_self]
  have hX : u 1 / u 3 * (u 3 / u 1) = 1 := by field_simp
  have h_ideal_mem_hyp_12 : S.polynomial_rings_lt_lem_158 (u 3 / u 1) = 1 := by rw [Valuation.map_div, h_step_hyp_32490, div_self h_le_hyp_7358]
  have h_step_hyp_8136 : S.polynomial_rings_lt_lem_158 (N (u 3 / u 1)) ≤ S.polynomial_rings_lt_lem_158 2 := by
    have hm := combinatorics_graph_le_lem_2698 D ap (u 1 / u 3) N hN (u 1 / u 3) (u 3 / u 1)
    rw [hX, h_abs_le_hyp_118, mul_zero, sub_zero, hx1, h_ideal_mem_hyp_12, mul_one, mul_one] at hm
    have e : u 1 / u 3 * N (u 3 / u 1) = N 1 - (N 1 - u 1 / u 3 * N (u 3 / u 1)) := by ring
    have := S.polynomial_rings_lt_lem_158.map_sub_le h_step_hyp_11580 hm
    rw [← e, Valuation.map_mul, hx1, one_mul] at this
    exact this
  have hI0 : u 0 / u 1 + 1 = (u 0 + u 1) / u 3 * (u 3 / u 1) := by field_simp
  have h_step_hyp_1284 : S.polynomial_rings_lt_lem_158 (N ((u 0 + u 1) / u 3 * (u 3 / u 1))) ≤ S.polynomial_rings_lt_lem_158 2 := by
    have ha := combinatorics_graph_le_lem_2802 D ap (u 1 / u 3) N hN (u 0 / u 1) 1
    rw [h_step_hyp_46728, map_one, max_self, mul_one, hI0] at ha
    have e : N ((u 0 + u 1) / u 3 * (u 3 / u 1)) = (N ((u 0 + u 1) / u 3 * (u 3 / u 1)) -
        N (u 0 / u 1) - N 1) + N (u 0 / u 1) + N 1 := by ring
    rw [e]
    exact S.polynomial_rings_lt_lem_158.map_add_le (S.polynomial_rings_lt_lem_158.map_add_le ha h_step_hyp_19492) h_step_hyp_11580
  have h_step_hyp_42072 : S.polynomial_rings_lt_lem_158 (N ((u 0 + u 1) / u 3)) ≤ S.polynomial_rings_lt_lem_158 2 := by
    have hm := combinatorics_graph_le_lem_2698 D ap (u 1 / u 3) N hN ((u 0 + u 1) / u 3) (u 3 / u 1)
    rw [h_ideal_mem_hyp_12, mul_one] at hm
    have hB : S.polynomial_rings_lt_lem_158 ((u 0 + u 1) / u 3 * N (u 3 / u 1)) ≤ S.polynomial_rings_lt_lem_158 2 := by
      rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' hb1.le).trans h_step_hyp_8136
    have := combinatorics_graph_le_lem_2208 S.polynomial_rings_lt_lem_158 (hm.trans (mul_le_of_le_one_right' hb1.le)) h_step_hyp_1284 hB
    rwa [Valuation.map_mul, h_ideal_mem_hyp_12, one_mul] at this
  have h_matrix_eq_hyp_4 : u 3 / u 1 = (u 1 / u 3)⁻¹ := (inv_div _ _).symm
  have h_step_hyp_18508 : S.polynomial_rings_lt_lem_158 (1 + (u 0 + u 1) / u 3) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have polynomial_rings_eq_lem_496 : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    intro h
    rw [h, map_zero] at h_step_hyp_18508
    exact zero_ne_one h_step_hyp_18508
  have h_le_hyp_4616 : u 2 / u 3 = -(1 + (u 0 + u 1) / u 3) := by
    rw [show u 2 = -(u 0 + u 1 + u 3) by linear_combination hsum]
    field_simp
    ring
  have h_step_hyp_23630 : artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u) = -(D ((u 0 + u 1) / u 3) / lam D u) / (1 + (u 0 + u 1) / u 3) := by
    have := combinatorics_graph_eq_lem_84 D (u 1 / u 3) ((u 0 + u 1) / u 3) hx0 h_coeff_ne_zero_hyp_14 polynomial_rings_eq_lem_496
    rw [← h_le_hyp_4616, ← h_matrix_eq_hyp_4] at this
    exact this
  have hg : absDef_186 D S.δ0 (core_arithmetic_prop_lem_170 u) 0 = N (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u)) +
      (S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) *
        (D (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u)) / lam D u) := by
    have := combinatorics_graph_eq_lem_1310 D S.δ0 (u 1 / u 3) (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u)) (mvpolyPolyDef_1070 D S.δ0 (core_arithmetic_prop_lem_170 u)) hx0 h_coeff_ne_zero_hyp_14
    rw [← h_matrix_eq_hyp_4, ← hN] at this
    exact this
  have hE : S.polynomial_rings_lt_lem_158 (S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) ≤ S.polynomial_rings_lt_lem_158 2 := by
    have hm := ap.mul (u 1 / u 3) (u 3 / u 1)
    rw [hX, hx1, h_ideal_mem_hyp_12, mul_one, mul_one] at hm
    have e : S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1) = S.δ0 1 -
        (S.δ0 1 - u 1 / u 3 * S.δ0 (u 3 / u 1) - u 3 / u 1 * S.δ0 (u 1 / u 3)) := by
      rw [h_matrix_eq_hyp_4]
      field_simp
      ring
    rw [e]
    exact S.polynomial_rings_lt_lem_158.map_sub_le (combinatorics_graph_le_lem_2044 ap) (by simpa using hm)
  rw [← hN, hg, h_step_hyp_23630]
  set b := (u 0 + u 1) / u 3 with supp_coeff_le_of_mvpoly_poly_lem_80
  set β := D b / lam D u with h_eq_hyp_6626
  set h := 1 + b with h_nat_deg_le_hyp_12
  have h_step_hyp_55350 : S.polynomial_rings_lt_lem_158 (-β / h) = S.polynomial_rings_lt_lem_158 β := by rw [Valuation.map_div, Valuation.map_neg, h_step_hyp_18508, div_one]
  have h_step_hyp_25680 : -β / h * h = -β := div_mul_cancel₀ _ polynomial_rings_eq_lem_496
  have hdt := combinatorics_graph_eq_lem_2236 D β h (lam D u) polynomial_rings_eq_lem_496 val_fld_4140
    (by rw [h_nat_deg_le_hyp_12, map_add, Derivation.map_one_eq_zero, zero_add, h_eq_hyp_6626, div_mul_cancel₀ _ val_fld_4140])
  have h_le_hyp_2972 : S.polynomial_rings_lt_lem_158 β ^ 2 ≤ 1 := h_le_hyp_1730.le.trans h_le_hyp_10286
  have h_step_hyp_28758 : S.polynomial_rings_lt_lem_158 (D (-β / h) / lam D u) ^ 2 < Θ := by
    rw [hdt]
    refine combinatorics_graph_lt_lem_702 S.polynomial_rings_lt_lem_158 ?_ ?_
    · rwa [Valuation.map_div, Valuation.map_neg, h_step_hyp_18508, div_one]
    · rw [Valuation.map_div, Valuation.map_pow, Valuation.map_pow, h_step_hyp_18508, one_pow, div_one]
      exact lt_of_le_of_lt (by rw [sq (S.polynomial_rings_lt_lem_158 β ^ 2)]; exact mul_le_of_le_one_right' h_le_hyp_2972) h_le_hyp_1730
  have linear_recurrence_eq_lem_486 : S.polynomial_rings_lt_lem_158 (N (-β) - -β / h * N h - h * N (-β / h)) ^ 2 < S.polynomial_rings_lt_lem_158 2 ^ 2 * Θ := by
    have hm := combinatorics_graph_le_lem_2698 D ap (u 1 / u 3) N hN (-β / h) h
    rw [h_step_hyp_25680, h_step_hyp_55350, h_step_hyp_18508, mul_one] at hm
    exact combinatorics_graph_lt_lem_308 S.polynomial_rings_lt_lem_158 h_ne_zero_hyp_1936 hm h_le_hyp_1730
  have linear_recurrence_eq_lem_500 : S.polynomial_rings_lt_lem_158 (N β + N (-β)) ^ 2 < S.polynomial_rings_lt_lem_158 2 ^ 2 * Θ := by
    have ha := combinatorics_graph_le_lem_2802 D ap (u 1 / u 3) N hN β (-β)
    rw [add_neg_cancel, val_fld_4070, Valuation.map_neg, max_self] at ha
    have e : N β + N (-β) = -(0 - N β - N (-β)) := by ring
    rw [e, Valuation.map_neg]
    exact combinatorics_graph_lt_lem_308 S.polynomial_rings_lt_lem_158 h_ne_zero_hyp_1936 ha h_le_hyp_1730
  have linear_recurrence_eq_lem_320 : S.polynomial_rings_lt_lem_158 (-β / h * (N h - N 1 - N b)) ^ 2 < S.polynomial_rings_lt_lem_158 2 ^ 2 * Θ := by
    have ha := combinatorics_graph_le_lem_2802 D ap (u 1 / u 3) N hN 1 b
    rw [map_one, max_eq_left hb1.le, mul_one] at ha
    refine combinatorics_graph_lt_lem_308 S.polynomial_rings_lt_lem_158 h_ne_zero_hyp_1936 ?_ h_le_hyp_1730
    rw [Valuation.map_mul, h_step_hyp_55350, mul_comm]
    exact mul_le_mul_of_nonneg_right ha zero_le
  have linear_recurrence_eq_lem_844 : S.polynomial_rings_lt_lem_158 (-β / h * N 1) ^ 2 < S.polynomial_rings_lt_lem_158 2 ^ 2 * Θ := by
    refine combinatorics_graph_lt_lem_308 S.polynomial_rings_lt_lem_158 h_ne_zero_hyp_1936 ?_ h_le_hyp_1730
    rw [Valuation.map_mul, h_step_hyp_55350, mul_comm]
    exact mul_le_mul_of_nonneg_right h_step_hyp_11580 zero_le
  have linear_recurrence_eq_lem_372 : S.polynomial_rings_lt_lem_158 (-β / h * N b) ^ 2 < S.polynomial_rings_lt_lem_158 2 ^ 2 * Θ := by
    refine combinatorics_graph_lt_lem_308 S.polynomial_rings_lt_lem_158 h_ne_zero_hyp_1936 ?_ h_le_hyp_1730
    rw [Valuation.map_mul, h_step_hyp_55350, mul_comm]
    exact mul_le_mul_of_nonneg_right h_step_hyp_42072 zero_le
  have core_arithmetic_le_of_matrix_zmod_lem : S.polynomial_rings_lt_lem_158 ((S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) *
      (D (-β / h) / lam D u)) ^ 2 < S.polynomial_rings_lt_lem_158 2 ^ 2 * Θ := by
    refine combinatorics_graph_lt_lem_308 S.polynomial_rings_lt_lem_158 h_ne_zero_hyp_1936 ?_ h_step_hyp_28758
    rw [Valuation.map_mul]
    exact mul_le_mul_of_nonneg_right hE zero_le
  have key := combinatorics_graph_lt_lem_790 S.polynomial_rings_lt_lem_158 (N (-β / h)) (N β) (N (-β)) (N h) (N 1) (N b) (-β / h) h
    (S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) (D (-β / h) / lam D u)
    polynomial_rings_eq_lem_496 h_step_hyp_18508 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372 core_arithmetic_le_of_matrix_zmod_lem
  refine lt_of_lt_of_le ?_ h_step_hyp_19990
  have matrix_linear_eq_lem_662 : ∀ a : Γ, a ^ 4 = (a ^ 2) ^ 2 := fun a => by rw [← pow_mul]
  rw [matrix_linear_eq_lem_662, matrix_linear_eq_lem_662, ← mul_pow]
  exact pow_lt_pow_left₀ key zero_le two_ne_zero

theorem combinatorics_graph_eq_lem_2242 {F : Type} [Field F] (u0 u1 wittMvpolyPolyDef_84 h_step_hyp_32164 h_step_hyp_23882 derivCoeffNatDegDef CombinatoricsGraphNs460 : F) (h1 : u1 ≠ 0)
    (h3 : wittMvpolyPolyDef_84 ≠ 0) (hs : u0 + u1 ≠ 0) (hD : derivCoeffNatDegDef ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * (u1 * ((u0 + u1) * ((h_step_hyp_32164 * CombinatoricsGraphNs460 - h_step_hyp_23882 * derivCoeffNatDegDef) / (u1 / wittMvpolyPolyDef_84 * ((u0 + u1) / wittMvpolyPolyDef_84)) / 2) / (u1 * wittMvpolyPolyDef_84))
      / (derivCoeffNatDegDef / (u1 / wittMvpolyPolyDef_84))) = -(h_step_hyp_23882 - h_step_hyp_32164 * CombinatoricsGraphNs460 / derivCoeffNatDegDef) := by
  field_simp
  ring

theorem combinatorics_graph_le_lem_2474 {F : Type} [Field F] (w : Valuation F Γ) (a c : F) (Y : Γ)
    (ha : w a ^ 4 ≤ Y) (hc : w c ^ 4 ≤ Y) : w (a + c) ^ 4 ≤ Y := by
  rcases le_total (w a) (w c) with h | h
  · exact (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le h le_rfl)) 4).trans hc
  · exact (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le le_rfl h)) 4).trans ha

theorem combinatorics_graph_lt_lem_784 {F : Type} [Field F] (w : Valuation F Γ) (a c : F) (Y : Γ)
    (ha : w a ^ 4 < Y) (hc : w c ^ 4 < Y) : w (a + c) ^ 4 < Y := by
  rcases le_total (w a) (w c) with h | h
  · exact lt_of_le_of_lt
      (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le h le_rfl)) 4) hc
  · exact lt_of_le_of_lt
      (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le le_rfl h)) 4) ha

theorem combinatorics_graph_lt_lem_568 {F : Type} [Field F] (w : Valuation F Γ) (x b CoreArithmeticNs1070 h_step_hyp_39314 f g J : F) (Y : Γ)
    (hY : Y ≠ 0) (hx : w x = 1) (hb : w b < 1) (matrix_eq_zero_lem_168 : J = -CoreArithmeticNs1070) (hf : w f ^ 4 ≤ Y)
    (hJY : w J ^ 4 ≤ Y) (hG : w (f - x * (h_step_hyp_39314 - CoreArithmeticNs1070) / (x - b)) ^ 4 < Y)
    (hH : w (g + h_step_hyp_39314 / (1 + b)) ^ 4 < Y) : w (f + g - J) ^ 4 < Y := by
  have hxb : w (x - b) = 1 := by rw [w.map_sub_eq_of_lt_left (by rw [hx]; exact hb), hx]
  have h1b : w (1 + b) = 1 := by
    rw [w.map_add_eq_of_lt_left (by rw [w.map_one]; exact hb), w.map_one]
  have h_step_hyp_56080 : x - b ≠ 0 := by
    intro h
    rw [h, w.map_zero] at hxb
    exact zero_ne_one hxb
  have h_ne_zero_hyp_1276 : 1 + b ≠ 0 := by
    intro h
    rw [h, w.map_zero] at h1b
    exact zero_ne_one h1b
  have hE : w (h_step_hyp_39314 - CoreArithmeticNs1070) = w (x * (h_step_hyp_39314 - CoreArithmeticNs1070) / (x - b)) := by
    rw [map_div₀, map_mul, hx, hxb, one_mul, div_one]
  have val_fld_2596 : w (h_step_hyp_39314 - CoreArithmeticNs1070) ^ 4 ≤ Y := by
    rw [hE]
    have : x * (h_step_hyp_39314 - CoreArithmeticNs1070) / (x - b) = f + -(f - x * (h_step_hyp_39314 - CoreArithmeticNs1070) / (x - b)) := by ring
    rw [this]
    exact combinatorics_graph_le_lem_2474 w _ _ Y hf (by rw [w.map_neg]; exact hG.le)
  have h_le_hyp_4398 : w CoreArithmeticNs1070 ^ 4 ≤ Y := by
    rw [matrix_eq_zero_lem_168, w.map_neg] at hJY
    exact hJY
  have h_not_hyp_44 : w h_step_hyp_39314 ^ 4 ≤ Y := by
    have : h_step_hyp_39314 = (h_step_hyp_39314 - CoreArithmeticNs1070) + CoreArithmeticNs1070 := by ring
    rw [this]
    exact combinatorics_graph_le_lem_2474 w _ _ Y val_fld_2596 h_le_hyp_4398
  have h_step_hyp_38566 : w b ^ 4 < 1 := pow_lt_one₀ zero_le hb (by norm_num)
  have h_lt_hyp_2004 : 0 < Y := zero_lt_iff.mpr hY
  have h_step_hyp_47216 : ∀ m : F, w m ^ 4 ≤ Y → (w b * w m) ^ 4 < Y := fun m hm => by
    rw [mul_pow]
    calc w b ^ 4 * w m ^ 4 ≤ w b ^ 4 * Y := mul_le_mul_right hm _
      _ < Y := mul_lt_of_lt_one_left h_lt_hyp_2004 h_step_hyp_38566
  have hR : w (b * (h_step_hyp_39314 - CoreArithmeticNs1070) / (x - b) + h_step_hyp_39314 * b / (1 + b)) ^ 4 < Y := by
    apply combinatorics_graph_lt_lem_784
    · rw [map_div₀, map_mul, hxb, div_one]
      exact h_step_hyp_47216 _ val_fld_2596
    · rw [map_div₀, map_mul, h1b, div_one, mul_comm]
      exact h_step_hyp_47216 _ h_not_hyp_44
  have key : f + g - J = (f - x * (h_step_hyp_39314 - CoreArithmeticNs1070) / (x - b)) + (g + h_step_hyp_39314 / (1 + b)) +
      (b * (h_step_hyp_39314 - CoreArithmeticNs1070) / (x - b) + h_step_hyp_39314 * b / (1 + b)) := by
    rw [matrix_eq_zero_lem_168]
    field_simp
    ring
  rw [key]
  exact combinatorics_graph_lt_lem_784 w _ _ Y (combinatorics_graph_lt_lem_784 w _ _ Y hG hH) hR

theorem combinatorics_graph_lt_lem_596 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) {L Θ : Γ}
    (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (IsConvexMeasureExistsPred82 : IsCoreArithmeticLePred266 u S Θ) (hT : IsWittSubspaceLePred160 u S Θ) (hM : ConvexMeasureNs1152 u S) :
    S.polynomial_rings_lt_lem_158 ((-(u 1 / u 3 * absDef_186 D S.δ0 u 0)) + (absDef_186 D S.δ0 (core_arithmetic_prop_lem_170 u) 0) - (2 * (u 1 * combinatoricsGraphDef_558 D S.δ0 u / lam
      D u))) ^ 4 < polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
  have hu1 := hu.ne 1
  have hu3 := hu.ne 3
  have hs : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  obtain ⟨hx1, -, -⟩ := combinatorics_graph_iff_lem_66 hu S hN IsConvexMeasureExistsPred82 hT hM
  have hC := (combinatorics_graph_lt_lem_140 hu S hN IsConvexMeasureExistsPred82 hT hM).1
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have hb1 : S.polynomial_rings_lt_lem_158 ((u 0 + u 1) / u 3) < 1 := by
    by_contra h
    push Not at h
    have := one_le_pow_of_one_le' h 2
    exact absurd (lt_of_lt_of_le hC hN.2.2.2.2.1.le) (not_lt.mpr this)
  have h_le_hyp_7358 : S.polynomial_rings_lt_lem_158 (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr hu3
  have h13 : S.polynomial_rings_lt_lem_158 (u 1) = S.polynomial_rings_lt_lem_158 (u 3) := by
    rw [map_div₀] at hx1
    exact (div_eq_one_iff_eq h_le_hyp_7358).mp hx1
  have hlt : S.polynomial_rings_lt_lem_158 (u 0 + u 1) < S.polynomial_rings_lt_lem_158 (u 3) := by
    have : u 0 + u 1 = (u 0 + u 1) / u 3 * u 3 := by field_simp
    rw [this, map_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr h_le_hyp_7358) hb1
  have matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (u 0) = S.polynomial_rings_lt_lem_158 (u 1) := by
    have : u 0 = -u 1 + (u 0 + u 1) := by ring
    rw [this, S.polynomial_rings_lt_lem_158.map_add_eq_of_lt_left (by rw [S.polynomial_rings_lt_lem_158.map_neg, h13]; exact hlt), S.polynomial_rings_lt_lem_158.map_neg]
  have h23 : S.polynomial_rings_lt_lem_158 (u 2) = S.polynomial_rings_lt_lem_158 (u 3) := by
    have he := hu.eq
    rw [Fin.sum_univ_four] at he
    have : u 2 = -u 3 + -(u 0 + u 1) := by linear_combination he
    rw [this, S.polynomial_rings_lt_lem_158.map_add_eq_of_lt_left (by rw [S.polynomial_rings_lt_lem_158.map_neg, S.polynomial_rings_lt_lem_158.map_neg]; exact hlt),
      S.polynomial_rings_lt_lem_158.map_neg]
  have h_eq_hyp_608 : core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u = u := by simp [core_arithmetic_eq_lem_22340, matrix_linear_le_lem_662, h23]
  have h_coeff_ne_zero_hyp_14 : D (u 1 / u 3) ≠ 0 := by
    intro h0
    have hL := (hN.2.2.2.2.2.1).1
    rw [h_eq_hyp_608, show lam D u = 0 by simp [lam, artinGaloisDef_26, h0], map_zero] at hL
    exact hN.1 hL.symm
  have matrix_eq_zero_lem_168 : 2 * (u 1 * combinatoricsGraphDef_558 D S.δ0 u / lam D u) = -(S.δ0 ((u 0 + u 1) / u 3) -
      S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3)) := by
    have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2, Ne, map_eq_zero]
      exact two_ne_zero
    simp only [combinatoricsGraphDef_558, combinatoricsGraphDef_306, symbol, lam, artinGaloisDef_26]
    exact combinatorics_graph_eq_lem_2242 _ _ _ _ _ _ _ hu1 hu3 hs h_coeff_ne_zero_hyp_14 h_ne_zero_hyp_556
  have hB := (combinatorics_graph_eq_lem_4454 hu S hN IsConvexMeasureExistsPred82 hT hM).1
  have hF := (combinatorics_graph_le_lem_2094 hu S hN IsConvexMeasureExistsPred82 hT hM).1
  have hf : S.polynomial_rings_lt_lem_158 (-(u 1 / u 3 * absDef_186 D S.δ0 u 0)) ^ 4 ≤ polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    rw [← hB]
    unfold polynomialRingsDef_766
    exact le_max_left _ _
  have h_step_hyp_19990 : polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u ≠ 0 := by
    have h2 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := by
      rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
      exact two_ne_zero
    have hpos : (0 : Γ) < S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hN.2.2.1))
    exact (lt_of_lt_of_le hpos hT.1).ne'
  exact combinatorics_graph_lt_lem_568 S.polynomial_rings_lt_lem_158 (u 1 / u 3) ((u 0 + u 1) / u 3) _ _ _ _ _ _ h_step_hyp_19990 hx1 hb1 matrix_eq_zero_lem_168 hf hF
    (combinatorics_graph_prop_lem_540 hu S hN IsConvexMeasureExistsPred82 hT hM) (combinatorics_graph_lt_lem_276 hu S hN IsConvexMeasureExistsPred82 hT hM)

theorem combinatorics_graph_eq_lem_364 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    matrixLinearDef_900 (γ * γ') = matrixLinearDef_900 γ + matrixLinearDef_900 γ' ∧ IsPolynomialRingsIffPred48 (γ * γ') = IsPolynomialRingsIffPred48 γ + IsPolynomialRingsIffPred48 γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add, Prod.snd_add, neg_add]
  simp

theorem combinatorics_graph_eq_zero_lem_260 : matrixLinearDef_900 (1 : Γ) = 0 ∧ IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  have e : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [e]
  refine ⟨?_, ?_⟩ <;> simp [matrixLinearDef_900, IsPolynomialRingsIffPred48] <;> rfl

theorem combinatorics_graph_eq_lem_1344 {γ : Γ} (h : γ ≠ 0) (n : ℕ) :
    matrixLinearDef_900 (γ ^ n) = n * matrixLinearDef_900 γ ∧ IsPolynomialRingsIffPred48 (γ ^ n) = n * IsPolynomialRingsIffPred48 γ := by
  induction n with
  | zero => simpa using combinatorics_graph_eq_zero_lem_260
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := combinatorics_graph_eq_lem_364 (pow_ne_zero n h) h
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem combinatorics_graph_iff_lem_412 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ matrixLinearDef_900 γ < matrixLinearDef_900 γ' ∨ (matrixLinearDef_900 γ = matrixLinearDef_900 γ' ∧ IsPolynomialRingsIffPred48 γ' < IsPolynomialRingsIffPred48 γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_lt_coe,
    neg_lt_neg_iff]
  rw [← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]

theorem combinatorics_graph_lt_lem_126 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) {g h : F} (hg : g ≠ 0) (hlt : S.polynomial_rings_lt_lem_158 h < S.polynomial_rings_lt_lem_158 g)
    (d : S.Dir) : S.w d h < S.w d g := by
  by_cases hh : h = 0
  · rw [hh, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hg)
  rw [combinatorics_graph_iff_lem_412 (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr hh) (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr hg), S.prop_fld_810, S.prop_fld_810] at hlt
  rw [combinatorics_graph_iff_lem_412 ((S.w d).ne_zero_iff.mpr hh) ((S.w d).ne_zero_iff.mpr hg), S.size,
    S.size]
  rcases hlt with hlt | ⟨_, hlt⟩
  · exact Or.inl hlt
  · exact absurd hlt (lt_irrefl 0)

theorem combinatorics_graph_prop_lem_1466 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 p K F D) (x linear_recurrence_eq_lem_96 matrixLinearDef_936 ConvexMeasureNs1902 : F) (fd tac_step_4 : S.Dir → F) (a b : S.Dir → Γ) (a0 matrix_linear_eq_lem_4104 : Γ)
    (hx1 : S.polynomial_rings_lt_lem_158 x = 1) (hxc : ∀ c : K, ¬ S.polynomial_rings_lt_lem_158 (x - algebraMap K F c) < 1)
    (ha0 : a0 = S.polynomial_rings_lt_lem_158 linear_recurrence_eq_lem_96 ^ 4) (polynomial_rings_eq_lem_496 : matrix_linear_eq_lem_4104 = S.polynomial_rings_lt_lem_158 matrixLinearDef_936 ^ 4) (hM : max a0 matrix_linear_eq_lem_4104 ≠ 0)
    (hab : ∀ d, a d * S.w d x ^ 2 * max 1 (S.w d x) ^ 2 = S.w d (fd d) ^ 4 ∧
      b d * max 1 (S.w d x) ^ 2 = S.w d (tac_step_4 d) ^ 4)
    (htop : ∀ d, max (a d) (b d) ≤ max a0 matrix_linear_eq_lem_4104)
    (h_eq_hyp_3334 : ∀ d, S.polynomial_rings_lt_lem_158 (fd d - linear_recurrence_eq_lem_96) ^ 4 < max a0 matrix_linear_eq_lem_4104 ∧ S.polynomial_rings_lt_lem_158 (tac_step_4 d - matrixLinearDef_936) ^ 4 < max a0 matrix_linear_eq_lem_4104)
    (hR : S.polynomial_rings_lt_lem_158 (linear_recurrence_eq_lem_96 + matrixLinearDef_936 - ConvexMeasureNs1902) ^ 4 < max a0 matrix_linear_eq_lem_4104)
    (matrix_eq_zero_lem_168 : S.polynomial_rings_lt_lem_158 ConvexMeasureNs1902 ^ 4 < max a0 matrix_linear_eq_lem_4104) :
    ∃ d, (S.w d x < 1 ∧ a d = max a0 matrix_linear_eq_lem_4104) ∨ (1 < S.w d x ∧ b d = max a0 matrix_linear_eq_lem_4104) := by
  set M := max a0 matrix_linear_eq_lem_4104 with h_step_hyp_22732
  have h_le_hyp_6776 : ∀ γ γ' : Γ, γ ^ 4 < γ' ^ 4 ↔ γ < γ' := fun γ γ' =>
    pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)
  have hsum : S.polynomial_rings_lt_lem_158 (linear_recurrence_eq_lem_96 + matrixLinearDef_936) ^ 4 < M := by
    have hle : S.polynomial_rings_lt_lem_158 (linear_recurrence_eq_lem_96 + matrixLinearDef_936) ≤ max (S.polynomial_rings_lt_lem_158 (linear_recurrence_eq_lem_96 + matrixLinearDef_936 - ConvexMeasureNs1902)) (S.polynomial_rings_lt_lem_158 ConvexMeasureNs1902) := by
      have := S.polynomial_rings_lt_lem_158.map_add (linear_recurrence_eq_lem_96 + matrixLinearDef_936 - ConvexMeasureNs1902) ConvexMeasureNs1902
      rwa [sub_add_cancel] at this
    rcases le_total (S.polynomial_rings_lt_lem_158 (linear_recurrence_eq_lem_96 + matrixLinearDef_936 - ConvexMeasureNs1902)) (S.polynomial_rings_lt_lem_158 ConvexMeasureNs1902) with h | h
    · rw [max_eq_right h] at hle
      exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 4) matrix_eq_zero_lem_168
    · rw [max_eq_left h] at hle
      exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 4) hR
  have hfg : S.polynomial_rings_lt_lem_158 linear_recurrence_eq_lem_96 = S.polynomial_rings_lt_lem_158 matrixLinearDef_936 := by
    by_contra coeff_ne_zero_of_val_lem
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h] at hsum
      have e : M = S.polynomial_rings_lt_lem_158 matrixLinearDef_936 ^ 4 := by
        rw [h_step_hyp_22732, ha0, polynomial_rings_eq_lem_496]
        exact max_eq_right (pow_le_pow_left₀ zero_le h.le 4)
      rw [e] at hsum
      exact lt_irrefl _ hsum
    · rw [Valuation.map_add_eq_of_lt_left _ h] at hsum
      have e : M = S.polynomial_rings_lt_lem_158 linear_recurrence_eq_lem_96 ^ 4 := by
        rw [h_step_hyp_22732, ha0, polynomial_rings_eq_lem_496]
        exact max_eq_left (pow_le_pow_left₀ zero_le h.le 4)
      rw [e] at hsum
      exact lt_irrefl _ hsum
  have hMf : M = S.polynomial_rings_lt_lem_158 linear_recurrence_eq_lem_96 ^ 4 := by rw [h_step_hyp_22732, ha0, polynomial_rings_eq_lem_496, hfg, max_self]
  have hMg : M = S.polynomial_rings_lt_lem_158 matrixLinearDef_936 ^ 4 := by rw [hMf, hfg]
  have core_arithmetic_eq_zero_lem_46 : linear_recurrence_eq_lem_96 ≠ 0 := by
    rintro rfl
    apply hM
    rw [hMf]
    simp
  have hg0 : matrixLinearDef_936 ≠ 0 := by
    rintro rfl
    apply hM
    rw [hMg]
    simp
  have h_step_hyp_18298 : x ≠ 0 := by
    rintro rfl
    simp at hx1
  have h_step_hyp_45586 : ∀ d, matrixLinearDef_900 (S.w d x) = 0 := fun d => by rw [S.size, hx1, combinatorics_graph_eq_zero_lem_260.1]
  have hfd : ∀ d, S.w d (fd d) = S.w d linear_recurrence_eq_lem_96 := fun d => by
    have h0 : S.polynomial_rings_lt_lem_158 (fd d - linear_recurrence_eq_lem_96) < S.polynomial_rings_lt_lem_158 linear_recurrence_eq_lem_96 := (h_le_hyp_6776 _ _).mp (by rw [← hMf]; exact (h_eq_hyp_3334 d).1)
    have := Valuation.map_add_eq_of_lt_right (S.w d) (combinatorics_graph_lt_lem_126 S core_arithmetic_eq_zero_lem_46 h0 d)
    rwa [sub_add_cancel] at this
  have hgf : ∀ d, S.w d matrixLinearDef_936 = S.w d linear_recurrence_eq_lem_96 := fun d => by
    have h0 : S.polynomial_rings_lt_lem_158 (linear_recurrence_eq_lem_96 + matrixLinearDef_936) < S.polynomial_rings_lt_lem_158 linear_recurrence_eq_lem_96 := (h_le_hyp_6776 _ _).mp (by rw [← hMf]; exact hsum)
    have h1 : S.w d (linear_recurrence_eq_lem_96 + matrixLinearDef_936) < S.w d (-linear_recurrence_eq_lem_96) := by
      rw [Valuation.map_neg]
      exact combinatorics_graph_lt_lem_126 S core_arithmetic_eq_zero_lem_46 h0 d
    have := Valuation.map_add_eq_of_lt_right (S.w d) h1
    have e : linear_recurrence_eq_lem_96 + matrixLinearDef_936 + -linear_recurrence_eq_lem_96 = matrixLinearDef_936 := by ring
    rwa [e, Valuation.map_neg] at this
  have hgd : ∀ d, S.w d (tac_step_4 d) = S.w d linear_recurrence_eq_lem_96 := fun d => by
    have h0 : S.polynomial_rings_lt_lem_158 (tac_step_4 d - matrixLinearDef_936) < S.polynomial_rings_lt_lem_158 matrixLinearDef_936 := (h_le_hyp_6776 _ _).mp (by rw [← hMg]; exact (h_eq_hyp_3334 d).2)
    have := Valuation.map_add_eq_of_lt_right (S.w d) (combinatorics_graph_lt_lem_126 S hg0 h0 d)
    rwa [sub_add_cancel, hgf] at this
  have hF : ∀ d, S.w d linear_recurrence_eq_lem_96 ≠ 0 := fun d => (S.w d).ne_zero_iff.mpr core_arithmetic_eq_zero_lem_46
  have h_step_hyp_28280 : matrixLinearDef_900 M = 4 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 linear_recurrence_eq_lem_96) ∧ IsPolynomialRingsIffPred48 M = 0 := by
    have e := combinatorics_graph_eq_lem_1344 (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr core_arithmetic_eq_zero_lem_46) 4
    rw [hMf, e.1, e.2, S.prop_fld_810]
    norm_num
  have key : ∀ d, a d ≠ 0 ∧ matrixLinearDef_900 (a d) = matrixLinearDef_900 M ∧
      (S.w d x ≤ 1 → IsPolynomialRingsIffPred48 (a d) + 2 * IsPolynomialRingsIffPred48 (S.w d x) = 4 * IsPolynomialRingsIffPred48 (S.w d linear_recurrence_eq_lem_96)) ∧
      IsPolynomialRingsIffPred48 (S.w d x) ≤ 2 * IsPolynomialRingsIffPred48 (S.w d linear_recurrence_eq_lem_96) := by
    intro d
    obtain ⟨ha, hb⟩ := hab d
    rw [hfd] at ha
    rw [hgd] at hb
    have hX := (S.w d).ne_zero_iff.mpr h_step_hyp_18298
    have h_step_hyp_62116 : max 1 (S.w d x) ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    have matrix_det_le_of_cont_lem : a d ≠ 0 := by
      intro h
      have := pow_ne_zero 4 (hF d)
      rw [← ha, h] at this
      simp at this
    have supp_coeff_le_of_mvpoly_poly_lem_80 : b d ≠ 0 := by
      intro h
      have := pow_ne_zero 4 (hF d)
      rw [← hb, h] at this
      simp at this
    have e1 := combinatorics_graph_eq_lem_364 (mul_ne_zero matrix_det_le_of_cont_lem (pow_ne_zero 2 hX)) (pow_ne_zero 2 h_step_hyp_62116)
    have e2 := combinatorics_graph_eq_lem_364 matrix_det_le_of_cont_lem (pow_ne_zero 2 hX)
    have matrix_linear_eq_lem_9940 := combinatorics_graph_eq_lem_1344 hX 2
    have matrix_linear_eq_lem_662 := combinatorics_graph_eq_lem_1344 h_step_hyp_62116 2
    have matrix_linear_eq_lem_8308 := combinatorics_graph_eq_lem_1344 (hF d) 4
    have core_arithmetic_eq_lem_18972 := combinatorics_graph_eq_lem_364 supp_coeff_le_of_mvpoly_poly_lem_80 (pow_ne_zero 2 h_step_hyp_62116)
    have la := congrArg matrixLinearDef_900 ha
    have matrixLinearDef_1582 := congrArg IsPolynomialRingsIffPred48 ha
    have lb := congrArg matrixLinearDef_900 hb
    have IsNormAbsLtPred := congrArg IsPolynomialRingsIffPred48 hb
    rw [e1.1, e2.1, matrix_linear_eq_lem_9940.1, matrix_linear_eq_lem_662.1, matrix_linear_eq_lem_8308.1] at la
    rw [e1.2, e2.2, matrix_linear_eq_lem_9940.2, matrix_linear_eq_lem_662.2, matrix_linear_eq_lem_8308.2] at matrixLinearDef_1582
    rw [core_arithmetic_eq_lem_18972.1, matrix_linear_eq_lem_662.1, matrix_linear_eq_lem_8308.1] at lb
    rw [core_arithmetic_eq_lem_18972.2, matrix_linear_eq_lem_662.2, matrix_linear_eq_lem_8308.2] at IsNormAbsLtPred
    have hlm : matrixLinearDef_900 (max 1 (S.w d x)) = 0 := by
      rcases le_total 1 (S.w d x) with h | h
      · rw [max_eq_right h, h_step_hyp_45586]
      · rw [max_eq_left h, combinatorics_graph_eq_zero_lem_260.1]
    rw [hlm, h_step_hyp_45586, S.size] at la
    rw [hlm, S.size] at lb
    have hla : matrixLinearDef_900 (a d) = matrixLinearDef_900 M := by
      rw [h_step_hyp_28280.1]
      push_cast at la
      linarith
    have hlb : matrixLinearDef_900 (b d) = matrixLinearDef_900 M := by
      rw [h_step_hyp_28280.1]
      push_cast at lb
      linarith
    have h_abs_le_hyp_136 : 0 ≤ IsPolynomialRingsIffPred48 (a d) := by
      have := combinatorics_graph_le_lem_2172 matrix_det_le_of_cont_lem hM hla (le_trans (le_max_left _ _) (htop d))
      rwa [h_step_hyp_28280.2] at this
    have h_eq_hyp_9796 : 0 ≤ IsPolynomialRingsIffPred48 (b d) := by
      have := combinatorics_graph_le_lem_2172 supp_coeff_le_of_mvpoly_poly_lem_80 hM hlb (le_trans (le_max_right _ _) (htop d))
      rwa [h_step_hyp_28280.2] at this
    push_cast at matrixLinearDef_1582 IsNormAbsLtPred
    refine ⟨matrix_det_le_of_cont_lem, hla, fun h => ?_, ?_⟩
    · rw [max_eq_left h, combinatorics_graph_eq_zero_lem_260.2] at matrixLinearDef_1582
      linarith
    · rcases le_total (S.w d x) 1 with h | h
      · rw [max_eq_left h, combinatorics_graph_eq_zero_lem_260.2] at matrixLinearDef_1582
        linarith
      · rw [max_eq_right h] at IsNormAbsLtPred
        linarith
  have heq := combinatorics_graph_eq_lem_3654 S linear_recurrence_eq_lem_96 x (fun d => (key d).2.2.2)
  obtain ⟨d, hd⟩ := (combinatorics_graph_exists_lem_158 S x hx1.le hxc).2
  have hX := (S.w d).ne_zero_iff.mpr h_step_hyp_18298
  have hlt : S.w d x < 1 := by
    rw [combinatorics_graph_iff_lem_412 hX one_ne_zero, h_step_hyp_45586, combinatorics_graph_eq_zero_lem_260.1, combinatorics_graph_eq_zero_lem_260.2]
    exact Or.inr ⟨rfl, hd⟩
  refine ⟨d, Or.inl ⟨hlt, ?_⟩⟩
  have h1 := (key d).2.2.1 hlt.le
  have h2 := heq d
  have matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 (a d) = 0 := by linarith
  exact core_arithmetic_eq_lem_5866 (key d).1 hM (key d).2.1 (by rw [matrix_linear_eq_lem_1488, h_step_hyp_28280.2])

theorem combinatorics_graph_le_lem_118 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hle : γ ≤ γ') :
    matrixLinearDef_900 γ ≤ matrixLinearDef_900 γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe] at hle
  rcases Prod.Lex.le_iff.mp (Multiplicative.toAdd_le.mpr hle) with h1 | ⟨h2, _⟩
  · exact h1.le
  · exact h2.le

theorem combinatorics_graph_eq_zero_lem_194 {γ γ' : Γ} (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ < matrixLinearDef_900 γ') : γ < γ' := by
  by_cases h : γ = 0
  · rw [h]; exact zero_lt_iff.mpr h'
  by_contra hc
  exact absurd (combinatorics_graph_le_lem_118 h' h (not_lt.mp hc)) (not_le.mpr hl)

theorem combinatorics_graph_lt_lem_602 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) {g h : F} (hlt : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h)
    (d : S.Dir) : S.w d g < S.w d h := by
  have infPlaceFinPlaceDiscrDef : S.polynomial_rings_lt_lem_158 h ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  have hh : h ≠ 0 := S.polynomial_rings_lt_lem_158.ne_zero_iff.mp infPlaceFinPlaceDiscrDef
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hh)
  have hg0 : S.polynomial_rings_lt_lem_158 g ≠ 0 := S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr hg
  have hl : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g) < matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 h) := by
    rcases lt_or_eq_of_le (combinatorics_graph_le_lem_118 hg0 infPlaceFinPlaceDiscrDef hlt.le) with h1 | h1
    · exact h1
    · exact absurd (core_arithmetic_eq_lem_5866 hg0 infPlaceFinPlaceDiscrDef h1 (by rw [S.prop_fld_810, S.prop_fld_810])) hlt.ne
  apply combinatorics_graph_eq_zero_lem_194 ((S.w d).ne_zero_iff.mpr hh)
  rw [S.size, S.size]
  exact hl

theorem combinatorics_graph_lt_lem_20 {γ γ' : Γ} (h : γ ^ 4 < γ' ^ 4) : γ < γ' :=
  lt_of_pow_lt_pow_left₀ 4 zero_le h

theorem combinatorics_graph_lt_lem_562 (γ : Γ) : γ ^ 4 = (γ ^ 2) ^ 2 := by
  rw [← pow_mul]

theorem combinatorics_graph_lt_lem_680 {F : Type} [Field F] (v : Valuation F Γ) {a b : F} {M : Γ}
    (ha : v a ^ 4 < M) (hb : v b ^ 4 < M) : v (a + b) ^ 4 < M := by
  rcases le_total (v a) (v b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le (v.map_add_le h le_rfl) 4) hb
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le (v.map_add_le le_rfl h) 4) ha

theorem combinatorics_graph_prop_lem_592 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 p K F D) (x linear_recurrence_eq_lem_96 matrixLinearDef_936 ConvexMeasureNs1902 : F) (fd tac_step_4 : S.Dir → F) (a b : S.Dir → Γ) (a0 matrix_linear_eq_lem_4104 : Γ)
    (hx1 : S.polynomial_rings_lt_lem_158 x = 1) (hxc : ∀ c : K, ¬ S.polynomial_rings_lt_lem_158 (x - algebraMap K F c) < 1)
    (ha0 : a0 = S.polynomial_rings_lt_lem_158 linear_recurrence_eq_lem_96 ^ 4) (polynomial_rings_eq_lem_496 : matrix_linear_eq_lem_4104 = S.polynomial_rings_lt_lem_158 matrixLinearDef_936 ^ 4) (hM : max a0 matrix_linear_eq_lem_4104 ≠ 0)
    (hab : ∀ d, a d * S.w d x ^ 2 * max 1 (S.w d x) ^ 2 = S.w d (fd d) ^ 4 ∧
      b d * max 1 (S.w d x) ^ 2 = S.w d (tac_step_4 d) ^ 4)
    (htop : ∀ d, max (a d) (b d) ≤ max a0 matrix_linear_eq_lem_4104)
    (h_eq_hyp_3334 : ∀ d, S.polynomial_rings_lt_lem_158 (fd d - linear_recurrence_eq_lem_96) ^ 4 < max a0 matrix_linear_eq_lem_4104 ∧ S.polynomial_rings_lt_lem_158 (tac_step_4 d - matrixLinearDef_936) ^ 4 < max a0 matrix_linear_eq_lem_4104)
    (hR : S.polynomial_rings_lt_lem_158 (linear_recurrence_eq_lem_96 + matrixLinearDef_936 - ConvexMeasureNs1902) ^ 4 < max a0 matrix_linear_eq_lem_4104)
    (absDef_316 : S.Dir → F) (matrix_eq_zero_lem_168 : S.polynomial_rings_lt_lem_158 ConvexMeasureNs1902 ^ 4 = max a0 matrix_linear_eq_lem_4104)
    (h_disjoint_hyp_26 : ∀ d, S.w d x < 1 → S.w d (absDef_316 d) ^ 2 = S.polynomial_rings_lt_lem_158 ConvexMeasureNs1902 ^ 2 * S.w d x)
    (h_step_hyp_56218 : ∀ d, S.polynomial_rings_lt_lem_158 (absDef_316 d - ConvexMeasureNs1902) ^ 4 < max a0 matrix_linear_eq_lem_4104) :
    ∃ d, (S.w d x < 1 ∧ a d = max a0 matrix_linear_eq_lem_4104) ∨ (1 < S.w d x ∧ b d = max a0 matrix_linear_eq_lem_4104) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx1
    exact zero_ne_one hx1
  have h_nat_deg_ne_zero_hyp : ∀ d, S.w d x ≠ 0 := fun d => (S.w d).ne_zero_iff.mpr hx0
  have h_step_hyp_14578 : ∀ d, S.polynomial_rings_lt_lem_158 (absDef_316 d) = S.polynomial_rings_lt_lem_158 ConvexMeasureNs1902 := by
    intro d
    have h1 : S.polynomial_rings_lt_lem_158 (absDef_316 d - ConvexMeasureNs1902) < S.polynomial_rings_lt_lem_158 ConvexMeasureNs1902 := combinatorics_graph_lt_lem_20 (by rw [matrix_eq_zero_lem_168]; exact h_step_hyp_56218 d)
    have h2 := S.polynomial_rings_lt_lem_158.map_add_eq_of_lt_left h1
    rwa [show ConvexMeasureNs1902 + (absDef_316 d - ConvexMeasureNs1902) = absDef_316 d by ring] at h2
  have hJx : ∀ d, S.w d x < 1 → S.w d (absDef_316 d) ^ 4 = max a0 matrix_linear_eq_lem_4104 * S.w d x ^ 2 := by
    intro d hd
    rw [combinatorics_graph_lt_lem_562, h_disjoint_hyp_26 d hd, mul_pow, ← combinatorics_graph_lt_lem_562, matrix_eq_zero_lem_168]
  have h_step_hyp_47216 : ∀ d e, S.polynomial_rings_lt_lem_158 e ^ 4 < max a0 matrix_linear_eq_lem_4104 → S.w d e < S.w d (absDef_316 d) := by
    intro d e he
    apply combinatorics_graph_lt_lem_602 S _ d
    rw [h_step_hyp_14578 d]
    exact combinatorics_graph_lt_lem_20 (by rw [matrix_eq_zero_lem_168]; exact he)
  obtain ⟨⟨dp, core_arithmetic_prop_of_abs_lem_6⟩, ⟨mvpoly_poly_tot_deg_le_lem_236, h_norm_lt_hyp_44⟩⟩ := combinatorics_graph_exists_lem_158 S x hx1.le hxc
  have hxz : S.w mvpoly_poly_tot_deg_le_lem_236 x < 1 := by
    by_contra hc
    have h1 := combinatorics_graph_le_lem_2172 (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr hx0) (h_nat_deg_ne_zero_hyp mvpoly_poly_tot_deg_le_lem_236) (S.size mvpoly_poly_tot_deg_le_lem_236 x).symm
      (by rw [hx1]; exact not_lt.mp hc)
    rw [S.prop_fld_810] at h1
    omega
  have hxp : 1 < S.w dp x := by
    by_contra hc
    have h1 := combinatorics_graph_le_lem_2172 (h_nat_deg_ne_zero_hyp dp) (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr hx0) (S.size dp x)
      (by rw [hx1]; exact not_lt.mp hc)
    rw [S.prop_fld_810] at h1
    omega
  rcases eq_or_lt_of_le (le_max_right a0 matrix_linear_eq_lem_4104) with h_step_hyp_49306 | h_step_hyp_49306
  ·
    have h_le_hyp_15442 : S.polynomial_rings_lt_lem_158 matrixLinearDef_936 ^ 4 = max a0 matrix_linear_eq_lem_4104 := by rw [← polynomial_rings_eq_lem_496]; exact h_step_hyp_49306
    have hg0 : S.polynomial_rings_lt_lem_158 matrixLinearDef_936 ≠ 0 := by
      intro h
      rw [h, zero_pow (by norm_num)] at h_le_hyp_15442
      exact hM h_le_hyp_15442.symm
    have h_ne_zero_hyp_436 : matrixLinearDef_936 ≠ 0 := S.polynomial_rings_lt_lem_158.ne_zero_iff.mp hg0
    have hgd : ∀ d, S.w d (tac_step_4 d) = S.w d matrixLinearDef_936 := by
      intro d
      have h1 : S.polynomial_rings_lt_lem_158 (tac_step_4 d - matrixLinearDef_936) < S.polynomial_rings_lt_lem_158 matrixLinearDef_936 := combinatorics_graph_lt_lem_20 (by rw [h_le_hyp_15442]; exact (h_eq_hyp_3334 d).2)
      have h2 := (S.w d).map_add_eq_of_lt_left (combinatorics_graph_lt_lem_602 S h1 d)
      rwa [show matrixLinearDef_936 + (tac_step_4 d - matrixLinearDef_936) = tac_step_4 d by ring] at h2
    have hP : ∀ d, S.w d matrixLinearDef_936 ^ 4 ≤ max a0 matrix_linear_eq_lem_4104 * S.w d x ^ 2 := by
      intro d
      rcases lt_or_ge (S.w d x) 1 with hxd | hxd
      · have hfd : S.w d (fd d) ≤ S.w d (absDef_316 d) := by
          apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) zero_le
          rw [← (hab d).1, max_eq_left hxd.le, one_pow, mul_one, hJx d hxd]
          exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (htop d)) zero_le
        have hE : S.polynomial_rings_lt_lem_158 (fd d + tac_step_4 d - absDef_316 d) ^ 4 < max a0 matrix_linear_eq_lem_4104 := by
          have e : fd d + tac_step_4 d - absDef_316 d =
              (fd d - linear_recurrence_eq_lem_96) + ((tac_step_4 d - matrixLinearDef_936) + ((linear_recurrence_eq_lem_96 + matrixLinearDef_936 - ConvexMeasureNs1902) + -(absDef_316 d - ConvexMeasureNs1902))) := by ring
          rw [e]
          exact combinatorics_graph_lt_lem_680 _ (h_eq_hyp_3334 d).1 (combinatorics_graph_lt_lem_680 _ (h_eq_hyp_3334 d).2
            (combinatorics_graph_lt_lem_680 _ hR (by rw [Valuation.map_neg]; exact h_step_hyp_56218 d)))
        have h_step_hyp_3412 : S.w d (tac_step_4 d) ≤ S.w d (absDef_316 d) := by
          have e : tac_step_4 d = (absDef_316 d - fd d) + (fd d + tac_step_4 d - absDef_316 d) := by ring
          rw [e]
          exact (S.w d).map_add_le ((S.w d).map_sub_le le_rfl hfd) (h_step_hyp_47216 d _ hE).le
        rw [← hgd d, ← hJx d hxd]
        exact pow_le_pow_left₀ zero_le h_step_hyp_3412 4
      · have h2 := (hab d).2
        rw [max_eq_right hxd, hgd d] at h2
        rw [← h2]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (htop d)) zero_le
    by_contra hno
    have supp_coeff_le_of_mvpoly_poly_lem_80 : b dp ≠ max a0 matrix_linear_eq_lem_4104 := fun h => hno ⟨dp, Or.inr ⟨hxp, h⟩⟩
    have hbd' : b dp < max a0 matrix_linear_eq_lem_4104 := lt_of_le_of_ne ((le_max_right _ _).trans (htop dp)) supp_coeff_le_of_mvpoly_poly_lem_80
    have hstrict : S.w dp matrixLinearDef_936 ^ 4 < max a0 matrix_linear_eq_lem_4104 * S.w dp x ^ 2 := by
      have h2 := (hab dp).2
      rw [max_eq_right hxp.le, hgd dp] at h2
      rw [← h2]
      exact mul_lt_mul_of_pos_right hbd' (zero_lt_iff.mpr (pow_ne_zero 2 (h_nat_deg_ne_zero_hyp dp)))
    have hy : matrixLinearDef_936 ^ 2 / x ≠ 0 := div_ne_zero (pow_ne_zero 2 h_ne_zero_hyp_436) hx0
    have hconv : ∀ d, S.w d (matrixLinearDef_936 ^ 2 / x) ≤ S.polynomial_rings_lt_lem_158 (matrixLinearDef_936 ^ 2 / x) := by
      intro d
      rw [Valuation.map_div, Valuation.map_div, Valuation.map_pow, Valuation.map_pow, hx1,
        div_one, div_le_iff₀ (zero_lt_iff.mpr (h_nat_deg_ne_zero_hyp d))]
      apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) zero_le
      rw [← combinatorics_graph_lt_lem_562, mul_pow, ← combinatorics_graph_lt_lem_562, h_le_hyp_15442]
      exact hP d
    have matrix_linear_exists_of_mvpoly_poly_lem_80 := flat S _ hy hconv
    have hlt : S.w dp (matrixLinearDef_936 ^ 2 / x) < S.polynomial_rings_lt_lem_158 (matrixLinearDef_936 ^ 2 / x) := by
      rw [Valuation.map_div, Valuation.map_div, Valuation.map_pow, Valuation.map_pow, hx1,
        div_one, div_lt_iff₀ (zero_lt_iff.mpr (h_nat_deg_ne_zero_hyp dp))]
      apply lt_of_pow_lt_pow_left₀ 2 zero_le
      rw [← combinatorics_graph_lt_lem_562, mul_pow, ← combinatorics_graph_lt_lem_562, h_le_hyp_15442]
      exact hstrict
    exact absurd (matrix_linear_exists_of_mvpoly_poly_lem_80 dp) hlt.ne
  ·
    refine ⟨mvpoly_poly_tot_deg_le_lem_236, Or.inl ⟨hxz, ?_⟩⟩
    have hg : S.polynomial_rings_lt_lem_158 (-matrixLinearDef_936) ^ 4 < max a0 matrix_linear_eq_lem_4104 := by rw [Valuation.map_neg, ← polynomial_rings_eq_lem_496]; exact h_step_hyp_49306
    have hE : S.polynomial_rings_lt_lem_158 (fd mvpoly_poly_tot_deg_le_lem_236 - absDef_316 mvpoly_poly_tot_deg_le_lem_236) ^ 4 < max a0 matrix_linear_eq_lem_4104 := by
      have e : fd mvpoly_poly_tot_deg_le_lem_236 - absDef_316 mvpoly_poly_tot_deg_le_lem_236 = (fd mvpoly_poly_tot_deg_le_lem_236 - linear_recurrence_eq_lem_96) + ((linear_recurrence_eq_lem_96 + matrixLinearDef_936 - ConvexMeasureNs1902) + (-matrixLinearDef_936 + -(absDef_316 mvpoly_poly_tot_deg_le_lem_236 - ConvexMeasureNs1902))) := by
        ring
      rw [e]
      exact combinatorics_graph_lt_lem_680 _ (h_eq_hyp_3334 mvpoly_poly_tot_deg_le_lem_236).1 (combinatorics_graph_lt_lem_680 _ hR (combinatorics_graph_lt_lem_680 _ hg
        (by rw [Valuation.map_neg]; exact h_step_hyp_56218 mvpoly_poly_tot_deg_le_lem_236)))
    have hf : S.w mvpoly_poly_tot_deg_le_lem_236 (fd mvpoly_poly_tot_deg_le_lem_236) = S.w mvpoly_poly_tot_deg_le_lem_236 (absDef_316 mvpoly_poly_tot_deg_le_lem_236) := by
      have h1 := (S.w mvpoly_poly_tot_deg_le_lem_236).map_add_eq_of_lt_left (h_step_hyp_47216 mvpoly_poly_tot_deg_le_lem_236 _ hE)
      rwa [show absDef_316 mvpoly_poly_tot_deg_le_lem_236 + (fd mvpoly_poly_tot_deg_le_lem_236 - absDef_316 mvpoly_poly_tot_deg_le_lem_236) = fd mvpoly_poly_tot_deg_le_lem_236 by ring] at h1
    have h2 := (hab mvpoly_poly_tot_deg_le_lem_236).1
    rw [max_eq_left hxz.le, one_pow, mul_one, hf, hJx mvpoly_poly_tot_deg_le_lem_236 hxz] at h2
    exact mul_right_cancel₀ (pow_ne_zero 2 (h_nat_deg_ne_zero_hyp mvpoly_poly_tot_deg_le_lem_236)) h2

end CombinatoricsGraphNs466

theorem CombinatoricsGraphNs466 : IsCoreArithmeticExistsPred312 := by
  intro K F _ _ _ _ _ D u hu S L Θ hN IsConvexMeasureExistsPred82 hT hM
  obtain ⟨hx1, hxc, hdir⟩ := CombinatoricsGraphNs466.combinatorics_graph_iff_lem_66 hu S hN IsConvexMeasureExistsPred82 hT hM
  obtain ⟨ha0, polynomial_rings_eq_lem_496, hab⟩ := CombinatoricsGraphNs466.combinatorics_graph_eq_lem_4454 hu S hN IsConvexMeasureExistsPred82 hT hM
  have hDf := CombinatoricsGraphNs466.combinatorics_graph_lt_lem_100 hu S hN IsConvexMeasureExistsPred82 hT hM
  have h_eq_hyp_986 := CombinatoricsGraphNs466.combinatorics_graph_lt_lem_798 hu S hN IsConvexMeasureExistsPred82 hT hM
  obtain ⟨h_le_hyp_12792, h_disjoint_hyp_26⟩ := CombinatoricsGraphNs466.combinatorics_graph_le_lem_2094 hu S hN IsConvexMeasureExistsPred82 hT hM
  have hR := CombinatoricsGraphNs466.combinatorics_graph_lt_lem_596 hu S hN IsConvexMeasureExistsPred82 hT hM
  have h_step_hyp_19990 : polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u ≠ 0 := by
    have h2 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := by
      rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
      exact two_ne_zero
    have hpos : (0 : Γ) < S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hN.2.2.1))
    exact (lt_of_lt_of_le hpos hT.1).ne'
  have key : ∃ d, (S.w d (u 1 / u 3) < 1 ∧ wittSubspaceDef_750 D (S.w d) (S.δ d) u = polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u) ∨
      (1 < S.w d (u 1 / u 3) ∧ wittSubspaceDef_750 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 u) = polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u) := by
    rcases lt_or_eq_of_le h_le_hyp_12792 with hlt | heq
    · exact CombinatoricsGraphNs466.combinatorics_graph_prop_lem_1466 S (u 1 / u 3) _ _ _ (fun d => -(u 1 / u 3 * absDef_186 D (S.δ d) u 0))
        (fun d => absDef_186 D (S.δ d) (core_arithmetic_prop_lem_170 u) 0) (fun d => wittSubspaceDef_750 D (S.w d) (S.δ d) u)
        (fun d => wittSubspaceDef_750 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 u)) _ _ hx1 hxc ha0 polynomial_rings_eq_lem_496 h_step_hyp_19990 hab (fun d => hT.2 d)
        (fun d => ⟨(hDf d).1, h_eq_hyp_986 d⟩) hR hlt
    · exact CombinatoricsGraphNs466.combinatorics_graph_prop_lem_592 S (u 1 / u 3) _ _ _ (fun d => -(u 1 / u 3 * absDef_186 D (S.δ d) u 0))
        (fun d => absDef_186 D (S.δ d) (core_arithmetic_prop_lem_170 u) 0) (fun d => wittSubspaceDef_750 D (S.w d) (S.δ d) u)
        (fun d => wittSubspaceDef_750 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 u)) _ _ hx1 hxc ha0 polynomial_rings_eq_lem_496 h_step_hyp_19990 hab (fun d => hT.2 d)
        (fun d => ⟨(hDf d).1, h_eq_hyp_986 d⟩) hR (fun d => 2 * (u 1 * combinatoricsGraphDef_558 D (S.δ d) u / lam D u)) heq h_disjoint_hyp_26
        (fun d => (hDf d).2)
  obtain ⟨d, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := key
  · exact ⟨u, by simp, d, (hdir d).1.mpr hx, hy⟩
  · refine ⟨core_arithmetic_prop_lem_170 u, by simp, d, ?_, hy⟩
    simpa [core_arithmetic_prop_lem_170] using (hdir d).2.mpr hx

end Arithmetic2.CoreArithmeticNs862
