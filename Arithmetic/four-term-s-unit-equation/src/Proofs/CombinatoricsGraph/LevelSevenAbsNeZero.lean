import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv
open Classical

namespace CombinatoricsGraphNs404

theorem abs_ne_zero_lem_18 {γ : Γ} (h0 : γ ≠ 0) (h1 : γ ≤ 1) : matrixLinearDef_900 γ ≤ 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hx : x ≤ 1 := WithZero.coe_le_one.mp h1
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  have : Multiplicative.toAdd x ≤ 0 := hx
  rcases (Prod.Lex.le_iff).mp this with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem abs_ne_zero_lem_118 {γ : Γ} (h0 : γ ≠ 0) (hl : matrixLinearDef_900 γ ≤ 0) (ho : IsPolynomialRingsIffPred48 γ = 0) : γ ≤ 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl ho
  refine WithZero.coe_le_one.mpr ?_
  show Multiplicative.toAdd x ≤ 0
  rcases hl.lt_or_eq with h | h
  · exact (Prod.Lex.le_iff).mpr (Or.inl h)
  · exact (Prod.Lex.le_iff).mpr (Or.inr ⟨h, le_of_eq ho⟩)

theorem combinatorics_graph_exists_lem_506 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 p K F D) {g : F} (hg : S.polynomial_rings_lt_lem_158 g ≤ 1)
    (hc : ∀ c : K, ¬ S.polynomial_rings_lt_lem_158 (g - algebraMap K F c) < 1) : ∃ d, 0 < IsPolynomialRingsIffPred48 (S.w d g) := by
  by_contra coeff_ne_zero_of_val_lem
  simp only [not_exists, not_lt] at coeff_ne_zero_of_val_lem
  have matrixLinearDef_936 : g ≠ 0 := by
    rintro rfl
    exact hc 0 (by simp)
  have hfin : (Function.support fun d => IsPolynomialRingsIffPred48 (S.w d g)).Finite := S.fin g
  have core_arithmetic_eq_lem_7230 : ∀ d, IsPolynomialRingsIffPred48 (S.w d g) = 0 := by
    have hs := S.sum g
    rw [finsum_eq_sum _ hfin] at hs
    have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun d _ => coeff_ne_zero_of_val_lem d)).mp hs
    intro d
    by_contra h
    exact h (hz d (by simpa using h))
  have hle : ∀ d, S.w d g ≤ 1 := fun d =>
    abs_ne_zero_lem_118 ((S.w d).ne_zero_iff.mpr matrixLinearDef_936)
      (by rw [S.size]; exact abs_ne_zero_lem_18 ((S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr matrixLinearDef_936) hg) (core_arithmetic_eq_lem_7230 d)
  obtain ⟨c, hc'⟩ := S.regular g hle
  exact hc c hc'

theorem combinatorics_graph_exists_lem_312 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (u : Fin 4 → F) (hm : ConvexMeasureNs1152 u S) :
    ∃ i j d, S.polynomial_rings_lt_lem_158 (u i) = norm_le_lem S.polynomial_rings_lt_lem_158 u ∧ 0 < IsPolynomialRingsIffPred48 (S.w d (u j / u i)) := by
  obtain ⟨i, j, hi, hc⟩ := hm
  have tensor_liouville_eq_lem_620 : u i ≠ 0 := by
    intro h
    apply hc 0
    simp [h]
  have hle : S.polynomial_rings_lt_lem_158 (u j / u i) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr tensor_liouville_eq_lem_620)), hi]
    exact Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (u k)) (Finset.mem_univ j)
  obtain ⟨d, hd⟩ := combinatorics_graph_exists_lem_506 S hle hc
  exact ⟨i, j, d, hi, hd⟩

def combinatoricsGraphDef_478 : Perm (Fin 4) := swap 0 2 * swap 1 3

theorem combinatorics_graph_eq_lem_4110 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (ρ : Perm (Fin 4)) :
    norm_le_lem w (v ∘ ρ) = norm_le_lem w v := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun k _ => Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ (ρ k))
  · refine Finset.sup_le fun k _ => ?_
    have := Finset.le_sup (f := fun k => w ((v ∘ ρ) k)) (Finset.mem_univ (ρ.symm k))
    simpa using this

theorem combinatorics_graph_eq_lem_800 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) : polynomial_rings_eq_lem_2 D w (v ∘ combinatoricsGraphDef_478) = polynomial_rings_eq_lem_2 D w v := by
  unfold polynomial_rings_eq_lem_2 pp
  rw [combinatorics_graph_eq_lem_4110]
  simp [combinatoricsGraphDef_478, swap_apply_of_ne_of_ne, max_comm]

theorem combinatorics_graph_prop_of_deriv_coeff_lem {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (I : Set (Fin 4)) (hI : I.Nonempty) (i : Fin 3)
    (hz : polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i u) < tensor_liouville_eq_lem D w u)
    (matrix_linear_le_lem_662 : swap 1 i.succ 0 ∈ I ↔ swap 1 i.succ 1 ∈ I)
    (h23 : swap 1 i.succ 2 ∈ I ↔ swap 1 i.succ 3 ∈ I) :
    ∃ σ : Perm (Fin 4), polynomial_rings_eq_lem_2 D w (u ∘ σ) < tensor_liouville_eq_lem D w u ∧
      (I = Set.univ ∨ I = {σ 0, σ 1}) := by
  set τ : Perm (Fin 4) := swap 1 i.succ with hτ
  have h_step_hyp_514 : polynomial_rings_eq_lem_2 D w (u ∘ τ) < tensor_liouville_eq_lem D w u := hz
  have core_arithmetic_eq_lem_7230 : ∀ k, ∃ m, k = τ m := fun k => ⟨τ.symm k, by simp⟩
  obtain ⟨linear_recurrence_eq_lem_476, core_arithmetic_exists_lem_758⟩ := hI
  by_cases a : τ 0 ∈ I
  · refine ⟨τ, h_step_hyp_514, ?_⟩
    by_cases b : τ 2 ∈ I
    · left
      ext k
      obtain ⟨m, rfl⟩ := core_arithmetic_eq_lem_7230 k
      fin_cases m <;> simp [a, b, matrix_linear_le_lem_662.mp a, h23.mp b]
    · right
      ext k
      obtain ⟨m, rfl⟩ := core_arithmetic_eq_lem_7230 k
      have polynomial_rings_eq_lem_3516 : τ 3 ∉ I := fun h => b (h23.mpr h)
      fin_cases m <;> simp [a, b, polynomial_rings_eq_lem_3516, matrix_linear_le_lem_662.mp a, τ.injective.eq_iff]
  · have a1 : τ 1 ∉ I := fun h => a (matrix_linear_le_lem_662.mpr h)
    have b : τ 2 ∈ I := by
      obtain ⟨m, rfl⟩ := core_arithmetic_eq_lem_7230 linear_recurrence_eq_lem_476
      fin_cases m
      · exact absurd core_arithmetic_exists_lem_758 a
      · exact absurd core_arithmetic_exists_lem_758 a1
      · exact core_arithmetic_exists_lem_758
      · exact h23.mpr core_arithmetic_exists_lem_758
    refine ⟨τ * combinatoricsGraphDef_478, ?_, Or.inr ?_⟩
    · have : u ∘ ⇑(τ * combinatoricsGraphDef_478) = (u ∘ τ) ∘ combinatoricsGraphDef_478 := rfl
      rw [this, combinatorics_graph_eq_lem_800]
      exact h_step_hyp_514
    · ext k
      obtain ⟨m, rfl⟩ := core_arithmetic_eq_lem_7230 k
      have e0 : (τ * combinatoricsGraphDef_478) 0 = τ 2 := by
        show τ (combinatoricsGraphDef_478 0) = τ 2
        rw [show combinatoricsGraphDef_478 0 = 2 by decide]
      have e1 : (τ * combinatoricsGraphDef_478) 1 = τ 3 := by
        show τ (combinatoricsGraphDef_478 1) = τ 3
        rw [show combinatoricsGraphDef_478 1 = 3 by decide]
      rw [e0, e1]
      fin_cases m <;> simp [a, a1, b, h23.mp b, τ.injective.eq_iff]

def IsCombinatoricsGraphLePred12 : Prop := CoreArithmeticNs186 fun {_ _} _ _ _ {D} u S _ q => ∀ I, I.Nonempty → Type' u S q I →
  ConvexMeasureNs1152 u S → (∀ d, tensor_liouville_eq_lem D (S.w d) u ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) → IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u

def IsCombinatoricsGraphIffPred10 : Prop := CoreArithmeticNs186 fun {_ _} _ _ _ {D} u S _ q => ∀ I, Type' u S q I → ConvexMeasureNs1152 u S →
  (∀ d, tensor_liouville_eq_lem D (S.w d) u ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) → ∀ i : Fin 3, polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i u) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u →
  (swap 1 i.succ 0 ∈ I ↔ swap 1 i.succ 1 ∈ I) ∧
    (swap 1 i.succ 2 ∈ I ↔ swap 1 i.succ 3 ∈ I)

theorem schemes_curves_mem_lem_314 (h1 : IsCombinatoricsGraphLePred12) (h2 : IsCombinatoricsGraphIffPred10) : IsWittSubspaceExistsPred300 := by
  intro K F _ _ _ _ _ D u hs S q0 q hb core_arithmetic_eq_zero_lem_46 hf I hI hT hM hE
  obtain ⟨i, hi⟩ := h1 K F D u hs S q0 q hb core_arithmetic_eq_zero_lem_46 hf I hI hT hM hE
  obtain ⟨a, b⟩ := h2 K F D u hs S q0 q hb core_arithmetic_eq_zero_lem_46 hf I hT hM hE i hi
  exact combinatorics_graph_prop_of_deriv_coeff_lem D S.polynomial_rings_lt_lem_158 u I hI i hi a b

def MatrixLinearNs708 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : CoreArithmeticNs212 2 K F D) (q0 : F → F) (q : S.Dir → F → F) (I : Set (Fin 4)) :
    Prop :=
  Loc ∧ CoreArithmeticOneNs D u ∧ (∃ t, ArtinGaloisNs758 S t) ∧ CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0 ∧ (∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d)) ∧
    Type' u S q I ∧ ConvexMeasureNs1152 u S ∧ ∀ d, tensor_liouville_eq_lem D (S.w d) u ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u

theorem combinatorics_graph_eq_lem_1282 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (ρ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (v ∘ ρ) i j = pp D w v (ρ i) (ρ j) := by
  unfold pp
  rw [combinatorics_graph_eq_lem_4110]
  rfl

theorem combinatorics_graph_eq_lem_5428 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (ρ : Perm (Fin 4)) : tensor_liouville_eq_lem D w (v ∘ ρ) = tensor_liouville_eq_lem D w v := by
  unfold tensor_liouville_eq_lem
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [combinatorics_graph_eq_lem_1282]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
      (Finset.mem_univ (ρ c.1, ρ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (v ∘ ρ) c.1 c.2)
      (Finset.mem_univ (ρ.symm c.1, ρ.symm c.2))
    simpa [combinatorics_graph_eq_lem_1282] using this

theorem combinatorics_graph_eq_lem_6172 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) {g : F}
    (hg : g ≠ 0) : artinGaloisDef_26 D g⁻¹ = -artinGaloisDef_26 D g := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_2536 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) : pp D w v i j = pp D w v j i := by
  unfold pp
  congr 1
  by_cases hi : v i = 0
  · simp [hi]
  by_cases hj : v j = 0
  · simp [hj]
  have h : artinGaloisDef_26 D (v j / v i) = -artinGaloisDef_26 D (v i / v j) := by
    rw [show v j / v i = (v i / v j)⁻¹ by rw [inv_div]]
    exact combinatorics_graph_eq_lem_6172 D (div_ne_zero hi hj)
  rw [h, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (v j)]

theorem combinatorics_graph_eq_lem_4764 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) : polynomial_rings_eq_lem_2 D w (v ∘ swap 0 1) = polynomial_rings_eq_lem_2 D w v := by
  unfold polynomial_rings_eq_lem_2
  rw [combinatorics_graph_eq_lem_1282, combinatorics_graph_eq_lem_1282, show (swap 0 1 : Perm (Fin 4)) 0 = 1 by decide,
    show (swap 0 1 : Perm (Fin 4)) 1 = 0 by decide, show (swap 0 1 : Perm (Fin 4)) 2 = 2 by decide,
    show (swap 0 1 : Perm (Fin 4)) 3 = 3 by decide, combinatorics_graph_eq_lem_2536 D w v 1 0]

theorem combinatorics_graph_eq_lem_2820 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    matrixLinearDef_900 (a * b) = matrixLinearDef_900 a + matrixLinearDef_900 b ∧ IsPolynomialRingsIffPred48 (a * b) = IsPolynomialRingsIffPred48 a + IsPolynomialRingsIffPred48 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.fst_add, Prod.snd_add, neg_add]
  exact ⟨trivial, trivial⟩

theorem combinatorics_graph_ne_zero_lem_234 : matrixLinearDef_900 (1 : Γ) = 0 ∧ IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero]
  exact ⟨rfl, rfl⟩

theorem combinatorics_graph_eq_lem_5178 {a : Γ} (ha : a ≠ 0) (n : ℕ) :
    matrixLinearDef_900 (a ^ n) = n * matrixLinearDef_900 a ∧ IsPolynomialRingsIffPred48 (a ^ n) = n * IsPolynomialRingsIffPred48 a := by
  induction n with
  | zero => simpa using combinatorics_graph_ne_zero_lem_234
  | succ n ih =>
    rw [pow_succ, (combinatorics_graph_eq_lem_2820 (pow_ne_zero n ha) ha).1,
      (combinatorics_graph_eq_lem_2820 (pow_ne_zero n ha) ha).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem combinatorics_graph_eq_zero_lem_142 {a b : Γ} (hb : b ≠ 0) (h : matrixLinearDef_900 a < matrixLinearDef_900 b) : a < b := by
  by_cases ha : a = 0
  · rw [ha]
    exact zero_lt_iff.mpr hb
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem combinatorics_graph_lt_lem_616 {γ : Γ} (h0 : γ ≠ 0) (h : γ < 1) (ho : IsPolynomialRingsIffPred48 γ = 0) : matrixLinearDef_900 γ < 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hx : Multiplicative.toAdd x < 0 := WithZero.coe_lt_one.mp h
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at ho ⊢
  rcases Prod.Lex.lt_iff.mp hx with h1 | ⟨-, h2⟩
  · exact h1
  · exfalso
    have : (ofLex (Multiplicative.toAdd x)).2 < 0 := h2
    omega

theorem combinatorics_graph_prop_lem_28 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : CoreArithmeticOneNs D u) (σ : Perm (Fin 4)) :
    CoreArithmeticOneNs D (u ∘ σ) where
  eq := by
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ u]
    exact hs.eq
  ne i := hs.ne (σ i)
  off i j h := hs.off (σ i) (σ j) (σ.injective.ne h)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hs.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_prop_lem_78 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} (h : ConvexMeasureNs1152 u S)
    (σ : Perm (Fin 4)) : ConvexMeasureNs1152 (u ∘ σ) S := by
  obtain ⟨i, j, hi, hc⟩ := h
  refine ⟨σ.symm i, σ.symm j, ?_, ?_⟩
  · rw [combinatorics_graph_eq_lem_4110]
    simpa using hi
  · simpa using hc

theorem prod_eq_lem_304 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (X : F) :
    nu_2 w v X = w ((∏ i, v i) ^ 2 / v 0) ^ 7 * w X ^ 49 := by
  unfold nu_2
  rw [mul_div_right_comm, map_mul, map_pow, mul_pow, ← pow_mul]

theorem combinatorics_graph_le_lem_362 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    {X Y : F} (h : w X ≤ w Y) : nu_2 w v X ≤ nu_2 w v Y := by
  rw [prod_eq_lem_304, prod_eq_lem_304]
  gcongr

theorem combinatorics_graph_eq_lem_4122 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (a b : Perm (Fin 4)) (h : a 0 = b 0) (X : F) : nu_2 w (u ∘ a) X = nu_2 w (u ∘ b) X := by
  unfold nu_2
  simp only [Function.comp_apply, Equiv.prod_comp, h]

theorem combinatorics_graph_le_lem_482 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (h_step_hyp_3070 : IsMatrixLinearEqPred) (h_le_hyp_1094 : IsPrimeSpectrumIdealNormIdealExistsPred34)
    (hs : CoreArithmeticOneNs D u) {w : Valuation F Γ} {δ q : F → F} (hw : w 2 < 1) (ha : ConvexMeasureNs14 2 w δ)
    (hf : CombinatoricsGraphStruct30 w δ q) (σ : Perm (Fin 4)) (k : Fin 4) :
    matrixDef_726 D w δ q (u ∘ σ) k ≤ max (matrixDef_726 D w δ q u (σ k)) (w 2 ^ 49 * PolynomialRingsNs1248 D w δ u) ∧
      (w 2 ^ 49 * PolynomialRingsNs1248 D w δ u < matrixDef_726 D w δ q u (σ k) →
        matrixDef_726 D w δ q (u ∘ σ) k = matrixDef_726 D w δ q u (σ k)) := by
  obtain ⟨h_step_hyp_62540, -⟩ := h_le_hyp_1094 K F D (u ∘ σ) (combinatorics_graph_prop_lem_28 hs σ) w δ q hw ha hf
  obtain ⟨h_step_hyp_34306, -⟩ := h_le_hyp_1094 K F D u hs w δ q hw ha hf
  have h1 : ∃ c : Perm (Fin 4) × F, c.1 0 = k ∧ IsCombinatoricsGraphLtPred2 D w δ q ((u ∘ σ) ∘ c.1) c.2 := by
    obtain ⟨τ, E, h0, hE⟩ := h_step_hyp_62540 k
    exact ⟨(τ, E), h0, hE⟩
  have h2 : ∃ c : Perm (Fin 4) × F, c.1 0 = σ k ∧ IsCombinatoricsGraphLtPred2 D w δ q (u ∘ c.1) c.2 := by
    obtain ⟨τ, E, h0, hE⟩ := h_step_hyp_34306 (σ k)
    exact ⟨(τ, E), h0, hE⟩
  unfold matrixDef_726
  rw [dif_pos h1, dif_pos h2]
  obtain ⟨e1, n1⟩ := h1.choose_spec
  obtain ⟨e2, polynomial_rings_not_lem_24⟩ := h2.choose_spec
  generalize h1.choose = a at e1 n1 ⊢
  generalize h2.choose = b at e2 polynomial_rings_not_lem_24 ⊢
  obtain ⟨-, hN2⟩ := h_le_hyp_1094 K F D (u ∘ b.1) (combinatorics_graph_prop_lem_28 hs b.1) w δ q hw ha hf
  have hρ : (b.1⁻¹ * (σ * a.1) : Perm (Fin 4)) 0 = 0 := by
    rw [Perm.mul_apply, Perm.mul_apply, e1, ← e2]
    simp
  have hcomp : (u ∘ b.1) ∘ ⇑(b.1⁻¹ * (σ * a.1)) = (u ∘ σ) ∘ a.1 := by
    funext x
    simp
  have hd := (hN2 b.2 polynomial_rings_not_lem_24).2 _ a.2 hρ (by rw [hcomp]; exact n1)
  rw [(h_step_hyp_3070 K F D u hs w δ q hw ha hf).2.1 b.1] at hd
  have hp : nu_2 w ((u ∘ σ) ∘ a.1) a.2 = nu_2 w (u ∘ b.1) a.2 :=
    combinatorics_graph_eq_lem_4122 w u (σ * a.1) b.1 (by rw [Perm.mul_apply, e1, e2]) a.2
  rw [hp]
  have key : w a.2 = w (b.2 - (b.2 - a.2)) := by rw [sub_sub_cancel]
  constructor
  · rcases le_total (w b.2) (w (b.2 - a.2)) with h | h
    · have : w a.2 ≤ w (b.2 - a.2) := by
        rw [key]
        exact (w.map_sub _ _).trans (max_le h le_rfl)
      exact le_max_of_le_right ((combinatorics_graph_le_lem_362 w _ this).trans hd)
    · have : w a.2 ≤ w b.2 := by
        rw [key]
        exact (w.map_sub _ _).trans (max_le le_rfl h)
      exact le_max_of_le_left (combinatorics_graph_le_lem_362 w _ this)
  · intro hlt
    have hlt' : w (b.2 - a.2) < w b.2 := by
      by_contra hc
      push_neg at hc
      exact absurd (hd.trans_lt hlt) (not_lt.mpr (combinatorics_graph_le_lem_362 w _ hc))
    have hab : w a.2 = w b.2 := by
      rw [key]
      exact w.map_sub_eq_of_lt_left hlt'
    rw [prod_eq_lem_304, prod_eq_lem_304, hab]

theorem combinatorics_graph_prop_lem_594 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I) (σ : Perm (Fin 4)) :
    MatrixLinearNs708 (u ∘ σ) S q0 q (σ ⁻¹' I) := by
  obtain ⟨hL, hs, hb, core_arithmetic_eq_zero_lem_46, hf, ⟨h_finite_hyp_214, hT⟩, hM, hE⟩ := hS
  have h_step_hyp_3070 : IsMatrixLinearEqPred := hL.2.1
  have h_eq_hyp_8192 : IsWittSubspaceEqPred := hL.2.2.1
  have h_le_hyp_1094 : IsPrimeSpectrumIdealNormIdealExistsPred34 := hL.2.2.2.1
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (_root_.map_ne_zero _).mpr two_ne_zero
  have hw0 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have h_eq_hyp_3330 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) < 0 :=
    combinatorics_graph_lt_lem_616 ((S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr h2) hw0 (S.prop_fld_810 2)
  have h_step_hyp_4210 : ∀ d, matrixLinearDef_900 (S.w d 2) < 0 := fun d => by rw [S.size]; exact h_eq_hyp_3330
  have h_deriv_hyp_20 : ∀ d, S.w d 2 < 1 := fun d =>
    combinatorics_graph_eq_zero_lem_142 one_ne_zero (by rw [combinatorics_graph_ne_zero_lem_234.1]; exact h_step_hyp_4210 d)
  have matrix_linear_eq_lem_1488 : ∀ d, IsPolynomialRingsIffPred48 (S.w d 2) = 0 := fun d => by
    have := S.const d 2
    rwa [map_ofNat] at this
  have submodule_eq_lem_274 := h_step_hyp_3070 K F D u hs S.polynomial_rings_lt_lem_158 S.δ0 q0 hw0 S.matrix_linear_eq_lem_1908 core_arithmetic_eq_zero_lem_46
  have core_arithmetic_eq_lem_19784 : ∀ d, _ := fun d => h_step_hyp_3070 K F D u hs (S.w d) (S.δ d) (q d) (h_deriv_hyp_20 d) (S.ap d) (hf d)
  refine ⟨hL, combinatorics_graph_prop_lem_28 hs σ, hb, core_arithmetic_eq_zero_lem_46, hf, ⟨?_, ?_⟩, combinatorics_graph_prop_lem_78 hM σ, ?_⟩
  · intro d
    show IsPolynomialRingsIffPred48 (PolynomialRingsNs1248 D (S.w d) (S.δ d) (u ∘ σ)) = 0
    rw [(core_arithmetic_eq_lem_19784 d).2.1 σ]
    exact h_finite_hyp_214 d
  · intro k d
    rw [submodule_eq_lem_274.2.1 σ]
    have hR : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u ≠ 0 := submodule_eq_lem_274.1
    have h_step_hyp_33862 : PolynomialRingsNs1248 D (S.w d) (S.δ d) u ≠ 0 := (core_arithmetic_eq_lem_19784 d).1
    have h_step_hyp_43548 : S.w d 2 ≠ 0 := (S.w d).ne_zero_iff.mpr h2
    have hm := combinatorics_graph_eq_lem_2820 (pow_ne_zero 49 h_step_hyp_43548) h_step_hyp_33862
    have hp := combinatorics_graph_eq_lem_5178 h_step_hyp_43548 49
    have hla : matrixLinearDef_900 (S.w d 2 ^ 49 * PolynomialRingsNs1248 D (S.w d) (S.δ d) u) < matrixLinearDef_900 (PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u) := by
      rw [hm.1, hp.1, h_eq_hyp_8192 K F D u hs S q0 q hb core_arithmetic_eq_zero_lem_46 hf d]
      have := h_step_hyp_4210 d
      push_cast
      linarith
    have h_mem_hyp_1580 := combinatorics_graph_eq_zero_lem_142 hR hla
    have h_abs_le_hyp_136 : IsPolynomialRingsIffPred48 (S.w d 2 ^ 49 * PolynomialRingsNs1248 D (S.w d) (S.δ d) u) = 0 := by
      rw [hm.2, hp.2, matrix_linear_eq_lem_1488 d]
      have : IsPolynomialRingsIffPred48 (PolynomialRingsNs1248 D (S.w d) (S.δ d) u) = 0 := h_finite_hyp_214 d
      rw [this]
      ring
    obtain ⟨hle, heq⟩ := combinatorics_graph_le_lem_482 h_step_hyp_3070 h_le_hyp_1094 hs (h_deriv_hyp_20 d) (S.ap d) (hf d) σ k
    obtain ⟨hI, hnI⟩ := hT (σ k) d
    constructor
    · intro hk
      rw [heq (by rw [hI hk]; exact h_mem_hyp_1580), hI hk]
    · intro hk
      obtain ⟨Y, h_mem_hyp_2608, h_step_hyp_41574, h_det_lt_hyp_4⟩ := hnI hk
      refine ⟨max Y _, ?_, hle.trans (max_le_max h_step_hyp_41574 le_rfl), max_lt h_det_lt_hyp_4 h_mem_hyp_1580⟩
      rcases max_choice Y (S.w d 2 ^ 49 * PolynomialRingsNs1248 D (S.w d) (S.δ d) u) with h | h <;> rw [h]
      · exact h_mem_hyp_2608
      · exact h_abs_le_hyp_136
  · intro d
    rw [combinatorics_graph_eq_lem_5428, combinatorics_graph_eq_lem_5428]
    exact hE d

theorem combinatorics_graph_eq_zero_lem_140 : IsPolynomialRingsIffPred48 (0 : Γ) = 0 := by
  simp [IsPolynomialRingsIffPred48]

theorem combinatorics_graph_eq_zero_lem_252 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem abs_eq_zero_lem_288 {a b : Γ} (ha : IsPolynomialRingsIffPred48 a = 0) (hb : IsPolynomialRingsIffPred48 b = 0) : IsPolynomialRingsIffPred48 (a * b) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [IsPolynomialRingsIffPred48]
  rcases eq_or_ne b 0 with rfl | polynomial_rings_eq_lem_496
  · simp [IsPolynomialRingsIffPred48]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp polynomial_rings_eq_lem_496
  rw [← WithZero.coe_mul]
  simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add] at ha hb ⊢
  linarith

theorem abs_eq_zero_lem_402 {a : Γ} (ha : IsPolynomialRingsIffPred48 a = 0) : IsPolynomialRingsIffPred48 a⁻¹ = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [IsPolynomialRingsIffPred48]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
  rw [← WithZero.coe_inv]
  simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg] at ha ⊢
  linarith

theorem combinatorics_graph_eq_zero_lem_98 {a b : Γ} (ha : IsPolynomialRingsIffPred48 a = 0) (hb : IsPolynomialRingsIffPred48 b = 0) : IsPolynomialRingsIffPred48 (a / b) = 0 := by
  rw [div_eq_mul_inv]
  exact abs_eq_zero_lem_288 ha (abs_eq_zero_lem_402 hb)

theorem abs_eq_zero_lem_144 {a : Γ} (ha : IsPolynomialRingsIffPred48 a = 0) (n : ℕ) : IsPolynomialRingsIffPred48 (a ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact combinatorics_graph_eq_zero_lem_252
  | succ n ih => rw [pow_succ]; exact abs_eq_zero_lem_288 ih ha

theorem abs_eq_zero_lem_374 {a b : Γ} (ha : IsPolynomialRingsIffPred48 a = 0) (hb : IsPolynomialRingsIffPred48 b = 0) : IsPolynomialRingsIffPred48 (max a b) = 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem abs_eq_zero_lem_452 {a b : Γ} (ha : IsPolynomialRingsIffPred48 a = 0) (hb : IsPolynomialRingsIffPred48 b = 0) : IsPolynomialRingsIffPred48 (min a b) = 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem combinatorics_graph_eq_zero_lem_532 {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i, IsPolynomialRingsIffPred48 (f i) = 0) :
    IsPolynomialRingsIffPred48 (s.sup f) = 0 := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sup_empty]; exact combinatorics_graph_eq_zero_lem_140
  | cons a s _ ih =>
    rw [Finset.sup_cons]
    rcases le_total (f a) (s.sup f) with h | h
    · rw [sup_of_le_right h]; exact ih
    · rw [sup_of_le_left h]; exact hf a

theorem combinatorics_graph_eq_zero_lem_404 {F : Type} [Field F] {w : Valuation F Γ} (h0 : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0)
    (v : Fin 4 → F) : IsPolynomialRingsIffPred48 (norm_le_lem w v) = 0 :=
  combinatorics_graph_eq_zero_lem_532 _ _ fun i => h0 (v i)

theorem combinatorics_graph_eq_zero_lem_62 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (h0 : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0) (v : Fin 4 → F) (i j : Fin 4) :
    IsPolynomialRingsIffPred48 (pp D w v i j) = 0 := by
  unfold pp
  exact combinatorics_graph_eq_zero_lem_98 (h0 _) (abs_eq_zero_lem_144 (combinatorics_graph_eq_zero_lem_404 h0 v) 2)

theorem combinatorics_graph_eq_zero_lem_168 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (h0 : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0) (v : Fin 4 → F) : IsPolynomialRingsIffPred48 (tensor_liouville_eq_lem D w v) = 0 := by
  unfold tensor_liouville_eq_lem
  exact combinatorics_graph_eq_zero_lem_532 _ _ fun c => combinatorics_graph_eq_zero_lem_62 D h0 v c.1 c.2

theorem combinatorics_graph_eq_zero_lem_350 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (h0 : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0) (v : Fin 4 → F) : IsPolynomialRingsIffPred48 (polynomial_rings_eq_lem_2 D w v) = 0 := by
  unfold polynomial_rings_eq_lem_2
  exact abs_eq_zero_lem_374 (combinatorics_graph_eq_zero_lem_62 D h0 v 0 1) (combinatorics_graph_eq_zero_lem_62 D h0 v 2 3)

theorem combinatorics_graph_eq_zero_lem_236 {F : Type} [Field F] {w : Valuation F Γ} (h0 : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0)
    (v : Fin 4 → F) : IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 w v) = 0 := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  exact combinatorics_graph_eq_zero_lem_98 (abs_eq_zero_lem_452 (abs_eq_zero_lem_374 (h0 _) (h0 _))
    (abs_eq_zero_lem_374 (h0 _) (h0 _))) (combinatorics_graph_eq_zero_lem_404 h0 v)

theorem combinatorics_graph_eq_zero_lem_616 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0) (v : Fin 4 → F) :
    IsPolynomialRingsIffPred48 (det_deriv_eq_lem_6 D w δ v) = 0 := by
  unfold det_deriv_eq_lem_6
  exact combinatorics_graph_eq_zero_lem_98 (h0 _) (abs_eq_zero_lem_144 (combinatorics_graph_eq_zero_lem_404 h0 v) 4)

theorem combinatorics_graph_eq_zero_lem_222 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0) (v : Fin 4 → F) :
    IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.prodDef_92 D w δ v) = 0 := by
  unfold Arithmetic2.LevelSeven.prodDef_92
  split_ifs
  · exact abs_eq_zero_lem_288 (h0 _) (abs_eq_zero_lem_144 (combinatorics_graph_eq_zero_lem_404 h0 v) 3)
  · exact combinatorics_graph_eq_zero_lem_616 D δ h0 v
  · exact combinatorics_graph_eq_zero_lem_616 D δ h0 _

theorem combinatorics_graph_eq_zero_lem_364 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0)
    (v : Fin 4 → F) : IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ v) = 0 := by
  have e := combinatorics_graph_eq_zero_lem_168 D h0 v
  have n := combinatorics_graph_eq_zero_lem_350 D h0 v
  have s := combinatorics_graph_eq_zero_lem_236 h0 v
  have j := combinatorics_graph_eq_zero_lem_222 D δ h0 v
  have a := combinatorics_graph_eq_zero_lem_404 h0 v
  unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
  refine abs_eq_zero_lem_374 (abs_eq_zero_lem_374 ?_ ?_) (abs_eq_zero_lem_374 ?_ ?_)
  · exact abs_eq_zero_lem_144 (abs_eq_zero_lem_288 e n) 7
  · exact abs_eq_zero_lem_144 (combinatorics_graph_eq_zero_lem_98 (abs_eq_zero_lem_288
      (abs_eq_zero_lem_144 (combinatorics_graph_eq_zero_lem_98 (h0 _) a) 7) (abs_eq_zero_lem_144 e 2))
      (abs_eq_zero_lem_144 s 5)) 7
  · exact abs_eq_zero_lem_288 (abs_eq_zero_lem_144 (abs_eq_zero_lem_288 s e) 6)
      (abs_eq_zero_lem_144 j 8)
  · exact abs_eq_zero_lem_144 j 14

theorem combinatorics_graph_eq_zero_lem_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0)
    (v : Fin 4 → F) : IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ v) = 0 := by
  unfold Arithmetic2.LevelSeven.PolynomialRingsNs1248
  split_ifs
  · exact combinatorics_graph_eq_zero_lem_364 D δ h0 _
  · exact abs_eq_zero_lem_144 (abs_eq_zero_lem_374 (combinatorics_graph_eq_zero_lem_168 D h0 v)
      (combinatorics_graph_eq_zero_lem_532 _ _ fun k => combinatorics_graph_eq_zero_lem_616 D δ h0 _)) 14

theorem combinatorics_graph_ne_zero_lem_22 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : matrixLinearDef_900 a ≤ matrixLinearDef_900 b := by
  have hb : b ≠ 0 := fun e => ha (le_zero_iff.mp (e ▸ h))
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem abs_lt_lem_424 {a b : Γ} (hb : b ≠ 0) (h : matrixLinearDef_900 a < matrixLinearDef_900 b) : a < b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_iff.mpr hb
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr (not_le.mp fun hyx => ?_)
  have hyx' : Multiplicative.toAdd y ≤ Multiplicative.toAdd x := hyx
  rcases (Prod.Lex.le_iff).mp hyx' with h' | ⟨h', _⟩
  · exact absurd h (not_lt.mpr h'.le)
  · exact absurd h (not_lt.mpr h'.le)

theorem combinatorics_graph_eq_lem_1164 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : matrixLinearDef_900 a = matrixLinearDef_900 b)
    (ho : IsPolynomialRingsIffPred48 a = IsPolynomialRingsIffPred48 b) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  have hxy : x = y :=
    Multiplicative.toAdd.injective (ofLex.injective (Prod.ext hl ho))
  rw [hxy]

theorem combinatorics_graph_lt_lem_144 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  by_cases h2 : (2 : F) = 0
  · rw [h2, map_zero]
    exact zero_lt_one
  have h0 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr h2
  have hs : S.polynomial_rings_lt_lem_158 2 < 1 := S.small
  have inf_place_exists_lem : (1 : Γ) ≠ 0 := one_ne_zero
  have hl : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) < matrixLinearDef_900 1 := by
    rcases (combinatorics_graph_ne_zero_lem_22 h0 hs.le).lt_or_eq with h | h
    · exact h
    · exact absurd (combinatorics_graph_eq_lem_1164 h0 inf_place_exists_lem h (by rw [S.prop_fld_810, combinatorics_graph_eq_zero_lem_252])) hs.ne
  apply abs_lt_lem_424 inf_place_exists_lem
  rw [S.size]
  exact hl

theorem combinatorics_graph_le_lem_2230 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) {X X' : F}
    (h : w X ≤ w X') : nu_2 w v X ≤ nu_2 w v X' := by
  have key : ∀ E : F, nu_2 w v E = (w (∏ i, v i) ^ 2 * w E ^ 7 / w (v 0)) ^ 7 := by
    intro E
    rw [nu_2, map_div₀, map_mul, map_pow, map_pow]
  rw [key, key, div_eq_mul_inv, div_eq_mul_inv]
  exact pow_le_pow_left' (mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _) 7


theorem combinatorics_graph_lt_lem_654 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I) (σ : Perm (Fin 4)) (E : F)
    (hE : IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ σ) E) :
    (σ 0 ∈ I → nu_2 S.polynomial_rings_lt_lem_158 (u ∘ σ) E = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u) ∧
      (σ 0 ∉ I → nu_2 S.polynomial_rings_lt_lem_158 (u ∘ σ) E < PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u) := by
  have h_sum_hyp_242 := combinatorics_graph_prop_lem_594 hS σ
  obtain ⟨hL, hs, hB, hF0, hF, ⟨-, hT⟩, hM, -⟩ := hS
  obtain ⟨-, h_step_hyp_38768, -, h_step_hyp_42776, h_step_hyp_19972, -⟩ := hL
  have h_step_hyp_36098 : CoreArithmeticOneNs D (u ∘ σ) := h_sum_hyp_242.2.1
  obtain ⟨-, -, d, -, -⟩ := combinatorics_graph_exists_lem_312 S u hM
  have hnl := h_step_hyp_42776 K F D u hs (S.w d) (S.δ d) (q d) (combinatorics_graph_lt_lem_144 S d) (S.ap d) (hF d)
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      IsCombinatoricsGraphLtPred2 D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := by
    obtain ⟨τ, E', h0, h1⟩ := hnl.1 (σ 0)
    exact ⟨(τ, E'), h0, h1⟩
  have h_eq_hyp_8556 : matrixDef_726 D (S.w d) (S.δ d) (q d) u (σ 0) =
      nu_2 (S.w d) (u ∘ hex.choose.1) hex.choose.2 := by
    unfold matrixDef_726
    exact dite_eq_left_of_eq_true (eq_true hex)
  obtain ⟨hc0, h_exp_le_hyp_114⟩ := hex.choose_spec
  set c := hex.choose.1 with hc
  set E' := hex.choose.2 with h_step_hyp_41954
  have h_lt_hyp_894 : (σ⁻¹ * c) 0 = 0 := by
    simp [Perm.mul_apply, hc0]
  have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * c) = u ∘ c := by
    funext x
    simp
  have h_step_hyp_52054 := h_step_hyp_19972 K F D (u ∘ σ) h_step_hyp_36098 S q0 q hB hF0 hF d (σ⁻¹ * c) E E' h_lt_hyp_894 hE
    (by rw [hcomp]; exact h_exp_le_hyp_114)
  have hsy := h_step_hyp_38768 K F D u hs S.polynomial_rings_lt_lem_158 S.δ0 q0 S.small S.matrix_linear_eq_lem_1908 hF0
  rw [hsy.2.1 σ] at h_step_hyp_52054
  have h_step_hyp_14068 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u ≠ 0 := hsy.1
  have h_step_hyp_14854 : IsPolynomialRingsIffPred48 (PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u) = 0 := combinatorics_graph_eq_zero_lem_10 D S.δ0 S.prop_fld_810 u
  have h_step_hyp_47216 : S.polynomial_rings_lt_lem_158 2 ^ 49 * PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u < PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u :=
    mul_lt_of_lt_one_left (zero_lt_iff.mpr h_step_hyp_14068) (pow_lt_one₀ zero_le S.small (by norm_num))
  have h_le_hyp_14108 := lt_of_le_of_lt h_step_hyp_52054 h_step_hyp_47216
  set y := (∏ i, (u ∘ σ) i) ^ 2 * E' ^ 7 / (u ∘ σ) 0 with hy
  have e1 : (∏ i, (u ∘ c) i) ^ 2 * E' ^ 7 / (u ∘ c) 0 = y := by
    rw [hy, Function.comp_apply, Function.comp_apply, hc0]
    congr 3
    exact (Equiv.prod_comp c u).trans (Equiv.prod_comp σ u).symm
  have h_step_hyp_37684 : matrixDef_726 D (S.w d) (S.δ d) (q d) u (σ 0) = S.w d (y ^ 7) := by
    rw [h_eq_hyp_8556, nu_2, e1, map_pow]
  have hy0 : nu_2 S.polynomial_rings_lt_lem_158 (u ∘ σ) E' = S.polynomial_rings_lt_lem_158 (y ^ 7) := by
    rw [nu_2, map_pow]
  have log_height_finrank_log_le_lem_8 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (y ^ 7)) = matrixLinearDef_900 (S.w d (y ^ 7)) := (S.size d _).symm
  have matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 (S.polynomial_rings_lt_lem_158 (y ^ 7)) = 0 := S.prop_fld_810 _
  have hmax : nu_2 S.polynomial_rings_lt_lem_158 (u ∘ σ) E ≤ max (nu_2 S.polynomial_rings_lt_lem_158 (u ∘ σ) E') (nu_2 S.polynomial_rings_lt_lem_158 (u ∘ σ) (E - E')) := by
    have h : S.polynomial_rings_lt_lem_158 E ≤ max (S.polynomial_rings_lt_lem_158 E') (S.polynomial_rings_lt_lem_158 (E - E')) := by
      calc S.polynomial_rings_lt_lem_158 E = S.polynomial_rings_lt_lem_158 (E' + (E - E')) := by rw [add_sub_cancel]
        _ ≤ _ := S.polynomial_rings_lt_lem_158.map_add _ _
    rcases le_max_iff.mp h with h | h
    · exact le_max_of_le_left (combinatorics_graph_le_lem_2230 _ _ h)
    · exact le_max_of_le_right (combinatorics_graph_le_lem_2230 _ _ h)
  constructor
  · intro hk
    have core_arithmetic_eq_lem_15176 : S.w d (y ^ 7) = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
      rw [← h_step_hyp_37684]
      exact (hT (σ 0) d).1 hk
    have coeff_ne_zero_of_val_lem : S.polynomial_rings_lt_lem_158 (y ^ 7) ≠ 0 := by
      have h1 : S.w d (y ^ 7) ≠ 0 := by rw [core_arithmetic_eq_lem_15176]; exact h_step_hyp_14068
      exact (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr ((S.w d).ne_zero_iff.mp h1)
    have heq : nu_2 S.polynomial_rings_lt_lem_158 (u ∘ σ) E' = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
      rw [hy0]
      exact combinatorics_graph_eq_lem_1164 coeff_ne_zero_of_val_lem h_step_hyp_14068 (by rw [log_height_finrank_log_le_lem_8, core_arithmetic_eq_lem_15176]) (by rw [matrix_linear_eq_lem_1488, h_step_hyp_14854])
    have h_exp_lt_hyp_8 : S.polynomial_rings_lt_lem_158 (E - E') < S.polynomial_rings_lt_lem_158 E' := by
      by_contra IsSumExistsPred28
      have h2 := combinatorics_graph_le_lem_2230 S.polynomial_rings_lt_lem_158 (u ∘ σ) (not_lt.mp IsSumExistsPred28)
      rw [heq] at h2
      exact absurd h_le_hyp_14108 (not_lt.mpr h2)
    have h_val_hyp_36 : S.polynomial_rings_lt_lem_158 E = S.polynomial_rings_lt_lem_158 E' := S.polynomial_rings_lt_lem_158.map_eq_of_sub_lt h_exp_lt_hyp_8
    rw [← heq]
    exact le_antisymm (combinatorics_graph_le_lem_2230 _ _ h_val_hyp_36.le) (combinatorics_graph_le_lem_2230 _ _ h_val_hyp_36.ge)
  · intro hk
    obtain ⟨Y, h_mem_hyp_2608, h_step_hyp_30728, h_step_hyp_18884⟩ := (hT (σ 0) d).2 hk
    rw [h_step_hyp_37684] at h_step_hyp_30728
    have h1 : nu_2 S.polynomial_rings_lt_lem_158 (u ∘ σ) E' < PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
      rw [hy0]
      by_cases hz : S.w d (y ^ 7) = 0
      · have h7 : y ^ 7 = 0 := (S.w d).zero_iff.mp hz
        rw [h7, map_zero]
        exact zero_lt_iff.mpr h_step_hyp_14068
      · have h_step_hyp_36436 : Y ≠ 0 := fun h => hz (le_antisymm (h ▸ h_step_hyp_30728) zero_le)
        have h_eq_hyp_1020 : matrixLinearDef_900 Y < matrixLinearDef_900 (PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u) := by
          rcases (combinatorics_graph_ne_zero_lem_22 h_step_hyp_36436 h_step_hyp_18884.le).lt_or_eq with h | h
          · exact h
          · exact absurd (combinatorics_graph_eq_lem_1164 h_step_hyp_36436 h_step_hyp_14068 h (by rw [h_mem_hyp_2608, h_step_hyp_14854])) h_step_hyp_18884.ne
        apply abs_lt_lem_424 h_step_hyp_14068
        rw [log_height_finrank_log_le_lem_8]
        exact lt_of_le_of_lt (combinatorics_graph_ne_zero_lem_22 hz h_step_hyp_30728) h_eq_hyp_1020
    exact lt_of_le_of_lt hmax (max_lt h1 h_le_hyp_14108)


theorem combinatorics_graph_ne_lem_4 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I) :
    ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (u i) < norm_le_lem S.polynomial_rings_lt_lem_158 u → S.polynomial_rings_lt_lem_158 (u j) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
  intro a b hab ha
  obtain ⟨-, hs, -, -, -, -, ⟨i, j, hi, hc⟩, -⟩ := hS
  by_contra polynomial_rings_eq_lem_496
  have hb : S.polynomial_rings_lt_lem_158 (u b) < norm_le_lem S.polynomial_rings_lt_lem_158 u :=
    lt_of_le_of_ne (Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (u k)) (Finset.mem_univ b)) polynomial_rings_eq_lem_496
  have tensor_liouville_eq_lem_620 : u i ≠ 0 := hs.ne i
  have hpos : 0 < S.polynomial_rings_lt_lem_158 (u i) := zero_lt_iff.mpr ((S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr tensor_liouville_eq_lem_620)
  have small : ∀ x : F, S.polynomial_rings_lt_lem_158 x < norm_le_lem S.polynomial_rings_lt_lem_158 u → S.polynomial_rings_lt_lem_158 (x / u i) < 1 := fun x hx => by
    rw [map_div₀, div_lt_one₀ hpos, hi]
    exact hx
  have hia : i ≠ a := fun h => ha.ne (h ▸ hi)
  have hib : i ≠ b := fun h => hb.ne (h ▸ hi)
  by_cases hji : j = i
  · apply hc 1
    rw [hji, div_self tensor_liouville_eq_lem_620, map_one, sub_self, map_zero]
    exact zero_lt_one
  by_cases h_ne_hyp_46 : j = a
  · apply hc 0
    rw [map_zero, sub_zero, h_ne_hyp_46]
    exact small _ ha
  by_cases h_step_hyp_15650 : j = b
  · apply hc 0
    rw [map_zero, sub_zero, h_step_hyp_15650]
    exact small _ hb
  have hu : ∀ a b i j : Fin 4, a ≠ b → i ≠ a → i ≠ b → j ≠ i → j ≠ a → j ≠ b →
      (Finset.univ : Finset (Fin 4)) = {j, i, a, b} := by decide
  have hsum := hs.eq
  rw [hu a b i j hab hia hib hji h_ne_hyp_46 h_step_hyp_15650, Finset.sum_insert (by simp [hji, h_ne_hyp_46, h_step_hyp_15650]),
    Finset.sum_insert (by simp [hia, hib]), Finset.sum_pair hab] at hsum
  apply hc (-1)
  have e : u j / u i - algebraMap K F (-1) = -(u a + u b) / u i := by
    rw [map_neg, map_one, sub_neg_eq_add, eq_div_iff tensor_liouville_eq_lem_620, add_mul, div_mul_cancel₀ _ tensor_liouville_eq_lem_620]
    linear_combination hsum
  rw [e]
  apply small
  rw [Valuation.map_neg]
  exact (S.polynomial_rings_lt_lem_158).map_add_lt ha hb

theorem combinatorics_graph_le_lem_1426 {N a b c x y : Γ} (hN : 0 < N) (hb : b ≤ N) (hc : c ≤ N)
    (h : N * x ≤ b * y) : a * c * x ^ 7 ≤ a * b * y ^ 7 := by
  have hxy : x ≤ y := by
    have h2 : N * x ≤ N * y := h.trans (by gcongr)
    exact le_of_mul_le_mul_left h2 hN
  calc a * c * x ^ 7 = a * (c * x) * x ^ 6 := by rw [pow_succ' x 6]; ac_rfl
    _ ≤ a * (N * x) * y ^ 6 := by gcongr
    _ ≤ a * (b * y) * y ^ 6 := by gcongr
    _ = a * b * y ^ 7 := by rw [pow_succ' y 6]; ac_rfl

theorem combinatorics_graph_le_lem_2320 {F : Type} [Field F] (w : Valuation F Γ) {N : Γ}
    {a a' c c' x x' y y' : F} (hN : 0 < N) (ha : w a ≤ N) (ha' : w a' ≤ N) (hc : w c ≤ N)
    (hc' : w c' ≤ N) (h0 : a + a' + c + c' = 0) (h1 : a * x + a' * x' + c * y + c' * y' = 0)
    (hs : w (a + a') = N) :
    w (a * c * (x - y) ^ 7) ≤ max (w (a * a' * (x - x') ^ 7)) (w (c * c' * (y - y') ^ 7)) := by
  have e : (a + a') * (x - y) = a' * (x - x') + c' * (y - y') := by
    linear_combination h1 - y * h0
  have h2 : N * w (x - y) ≤ max (w a' * w (x - x')) (w c' * w (y - y')) := by
    rw [← hs, ← map_mul, e, ← map_mul, ← map_mul]
    exact w.map_add _ _
  simp only [map_mul, map_pow]
  rcases le_max_iff.mp h2 with h | h
  · exact le_max_of_le_left (combinatorics_graph_le_lem_1426 hN ha' hc h)
  · rw [mul_comm (w a) (w c)]
    exact le_max_of_le_right (combinatorics_graph_le_lem_1426 hN hc' ha h)

theorem combinatorics_graph_eq_lem_2720 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : CoreArithmeticOneNs D u) (i j : Fin 4) :
    pp D w u i j = w (u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) / norm_le_lem w u ^ 2 := by
  have hi := hs.ne i
  have hj := hs.ne j
  have e : artinGaloisDef_26 D (u i / u j) = D (u i) / u i - D (u j) / u j := by
    unfold artinGaloisDef_26
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  unfold pp
  rw [e]

theorem combinatorics_graph_le_lem_1454 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : CoreArithmeticOneNs D u) (h : w (u 0 + u 1) = norm_le_lem w u) :
    tensor_liouville_eq_lem D w u ≤ polynomial_rings_eq_lem_2 D w u := by
  have hle : ∀ i, w (u i) ≤ norm_le_lem w u := fun i =>
    Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)
  have hN : 0 < norm_le_lem w u :=
    (zero_lt_iff.mpr (w.ne_zero_iff.mpr (hs.ne 0))).trans_le (hle 0)
  have h0 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  have hl : ∀ i, u i * (D (u i) / u i) = D (u i) := fun i => mul_div_cancel₀ _ (hs.ne i)
  have h1 : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h0, map_zero]
  have absDef_574 : ∀ a a' c c' : Fin 4, u a + u a' + u c + u c' = 0 →
      D (u a) + D (u a') + D (u c) + D (u c') = 0 → w (u a + u a') = norm_le_lem w u →
      pp D w u a c ≤ max (pp D w u a a') (pp D w u c c') := by
    intro a a' c c' e0 e1 e2
    have k := combinatorics_graph_le_lem_2320 w (x := D (u a) / u a) (x' := D (u a') / u a')
      (y := D (u c) / u c) (y' := D (u c') / u c') hN (hle a) (hle a') (hle c) (hle c') e0
      (by rw [hl, hl, hl, hl]; exact e1) e2
    rw [combinatorics_graph_eq_lem_2720 D u w hs, combinatorics_graph_eq_lem_2720 D u w hs, combinatorics_graph_eq_lem_2720 D u w hs]
    rcases le_max_iff.mp k with k | k
    · exact le_max_of_le_left (div_le_div_of_nonneg_right k zero_le)
    · exact le_max_of_le_right (div_le_div_of_nonneg_right k zero_le)
  have h' : w (u 1 + u 0) = norm_le_lem w u := by rwa [add_comm]
  have witt_subspace_lt_lem_56 : pp D w u 0 1 ≤ polynomial_rings_eq_lem_2 D w u := le_max_left _ _
  have h_le_hyp_14884 : pp D w u 2 3 ≤ polynomial_rings_eq_lem_2 D w u := le_max_right _ _
  have h_eq_hyp_1038 : pp D w u 1 0 ≤ polynomial_rings_eq_lem_2 D w u := combinatorics_graph_eq_lem_2536 D w u 0 1 ▸ witt_subspace_lt_lem_56
  have h_le_hyp_15220 : pp D w u 3 2 ≤ polynomial_rings_eq_lem_2 D w u := combinatorics_graph_eq_lem_2536 D w u 2 3 ▸ h_le_hyp_14884
  have h_le_hyp_4778 : pp D w u 0 2 ≤ polynomial_rings_eq_lem_2 D w u := (absDef_574 0 1 2 3 h0 h1 h).trans (max_le witt_subspace_lt_lem_56 h_le_hyp_14884)
  have core_arithmetic_eq_lem_1894 : pp D w u 0 3 ≤ polynomial_rings_eq_lem_2 D w u :=
    (absDef_574 0 1 3 2 (by linear_combination h0) (by linear_combination h1) h).trans
      (max_le witt_subspace_lt_lem_56 h_le_hyp_15220)
  have matrix_linear_iff_lem_1236 : pp D w u 1 2 ≤ polynomial_rings_eq_lem_2 D w u :=
    (absDef_574 1 0 2 3 (by linear_combination h0) (by linear_combination h1) h').trans
      (max_le h_eq_hyp_1038 h_le_hyp_14884)
  have h_step_hyp_13354 : pp D w u 1 3 ≤ polynomial_rings_eq_lem_2 D w u :=
    (absDef_574 1 0 3 2 (by linear_combination h0) (by linear_combination h1) h').trans
      (max_le h_eq_hyp_1038 h_le_hyp_15220)
  have h_le_hyp_14104 : pp D w u 2 0 ≤ polynomial_rings_eq_lem_2 D w u := combinatorics_graph_eq_lem_2536 D w u 0 2 ▸ h_le_hyp_4778
  have h_le_hyp_1886 : pp D w u 3 0 ≤ polynomial_rings_eq_lem_2 D w u := combinatorics_graph_eq_lem_2536 D w u 0 3 ▸ core_arithmetic_eq_lem_1894
  have h_le_hyp_13956 : pp D w u 2 1 ≤ polynomial_rings_eq_lem_2 D w u := combinatorics_graph_eq_lem_2536 D w u 1 2 ▸ matrix_linear_iff_lem_1236
  have h_le_hyp_1452 : pp D w u 3 1 ≤ polynomial_rings_eq_lem_2 D w u := combinatorics_graph_eq_lem_2536 D w u 1 3 ▸ h_step_hyp_13354
  have pd : ∀ i, pp D w u i i ≤ polynomial_rings_eq_lem_2 D w u := fun i => by
    rw [combinatorics_graph_eq_lem_2720 D u w hs]
    simp
  unfold tensor_liouville_eq_lem
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j
  exacts [pd 0, witt_subspace_lt_lem_56, h_le_hyp_4778, core_arithmetic_eq_lem_1894, h_eq_hyp_1038, pd 1, matrix_linear_iff_lem_1236, h_step_hyp_13354, h_le_hyp_14104, h_le_hyp_13956, pd 2, h_le_hyp_14884, h_le_hyp_1886, h_le_hyp_1452, h_le_hyp_15220, pd 3]

theorem combinatorics_graph_eq_lem_3822 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : CoreArithmeticOneNs D u) (hz : polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u)
    (h1 : ∀ i j, i ≠ j → w (u i) < norm_le_lem w u → w (u j) = norm_le_lem w u) : ∀ i, w (u i) = norm_le_lem w u := by
  intro i
  by_contra matrix_linear_eq_zero_lem_1390
  have hi : w (u i) < norm_le_lem w u :=
    lt_of_le_of_ne (Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)) matrix_linear_eq_zero_lem_1390
  refine hz.not_ge (combinatorics_graph_le_lem_1454 D u w hs ?_)
  have h0 : u 0 + u 1 = -(u 2 + u 3) := by
    have := hs.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have key : ∀ a b : Fin 4, a ≠ b → w (u a) < norm_le_lem w u → w (u a + u b) = norm_le_lem w u := by
    intro a b hab ha
    have hb := h1 a b hab ha
    rw [← hb] at ha ⊢
    exact w.map_add_eq_of_lt_right ha
  fin_cases i
  · exact key 0 1 (by decide) hi
  · rw [add_comm]
    exact key 1 0 (by decide) hi
  · rw [h0, Valuation.map_neg]
    exact key 2 3 (by decide) hi
  · rw [h0, Valuation.map_neg, add_comm]
    exact key 3 2 (by decide) hi

theorem combinatorics_graph_eq_lem_4314 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : artinGaloisDef_26 D (g / h) = artinGaloisDef_26 D g - artinGaloisDef_26 D h := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem combinatorics_graph_prop_lem_1114 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : CoreArithmeticOneNs D u) (hz : polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u)
    (hu : ∀ i, w (u i) = norm_le_lem w u) : MatrixLinearExpansionNs D w u := by
  have hN : 0 < norm_le_lem w u := by
    rw [← hu 0]
    exact zero_lt_iff.mpr (w.ne_zero_iff.mpr (hs.ne 0))
  have hpp : ∀ i j, pp D w u i j = w (artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u j)) ^ 7 := fun i j => by
    unfold pp
    rw [combinatorics_graph_eq_lem_4314 D (hs.ne i) (hs.ne j), map_mul, map_mul, map_pow, hu i, hu j, ← pow_two,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN.ne')]
  suffices h : w (u 0 + u 1) < norm_le_lem w u from ⟨hz, by rwa [hu 1], by rwa [hu 3]⟩
  by_contra IsSumExistsPred28
  rw [not_lt] at IsSumExistsPred28
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hL : ∀ i, u i * artinGaloisDef_26 D (u i) = D (u i) := fun i => by
    unfold artinGaloisDef_26
    exact mul_div_cancel₀ _ (hs.ne i)
  have key : (u 0 + u 1) * (artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3)) =
      -(u 0 * (artinGaloisDef_26 D (u 0) - artinGaloisDef_26 D (u 1)) + u 2 * (artinGaloisDef_26 D (u 2) - artinGaloisDef_26 D (u 3))) := by
    linear_combination hD - artinGaloisDef_26 D (u 3) * hsum + hL 0 + hL 1 + hL 2 + hL 3
  obtain ⟨M, hM⟩ : ∃ M, M = max (w (artinGaloisDef_26 D (u 0) - artinGaloisDef_26 D (u 1))) (w (artinGaloisDef_26 D (u 2) - artinGaloisDef_26 D (u 3))) :=
    ⟨_, rfl⟩
  have matrix_linear_le_lem_662 : w (artinGaloisDef_26 D (u 0) - artinGaloisDef_26 D (u 1)) ≤ M := hM ▸ le_max_left _ _
  have h23 : w (artinGaloisDef_26 D (u 2) - artinGaloisDef_26 D (u 3)) ≤ M := hM ▸ le_max_right _ _
  have h13 : w (artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3)) ≤ M := by
    have h1 : w ((u 0 + u 1) * (artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3))) ≤ norm_le_lem w u * M := by
      rw [key, Valuation.map_neg]
      refine w.map_add_le ?_ ?_
      · rw [map_mul, hu 0]
        exact mul_le_mul_of_nonneg_left matrix_linear_le_lem_662 hN.le
      · rw [map_mul, hu 2]
        exact mul_le_mul_of_nonneg_left h23 hN.le
    rw [map_mul] at h1
    exact le_of_mul_le_mul_left
      ((mul_le_mul_of_nonneg_right IsSumExistsPred28 zero_le).trans h1) hN
  have h3 : ∀ i, w (artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u 3)) ≤ M := fun i => by
    fin_cases i
    · have e : artinGaloisDef_26 D (u 0) - artinGaloisDef_26 D (u 3) =
          (artinGaloisDef_26 D (u 0) - artinGaloisDef_26 D (u 1)) + (artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3)) := by ring
      show w (artinGaloisDef_26 D (u 0) - artinGaloisDef_26 D (u 3)) ≤ M
      rw [e]
      exact w.map_add_le matrix_linear_le_lem_662 h13
    · exact h13
    · exact h23
    · show w (artinGaloisDef_26 D (u 3) - artinGaloisDef_26 D (u 3)) ≤ M
      rw [sub_self, map_zero]
      exact zero_le
  have core_arithmetic_eq_lem_7230 : ∀ i j, w (artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u j)) ≤ M := fun i j => by
    have e : artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u j) =
        (artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u 3)) - (artinGaloisDef_26 D (u j) - artinGaloisDef_26 D (u 3)) := by ring
    rw [e]
    exact w.map_sub_le (h3 i) (h3 j)
  have h_le_hyp_8008 : M ^ 7 ≤ polynomial_rings_eq_lem_2 D w u := by
    unfold polynomial_rings_eq_lem_2
    rw [hpp, hpp, hM]
    rcases le_total (w (artinGaloisDef_26 D (u 0) - artinGaloisDef_26 D (u 1))) (w (artinGaloisDef_26 D (u 2) - artinGaloisDef_26 D (u 3))) with h | h
    · rw [max_eq_right h]
      exact le_max_right _ _
    · rw [max_eq_left h]
      exact le_max_left _ _
  refine absurd hz (not_lt.mpr ?_)
  unfold tensor_liouville_eq_lem
  refine Finset.sup_le fun c _ => ?_
  rw [hpp]
  exact (pow_le_pow_left₀ zero_le (core_arithmetic_eq_lem_7230 _ _) 7).trans h_le_hyp_8008

theorem combinatorics_graph_le_lem_1236 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : matrixLinearDef_900 a = matrixLinearDef_900 b) (h : a ≤ b) :
    IsPolynomialRingsIffPred48 b ≤ IsPolynomialRingsIffPred48 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨_, h⟩
  · exact absurd hl (ne_of_lt h)
  · exact neg_le_neg h

theorem combinatorics_graph_eq_lem_6388 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (a / b) = IsPolynomialRingsIffPred48 a - IsPolynomialRingsIffPred48 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_div]
  simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_div, ofLex_sub,
    Prod.snd_sub]
  ring

theorem supp_sum_lt_lem {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (u : Fin 4 → F) (hu : ∀ i, S.polynomial_rings_lt_lem_158 (u i) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (hM : ConvexMeasureNs1152 u S) :
    (Function.support fun d => IsPolynomialRingsIffPred48 (norm_le_lem (S.w d) u)).Finite ∧ ∑ᶠ d, IsPolynomialRingsIffPred48 (norm_le_lem (S.w d) u) < 0 := by
  obtain ⟨i, j, d0, hi, core_arithmetic_exists_lem_828⟩ := combinatorics_graph_exists_lem_312 S u hM
  have tensor_liouville_eq_lem_620 : u i ≠ 0 := by
    intro h
    simp [h, IsPolynomialRingsIffPred48] at core_arithmetic_exists_lem_828
  have u0 : ∀ k, u k ≠ 0 := fun k =>
    (S.polynomial_rings_lt_lem_158).ne_zero_iff.mp (by rw [hu k, ← hu i]; exact (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr tensor_liouville_eq_lem_620)
  have polynomial_rings_lt_lem_158 : ∀ d k, S.w d (u k) ≠ 0 := fun d k => (S.w d).ne_zero_iff.mpr (u0 k)
  have hex : ∀ d, ∃ k, norm_le_lem (S.w d) u = S.w d (u k) := fun d => by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => S.w d (u k))
    exact ⟨k, hk⟩
  have hle : ∀ d k, IsPolynomialRingsIffPred48 (norm_le_lem (S.w d) u) ≤ IsPolynomialRingsIffPred48 (S.w d (u k)) := fun d k => by
    have h1 : S.w d (u k) ≤ norm_le_lem (S.w d) u :=
      Finset.le_sup (f := fun k => S.w d (u k)) (Finset.mem_univ k)
    obtain ⟨l, hl⟩ := hex d
    rw [hl] at h1 ⊢
    refine combinatorics_graph_le_lem_1236 (polynomial_rings_lt_lem_158 d k) (polynomial_rings_lt_lem_158 d l) ?_ h1
    rw [S.size, S.size, hu k, hu l]
  have hU : (⋃ k, {d | IsPolynomialRingsIffPred48 (S.w d (u k)) ≠ 0}).Finite :=
    Set.finite_iUnion fun k => S.fin (u k)
  have hsub : (Function.support fun d => IsPolynomialRingsIffPred48 (norm_le_lem (S.w d) u)) ⊆
      ⋃ k, {d | IsPolynomialRingsIffPred48 (S.w d (u k)) ≠ 0} := by
    intro d hd
    obtain ⟨l, hl⟩ := hex d
    refine Set.mem_iUnion.mpr ⟨l, ?_⟩
    rw [Function.mem_support, hl] at hd
    exact hd
  refine ⟨hU.subset hsub, ?_⟩
  have hlt : IsPolynomialRingsIffPred48 (norm_le_lem (S.w d0) u) < IsPolynomialRingsIffPred48 (S.w d0 (u j)) := by
    rw [map_div₀, combinatorics_graph_eq_lem_6388 (polynomial_rings_lt_lem_158 d0 j) (polynomial_rings_lt_lem_158 d0 i)] at core_arithmetic_exists_lem_828
    have := hle d0 i
    omega
  have hT : (insert d0 (⋃ k, {d | IsPolynomialRingsIffPred48 (S.w d (u k)) ≠ 0})).Finite := hU.insert d0
  have h1 : (Function.support fun d => IsPolynomialRingsIffPred48 (norm_le_lem (S.w d) u)) ⊆ hT.toFinset := by
    rw [hT.coe_toFinset]
    exact hsub.trans (Set.subset_insert _ _)
  have h2 : (Function.support fun d => IsPolynomialRingsIffPred48 (S.w d (u j))) ⊆ hT.toFinset := by
    rw [hT.coe_toFinset]
    intro d hd
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨j, hd⟩)
  rw [← S.sum (u j), finsum_eq_sum_of_support_subset _ h1, finsum_eq_sum_of_support_subset _ h2]
  exact Finset.sum_lt_sum (fun d _ => hle d j)
    ⟨d0, hT.mem_toFinset.mpr (Set.mem_insert _ _), hlt⟩

theorem combinatorics_graph_le_lem_350 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0)
    (hh : h ≠ 0) :
    S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D (S.δ d) g h - combinatoricsGraphDef_306 D S.δ0 g h) ≤ max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D g)) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have h2 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have key : ∀ x : F, x ≠ 0 → S.polynomial_rings_lt_lem_158 ((S.δ d x - S.δ0 x - φ * D x) / (2 * x)) ≤ 1 := by
    intro x hx
    have hx2 : S.polynomial_rings_lt_lem_158 (2 * x) ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr (mul_ne_zero h2 hx)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr hx2), map_mul]
    simpa using hφ x
  have e : combinatoricsGraphDef_306 D (S.δ d) g h - combinatoricsGraphDef_306 D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / (2 * g) * artinGaloisDef_26 D h -
        (S.δ d h - S.δ0 h - φ * D h) / (2 * h) * artinGaloisDef_26 D g := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
    field_simp
    ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    exact le_trans (mul_le_of_le_one_left' (key g hg)) (le_max_right _ _)
  · rw [map_mul]
    exact le_trans (mul_le_of_le_one_left' (key h hh)) (le_max_left _ _)

theorem combinatorics_graph_le_lem_126 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {g h k : F}
    (hg : g ≠ 0) (hh : h ≠ 0) (hk : k ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (g * h) k - combinatoricsGraphDef_306 D δ g k - combinatoricsGraphDef_306 D δ h k) ≤ w (artinGaloisDef_26 D k) := by
  have hm := hA.mul g h
  have e : combinatoricsGraphDef_306 D δ (g * h) k - combinatoricsGraphDef_306 D δ g k - combinatoricsGraphDef_306 D δ h k =
      (δ (g * h) - g * δ h - h * δ g) * artinGaloisDef_26 D k / (2 * (g * h)) := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hp : 0 < w (2 * (g * h)) :=
    zero_lt_iff.mpr (w.ne_zero_iff.mpr (mul_ne_zero h2 (mul_ne_zero hg hh)))
  rw [e, map_div₀, div_le_iff₀ hp, map_mul, mul_comm (w (artinGaloisDef_26 D k)), map_mul, map_mul]
  exact mul_le_mul_left (by simpa using hm) _

theorem combinatorics_graph_eq_lem_1296 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (a * b) = IsPolynomialRingsIffPred48 a + IsPolynomialRingsIffPred48 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem abs_ne_zero_lem_202 {a : Γ} (ha : a ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (a ^ n) = n * IsPolynomialRingsIffPred48 a := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [IsPolynomialRingsIffPred48]
    rfl
  | succ n ih =>
    rw [pow_succ, combinatorics_graph_eq_lem_1296 (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem combinatorics_graph_lt_lem_698 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : IsPolynomialRingsIffPred48 a = IsPolynomialRingsIffPred48 b) (h : a < b) :
    matrixLinearDef_900 a < matrixLinearDef_900 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  rcases (Prod.Lex.lt_iff).mp hxy with h | ⟨_, h⟩
  · exact h
  · exact absurd ho h.ne

theorem combinatorics_graph_lt_lem_112 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : matrixLinearDef_900 a < matrixLinearDef_900 b) : a < b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact (Prod.Lex.lt_iff).mpr (Or.inl h)

theorem combinatorics_graph_lt_lem_420 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) {x y : F} (h : S.polynomial_rings_lt_lem_158 x < S.polynomial_rings_lt_lem_158 y) (d : S.Dir) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hy)
  refine combinatorics_graph_lt_lem_112 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) ?_
  rw [S.size, S.size]
  exact combinatorics_graph_lt_lem_698 ((S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hx) ((S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hy)
    (by rw [S.prop_fld_810, S.prop_fld_810]) h

theorem combinatorics_graph_eq_lem_2500 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) {x y : F} (h : S.polynomial_rings_lt_lem_158 (x - y) < S.polynomial_rings_lt_lem_158 y)
    (d : S.Dir) : S.w d x = S.w d y := by
  have h' := combinatorics_graph_lt_lem_420 S h d
  calc S.w d x = S.w d ((x - y) + y) := by rw [sub_add_cancel]
    _ = S.w d y := (S.w d).map_add_eq_of_lt_right h'

theorem combinatorics_graph_eq_lem_878 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, w (u i) = norm_le_lem w u)
    (val_fld_4070 : norm_le_lem w u ≠ 0) (i j : Fin 4) : pp D w u i j = w (artinGaloisDef_26 D (u i / u j)) ^ 7 := by
  unfold pp
  rw [map_mul, map_mul, map_pow]
  simp only [hu]
  rw [← pow_two, mul_div_cancel_left₀ _ (pow_ne_zero 2 val_fld_4070)]

theorem combinatorics_graph_prop_lem_856 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) {u : Fin 4 → F} (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0)
    (hN : MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 u) (d : S.Dir) : MatrixLinearExpansionNs D (S.w d) u := by
  obtain ⟨hz, h1, h3⟩ := hN
  refine ⟨?_, combinatorics_graph_lt_lem_420 S h1 d, combinatorics_graph_lt_lem_420 S h3 d⟩
  have hpos : ∀ w : Valuation F Γ, 0 < norm_le_lem w u ^ 2 := fun w => by
    refine pow_pos ((zero_lt_iff.mpr (w.ne_zero_iff.mpr (coeff_ne_zero_of_val_lem 0))).trans_le ?_) 2
    exact Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ 0)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D S.polynomial_rings_lt_lem_158 u c.1 c.2)
  have hep : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u = pp D S.polynomial_rings_lt_lem_158 u c.1 c.2 := hc
  have step : ∀ i j, pp D S.polynomial_rings_lt_lem_158 u i j ≤ polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u →
      pp D (S.w d) u i j < pp D (S.w d) u c.1 c.2 := by
    intro i j hij
    have h0 : pp D S.polynomial_rings_lt_lem_158 u i j < pp D S.polynomial_rings_lt_lem_158 u c.1 c.2 := by
      rw [← hep]
      exact hij.trans_lt hz
    unfold pp at h0 ⊢
    rw [div_lt_div_iff_of_pos_right (hpos _)] at h0 ⊢
    exact combinatorics_graph_lt_lem_420 S h0 d
  have hd : pp D (S.w d) u c.1 c.2 ≤ tensor_liouville_eq_lem D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ c)
  exact (max_lt (step 0 1 (le_max_left _ _)) (step 2 3 (le_max_right _ _))).trans_le hd

theorem combinatorics_graph_lt_lem_592 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I)
    (hz : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (hu : ∀ i, S.polynomial_rings_lt_lem_158 (u i) = norm_le_lem S.polynomial_rings_lt_lem_158 u)
    (hN : MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 u) : prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 u ^ 14 < PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
  obtain ⟨L, hs, hb, core_arithmetic_eq_zero_lem_46, hf, hT, hM, -⟩ := hS
  obtain ⟨-, h_step_hyp_3070, h_eq_hyp_8192, -, -, -⟩ := L
  have coeff_ne_zero_of_val_lem := hs.ne
  have matrix_linear_le_lem_662 : u 0 + u 1 ≠ 0 := hs.off 0 1 (by decide)
  have val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 u ≠ 0 := by
    rw [← hu 0]
    exact (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr (coeff_ne_zero_of_val_lem 0)
  have h_le_hyp_11598 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have h_step_hyp_43548 : ∀ d, S.w d 2 < 1 := fun d => by
    have := combinatorics_graph_lt_lem_420 S (x := 2) (y := 1) (by rwa [map_one]) d
    rwa [map_one] at this
  obtain ⟨MatrixLinearNs1918, -, h_norm_le_hyp_36⟩ := h_step_hyp_3070 K F D u hs S.polynomial_rings_lt_lem_158 S.δ0 q0 h_le_hyp_11598 S.matrix_linear_eq_lem_1908 core_arithmetic_eq_zero_lem_46
  have h_eq_hyp_1778 := h_norm_le_hyp_36 hz
  have h_card_hyp_38 : prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 u ^ 14 ≤ combinatoricsGraphDef_342 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    unfold combinatoricsGraphDef_342
    exact le_max_of_le_right (le_max_right _ _)
  by_contra hlt
  have hle : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u ≤ prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 u ^ 14 := not_lt.mp hlt
  have h_le_hyp_8764 : prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 u ^ 14 = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := le_antisymm (h_card_hyp_38.trans_eq h_eq_hyp_1778.symm) hle
  have h_lt_hyp_1466 : prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 u ≠ 0 := by
    have h_step_hyp_27294 : prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 u ^ 14 ≠ 0 := h_le_hyp_8764 ▸ MatrixLinearNs1918
    exact fun h => h_step_hyp_27294 (by rw [h]; norm_num)
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u = 1 := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [hu 0, hu 1, hu 2, hu 3, max_self, min_self, div_self val_fld_4070]
  have h_step_hyp_51080 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u * polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u ≤ prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 u ^ 2 := by
    have matrix_linear_eq_lem_13028 : (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u * polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u) ^ 7 ≤ combinatoricsGraphDef_342 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
      unfold combinatoricsGraphDef_342
      exact le_max_of_le_left (le_max_left _ _)
    have h : (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u * polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u) ^ 7 ≤ (prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 u ^ 2) ^ 7 := by
      rw [← pow_mul]
      exact matrix_linear_eq_lem_13028.trans (h_eq_hyp_1778.symm.le.trans hle)
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h
  have h_step_hyp_35208 : (S.polynomial_rings_lt_lem_158 (u 0 + u 1) / norm_le_lem S.polynomial_rings_lt_lem_158 u) ^ 7 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2 ≤ prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 u ^ 2 := by
    have hz2 : ((S.polynomial_rings_lt_lem_158 (u 0 + u 1) / norm_le_lem S.polynomial_rings_lt_lem_158 u) ^ 7 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u ^ 5) ^ 7 ≤
        combinatoricsGraphDef_342 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
      unfold combinatoricsGraphDef_342
      exact le_max_of_le_left (le_max_right _ _)
    rw [mvpoly_poly_supp_mem_lem_114, one_pow, div_one] at hz2
    have h : ((S.polynomial_rings_lt_lem_158 (u 0 + u 1) / norm_le_lem S.polynomial_rings_lt_lem_158 u) ^ 7 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2) ^ 7 ≤
        (prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 u ^ 2) ^ 7 := by
      rw [← pow_mul]
      exact hz2.trans (h_eq_hyp_1778.symm.le.trans hle)
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h
  have h_step_hyp_4904 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ≠ 0 := (zero_le.trans_lt hz).ne'
  have hB1 : S.polynomial_rings_lt_lem_158 (u 0 + u 1) / norm_le_lem S.polynomial_rings_lt_lem_158 u < 1 := by
    rw [div_lt_one₀ (zero_lt_iff.mpr val_fld_4070), ← hu 1]
    exact hN.2.1
  have hB0 : S.polynomial_rings_lt_lem_158 (u 0 + u 1) / norm_le_lem S.polynomial_rings_lt_lem_158 u ≠ 0 := div_ne_zero ((S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr matrix_linear_le_lem_662) val_fld_4070
  have hc1 : (S.polynomial_rings_lt_lem_158 (u 0 + u 1) / norm_le_lem S.polynomial_rings_lt_lem_158 u) ^ 7 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u < prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
    have hp : 0 < (S.polynomial_rings_lt_lem_158 (u 0 + u 1) / norm_le_lem S.polynomial_rings_lt_lem_158 u) ^ 7 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2 :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ hB0) (pow_ne_zero _ h_step_hyp_4904))
    calc ((S.polynomial_rings_lt_lem_158 (u 0 + u 1) / norm_le_lem S.polynomial_rings_lt_lem_158 u) ^ 7 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) ^ 2
        = (S.polynomial_rings_lt_lem_158 (u 0 + u 1) / norm_le_lem S.polynomial_rings_lt_lem_158 u) ^ 7 *
          ((S.polynomial_rings_lt_lem_158 (u 0 + u 1) / norm_le_lem S.polynomial_rings_lt_lem_158 u) ^ 7 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2) := by
          rw [mul_pow, pow_two ((S.polynomial_rings_lt_lem_158 (u 0 + u 1) / norm_le_lem S.polynomial_rings_lt_lem_158 u) ^ 7), mul_assoc]
      _ < (S.polynomial_rings_lt_lem_158 (u 0 + u 1) / norm_le_lem S.polynomial_rings_lt_lem_158 u) ^ 7 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2 :=
          mul_lt_of_lt_one_left hp (pow_lt_one₀ zero_le hB1 (by norm_num))
      _ ≤ prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 u ^ 2 := h_step_hyp_35208
  have norm_le_lem_26 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u < prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    rcases eq_or_ne (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u) 0 with h | h
    · rw [h]
      exact zero_lt_iff.mpr h_lt_hyp_1466
    · refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
      calc polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u ^ 2 = polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u * polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u := pow_two _
        _ < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u * polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u := mul_lt_mul_of_pos_right hz (zero_lt_iff.mpr h)
        _ ≤ prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 u ^ 2 := h_step_hyp_51080
  have hP : S.polynomial_rings_lt_lem_158 (∏ i, u i) = norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 4 := by
    rw [map_prod, Fin.prod_univ_four, hu, hu, hu, hu]
    simp only [pow_succ, pow_zero, one_mul]
  have h_le_hyp_9586 : prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 u = S.polynomial_rings_lt_lem_158 ((∏ i, u i) * combinatoricsGraphDef_558 D S.δ0 u ^ 7) * norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 3 := by
    unfold prodDef_92
    rw [if_pos hN]
  have matrix_eq_zero_lem_168 : prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 u = S.polynomial_rings_lt_lem_158 (u 3 * combinatoricsGraphDef_558 D S.δ0 u) ^ 7 := by
    rw [h_le_hyp_9586, map_mul, map_pow, hP, map_mul, mul_pow, hu 3, mul_right_comm, ← pow_add]
  have h_step_hyp_31328 : ∀ i j, pp D S.polynomial_rings_lt_lem_158 u i j ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.polynomial_rings_lt_lem_158 u c.1 c.2) (Finset.mem_univ (i, j))
  have val_fld_5822 : S.polynomial_rings_lt_lem_158 ((u 0 + u 1) / u 1) * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) <
      S.polynomial_rings_lt_lem_158 (u 3 * combinatoricsGraphDef_558 D S.δ0 u) := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le ?_
    rw [← matrix_eq_zero_lem_168, mul_pow, map_div₀, hu 1, ← combinatorics_graph_eq_lem_878 D S.polynomial_rings_lt_lem_158 u hu val_fld_4070 1 3]
    exact (mul_le_mul_right (h_step_hyp_31328 1 3) _).trans_lt hc1
  have coreArithmeticDef_2274 : (u 0 + u 1) / u 1 * artinGaloisDef_26 D ((u 0 + u 1) / u 3) = -(u 2 / u 1) * artinGaloisDef_26 D (u 2 / u 3) := by
    have h1 := coeff_ne_zero_of_val_lem 1
    have h2 := coeff_ne_zero_of_val_lem 2
    have h3 := coeff_ne_zero_of_val_lem 3
    have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
      have := hs.eq
      rwa [Fin.sum_univ_four] at this
    have h_step_hyp_39484 : D ((u 0 + u 1) / u 3) = -D (u 2 / u 3) := by
      have e : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
        field_simp
        linear_combination hsum
      rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold artinGaloisDef_26
    rw [h_step_hyp_39484]
    field_simp
  have val_fld_6406 : S.polynomial_rings_lt_lem_158 ((u 0 + u 1) / u 1) * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D ((u 0 + u 1) / u 3)) <
      S.polynomial_rings_lt_lem_158 (u 3 * combinatoricsGraphDef_558 D S.δ0 u) := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le ?_
    rw [← matrix_eq_zero_lem_168, ← map_mul, coreArithmeticDef_2274, map_mul, Valuation.map_neg, map_div₀, hu 1, hu 2, div_self val_fld_4070,
      one_mul, ← combinatorics_graph_eq_lem_878 D S.polynomial_rings_lt_lem_158 u hu val_fld_4070 2 3]
    exact (le_max_right _ _ : pp D S.polynomial_rings_lt_lem_158 u 2 3 ≤ polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u).trans_lt norm_le_lem_26
  have matrix_linear_eq_lem_9940 : ∀ δ : F → F, u 3 * combinatoricsGraphDef_558 D δ u =
      (u 0 + u 1) / u 1 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) := by
    intro δ
    have h1 := coeff_ne_zero_of_val_lem 1
    have h3 := coeff_ne_zero_of_val_lem 3
    unfold combinatoricsGraphDef_558
    field_simp
  rw [matrix_linear_eq_lem_9940] at val_fld_5822 val_fld_6406
  have h_eq_hyp_322 : ∀ d, S.w d (combinatoricsGraphDef_558 D (S.δ d) u) = S.w d (combinatoricsGraphDef_558 D S.δ0 u) := by
    intro d
    have hd := combinatorics_graph_eq_lem_2500 S (x := u 3 * combinatoricsGraphDef_558 D (S.δ d) u) (y := u 3 * combinatoricsGraphDef_558 D S.δ0 u) ?_ d
    · rw [map_mul, map_mul] at hd
      exact mul_left_cancel₀ ((S.w d).ne_zero_iff.mpr (coeff_ne_zero_of_val_lem 3)) hd
    · rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_9940, ← mul_sub, map_mul]
      rcases le_max_iff.mp (combinatorics_graph_le_lem_350 S d (div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)) (div_ne_zero matrix_linear_le_lem_662 (coeff_ne_zero_of_val_lem 3)))
        with h | h
      · exact (mul_le_mul_right h _).trans_lt val_fld_5822
      · exact (mul_le_mul_right h _).trans_lt val_fld_6406
  have hg : (∏ i, u i) * combinatoricsGraphDef_558 D S.δ0 u ^ 7 ≠ 0 := by
    intro h
    apply h_lt_hyp_1466
    rw [h_le_hyp_9586, h, map_zero, zero_mul]
  have core_arithmetic_eq_lem_7230 : ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (S.w d ((∏ i, u i) * combinatoricsGraphDef_558 D S.δ0 u ^ 7)) + 3 * IsPolynomialRingsIffPred48 (norm_le_lem (S.w d) u) := by
    intro d
    have h_tot_deg_le_hyp_6 := combinatorics_graph_prop_lem_856 S coeff_ne_zero_of_val_lem hN d
    obtain ⟨h_step_hyp_42130, -, h_step_hyp_24502⟩ := h_step_hyp_3070 K F D u hs (S.w d) (S.δ d) (q d) (h_step_hyp_43548 d) (S.ap d) (hf d)
    have h_step_hyp_33862 := h_step_hyp_24502 h_tot_deg_le_hyp_6.1
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => S.w d (u k))
    have hnA : norm_le_lem (S.w d) u = S.w d (u k) := hk
    have h_step_hyp_57382 : prodDef_92 D (S.w d) (S.δ d) u =
        S.w d ((∏ i, u i) * combinatoricsGraphDef_558 D S.δ0 u ^ 7) * norm_le_lem (S.w d) u ^ 3 := by
      unfold prodDef_92
      rw [if_pos h_tot_deg_le_hyp_6]
      simp only [map_mul, map_pow, h_eq_hyp_322 d]
    have hG : (∏ i, u i) * combinatoricsGraphDef_558 D S.δ0 u ^ 7 * u k ^ 3 ≠ 0 := mul_ne_zero hg (pow_ne_zero _ (coeff_ne_zero_of_val_lem k))
    have h_step_hyp_55264 : prodDef_92 D (S.w d) (S.δ d) u = S.w d ((∏ i, u i) * combinatoricsGraphDef_558 D S.δ0 u ^ 7 * u k ^ 3) := by
      rw [h_step_hyp_57382, hnA, map_mul (S.w d) _ (u k ^ 3), map_pow]
    have h_le_hyp_9440 : prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 u = S.polynomial_rings_lt_lem_158 ((∏ i, u i) * combinatoricsGraphDef_558 D S.δ0 u ^ 7 * u k ^ 3) := by
      rw [h_le_hyp_9586, map_mul S.polynomial_rings_lt_lem_158 _ (u k ^ 3), map_pow, hu k]
    have hlg : matrixLinearDef_900 (prodDef_92 D (S.w d) (S.δ d) u ^ 14) = matrixLinearDef_900 (PolynomialRingsNs1248 D (S.w d) (S.δ d) u) := by
      rw [h_eq_hyp_8192 K F D u hs S q0 q hb core_arithmetic_eq_zero_lem_46 hf d, h_step_hyp_55264, ← map_pow, S.size, map_pow, ← h_le_hyp_9440, h_le_hyp_8764]
    have h_step_hyp_22482 : prodDef_92 D (S.w d) (S.δ d) u ^ 14 ≤ PolynomialRingsNs1248 D (S.w d) (S.δ d) u := by
      rw [h_step_hyp_33862]
      unfold combinatoricsGraphDef_342
      exact le_max_of_le_right (le_max_right _ _)
    have h_step_hyp_50964 : prodDef_92 D (S.w d) (S.δ d) u ≠ 0 := by
      rw [h_step_hyp_55264]
      exact (S.w d).ne_zero_iff.mpr hG
    have matrix_linear_eq_lem_1488 := combinatorics_graph_le_lem_1236 (pow_ne_zero 14 h_step_hyp_50964) h_step_hyp_42130 hlg h_step_hyp_22482
    have hfl : IsPolynomialRingsIffPred48 (PolynomialRingsNs1248 D (S.w d) (S.δ d) u) = 0 := hT.1 d
    have hgd : S.w d ((∏ i, u i) * combinatoricsGraphDef_558 D S.δ0 u ^ 7) ≠ 0 := (S.w d).ne_zero_iff.mpr hg
    have hnd : norm_le_lem (S.w d) u ≠ 0 := by
      rw [hnA]
      exact (S.w d).ne_zero_iff.mpr (coeff_ne_zero_of_val_lem k)
    rw [hfl, abs_ne_zero_lem_202 h_step_hyp_50964, h_step_hyp_57382, combinatorics_graph_eq_lem_1296 hgd (pow_ne_zero 3 hnd),
      abs_ne_zero_lem_202 hnd] at matrix_linear_eq_lem_1488
    push_cast at matrix_linear_eq_lem_1488
    omega
  obtain ⟨h_log_supp_eq_hyp_2, h_sum_hyp_348⟩ := supp_sum_lt_lem S u hu hM
  have h3 : (Function.support fun d => 3 * IsPolynomialRingsIffPred48 (norm_le_lem (S.w d) u)).Finite := by
    refine h_log_supp_eq_hyp_2.subset fun d hd => ?_
    simp only [Function.mem_support] at hd ⊢
    intro h
    exact hd (by rw [h, mul_zero])
  have h_le_hyp_7034 : ∑ᶠ d, (IsPolynomialRingsIffPred48 (S.w d ((∏ i, u i) * combinatoricsGraphDef_558 D S.δ0 u ^ 7)) + 3 * IsPolynomialRingsIffPred48 (norm_le_lem (S.w d) u)) =
      3 * ∑ᶠ d, IsPolynomialRingsIffPred48 (norm_le_lem (S.w d) u) := by
    rw [finsum_add_distrib (S.fin _) h3, S.sum, zero_add, mul_finsum]
  have hnn := finsum_nonneg core_arithmetic_eq_lem_7230
  rw [h_le_hyp_7034] at hnn
  omega

theorem combinatorics_graph_eq_lem_1358 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    artinGaloisDef_26 D (g * h) = artinGaloisDef_26 D g + artinGaloisDef_26 D h := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_5316 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : artinGaloisDef_26 D (-g) = artinGaloisDef_26 D g := by
  unfold artinGaloisDef_26
  rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_lt_lem_758 {R x y : Γ} (hx : (x ^ 2) ^ 49 < R) (hy : (y ^ 2) ^ 49 < R) :
    (max x y ^ 2) ^ 49 < R := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    exact hy
  · rw [max_eq_left h]
    exact hx

theorem combinatorics_graph_le_lem_386 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : ConvexMeasureNs14 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have := hA.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (w.zero_iff).mp (le_antisymm this zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have := hA.mul 1 1
    simp only [mul_one, one_mul, map_one, Nat.cast_ofNat] at this
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this
    exact this
  have h2 := hA.add 1 (-1)
  rw [add_neg_cancel, Valuation.map_neg, max_self, map_one, mul_one, h0] at h2
  simp only [Nat.cast_ofNat] at h2
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rw [Valuation.map_neg]; exact h2) h1

theorem combinatorics_graph_eq_lem_3254 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hvw : ∀ i, w (v i) = w (v 3)) : norm_le_lem w v = w (v 3) :=
  le_antisymm (Finset.sup_le fun i _ => (hvw i).le)
    (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))

theorem combinatorics_graph_eq_lem_3732 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (core_arithmetic_eq_lem_15176 : ∀ i, v i ≠ 0) (hvw : ∀ i, w (v i) = w (v 3)) (E : F) :
    nu_2 w v E = w (v 3 * E) ^ 49 := by
  have hN : w (v 3) ≠ 0 := w.ne_zero_iff.mpr (core_arithmetic_eq_lem_15176 3)
  have hC : w (v 0 / v 3 * (v 1 / v 3) ^ 2 * (v 2 / v 3) ^ 2) = 1 := by
    simp only [map_mul, map_div₀, map_pow, hvw, div_self hN, one_pow, mul_one]
  have e : (∏ i, v i) ^ 2 * E ^ 7 / v 0 =
      (v 3 * E) ^ 7 * (v 0 / v 3 * (v 1 / v 3) ^ 2 * (v 2 / v 3) ^ 2) := by
    rw [Fin.prod_univ_four]
    have := core_arithmetic_eq_lem_15176 0
    have := core_arithmetic_eq_lem_15176 1
    have := core_arithmetic_eq_lem_15176 2
    have := core_arithmetic_eq_lem_15176 3
    field_simp
  unfold nu_2
  rw [e, Valuation.map_mul, Valuation.map_pow, hC, mul_one, ← pow_mul]

theorem combinatorics_graph_eq_lem_2994 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : ∀ i, v i ≠ 0)
    (hvw : ∀ i, w (v i) = w (v 3)) (hN : MatrixLinearExpansionNs D w v) :
    prodDef_92 D w δ v = w ((v 0 + v 1) / v 3 * combinatoricsGraphDef_306 D δ (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 7 := by
  have prop_fld_854 : w (v 3) ≠ 0 := w.ne_zero_iff.mpr (core_arithmetic_eq_lem_15176 3)
  have hC : w (v 0 / v 1 * (v 2 / v 1) * (v 3 / v 1) ^ 4) = 1 := by
    simp only [map_mul, map_div₀, map_pow, hvw, div_self prop_fld_854, one_pow, mul_one]
  have e : (∏ i, v i) * ((v 0 + v 1) * combinatoricsGraphDef_306 D δ (v 1 / v 3) ((v 0 + v 1) / v 3) / (v 1 * v 3)) ^ 7 *
      v 3 ^ 3 = ((v 0 + v 1) / v 3 * combinatoricsGraphDef_306 D δ (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 7 *
      (v 0 / v 1 * (v 2 / v 1) * (v 3 / v 1) ^ 4) := by
    rw [Fin.prod_univ_four]
    have := core_arithmetic_eq_lem_15176 0
    have := core_arithmetic_eq_lem_15176 1
    have := core_arithmetic_eq_lem_15176 2
    have := core_arithmetic_eq_lem_15176 3
    field_simp
  unfold prodDef_92 combinatoricsGraphDef_558
  rw [if_pos hN, combinatorics_graph_eq_lem_3254 w v hvw, ← Valuation.map_pow w (v 3) 3, ← Valuation.map_mul w, e,
    Valuation.map_mul, Valuation.map_pow, hC, mul_one]

theorem combinatorics_graph_le_lem_3086 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : ConvexMeasureNs14 2 w δ)
    (h2 : (2 : F) ≠ 0) {b : F} (hb : b ≠ 0) : w (b * combinatoricsGraphDef_306 D δ (-1) b) ≤ w (D b) := by
  have e : b * combinatoricsGraphDef_306 D δ (-1) b = -(δ (-1) / 2) * D b := by
    unfold combinatoricsGraphDef_306 symbol
    rw [map_neg, Derivation.map_one_eq_zero]
    field_simp
    ring
  have h_le_hyp_3960 : 0 < w 2 := zero_lt_iff.mpr (w.ne_zero_iff.mpr h2)
  rw [e, Valuation.map_mul, Valuation.map_neg]
  refine mul_le_of_le_one_left' ?_
  rw [map_div₀, div_le_one₀ h_le_hyp_3960]
  exact combinatorics_graph_le_lem_386 w δ hA

theorem combinatorics_graph_eq_lem_5354 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) {U V b : F} (hU : U ≠ 0) (hV : V ≠ 0) :
    (b ^ 2 * sum_eq_lem_32 D δ q (U * V) b + b * artinGaloisDef_26 D (U * V) * (artinGaloisDef_26 D b - artinGaloisDef_26 D (U * V))) -
      (b ^ 2 * sum_eq_lem_32 D δ q U b + b * artinGaloisDef_26 D U * (artinGaloisDef_26 D b - artinGaloisDef_26 D U)) =
    b ^ 2 * (sum_eq_lem_32 D δ q (U * V) b - sum_eq_lem_32 D δ q U b - sum_eq_lem_32 D δ q V b) + b ^ 2 * sum_eq_lem_32 D δ q V b +
      artinGaloisDef_26 D V * (b * artinGaloisDef_26 D b - 2 * b * artinGaloisDef_26 D U - b * artinGaloisDef_26 D V) := by
  rw [combinatorics_graph_eq_lem_1358 D hU hV]
  ring

theorem combinatorics_graph_le_lem_1046 {a p q r M : Γ} (hp : a * p ≤ M) (hq : a * q ≤ M)
    (hr : a * r ≤ M) : a * max p (max q r) ≤ M := by
  rcases le_total p (max q r) with h | h
  · rw [max_eq_right h]
    rcases le_total q r with h' | h'
    · rw [max_eq_right h']
      exact hr
    · rw [max_eq_left h']
      exact hq
  · rw [max_eq_left h]
    exact hp

theorem combinatorics_graph_prop_lem_926 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (R : Γ)
    (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (hu : ∀ i, w (u i) = w (u 3)) (hoff : u 0 + u 1 ≠ 0)
    (hsum : u 0 + u 1 + u 2 + u 3 = 0) (core_arithmetic_exists_lem_718 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (hF : CombinatoricsGraphStruct30 w δ q)
    (h2 : (2 : F) ≠ 0)
    (h_step_hyp_28838 : ∀ g h g', g ≠ 0 → h ≠ 0 → g' ≠ 0 → w (sum_eq_lem_32 D δ q (g * g') h - sum_eq_lem_32 D δ q g h -
      sum_eq_lem_32 D δ q g' h) ≤ w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2)
    (hb : w (u 0 + u 1) < w (u 3)) (hR : R ≠ 0)
    (hm : (max (w (artinGaloisDef_26 D (u 0 / u 1))) (w (artinGaloisDef_26 D (u 2 / u 3))) ^ 2) ^ 49 < R)
    (hJ1 : (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 < R)
    (h_lt_hyp_1466 : (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 0 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 < R)
    (hX : w (u 3 * (combinatoricsGraphDef_90 D δ q (u ∘ swap 0 1) / u 1)) ^ 49 ≤ R) :
    w (u 3 * (combinatoricsGraphDef_90 D δ q u / u 0 + combinatoricsGraphDef_90 D δ q (u ∘ swap 0 1) / u 1)) ^ 49 < R := by
  obtain ⟨b, h_step_hyp_54758⟩ : ∃ b, b = (u 0 + u 1) / u 3 := ⟨_, rfl⟩
  obtain ⟨U, h_step_hyp_7584⟩ : ∃ U, U = -u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨V, h_step_hyp_56340⟩ : ∃ V, V = u 0 / u 1 := ⟨_, rfl⟩
  obtain ⟨x, h_step_hyp_6264⟩ : ∃ x, x = u 1 / u 3 := ⟨_, rfl⟩
  have h_step_hyp_11710 := coeff_ne_zero_of_val_lem 0
  have hne1 := coeff_ne_zero_of_val_lem 1
  have hne2 := coeff_ne_zero_of_val_lem 2
  have h_coeff_ne_zero_hyp_16 := coeff_ne_zero_of_val_lem 3
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by rw [h_step_hyp_54758]; exact div_ne_zero hoff h_coeff_ne_zero_hyp_16
  have h_le_hyp_6554 : U ≠ 0 := by rw [h_step_hyp_7584]; exact div_ne_zero (neg_ne_zero.mpr hne1) h_coeff_ne_zero_hyp_16
  have hV0 : V ≠ 0 := by rw [h_step_hyp_56340]; exact div_ne_zero h_step_hyp_11710 hne1
  have hx0 : x ≠ 0 := by rw [h_step_hyp_6264]; exact div_ne_zero hne1 h_coeff_ne_zero_hyp_16
  have hN : w (u 3) ≠ 0 := w.ne_zero_iff.mpr h_coeff_ne_zero_hyp_16
  have unit : ∀ i j, w (u i / u j) = 1 := fun i j => by rw [map_div₀, hu i, hu j, div_self hN]
  have hwb : w b < 1 := by
    rw [h_step_hyp_54758, map_div₀, div_lt_one₀ (zero_lt_iff.mpr hN)]
    exact hb
  have h_le_hyp_1920 : w b ≤ 1 := hwb.le
  have h_step_hyp_32716 : w 2 ≤ 1 := core_arithmetic_exists_lem_718.le
  have hbu : u 0 = b * u 3 - u 1 := by rw [h_step_hyp_54758]; field_simp; ring
  have h1b : 1 + b = -(u 2 / u 3) := by
    rw [h_step_hyp_54758]
    field_simp
    linear_combination hsum
  have h_step_hyp_17862 : w (1 + b) = 1 := by rw [h1b, Valuation.map_neg, unit]
  have h_ne_zero_hyp_1276 : 1 + b ≠ 0 := by
    intro h
    rw [h, map_zero] at h_step_hyp_17862
    exact zero_ne_one h_step_hyp_17862
  obtain ⟨matrixLinearDef_1072, h_le_hyp_10292⟩ : ∃ X, X = b ^ 2 * sum_eq_lem_32 D δ q U b + b * artinGaloisDef_26 D U * (artinGaloisDef_26 D b - artinGaloisDef_26 D U) :=
    ⟨_, rfl⟩
  obtain ⟨h_nat_deg_eq_hyp_20, h_step_hyp_5732⟩ : ∃ X, X = b ^ 2 * sum_eq_lem_32 D δ q (U * V) b +
      b * artinGaloisDef_26 D (U * V) * (artinGaloisDef_26 D b - artinGaloisDef_26 D (U * V)) := ⟨_, rfl⟩
  have h_eq_hyp_8484 : combinatoricsGraphDef_90 D δ q u = matrixLinearDef_1072 / (1 + b) ^ 2 := by
    rw [h_le_hyp_10292, h_step_hyp_54758, h_step_hyp_7584]
    rfl
  have e0 : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by simp [swap_apply_left]
  have e1 : (u ∘ swap (0 : Fin 4) 1) 1 = u 0 := by simp [swap_apply_right]
  have matrix_linear_eq_lem_9940 : (u ∘ swap (0 : Fin 4) 1) 3 = u 3 := by
    simp [swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
      (show (3 : Fin 4) ≠ 1 by decide)]
  have h_step_hyp_38494 : combinatoricsGraphDef_90 D δ q (u ∘ swap 0 1) = h_nat_deg_eq_hyp_20 / (1 + b) ^ 2 := by
    have hUV : U * V = -u 0 / u 3 := by rw [h_step_hyp_7584, h_step_hyp_56340]; field_simp
    rw [h_step_hyp_5732, hUV, h_step_hyp_54758]
    simp only [combinatoricsGraphDef_90, e0, e1, matrix_linear_eq_lem_9940, add_comm (u 1) (u 0)]
  have hsplit : u 3 * (combinatoricsGraphDef_90 D δ q u / u 0 + combinatoricsGraphDef_90 D δ q (u ∘ swap 0 1) / u 1) =
      u 3 / u 0 * (u 3 / u 1) * (u 1 / u 3 * (matrixLinearDef_1072 - h_nat_deg_eq_hyp_20) + b * h_nat_deg_eq_hyp_20) / (1 + b) ^ 2 := by
    rw [h_eq_hyp_8484, h_step_hyp_38494]
    field_simp
    rw [hbu]
    ring
  have h_mvpoly_poly_hyp_44 : w h_nat_deg_eq_hyp_20 ^ 49 ≤ R := by
    have e : u 3 * (combinatoricsGraphDef_90 D δ q (u ∘ swap 0 1) / u 1) = u 3 / u 1 * h_nat_deg_eq_hyp_20 / (1 + b) ^ 2 := by
      rw [h_step_hyp_38494]
      field_simp
    rw [e, map_div₀, Valuation.map_mul, unit, one_mul, Valuation.map_pow, h_step_hyp_17862, one_pow,
      div_one] at hX
    exact hX
  obtain ⟨m, h_step_hyp_22828⟩ : ∃ m, m = max (w (artinGaloisDef_26 D (u 0 / u 1))) (w (artinGaloisDef_26 D (u 2 / u 3))) := ⟨_, rfl⟩
  rw [← h_step_hyp_22828] at hm
  have hwa : w (artinGaloisDef_26 D V) ≤ m := by rw [h_step_hyp_22828, h_step_hyp_56340]; exact le_max_left _ _
  have h_step_hyp_52604 : D b = -(u 2 / u 3) * artinGaloisDef_26 D (u 2 / u 3) := by
    have hb' : b = -1 - u 2 / u 3 := by linear_combination h1b
    have h23 : u 2 / u 3 ≠ 0 := div_ne_zero hne2 h_coeff_ne_zero_hyp_16
    rw [hb', map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
    unfold artinGaloisDef_26
    field_simp
  have h_step_hyp_22120 : w (D b) ≤ m := by
    rw [h_step_hyp_52604, Valuation.map_mul, Valuation.map_neg, unit, one_mul, h_step_hyp_22828]
    exact le_max_right _ _
  have h_step_hyp_35952 : b * artinGaloisDef_26 D b = D b := by
    unfold artinGaloisDef_26
    field_simp
  have hUx : U = -x := by rw [h_step_hyp_7584, h_step_hyp_6264, neg_div]
  have h_eq_hyp_322 : b * artinGaloisDef_26 D x = -(u 0 / u 3 * artinGaloisDef_26 D (u 0 / u 1) + u 2 / u 3 * artinGaloisDef_26 D (u 2 / u 3)) := by
    have hu2 : u 2 = -(u 0 + u 1 + u 3) := by linear_combination hsum
    have hD : D (u 2) = -(D (u 0) + D (u 1) + D (u 3)) := by
      conv_lhs => rw [hu2]
      rw [map_neg, map_add, map_add]
    have h2' : u 0 + u 1 + u 3 ≠ 0 := by
      intro h
      apply hne2
      rw [hu2, h, neg_zero]
    rw [h_step_hyp_54758, h_step_hyp_6264]
    unfold artinGaloisDef_26
    simp only [Derivation.leibniz_div, smul_eq_mul]
    rw [hD, hu2]
    field_simp
    ring
  have hbe : w b * w (artinGaloisDef_26 D U) ≤ m := by
    rw [hUx, combinatorics_graph_eq_lem_5316, ← Valuation.map_mul, h_eq_hyp_322, Valuation.map_neg]
    apply Valuation.map_add_le
    · rw [Valuation.map_mul, unit, one_mul, h_step_hyp_22828]
      exact le_max_left _ _
    · rw [Valuation.map_mul, unit, one_mul, h_step_hyp_22828]
      exact le_max_right _ _
  rw [← h_step_hyp_54758, ← h_step_hyp_6264] at hJ1
  rw [← h_step_hyp_54758] at h_lt_hyp_1466
  obtain ⟨M, h_step_hyp_22732⟩ : ∃ M, M = max (max (w (b * combinatoricsGraphDef_306 D δ x b)) (w (b * combinatoricsGraphDef_306 D δ (u 0 / u 3) b))) m :=
    ⟨_, rfl⟩
  have hM : (M ^ 2) ^ 49 < R := by
    rw [h_step_hyp_22732]
    exact combinatorics_graph_lt_lem_758 (combinatorics_graph_lt_lem_758 hJ1 h_lt_hyp_1466) hm
  have hmM : m ≤ M := by rw [h_step_hyp_22732]; exact le_max_right _ _
  have h_step_hyp_37796 : w (b * combinatoricsGraphDef_306 D δ x b) ≤ M := by
    rw [h_step_hyp_22732]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h_step_hyp_31400 : w (b * combinatoricsGraphDef_306 D δ (u 0 / u 3) b) ≤ M := by
    rw [h_step_hyp_22732]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h_step_hyp_55902 : w (D b) ≤ M := le_trans h_step_hyp_22120 hmM
  have h_sum_hyp_8 : ∀ g, w (b * g) ≤ w b * w (artinGaloisDef_26 D b) → w (b * g) ≤ M := fun g h => by
    refine le_trans h ?_
    rw [← Valuation.map_mul, h_step_hyp_35952]
    exact h_step_hyp_55902
  have h_lt_hyp_728 : w (b * combinatoricsGraphDef_306 D δ U b) ≤ M := by
    have em := combinatorics_graph_le_lem_126 D w δ hA h2 (neg_ne_zero.mpr one_ne_zero) hx0 polynomial_rings_eq_lem_496
    have combinatoricsGraphDef_120 : b * combinatoricsGraphDef_306 D δ U b = b * combinatoricsGraphDef_306 D δ (-1) b + b * combinatoricsGraphDef_306 D δ x b +
        b * (combinatoricsGraphDef_306 D δ (-1 * x) b - combinatoricsGraphDef_306 D δ (-1) b - combinatoricsGraphDef_306 D δ x b) := by
      rw [hUx, show -x = -1 * x by ring]
      ring
    rw [combinatoricsGraphDef_120]
    refine Valuation.map_add_le w (Valuation.map_add_le w ?_ h_step_hyp_37796) ?_
    · exact le_trans (combinatorics_graph_le_lem_3086 D w δ hA h2 polynomial_rings_eq_lem_496) h_step_hyp_55902
    · refine h_sum_hyp_8 _ ?_
      rw [Valuation.map_mul]
      exact mul_le_mul' le_rfl em
  have h_lt_hyp_1796 : w (b * combinatoricsGraphDef_306 D δ V b) ≤ M := by
    have em := combinatorics_graph_le_lem_126 D w δ hA h2 hV0 hx0 polynomial_rings_eq_lem_496
    have hVx : u 0 / u 3 = V * x := by rw [h_step_hyp_56340, h_step_hyp_6264]; field_simp
    have coreArithmeticDef_2818 : b * combinatoricsGraphDef_306 D δ V b = b * combinatoricsGraphDef_306 D δ (u 0 / u 3) b - b * combinatoricsGraphDef_306 D δ x b -
        b * (combinatoricsGraphDef_306 D δ (V * x) b - combinatoricsGraphDef_306 D δ V b - combinatoricsGraphDef_306 D δ x b) := by
      rw [hVx]
      ring
    rw [coreArithmeticDef_2818]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w h_step_hyp_31400 h_step_hyp_37796) ?_
    refine h_sum_hyp_8 _ ?_
    rw [Valuation.map_mul]
    exact mul_le_mul' le_rfl em
  have h_step_hyp_38092 : w b * w (artinGaloisDef_26 D b) ≤ M := by rw [← Valuation.map_mul, h_step_hyp_35952]; exact h_step_hyp_55902
  have val_fld_5822 : w (b ^ 2 * (sum_eq_lem_32 D δ q (U * V) b - sum_eq_lem_32 D δ q U b - sum_eq_lem_32 D δ q V b)) ≤ M ^ 2 := by
    have hl := h_step_hyp_28838 U b V h_le_hyp_6554 polynomial_rings_eq_lem_496 hV0
    have hsU : w b * size D w δ U b ≤ M := by
      unfold size
      refine combinatorics_graph_le_lem_1046 ?_ ?_ h_step_hyp_38092
      · rw [← Valuation.map_mul]; exact h_lt_hyp_728
      · exact le_trans hbe hmM
    have h_card_supp_le_hyp : w b * size D w δ V b ≤ M := by
      unfold size
      refine combinatorics_graph_le_lem_1046 ?_ ?_ h_step_hyp_38092
      · rw [← Valuation.map_mul]; exact h_lt_hyp_1796
      · exact le_trans (mul_le_of_le_one_left' h_le_hyp_1920) (le_trans hwa hmM)
    have hmax : w b * max (size D w δ U b) (size D w δ V b) ≤ M := by
      rcases le_total (size D w δ U b) (size D w δ V b) with h | h
      · rw [max_eq_right h]; exact h_card_supp_le_hyp
      · rw [max_eq_left h]; exact hsU
    rw [Valuation.map_mul, Valuation.map_pow]
    calc w b ^ 2 * w (sum_eq_lem_32 D δ q (U * V) b - sum_eq_lem_32 D δ q U b - sum_eq_lem_32 D δ q V b)
        ≤ w b ^ 2 * (w 2 * max (size D w δ U b) (size D w δ V b) ^ 2) := mul_le_mul' le_rfl hl
      _ ≤ w b ^ 2 * max (size D w δ U b) (size D w δ V b) ^ 2 :=
          mul_le_mul' le_rfl (mul_le_of_le_one_left' h_step_hyp_32716)
      _ = (w b * max (size D w δ U b) (size D w δ V b)) ^ 2 := by rw [mul_pow]
      _ ≤ M ^ 2 := pow_le_pow_left' hmax 2
  have val_fld_6406 : w (b ^ 2 * sum_eq_lem_32 D δ q V b) ≤ M ^ 2 := by
    have coreArithmeticDef_570 : b ^ 2 * sum_eq_lem_32 D δ q V b = (b * combinatoricsGraphDef_306 D δ V b) ^ 2 + q V / V ^ 2 * (b * artinGaloisDef_26 D b) ^ 2 +
        q b * artinGaloisDef_26 D V ^ 2 + b * artinGaloisDef_26 D V * (b * artinGaloisDef_26 D b) := by
      unfold sum_eq_lem_32
      field_simp
    have hqV : w (q V / V ^ 2) ≤ 1 := by
      rw [map_div₀, Valuation.map_pow,
        div_le_one₀ (pow_pos (zero_lt_iff.mpr (w.ne_zero_iff.mpr hV0)) 2)]
      exact hF.bound V
    have hqb : w (q b) ≤ 1 := le_trans (hF.bound b) (pow_le_one' h_le_hyp_1920 2)
    rw [coreArithmeticDef_570, h_step_hyp_35952]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [Valuation.map_pow]; exact pow_le_pow_left' h_lt_hyp_1796 2
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact le_trans (mul_le_of_le_one_left' hqV) (pow_le_pow_left' h_step_hyp_55902 2)
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact le_trans (mul_le_of_le_one_left' hqb) (pow_le_pow_left' (le_trans hwa hmM) 2)
    · rw [Valuation.map_mul, Valuation.map_mul, pow_two]
      exact mul_le_mul' (le_trans (mul_le_of_le_one_left' h_le_hyp_1920) (le_trans hwa hmM)) h_step_hyp_55902
  have val_fld_5644 : w (artinGaloisDef_26 D V * (b * artinGaloisDef_26 D b - 2 * b * artinGaloisDef_26 D U - b * artinGaloisDef_26 D V)) ≤ M ^ 2 := by
    rw [Valuation.map_mul, pow_two]
    refine mul_le_mul' (le_trans hwa hmM) ?_
    rw [h_step_hyp_35952]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w h_step_hyp_55902 ?_) ?_
    · rw [mul_assoc, Valuation.map_mul, Valuation.map_mul]
      exact le_trans (mul_le_of_le_one_left' h_step_hyp_32716) (le_trans hbe hmM)
    · rw [Valuation.map_mul]
      exact le_trans (mul_le_of_le_one_left' h_le_hyp_1920) (le_trans hwa hmM)
  have hdiff : w (h_nat_deg_eq_hyp_20 - matrixLinearDef_1072) ≤ M ^ 2 := by
    rw [h_step_hyp_5732, h_le_hyp_10292, combinatorics_graph_eq_lem_5354 D δ q h_le_hyp_6554 hV0]
    exact Valuation.map_add_le w (Valuation.map_add_le w val_fld_5822 val_fld_6406) val_fld_5644
  have hbound : w (u 3 * (combinatoricsGraphDef_90 D δ q u / u 0 + combinatoricsGraphDef_90 D δ q (u ∘ swap 0 1) / u 1)) ≤
      max (M ^ 2) (w b * w h_nat_deg_eq_hyp_20) := by
    rw [hsplit, map_div₀, Valuation.map_mul, Valuation.map_mul, unit, unit, one_mul, one_mul,
      Valuation.map_pow, h_step_hyp_17862, one_pow, div_one]
    apply Valuation.map_add_le
    · rw [Valuation.map_mul, unit, one_mul, ← Valuation.map_neg, neg_sub]
      exact le_trans hdiff (le_max_left _ _)
    · rw [Valuation.map_mul]
      exact le_max_right _ _
  refine lt_of_le_of_lt (pow_le_pow_left' hbound 49) ?_
  rcases le_total (M ^ 2) (w b * w h_nat_deg_eq_hyp_20) with h | h
  · rw [max_eq_right h, mul_pow]
    calc w b ^ 49 * w h_nat_deg_eq_hyp_20 ^ 49 ≤ w b ^ 49 * R := mul_le_mul' le_rfl h_mvpoly_poly_hyp_44
      _ < R := mul_lt_of_lt_one_left (zero_lt_iff.mpr hR) (pow_lt_one₀ zero_le hwb (by norm_num))
  · rw [max_eq_left h]
    exact hM


theorem combinatorics_graph_prop_lem_730 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I)
    (hz : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (hu : ∀ i, S.polynomial_rings_lt_lem_158 (u i) = norm_le_lem S.polynomial_rings_lt_lem_158 u)
    (hN : MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 u) (matrix_eq_zero_lem_168 : prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 u ^ 14 < PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u)
    (hJ' : prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ swap 0 1) ^ 14 < PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u) :
    nu_2 S.polynomial_rings_lt_lem_158 u (combinatoricsGraphDef_90 D S.δ0 q0 u / u 0 + combinatoricsGraphDef_90 D S.δ0 q0 (u ∘ swap 0 1) / u 1) <
      PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
  have hs : CoreArithmeticOneNs D u := hS.2.1
  have hS' := combinatorics_graph_prop_lem_594 hS (swap 0 1)
  have hs' : CoreArithmeticOneNs D (u ∘ swap 0 1) := hS'.2.1
  have hF : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0 := hS.2.2.2.1
  have hsy := hS.1.2.1 K F D u hs S.polynomial_rings_lt_lem_158 S.δ0 q0 S.small S.matrix_linear_eq_lem_1908 hF
  have h_step_hyp_28838 := hS.1.1.2.1 K F D u hs S.polynomial_rings_lt_lem_158 S.δ0 q0 S.small S.matrix_linear_eq_lem_1908 hF
  have hnl := hS.1.2.2.2.1 K F D (u ∘ swap 0 1) hs' S.polynomial_rings_lt_lem_158 S.δ0 q0 S.small S.matrix_linear_eq_lem_1908 hF
  have h_step_hyp_14068 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u ≠ 0 := hsy.1
  have h_norm_le_hyp_36 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u = combinatoricsGraphDef_342 D S.polynomial_rings_lt_lem_158 S.δ0 u := hsy.2.2 hz
  have h_eq_hyp_2588 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ swap 0 1) = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := hsy.2.1 (swap 0 1)
  have h2 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hu3 : ∀ i, S.polynomial_rings_lt_lem_158 (u i) = S.polynomial_rings_lt_lem_158 (u 3) := fun i => (hu i).trans (hu 3).symm
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  have hz' : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (u ∘ swap 0 1) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (u ∘ swap 0 1) := by
    rw [combinatorics_graph_eq_lem_4764, combinatorics_graph_eq_lem_5428]
    exact hz
  have hu' : ∀ i, S.polynomial_rings_lt_lem_158 ((u ∘ swap 0 1) i) = norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ swap 0 1) := fun i => by
    rw [combinatorics_graph_eq_lem_4110]
    exact hu _
  have hN' : MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 (u ∘ swap 0 1) := combinatorics_graph_prop_lem_1114 D _ S.polynomial_rings_lt_lem_158 hs' hz' hu'
  have h_log_le_hyp_782 : ∀ i, S.polynomial_rings_lt_lem_158 ((u ∘ swap 0 1) i) = S.polynomial_rings_lt_lem_158 ((u ∘ swap 0 1) 3) := fun i =>
    (hu' i).trans (hu' 3).symm
  have e : ∀ y : Γ, (y ^ 2) ^ 49 = (y ^ 7) ^ 14 := fun y => by rw [← pow_mul, ← pow_mul]
  have h_log_height_finrank_le_hyp : (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u * polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u) ^ 7 ≤ PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    rw [h_norm_le_hyp_36]
    unfold combinatoricsGraphDef_342
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hm : (max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 0 / u 1))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 3))) ^ 2) ^ 49 <
      PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    have val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 u ≠ 0 := by
      rw [← hu 0]
      exact S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (hs.ne 0)
    have hpp : ∀ i j, pp D S.polynomial_rings_lt_lem_158 u i j = S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u i / u j)) ^ 7 := fun i j => by
      unfold pp
      rw [map_mul, map_mul, map_pow, hu i, hu j, ← pow_two,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 val_fld_4070)]
    have hle : max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 0 / u 1))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 3))) ^ 7 ≤ polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u := by
      unfold polynomial_rings_eq_lem_2
      rw [hpp, hpp]
      rcases le_total (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 0 / u 1))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 3))) with h | h
      · rw [max_eq_right h]
        exact le_max_right _ _
      · rw [max_eq_left h]
        exact le_max_left _ _
    rw [e]
    refine lt_of_le_of_lt (pow_le_pow_left' hle 14) ?_
    by_cases h0 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u = 0
    · rw [h0, zero_pow (by norm_num)]
      exact zero_lt_iff.mpr h_step_hyp_14068
    · have hlt : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u * polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u * polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u :=
        mul_lt_mul_of_pos_right hz (zero_lt_iff.mpr h0)
      have e2 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u ^ 14 = (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u * polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u) ^ 7 := by
        rw [← pow_two, ← pow_mul]
      rw [e2]
      exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) h_log_height_finrank_le_hyp
  have hJ1 : (S.polynomial_rings_lt_lem_158 ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 <
      PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    rw [combinatorics_graph_eq_lem_2994 D S.polynomial_rings_lt_lem_158 S.δ0 u hs.ne hu3 hN] at matrix_eq_zero_lem_168
    rw [e]
    exact matrix_eq_zero_lem_168
  have e0 : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by simp [swap_apply_left]
  have e1 : (u ∘ swap (0 : Fin 4) 1) 1 = u 0 := by simp [swap_apply_right]
  have matrix_linear_eq_lem_9940 : (u ∘ swap (0 : Fin 4) 1) 3 = u 3 := by
    simp [swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
      (show (3 : Fin 4) ≠ 1 by decide)]
  have h_lt_hyp_1466 : (S.polynomial_rings_lt_lem_158 ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D S.δ0 (u 0 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 <
      PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    rw [combinatorics_graph_eq_lem_2994 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ swap 0 1) hs'.ne h_log_le_hyp_782 hN', e0, e1, matrix_linear_eq_lem_9940,
      add_comm (u 1) (u 0)] at hJ'
    rw [e]
    exact hJ'
  have val_fld_2826 : IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ swap 0 1) (combinatoricsGraphDef_90 D S.δ0 q0 (u ∘ swap 0 1) / u 1) :=
    Or.inl ⟨hN', rfl⟩
  have hX := (hnl.2 _ val_fld_2826).1
  rw [combinatorics_graph_eq_lem_3732 S.polynomial_rings_lt_lem_158 _ hs'.ne h_log_le_hyp_782, h_eq_hyp_2588, matrix_linear_eq_lem_9940] at hX
  rw [combinatorics_graph_eq_lem_3732 S.polynomial_rings_lt_lem_158 u hs.ne hu3]
  exact combinatorics_graph_prop_lem_926 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u _ hs.ne hu3 (hs.off 0 1 (by decide)) hsum S.small
    S.matrix_linear_eq_lem_1908 hF h2 (fun g h g' hg hh hg' => (h_step_hyp_28838 g h g' hg hh hg').1) hN.2.2 h_step_hyp_14068 hm hJ1 h_lt_hyp_1466 hX

theorem combinatorics_graph_eq_lem_1688 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (PolynomialRingsNs1206 CoreArithmeticNs3744 : F) (R : Γ)
    (matrix_linear_le_lem_662 : w (u 0) = w (u 1)) (h0 : nu_2 w u PolynomialRingsNs1206 = R) (hs : nu_2 w u (PolynomialRingsNs1206 + CoreArithmeticNs3744) < R) :
    nu_2 w (u ∘ swap 0 1) CoreArithmeticNs3744 = R := by
  have key : ∀ (v : Fin 4 → F) (E : F),
      nu_2 w v E = (w (∏ i, v i) ^ 2 * w E ^ 7 / w (v 0)) ^ 7 := by
    intro v E
    rw [nu_2, map_div₀, map_mul, map_pow, map_pow]
  have hlt : w (PolynomialRingsNs1206 + CoreArithmeticNs3744) < w PolynomialRingsNs1206 := by
    by_contra IsSumExistsPred28
    have hle : w PolynomialRingsNs1206 ≤ w (PolynomialRingsNs1206 + CoreArithmeticNs3744) := not_lt.mp IsSumExistsPred28
    refine absurd hs (not_lt.mpr ?_)
    rw [← h0, key, key, div_eq_mul_inv, div_eq_mul_inv]
    exact pow_le_pow_left' (mul_le_mul_left
      (mul_le_mul_right (pow_le_pow_left' hle 7) _) _) 7
  have hE : w CoreArithmeticNs3744 = w PolynomialRingsNs1206 := by
    have h1 : w (CoreArithmeticNs3744 - -PolynomialRingsNs1206) < w (-PolynomialRingsNs1206) := by
      rw [sub_neg_eq_add, add_comm, w.map_neg]
      exact hlt
    rw [w.map_eq_of_sub_lt h1, w.map_neg]
  have hp : ∏ i, (u ∘ swap 0 1) i = ∏ i, u i := Equiv.prod_comp (swap 0 1) u
  have h_step_hyp_48100 : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by
    rw [Function.comp_apply, swap_apply_left]
  rw [← h0, key, key, hp, h_step_hyp_48100, hE, matrix_linear_le_lem_662]


theorem combinatorics_graph_mem_lem_172 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I)
    (hz : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (h0 : 0 ∈ I) : 1 ∈ I := by
  have hs : CoreArithmeticOneNs D u := hS.2.1
  have hu := combinatorics_graph_eq_lem_3822 D u S.polynomial_rings_lt_lem_158 hs hz (combinatorics_graph_ne_lem_4 hS)
  have hN := combinatorics_graph_prop_lem_1114 D u S.polynomial_rings_lt_lem_158 hs hz hu
  have hS' := combinatorics_graph_prop_lem_594 hS (swap 0 1)
  have hz' : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (u ∘ swap 0 1) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (u ∘ swap 0 1) := by
    rw [combinatorics_graph_eq_lem_4764, combinatorics_graph_eq_lem_5428]
    exact hz
  have hs' : CoreArithmeticOneNs D (u ∘ swap 0 1) := hS'.2.1
  have hu' := combinatorics_graph_eq_lem_3822 D _ S.polynomial_rings_lt_lem_158 hs' hz' (combinatorics_graph_ne_lem_4 hS')
  have hN' := combinatorics_graph_prop_lem_1114 D _ S.polynomial_rings_lt_lem_158 hs' hz' hu'
  have matrix_eq_zero_lem_168 := combinatorics_graph_lt_lem_592 hS hz hu hN
  have hsy := hS.1.2.1 K F D u hs S.polynomial_rings_lt_lem_158 S.δ0 q0 S.small S.matrix_linear_eq_lem_1908 hS.2.2.2.1
  have h_eq_hyp_1778 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ swap 0 1) = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := hsy.2.1 (swap 0 1)
  have hJ' : prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ swap 0 1) ^ 14 < PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    rw [← h_eq_hyp_1778]
    exact combinatorics_graph_lt_lem_592 hS' hz' hu' hN'
  have hP := combinatorics_graph_prop_lem_730 hS hz hu hN matrix_eq_zero_lem_168 hJ'
  have h_step_hyp_4904 : IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ ⇑(1 : Perm (Fin 4))) (combinatoricsGraphDef_90 D S.δ0 q0 u / u 0) :=
    Or.inl ⟨hN, rfl⟩
  have n0 : nu_2 S.polynomial_rings_lt_lem_158 u (combinatoricsGraphDef_90 D S.δ0 q0 u / u 0) = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u :=
    (combinatorics_graph_lt_lem_654 hS 1 _ h_step_hyp_4904).1 (by simpa using h0)
  have val_fld_2826 : IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ ⇑(swap (0 : Fin 4) 1))
      (combinatoricsGraphDef_90 D S.δ0 q0 (u ∘ swap 0 1) / u 1) := Or.inl ⟨hN', rfl⟩
  have n1 := combinatorics_graph_eq_lem_1688 S.polynomial_rings_lt_lem_158 u _ _ _ ((hu 0).trans (hu 1).symm) n0 hP
  by_contra h1
  have := (combinatorics_graph_lt_lem_654 hS (swap 0 1) _ val_fld_2826).2 (by simpa using h1)
  exact (ne_of_lt this) n1


def combinatoricsGraphDef_136 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (u : Fin 4 → F) : Γ :=
  Finset.univ.sup fun k : Fin 4 => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)

theorem combinatorics_graph_eq_lem_1860 {γ γ' : Γ} (h0 : γ ≠ 0) (h_deriv_hyp_28 : γ' ≠ 0) (hl : matrixLinearDef_900 γ = matrixLinearDef_900 γ')
    (ho : IsPolynomialRingsIffPred48 γ = IsPolynomialRingsIffPred48 γ') : γ = γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h_deriv_hyp_28
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem combinatorics_graph_eq_zero_lem_494 {γ γ' : Γ} (h_deriv_hyp_28 : γ' ≠ 0) (hl : matrixLinearDef_900 γ < matrixLinearDef_900 γ') : γ < γ' := by
  by_cases h0 : γ = 0
  · rw [h0]
    exact zero_lt_iff.mpr h_deriv_hyp_28
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h_deriv_hyp_28
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact Prod.Lex.lt_iff.mpr (Or.inl hl)

theorem combinatorics_graph_lt_lem_272 {γ γ' : Γ} (h0 : γ ≠ 0) (h : γ < γ') (ho : IsPolynomialRingsIffPred48 γ = IsPolynomialRingsIffPred48 γ') :
    matrixLinearDef_900 γ < matrixLinearDef_900 γ' := by
  have h_deriv_hyp_28 : γ' ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h_deriv_hyp_28
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  rcases Prod.Lex.lt_iff.mp hxy with h1 | ⟨_, h1⟩
  · exact h1
  · exact absurd ho (ne_of_lt h1)

theorem combinatorics_graph_ne_zero_lem_408 {a b : Γ} (h : a ^ 7 = b ^ 7) : a = b := by
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h

theorem combinatorics_graph_lt_lem_554 {A N a b t : Γ} (hA : A ≠ 0) (hN : N ≠ 0) (hb : b ≠ 0)
    (ht : t < 1) (h : (A * a ^ 7 / N) ^ 7 ≤ t ^ 49 * (A * b ^ 7 / N) ^ 7) : a < b := by
  by_contra hab
  rw [not_lt] at hab
  have hX : (A * b ^ 7 / N) ^ 7 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (mul_ne_zero hA (pow_ne_zero _ hb)) hN)
  have h1 : (A * b ^ 7 / N) ^ 7 ≤ (A * a ^ 7 / N) ^ 7 := by
    gcongr
    exact zero_le
  have h2 : t ^ 49 * (A * b ^ 7 / N) ^ 7 < (A * b ^ 7 / N) ^ 7 := by
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr hX) (pow_lt_one₀ zero_le ht (by norm_num))
  exact lt_irrefl _ (lt_of_le_of_lt h1 (lt_of_le_of_lt h h2))

theorem prod_lt_lem_14 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I)
    (σ : Perm (Fin 4)) (E : F) (hE : IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ σ) E) (hk : σ 0 ∈ I) :
    (∀ d, IsPolynomialRingsIffPred48 (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
      ∃ c : K, S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
        S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) := by
  have hA := combinatorics_graph_prop_lem_594 hS σ
  have hB := (combinatorics_graph_lt_lem_654 hS σ E hE).1 hk
  obtain ⟨hL, hs, hb, core_arithmetic_eq_zero_lem_46, hf, hT, -, -⟩ := hS
  have h_step_hyp_36098 : CoreArithmeticOneNs D (u ∘ σ) := hA.2.1
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have h_step_hyp_22306 := hL.2.1 K F D u hs S.polynomial_rings_lt_lem_158 S.δ0 q0 h2 S.matrix_linear_eq_lem_1908 core_arithmetic_eq_zero_lem_46
  have h_step_hyp_14068 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u ≠ 0 := h_step_hyp_22306.1
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ ρ : Perm (Fin 4), ∏ i, (u ∘ ρ) i = ∏ i, u i := fun ρ => Equiv.prod_comp ρ u
  set f := (∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) with h_step_hyp_3754
  have hBf : S.polynomial_rings_lt_lem_158 f ^ 7 = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    rw [← hB]
    unfold nu_2
    rw [mvpoly_poly_tot_deg_le_lem_206]
    rfl
  have h_ne_zero_hyp_494 : S.polynomial_rings_lt_lem_158 f ≠ 0 := fun h => h_step_hyp_14068 (by rw [← hBf, h, zero_pow (by norm_num)])
  have hu : ∀ i, u i ≠ 0 := hs.ne
  have h_nat_deg_ne_zero_hyp_8 : E ≠ 0 := by
    rintro rfl
    exact h_ne_zero_hyp_494 (by simp [f])
  have key : ∀ d, S.w d f = S.polynomial_rings_lt_lem_158 f := by
    intro d
    have core_arithmetic_eq_lem_15176 := (hT.2 (σ 0) d).1 hk
    have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        IsCombinatoricsGraphLtPred2 D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := by
      by_contra coeff_ne_zero_of_val_lem
      unfold matrixDef_726 at core_arithmetic_eq_lem_15176
      rw [dif_neg coeff_ne_zero_of_val_lem] at core_arithmetic_eq_lem_15176
      exact h_step_hyp_14068 core_arithmetic_eq_lem_15176.symm
    unfold matrixDef_726 at core_arithmetic_eq_lem_15176
    rw [dif_pos hex] at core_arithmetic_eq_lem_15176
    obtain ⟨hc0, h_step_hyp_39136⟩ := hex.choose_spec
    set π := hex.choose.1 with hπ
    set E' := hex.choose.2 with h_exp_le_hyp_114
    have hv' : S.w d ((∏ i, u i) ^ 2 * E' ^ 7 / u (σ 0)) ^ 7 = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
      rw [← core_arithmetic_eq_lem_15176]
      unfold nu_2
      rw [mvpoly_poly_tot_deg_le_lem_206, Function.comp_apply, hc0]
    have hρ : (σ⁻¹ * π) 0 = 0 := by
      simp [Perm.mul_apply, hc0]
    have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * π) = u ∘ π := by
      ext i
      simp
    have h_step_hyp_52054 := hL.2.2.2.2.1 K F D (u ∘ σ) h_step_hyp_36098 S q0 q hb core_arithmetic_eq_zero_lem_46 hf d (σ⁻¹ * π) E E' hρ hE
      (by rw [hcomp]; exact h_step_hyp_39136)
    rw [h_step_hyp_22306.2.1 σ, ← hBf] at h_step_hyp_52054
    unfold nu_2 at h_step_hyp_52054
    rw [mvpoly_poly_tot_deg_le_lem_206, Function.comp_apply] at h_step_hyp_52054
    have h_zmod_eq_hyp_14 : S.w d E' = S.w d E := by
      by_cases h_step_hyp_336 : E = E'
      · rw [h_step_hyp_336]
      have h_eq_hyp_2556 : S.polynomial_rings_lt_lem_158 (E - E') < S.polynomial_rings_lt_lem_158 E := by
        refine combinatorics_graph_lt_lem_554 (A := S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2)) (N := S.polynomial_rings_lt_lem_158 (u (σ 0)))
          (t := S.polynomial_rings_lt_lem_158 2) ?_ ?_ ?_ h2 ?_
        · exact (S.polynomial_rings_lt_lem_158.ne_zero_iff).mpr (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr
            fun i _ => hu i))
        · exact (S.polynomial_rings_lt_lem_158.ne_zero_iff).mpr (hu _)
        · exact (S.polynomial_rings_lt_lem_158.ne_zero_iff).mpr h_nat_deg_ne_zero_hyp_8
        · simpa only [f, map_div₀, map_mul, map_pow] using h_step_hyp_52054
      have hl : matrixLinearDef_900 (S.w d (E - E')) < matrixLinearDef_900 (S.w d E) := by
        rw [S.size, S.size]
        exact combinatorics_graph_lt_lem_272 ((S.polynomial_rings_lt_lem_158.ne_zero_iff).mpr (sub_ne_zero.mpr h_step_hyp_336)) h_eq_hyp_2556
          (by rw [S.prop_fld_810, S.prop_fld_810])
      have hlt := combinatorics_graph_eq_zero_lem_494 ((S.w d).ne_zero_iff.mpr h_nat_deg_ne_zero_hyp_8) hl
      exact Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
    have h1 : S.w d f = S.w d ((∏ i, u i) ^ 2 * E' ^ 7 / u (σ 0)) := by
      simp only [f, map_div₀, map_mul, map_pow, h_zmod_eq_hyp_14]
    rw [h1]
    exact combinatorics_graph_ne_zero_lem_408 (hv'.trans hBf.symm)
  have matrix_linear_eq_lem_1488 : ∀ d, IsPolynomialRingsIffPred48 (S.w d f) = 0 := fun d => by rw [key d, S.prop_fld_810]
  refine ⟨matrix_linear_eq_lem_1488, ?_⟩
  obtain ⟨ρ, hρ⟩ := S.scale f
  have h_lt_hyp_894 : algebraMap K F ρ ≠ 0 := fun h => h_ne_zero_hyp_494 (by rw [hρ, h, map_zero])
  have hg : ∀ d, S.w d (f / algebraMap K F ρ) ≤ 1 := by
    intro d
    have hd : S.w d (algebraMap K F ρ) = S.w d f := by
      rw [key d]
      refine combinatorics_graph_eq_lem_1860 ((S.w d).ne_zero_iff.mpr h_lt_hyp_894) h_ne_zero_hyp_494 ?_ ?_
      · rw [S.size, hρ]
      · rw [S.const, S.prop_fld_810]
    rw [map_div₀, hd, div_self (by rw [key d]; exact h_ne_zero_hyp_494)]
  obtain ⟨c, hc⟩ := S.regular _ hg
  refine ⟨ρ * c, ?_⟩
  have he : f - algebraMap K F (ρ * c) =
      algebraMap K F ρ * (f / algebraMap K F ρ - algebraMap K F c) := by
    rw [map_mul]
    field_simp
  rw [he, map_mul, ← hρ]
  have := mul_lt_mul_of_pos_left hc (zero_lt_iff.mpr h_ne_zero_hyp_494)
  simpa using this

theorem combinatorics_graph_le_lem_464 {γ γ' : Γ} (h0 : γ ≠ 0) (h : γ ≤ γ') (hl : matrixLinearDef_900 γ = matrixLinearDef_900 γ') :
    IsPolynomialRingsIffPred48 γ' ≤ IsPolynomialRingsIffPred48 γ := by
  have h_deriv_hyp_28 : γ' ≠ 0 := fun e => h0 (le_zero_iff.mp (e ▸ h))
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h_deriv_hyp_28
  have hx : x ≤ y := WithZero.coe_le_coe.mp h
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := hx
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨_, h⟩
  · exact absurd hl (ne_of_lt h)
  · exact neg_le_neg h

theorem combinatorics_graph_exists_lem_264 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (d : S.Dir) :
    ∃ a, norm_le_lem (S.w d) u = S.w d (u a) ∧ norm_le_lem S.polynomial_rings_lt_lem_158 u = S.polynomial_rings_lt_lem_158 (u a) := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.w d (u k))
  refine ⟨a, ha, le_antisymm (Finset.sup_le fun k _ => ?_)
    (Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (u k)) (Finset.mem_univ a))⟩
  have hk : u k / u a ≠ 0 := div_ne_zero (hu k) (hu a)
  have h1 : S.w d (u k / u a) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr (hu a))), ← ha]
    exact Finset.le_sup (f := fun k => S.w d (u k)) (Finset.mem_univ k)
  have h2 := abs_ne_zero_lem_18 ((S.w d).ne_zero_iff.mpr hk) h1
  rw [S.size] at h2
  have h3 := abs_ne_zero_lem_118 (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr hk) h2 (S.prop_fld_810 _)
  rwa [map_div₀, div_le_one₀ (zero_lt_iff.mpr (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (hu a)))] at h3

theorem combinatorics_graph_le_lem_2216 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I)
    (i j : Fin 4) (h : pp D S.polynomial_rings_lt_lem_158 u i j = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (d : S.Dir) :
    0 ≤ IsPolynomialRingsIffPred48 (pp D (S.w d) u i j) := by
  have hs : CoreArithmeticOneNs D u := hS.2.1
  have hE : tensor_liouville_eq_lem D (S.w d) u ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u := hS.2.2.2.2.2.2.2 d
  have hle : pp D (S.w d) u i j ≤ pp D S.polynomial_rings_lt_lem_158 u i j := by
    rw [h]
    exact le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ (i, j))) hE
  obtain ⟨a, ha, ha0⟩ := combinatorics_graph_exists_lem_264 S u hs.ne d
  have e1 : pp D (S.w d) u i j = S.w d (u i * u j * artinGaloisDef_26 D (u i / u j) ^ 7 / u a ^ 2) := by
    rw [pp, ha, map_div₀, map_pow (S.w d) (u a)]
  have e0 : pp D S.polynomial_rings_lt_lem_158 u i j = S.polynomial_rings_lt_lem_158 (u i * u j * artinGaloisDef_26 D (u i / u j) ^ 7 / u a ^ 2) := by
    rw [pp, ha0, map_div₀, map_pow S.polynomial_rings_lt_lem_158 (u a)]
  by_cases hz : pp D (S.w d) u i j = 0
  · rw [hz]
    simp [IsPolynomialRingsIffPred48]
  · have := combinatorics_graph_le_lem_464 hz hle (by rw [e1, e0, S.size])
    rwa [e0, S.prop_fld_810] at this

theorem combinatorics_graph_le_lem_2534 {N a t M R x : Γ} (hN : N ≠ 0) (hx : x ≤ t * (N * M) ^ 2)
    (hM : a * M ^ 7 / N ≤ R) :
    ((N * N * a * N) ^ 2 * (x / (N * N ^ 2)) ^ 7 / N) ^ 7 ≤ t ^ 49 * R ^ 14 := by
  have e : ((N * N * a * N) ^ 2 * (t * (N * M) ^ 2 / (N * N ^ 2)) ^ 7 / N) ^ 7 =
      t ^ 49 * (a * M ^ 7 / N) ^ 14 := by
    field_simp
  refine le_trans ?_ (le_trans e.le (mul_le_mul_right (pow_le_pow_left' hM 14) _))
  simp only [div_eq_mul_inv]
  exact pow_le_pow_left' (mul_le_mul_left (mul_le_mul_right
    (pow_le_pow_left' (mul_le_mul_left hx _) 7) _) _) 7

theorem combinatorics_graph_le_lem_566 {N a R x y : Γ} (hx : a * x ^ 7 / N ≤ R) (hy : a * y ^ 7 / N ≤ R) :
    a * max x y ^ 7 / N ≤ R := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem combinatorics_graph_eq_lem_938 (f : Fin 4 → Fin 4 → Γ) (hf : ∀ i j, f i j = f j i) (τ : Perm (Fin 4)) :
    ∃ j : Fin 3, max (f (τ 0) (τ 1)) (f (τ 2) (τ 3)) =
      max (f (swap 1 j.succ 0) (swap 1 j.succ 1)) (f (swap 1 j.succ 2) (swap 1 j.succ 3)) := by
  have key : ∀ a b c d : Fin 4, [a, b, c, d].Nodup → ∃ j : Fin 3,
      (s(a, b) = s(swap 1 j.succ 0, swap 1 j.succ 1) ∧
        s(c, d) = s(swap 1 j.succ 2, swap 1 j.succ 3)) ∨
      (s(c, d) = s(swap 1 j.succ 0, swap 1 j.succ 1) ∧
        s(a, b) = s(swap 1 j.succ 2, swap 1 j.succ 3)) := by
    decide
  have hs : ∀ a b c d : Fin 4, s(a, b) = s(c, d) → f a b = f c d := by
    intro a b c d h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hf _ _
  have hn : [τ 0, τ 1, τ 2, τ 3].Nodup :=
    List.Nodup.map τ.injective (show [(0 : Fin 4), 1, 2, 3].Nodup by decide)
  obtain ⟨j, h | h⟩ := key (τ 0) (τ 1) (τ 2) (τ 3) hn
  · exact ⟨j, by rw [hs _ _ _ _ h.1, hs _ _ _ _ h.2]⟩
  · exact ⟨j, by rw [hs _ _ _ _ h.1, hs _ _ _ _ h.2, max_comm]⟩

theorem combinatorics_graph_prop_lem_152 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (h : IsCombinatoricsGraphExistsPred20 D w (u ∘ σ)) :
    IsCombinatoricsGraphExistsPred20 D w u := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := combinatorics_graph_eq_lem_938 (pp D w u) (combinatorics_graph_eq_lem_2536 D w u) (σ * swap 1 i.succ)
  refine ⟨j, ?_⟩
  have e1 : coreArithmeticDef_2112 i (u ∘ σ) = u ∘ ⇑(σ * swap 1 i.succ) := rfl
  have e2 : coreArithmeticDef_2112 j u = u ∘ ⇑(swap 1 j.succ) := rfl
  rw [e1, combinatorics_graph_eq_lem_5428, polynomial_rings_eq_lem_2, combinatorics_graph_eq_lem_1282, combinatorics_graph_eq_lem_1282, hj] at hi
  rw [e2, polynomial_rings_eq_lem_2, combinatorics_graph_eq_lem_1282, combinatorics_graph_eq_lem_1282]
  exact hi

theorem combinatorics_graph_prop_lem_120 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : ∀ i, v i ≠ 0)
    (h0 : w (v 0) = norm_le_lem w v) (h1 : w (v 1) = norm_le_lem w v) (h3 : w (v 3) = norm_le_lem w v)
    (hk : w (v 1 ^ 2 * complexAnalyticDef_2 D δ q v + v 0 ^ 2 * complexAnalyticDef_2 D δ q (v ∘ swap 0 1) -
        v 0 * v 1 * artinGaloisDef_26 D (v 2 / v 3) * artinGaloisDef_1432 D v) ≤
      w 2 * max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
        (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * artinGaloisDef_26 D (v 2 / v 3))) ^ 2) :
    w ((∏ i, v i) ^ 2 * (complexAnalyticDef_2 D δ q v / v 0 + v 0 * complexAnalyticDef_2 D δ q (v ∘ swap 0 1) / v 1 ^ 2 -
      artinGaloisDef_26 D (v 2 / v 3) * artinGaloisDef_1432 D v / v 1) ^ 7 / v 0) ^ 7 ≤
      w 2 ^ 49 * max (tensor_liouville_eq_lem D w v) (combinatoricsGraphDef_136 D w δ v) ^ 14 := by
  have hN : norm_le_lem w v ≠ 0 := h0 ▸ w.ne_zero_iff.mpr (core_arithmetic_eq_lem_15176 0)
  have ha : w (v 2) ≤ norm_le_lem w v := Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ 2)
  have hP : w (∏ i, v i) = norm_le_lem w v * norm_le_lem w v * w (v 2) * norm_le_lem w v := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h0, h1, h3]
  have hpp : ∀ i j, pp D w v i j ≤ max (tensor_liouville_eq_lem D w v) (combinatoricsGraphDef_136 D w δ v) := fun i j =>
    le_max_of_le_left (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
      (Finset.mem_univ (i, j)))
  have hjk : ∀ k, det_deriv_eq_lem_6 D w δ (v ∘ swap 0 k) ≤ max (tensor_liouville_eq_lem D w v) (combinatoricsGraphDef_136 D w δ v) := fun k =>
    le_max_of_le_right (Finset.le_sup (f := fun k : Fin 4 => det_deriv_eq_lem_6 D w δ (v ∘ Equiv.swap 0 k))
      (Finset.mem_univ k))
  have hom : ∀ i, w (v 2) ≤ w (v i) →
      w (v 2) * w (artinGaloisDef_26 D (v i / v 3)) ^ 7 / norm_le_lem w v ≤ max (tensor_liouville_eq_lem D w v) (combinatoricsGraphDef_136 D w δ v) := by
    intro i hi
    refine le_trans ?_ (hpp i 3)
    have e : pp D w v i 3 = w (v i) * w (artinGaloisDef_26 D (v i / v 3)) ^ 7 / norm_le_lem w v := by
      rw [pp, map_mul, map_mul, map_pow, h3]
      field_simp
    rw [e, div_eq_mul_inv _ (norm_le_lem w v), div_eq_mul_inv _ (norm_le_lem w v)]
    exact mul_le_mul_left (mul_le_mul_left hi _) _
  have h_step_hyp_38906 : ∀ (k : Fin 4) (g : F), (v ∘ swap 0 k) 1 = g → (v ∘ swap 0 k) 2 = v 2 →
      (v ∘ swap 0 k) 3 = v 3 → w (v 2) * w (combinatoricsGraphDef_306 D δ (g / v 3) (v 2 / v 3)) ^ 7 / norm_le_lem w v ≤
        max (tensor_liouville_eq_lem D w v) (combinatoricsGraphDef_136 D w δ v) := by
    intro k g e1 e2 matrix_linear_eq_lem_9940
    refine le_trans (le_of_eq ?_) (hjk k)
    have hp : ∏ i, (v ∘ swap 0 k) i = ∏ i, v i := Equiv.prod_comp (swap 0 k) v
    rw [det_deriv_eq_lem_6, combinatorics_graph_eq_lem_4110, hp, e1, e2, matrix_linear_eq_lem_9940, map_mul, map_pow, hP]
    field_simp
  have artin_galois_eq_lem_252 := hom 0 (h0 ▸ ha)
  have matrix_linear_le_lem_2040 := hom 1 (h1 ▸ ha)
  have polynomial_rings_le_lem_1078 := hom 2 le_rfl
  have mvpolyPolyDef_950 := h_step_hyp_38906 0 (v 1) rfl rfl rfl
  have ideal_zmod_eventually_lem := h_step_hyp_38906 1 (v 0) rfl rfl rfl
  have hM := combinatorics_graph_le_lem_566 (combinatorics_graph_le_lem_566 (combinatorics_graph_le_lem_566 mvpolyPolyDef_950 (combinatorics_graph_le_lem_566 matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078))
    (combinatorics_graph_le_lem_566 ideal_zmod_eventually_lem (combinatorics_graph_le_lem_566 artin_galois_eq_lem_252 polynomial_rings_le_lem_1078))) polynomial_rings_le_lem_1078
  rw [map_mul, h0, h1, h3, ← mul_max, ← mul_max] at hk
  have e : complexAnalyticDef_2 D δ q v / v 0 + v 0 * complexAnalyticDef_2 D δ q (v ∘ swap 0 1) / v 1 ^ 2 -
      artinGaloisDef_26 D (v 2 / v 3) * artinGaloisDef_1432 D v / v 1 =
      (v 1 ^ 2 * complexAnalyticDef_2 D δ q v + v 0 ^ 2 * complexAnalyticDef_2 D δ q (v ∘ swap 0 1) -
        v 0 * v 1 * artinGaloisDef_26 D (v 2 / v 3) * artinGaloisDef_1432 D v) / (v 0 * v 1 ^ 2) := by
    have := core_arithmetic_eq_lem_15176 0
    have := core_arithmetic_eq_lem_15176 1
    field_simp
  rw [e, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_pow, hP, h0, h1]
  exact combinatorics_graph_le_lem_2534 hN hk hM

theorem prod_prop_lem_38 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I)
    (hz : ¬ IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u) (σ : Perm (Fin 4))
    (h0 : S.polynomial_rings_lt_lem_158 (u (σ 0)) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (h1 : S.polynomial_rings_lt_lem_158 (u (σ 1)) = norm_le_lem S.polynomial_rings_lt_lem_158 u)
    (h3 : S.polynomial_rings_lt_lem_158 (u (σ 3)) = norm_le_lem S.polynomial_rings_lt_lem_158 u) :
    S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * (complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / u (σ 0) +
      u (σ 0) * complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
      artinGaloisDef_26 D (u (σ 2) / u (σ 3)) * artinGaloisDef_1432 D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
      S.polynomial_rings_lt_lem_158 2 ^ 49 * PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
  have hs : CoreArithmeticOneNs D u := hS.2.1
  have hs' : CoreArithmeticOneNs D (u ∘ σ) := by
    obtain ⟨i, j, hij⟩ := hs.core_arithmetic_exists_lem_1016
    exact ⟨(Equiv.sum_comp σ u).trans hs.eq, fun i => hs.ne _,
      fun i j h => hs.off _ _ (σ.injective.ne h), σ.symm i, σ.symm j, by simpa using hij⟩
  have hN := (combinatorics_graph_eq_lem_4110 S.polynomial_rings_lt_lem_158 u σ).symm
  have hsy := hS.1.2.1 K F D u hs S.polynomial_rings_lt_lem_158 S.δ0 q0 S.small S.matrix_linear_eq_lem_1908 hS.2.2.2.1
  have h_eq_hyp_322 : SchemesCurvesNs38 := hS.1.1.2.2.1
  have hk := (h_eq_hyp_322 K F D (u ∘ σ) hs' S.polynomial_rings_lt_lem_158 S.δ0 q0 S.small S.matrix_linear_eq_lem_1908 hS.2.2.2.1 (h3.trans hN)).2
  have hb := combinatorics_graph_prop_lem_120 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ σ) hs'.ne (h0.trans hN) (h1.trans hN)
    (h3.trans hN) hk
  have hR : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u =
      max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (u ∘ σ)) (combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ σ)) ^ 14 := by
    rw [← hsy.2.1 σ, PolynomialRingsNs1248, dite_eq_right fun h => hz (combinatorics_graph_prop_lem_152 D S.polynomial_rings_lt_lem_158 u σ h)]
    rfl
  have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
  rw [hR, ← hp]
  exact hb

def IsCombinatoricsGraphPropPred16 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : CoreArithmeticNs212 2 K F D) (q0 : F → F) (I : Set (Fin 4)) : Prop :=
  ¬ IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u ∧
  (∀ (σ : Perm (Fin 4)) E, IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ σ) E →
    (σ 0 ∈ I → nu_2 S.polynomial_rings_lt_lem_158 (u ∘ σ) E = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u) ∧
      (σ 0 ∉ I → nu_2 S.polynomial_rings_lt_lem_158 (u ∘ σ) E < PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u)) ∧
  (∀ (σ : Perm (Fin 4)) E, IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ σ) E → σ 0 ∈ I →
    (∀ d, IsPolynomialRingsIffPred48 (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
      ∃ c : K, S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
        S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) ∧
  (∀ i j, pp D S.polynomial_rings_lt_lem_158 u i j = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u → ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (pp D (S.w d) u i j)) ∧
  (∀ σ : Perm (Fin 4), S.polynomial_rings_lt_lem_158 (u (σ 0)) = norm_le_lem S.polynomial_rings_lt_lem_158 u → S.polynomial_rings_lt_lem_158 (u (σ 1)) = norm_le_lem S.polynomial_rings_lt_lem_158 u →
    S.polynomial_rings_lt_lem_158 (u (σ 3)) = norm_le_lem S.polynomial_rings_lt_lem_158 u →
    S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * (complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / u (σ 0) +
      u (σ 0) * complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
      artinGaloisDef_26 D (u (σ 2) / u (σ 3)) * artinGaloisDef_1432 D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
      S.polynomial_rings_lt_lem_158 2 ^ 49 * PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u) ∧
  combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u

structure Choice {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : CoreArithmeticNs212 2 K F D) (q0 : F → F) (I : Set (Fin 4)) where
  σ : Fin 4 → Perm (Fin 4)
  E : Fin 4 → F
  c : Fin 4 → K
  fix : ∀ k, σ k 0 = k
  prop_fld_2022 : ∀ k, IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ σ k) (E k)
  IsAbelianHeightsLePred24 : ∀ k ∈ I, S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * E k ^ 7 / u k - algebraMap K F (c k)) <
    S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * E k ^ 7 / u k)

def submodule_eq_lem_242 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) : Γ :=
  tensor_liouville_eq_lem D w u ^ 4 * norm_le_lem w u ^ 16
theorem combinatorics_graph_nonempty_lem_18 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I)
    (hM : IsCombinatoricsGraphPropPred16 u S q0 I) : Nonempty (Choice u S q0 I) := by
  have hN := (hS.1.2.2.2.1 K F D u hS.2.1 S.polynomial_rings_lt_lem_158 S.δ0 q0 S.small S.matrix_linear_eq_lem_1908 hS.2.2.2.1).1
  choose σ E hfix h_eq_hyp_2426 using hN
  have hc : ∀ k, ∃ c : K, k ∈ I →
      S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * E k ^ 7 / u k - algebraMap K F c) <
        S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * E k ^ 7 / u k) := by
    intro k
    by_cases hk : k ∈ I
    · obtain ⟨c, hc⟩ := (hM.2.2.1 (σ k) (E k) (h_eq_hyp_2426 k) (by rw [hfix k]; exact hk)).2
      rw [hfix k] at hc
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose c hc using hc
  exact ⟨⟨σ, E, c, hfix, h_eq_hyp_2426, hc⟩⟩

def IsCombinatoricsGraphLePred22 {F : Type} [Field F] (W : Valuation F Γ) (c T : Γ) (x : F) : Prop :=
  W x ^ 7 * c ≤ T

theorem combinatorics_graph_prop_lem_894 {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : IsCombinatoricsGraphLePred22 W c T x) (hy : IsCombinatoricsGraphLePred22 W c T y) :
    IsCombinatoricsGraphLePred22 W c T (x + y) := by
  unfold IsCombinatoricsGraphLePred22 at *
  rcases le_total (W x) (W y) with h | h
  · exact le_trans (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le h le_rfl)) 7) le_rfl) hy
  · exact le_trans (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le le_rfl h)) 7) le_rfl) hx

theorem combinatorics_graph_prop_lem_242 {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x : F}
    (hx : IsCombinatoricsGraphLePred22 W c T x) : IsCombinatoricsGraphLePred22 W c T (-x) := by
  unfold IsCombinatoricsGraphLePred22 at *
  rwa [Valuation.map_neg]

theorem combinatorics_graph_prop_lem_1280 {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : IsCombinatoricsGraphLePred22 W c T x) (hy : IsCombinatoricsGraphLePred22 W c T y) :
    IsCombinatoricsGraphLePred22 W c T (x - y) := by
  rw [sub_eq_add_neg]
  exact combinatorics_graph_prop_lem_894 hx (combinatorics_graph_prop_lem_242 hy)

theorem combinatorics_graph_lt_lem_520 {F : Type} [Field F] {W : Valuation F Γ} {c t T : Γ} {x : F}
    (ht : t < 1) (hT : T ≠ 0) (h : IsCombinatoricsGraphLePred22 W c (t ^ 7 * T) x) : W x ^ 7 * c < T :=
  lt_of_le_of_lt h (mul_lt_of_lt_one_left (zero_lt_iff.mpr hT)
    (pow_lt_one₀ zero_le ht (by norm_num)))

theorem combinatorics_graph_lt_lem_414 {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : W x ^ 7 * c < T) (hy : W y ^ 7 * c < T) : W (x + y) ^ 7 * c < T := by
  rcases le_total (W x) (W y) with h | h
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le h le_rfl)) 7) le_rfl) hy
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le le_rfl h)) 7) le_rfl) hx

theorem combinatorics_graph_lt_lem_768 {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : W x ^ 7 * c < T) (hy : W y ^ 7 * c < T) : W (x - y) ^ 7 * c < T := by
  rw [sub_eq_add_neg]
  exact combinatorics_graph_lt_lem_414 hx (by rwa [Valuation.map_neg])

theorem combinatorics_graph_prop_lem_748 {F : Type} [Field F] (W : Valuation F Γ) {P Z h_exists_hyp_138 ul : F} {N t e : Γ}
    (hN : N ≠ 0) (h_le_hyp_7606 : W h_exists_hyp_138 = N) (hul : W ul ≤ N)
    (h : W (P ^ 2 * Z ^ 7 / h_exists_hyp_138) ^ 7 ≤ t ^ 49 * e ^ 14) :
    IsCombinatoricsGraphLePred22 W (W P ^ 2) (t ^ 7 * (e ^ 2 * N ^ 8)) (ul * Z) := by
  have h1 : W P ^ 2 * W Z ^ 7 / N ≤ t ^ 7 * e ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) zero_le ?_
    have h_eq_hyp_5750 : (t ^ 7 * e ^ 2) ^ 7 = t ^ 49 * e ^ 14 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [h_eq_hyp_5750]
    rwa [map_div₀, map_mul, map_pow, map_pow, h_le_hyp_7606] at h
  have h2 : W P ^ 2 * W Z ^ 7 ≤ t ^ 7 * e ^ 2 * N :=
    (div_le_iff₀ (zero_lt_iff.mpr hN)).mp h1
  unfold IsCombinatoricsGraphLePred22
  calc W (ul * Z) ^ 7 * W P ^ 2 = W ul ^ 7 * (W P ^ 2 * W Z ^ 7) := by
        rw [map_mul, mul_pow, mul_assoc, mul_comm (W Z ^ 7)]
    _ ≤ N ^ 7 * (t ^ 7 * e ^ 2 * N) :=
        mul_le_mul' (pow_le_pow_left₀ zero_le hul 7) h2
    _ = t ^ 7 * (e ^ 2 * N ^ 8) := by rw [pow_succ N 7]; ac_rfl

theorem combinatorics_graph_lt_lem_440 {F : Type} [Field F] (W : Valuation F Γ) {P Z h_exists_hyp_138 ul : F} {N e : Γ}
    (hN : N ≠ 0) (he : e ≠ 0) (h_le_hyp_7606 : W h_exists_hyp_138 = N) (hul : W ul < N)
    (h : W (P ^ 2 * Z ^ 7 / h_exists_hyp_138) ^ 7 ≤ e ^ 14) :
    W (ul * Z) ^ 7 * W P ^ 2 < e ^ 2 * N ^ 8 := by
  have h1 : W P ^ 2 * W Z ^ 7 / N ≤ e ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) zero_le ?_
    rw [← pow_mul]
    rwa [map_div₀, map_mul, map_pow, map_pow, h_le_hyp_7606] at h
  have h2 : W P ^ 2 * W Z ^ 7 ≤ e ^ 2 * N := (div_le_iff₀ (zero_lt_iff.mpr hN)).mp h1
  calc W (ul * Z) ^ 7 * W P ^ 2 = W ul ^ 7 * (W P ^ 2 * W Z ^ 7) := by
        rw [map_mul, mul_pow, mul_assoc, mul_comm (W Z ^ 7)]
    _ ≤ W ul ^ 7 * (e ^ 2 * N) := mul_le_mul' le_rfl h2
    _ < N ^ 7 * (e ^ 2 * N) := mul_lt_mul_of_pos_right
        (pow_lt_pow_left₀ hul zero_le (by norm_num))
        (zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ he) hN))
    _ = e ^ 2 * N ^ 8 := by rw [pow_succ N 7]; ac_rfl

theorem combinatorics_graph_le_lem_3004 {t e N PolynomialRingsNs922 a b matrixLinearDef_96 ub : Γ} (ha : matrixLinearDef_96 * a ^ 7 ≤ e * N)
    (hb : ub * b ^ 7 ≤ e * N) (hPa : PolynomialRingsNs922 ≤ N ^ 3 * matrixLinearDef_96) (hPb : PolynomialRingsNs922 ≤ N ^ 3 * ub) :
    (t * a * b) ^ 7 * PolynomialRingsNs922 ^ 2 ≤ t ^ 7 * (e ^ 2 * N ^ 8) := by
  calc (t * a * b) ^ 7 * PolynomialRingsNs922 ^ 2 = t ^ 7 * (a ^ 7 * b ^ 7 * (PolynomialRingsNs922 * PolynomialRingsNs922)) := by
        rw [mul_pow, mul_pow, pow_two]; ac_rfl
    _ ≤ t ^ 7 * (a ^ 7 * b ^ 7 * (N ^ 3 * matrixLinearDef_96 * (N ^ 3 * ub))) := by gcongr
    _ = t ^ 7 * (N ^ 3 * N ^ 3 * ((matrixLinearDef_96 * a ^ 7) * (ub * b ^ 7))) := by ac_rfl
    _ ≤ t ^ 7 * (N ^ 3 * N ^ 3 * ((e * N) * (e * N))) := by gcongr
    _ = t ^ 7 * (e ^ 2 * N ^ 8) := by
        rw [pow_two, show N ^ 8 = N ^ 3 * N ^ 3 * N * N by
          rw [← pow_add, ← pow_succ, ← pow_succ]]
        ac_rfl

theorem combinatorics_graph_eq_lem_3158 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    artinGaloisDef_26 D (x / y) = artinGaloisDef_26 D x - artinGaloisDef_26 D y := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem combinatorics_graph_le_lem_2632 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (W : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a : Fin 4)
    (ha : W (u a) = norm_le_lem W u) :
    ∃ A : Fin 4 → F, (∀ i j, artinGaloisDef_26 D (u i / u j) = A i - A j) ∧
      ∀ i, W (u i) * W (A i) ^ 7 ≤ tensor_liouville_eq_lem D W u * norm_le_lem W u := by
  refine ⟨fun i => artinGaloisDef_26 D (u i / u a), fun i j => ?_, fun i => ?_⟩
  · simp only [combinatorics_graph_eq_lem_3158 D (hu _) (hu _)]
    ring
  · have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D W u c.1 c.2)
      (Finset.mem_univ (i, a))
    change pp D W u i a ≤ tensor_liouville_eq_lem D W u at h
    have hN : norm_le_lem W u ≠ 0 := ha ▸ W.ne_zero_iff.mpr (hu a)
    rw [Arithmetic2.LevelSeven.pp, map_mul, map_mul, map_pow, ha,
      div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))] at h
    have h' : (W (u i) * W (artinGaloisDef_26 D (u i / u a)) ^ 7) * norm_le_lem W u ≤
        (tensor_liouville_eq_lem D W u * norm_le_lem W u) * norm_le_lem W u := by
      calc _ = W (u i) * norm_le_lem W u * W (artinGaloisDef_26 D (u i / u a)) ^ 7 := by ac_rfl
        _ ≤ tensor_liouville_eq_lem D W u * norm_le_lem W u ^ 2 := h
        _ = _ := by rw [pow_two]; ac_rfl
    exact le_of_mul_le_mul_right h' (zero_lt_iff.mpr hN)

theorem prod_le_lem_46 {F : Type} [Field F] (W : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    W (∏ k, u k) ≤ norm_le_lem W u ^ 3 * W (u i) := by
  have hle : ∀ k, W (u k) ≤ norm_le_lem W u := fun k =>
    Finset.le_sup (f := fun k => W (u k)) (Finset.mem_univ k)
  rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i), map_mul, map_prod, mul_comm]
  refine mul_le_mul' ?_ le_rfl
  calc _ ≤ norm_le_lem W u ^ (Finset.univ.erase i).card :=
        Finset.prod_le_pow_card _ _ _ fun k _ => hle k
    _ = _ := by rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; simp

theorem combinatorics_graph_eq_lem_3414 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {I : Set (Fin 4)}
    (hM : IsCombinatoricsGraphPropPred16 u S q0 I) : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 14 := by
  rw [Arithmetic2.LevelSeven.PolynomialRingsNs1248, dite_eq_right_iff.mpr fun h => absurd h hM.1]
  exact congrArg (· ^ 14) (max_eq_left hM.2.2.2.2.2)

theorem combinatorics_graph_not_lem_82 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {u : Fin 4 → F} (hz : ¬ IsCombinatoricsGraphExistsPred20 D w u)
    (σ : Perm (Fin 4)) (i : Fin 3) : ¬ MatrixLinearExpansionNs D w (coreArithmeticDef_2112 i (u ∘ σ)) := by
  intro hN
  apply hz
  apply combinatorics_graph_prop_lem_152 D w u (σ * swap 1 i.succ)
  refine ⟨0, ?_⟩
  have e : coreArithmeticDef_2112 0 (u ∘ ⇑(σ * swap 1 i.succ)) = coreArithmeticDef_2112 i (u ∘ σ) := by
    funext j
    simp [coreArithmeticDef_2112]
  rw [e, combinatorics_graph_eq_lem_5428]
  have h := hN.1
  rwa [show coreArithmeticDef_2112 i (u ∘ σ) = u ∘ ⇑(σ * swap 1 i.succ) from rfl, combinatorics_graph_eq_lem_5428] at h

theorem prod_le_lem_60 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I)
    (hz : ¬ IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u) (C : Choice u S q0 I) (σ : Perm (Fin 4)) (k : Fin 4)
    (hk : σ 0 = k) (hb : S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u) :
    S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * (C.E k - complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / u k) ^ 7 / u k) ^ 7 ≤
      S.polynomial_rings_lt_lem_158 2 ^ 49 * PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
  have hs : CoreArithmeticOneNs D u := hS.2.1
  have artin_galois_eq_lem_4258 : CoreArithmeticOneNs D (u ∘ C.σ k) := by
    obtain ⟨i, j, hij⟩ := hs.core_arithmetic_exists_lem_1016
    exact ⟨(Equiv.sum_comp (C.σ k) u).trans hs.eq, fun i => hs.ne _,
      fun i j h => hs.off _ _ ((C.σ k).injective.ne h), (C.σ k).symm i, (C.σ k).symm j,
      by simpa using hij⟩
  have hN := (hS.1.2.2.2.1 K F D (u ∘ C.σ k) artin_galois_eq_lem_4258 S.polynomial_rings_lt_lem_158 S.δ0 q0 S.small S.matrix_linear_eq_lem_1908
    hS.2.2.2.1).2 (C.E k) (C.prop_fld_2022 k)
  have hρ : ((C.σ k)⁻¹ * σ) 0 = 0 := by
    rw [Perm.mul_apply, hk, Perm.inv_eq_iff_eq]
    exact (C.fix k).symm
  have core_arithmetic_eq_lem_15176 : (u ∘ C.σ k) ∘ ⇑((C.σ k)⁻¹ * σ) = u ∘ σ := by
    funext i
    simp
  have hE : IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 ((u ∘ C.σ k) ∘ ⇑((C.σ k)⁻¹ * σ))
      (complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / u k) := by
    rw [core_arithmetic_eq_lem_15176]
    refine Or.inr ⟨combinatorics_graph_not_lem_82 hz σ, Or.inl ⟨?_, ?_⟩⟩
    · rw [combinatorics_graph_eq_lem_4110]
      simpa [hk] using hb
    · simp [hk]
  have h := hN.2 _ _ hρ hE
  have hsy := hS.1.2.1 K F D u hs S.polynomial_rings_lt_lem_158 S.δ0 q0 S.small S.matrix_linear_eq_lem_1908 hS.2.2.2.1
  rw [hsy.2.1 (C.σ k)] at h
  unfold Arithmetic2.LevelSeven.nu_2 at h
  simpa only [Function.comp_apply, Equiv.prod_comp, C.fix k] using h

theorem prod_le_lem_226 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {I : Set (Fin 4)} (hM : IsCombinatoricsGraphPropPred16 u S q0 I) (C : Choice u S q0 I) (k : Fin 4) :
    S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) ^ 7 ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 14 := by
  have h := hM.2.1 (C.σ k) (C.E k) (C.prop_fld_2022 k)
  have h' : nu_2 S.polynomial_rings_lt_lem_158 (u ∘ C.σ k) (C.E k) ≤ PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    by_cases hk : C.σ k 0 ∈ I
    · exact (h.1 hk).le
    · exact (h.2 hk).le
  rw [combinatorics_graph_eq_lem_3414 hM] at h'
  unfold Arithmetic2.LevelSeven.nu_2 at h'
  simpa only [Function.comp_apply, Equiv.prod_comp, C.fix k] using h'

theorem combinatorics_graph_prop_lem_378 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I)
    (hM : IsCombinatoricsGraphPropPred16 u S q0 I) (C : Choice u S q0 I) {A : Fin 4 → F}
    (hA : ∀ i j, artinGaloisDef_26 D (u i / u j) = A i - A j) (σ : Perm (Fin 4)) (k l m j : Fin 4)
    (h0 : σ 0 = k) (h1 : σ 1 = l) (h2 : σ 2 = m) (h3 : σ 3 = j)
    (matrixLinearDef_962 : S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (matrixLinearDef_486 : S.polynomial_rings_lt_lem_158 (u l) = norm_le_lem S.polynomial_rings_lt_lem_158 u)
    (norm_exists_lem_166 : S.polynomial_rings_lt_lem_158 (u j) = norm_le_lem S.polynomial_rings_lt_lem_158 u) :
    IsCombinatoricsGraphLePred22 S.polynomial_rings_lt_lem_158 (S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 2)
      (S.polynomial_rings_lt_lem_158 2 ^ 7 * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2 * norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 8))
      (u l * C.E k + u k * C.E l - (A m - A j) * (A k - A l + A m - A j)) := by
  have hs : CoreArithmeticOneNs D u := hS.2.1
  have hN : norm_le_lem S.polynomial_rings_lt_lem_158 u ≠ 0 := matrixLinearDef_962 ▸ S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (hs.ne k)
  have hR := combinatorics_graph_eq_lem_3414 hM
  have hle : ∀ i, S.polynomial_rings_lt_lem_158 (u i) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 u := fun i =>
    Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (u i)) (Finset.mem_univ i)
  have hY := hM.2.2.2.2.1 σ (by rw [h0]; exact matrixLinearDef_962) (by rw [h1]; exact matrixLinearDef_486)
    (by rw [h3]; exact norm_exists_lem_166)
  have d1 := prod_le_lem_60 hS hM.1 C σ k h0 matrixLinearDef_962
  have d2 := prod_le_lem_60 hS hM.1 C (σ * swap 0 1) l
    (by rw [Perm.mul_apply, swap_apply_left, h1]) matrixLinearDef_486
  have hc : complexAnalyticDef_2 D S.δ0 q0 (u ∘ ⇑(σ * swap 0 1 : Perm (Fin 4))) =
      complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) := rfl
  rw [hR] at hY d1 d2
  rw [hc] at d2
  rw [h0, h1, h2, h3] at hY
  have hg : artinGaloisDef_1432 D (u ∘ σ) = A k - A l + (A m - A j) := by
    simp only [artinGaloisDef_1432, Function.comp_apply, h0, h1, h2, h3, hA]
  have e : u l * C.E k + u k * C.E l - (A m - A j) * (A k - A l + A m - A j) =
      u l * (complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / u k + u k * complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 -
        artinGaloisDef_26 D (u m / u j) * artinGaloisDef_1432 D (u ∘ σ) / u l) +
      u l * (C.E k - complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / u k) +
      u k * (C.E l - complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l) := by
    rw [hg, hA m j]
    have := hs.ne k
    have := hs.ne l
    field_simp
    ring
  rw [e]
  exact combinatorics_graph_prop_lem_894 (combinatorics_graph_prop_lem_894
    (combinatorics_graph_prop_lem_748 S.polynomial_rings_lt_lem_158 hN matrixLinearDef_962 (hle l) hY) (combinatorics_graph_prop_lem_748 S.polynomial_rings_lt_lem_158 hN matrixLinearDef_962 (hle l) d1))
    (combinatorics_graph_prop_lem_748 S.polynomial_rings_lt_lem_158 hN matrixLinearDef_486 (hle k) d2)

theorem prod_lt_lem_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (W : Valuation F Γ) (u : Fin 4 → F) {x : F}
    (h : W x ^ 7 * W (∏ i, u i) ^ 2 < tensor_liouville_eq_lem D W u ^ 2 * norm_le_lem W u ^ 8) :
    W x ^ 14 * W (∏ i, u i) ^ 4 < submodule_eq_lem_242 D W u := by
  have e1 : W x ^ 14 * W (∏ i, u i) ^ 4 = (W x ^ 7 * W (∏ i, u i) ^ 2) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  have e2 : submodule_eq_lem_242 D W u = (tensor_liouville_eq_lem D W u ^ 2 * norm_le_lem W u ^ 8) ^ 2 := by
    rw [submodule_eq_lem_242, mul_pow, ← pow_mul, ← pow_mul]
  rw [e1, e2]
  exact pow_lt_pow_left₀ h zero_le (by norm_num)

theorem sum_prod_lt_lem {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I)
    (hM : IsCombinatoricsGraphPropPred16 u S q0 I) (C : Choice u S q0 I) :
    S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u),
      u k * C.E k) ^ 14 * S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 4 < submodule_eq_lem_242 D S.polynomial_rings_lt_lem_158 u := by
  have hs : CoreArithmeticOneNs D u := hS.2.1
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.polynomial_rings_lt_lem_158 (u k))
  have ha' : S.polynomial_rings_lt_lem_158 (u a) = norm_le_lem S.polynomial_rings_lt_lem_158 u := ha.symm
  obtain ⟨A, hA, h_log_hyp_526⟩ := combinatorics_graph_le_lem_2632 D S.polynomial_rings_lt_lem_158 u hs.ne a ha'
  have hN : norm_le_lem S.polynomial_rings_lt_lem_158 u ≠ 0 := ha' ▸ S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (hs.ne a)
  have hle : ∀ i, S.polynomial_rings_lt_lem_158 (u i) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 u := fun i =>
    Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (u i)) (Finset.mem_univ i)
  have he : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hs.core_arithmetic_exists_lem_1016
    have hom : artinGaloisDef_26 D (u i / u j) ≠ 0 := div_ne_zero hij (div_ne_zero (hs.ne i) (hs.ne j))
    have hpp : pp D S.polynomial_rings_lt_lem_158 u i j ≠ 0 := by
      rw [Arithmetic2.LevelSeven.pp]
      exact div_ne_zero (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (hs.ne i) (hs.ne j))
        (pow_ne_zero _ hom))) (pow_ne_zero _ hN)
    intro h0
    apply hpp
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.polynomial_rings_lt_lem_158 u c.1 c.2)
      (Finset.mem_univ (i, j))
    change pp D S.polynomial_rings_lt_lem_158 u i j ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u at h
    rw [h0] at h
    exact le_antisymm h zero_le
  have hT : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2 * norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 8 ≠ 0 := mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ hN)
  have ht : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have hQ : ∀ i j, IsCombinatoricsGraphLePred22 S.polynomial_rings_lt_lem_158 (S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 2)
      (S.polynomial_rings_lt_lem_158 2 ^ 7 * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2 * norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 8)) (2 * A i * A j) := fun i j => by
    unfold IsCombinatoricsGraphLePred22
    rw [map_mul, map_mul]
    exact combinatorics_graph_le_lem_3004 (h_log_hyp_526 i) (h_log_hyp_526 j) (prod_le_lem_46 _ _ i) (prod_le_lem_46 _ _ j)
  have val_fld_1074 : artinGaloisDef_1432 D u = A 0 - A 1 + (A 2 - A 3) := by
    simp only [artinGaloisDef_1432, hA]
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  apply prod_lt_lem_6
  rw [val_fld_1074]
  by_cases h4 : ∀ i, S.polynomial_rings_lt_lem_158 (u i) = norm_le_lem S.polynomial_rings_lt_lem_158 u
  · rw [Finset.filter_true_of_mem (fun i _ => h4 i), Fin.sum_univ_four]
    have p1 := combinatorics_graph_prop_lem_378 hS hM C hA 1 0 1 2 3 rfl rfl rfl rfl (h4 0) (h4 1) (h4 3)
    have p2 := combinatorics_graph_prop_lem_378 hS hM C hA (swap 1 2) 0 2 1 3 (by decide) (by decide)
      (by decide) (by decide) (h4 0) (h4 2) (h4 3)
    have core_arithmetic_ne_zero_lem_70 := combinatorics_graph_prop_lem_378 hS hM C hA (swap 1 3 * swap 2 3) 0 3 1 2 (by decide)
      (by decide) (by decide) (by decide) (h4 0) (h4 3) (h4 2)
    have matrix_linear_le_lem_512 := combinatorics_graph_prop_lem_378 hS hM C hA (swap 0 1 * swap 1 2) 1 2 0 3 (by decide)
      (by decide) (by decide) (by decide) (h4 1) (h4 2) (h4 3)
    have core_arithmetic_iff_lem_736 := combinatorics_graph_prop_lem_378 hS hM C hA (swap 0 1 * swap 1 3 * swap 2 3) 1 3 0 2
      (by decide) (by decide) (by decide) (by decide) (h4 1) (h4 3) (h4 2)
    have matrix_linear_eq_lem_10522 := combinatorics_graph_prop_lem_378 hS hM C hA (swap 0 2 * swap 1 3) 2 3 0 1 (by decide)
      (by decide) (by decide) (by decide) (h4 2) (h4 3) (h4 1)
    have key : (A 0 - A 1 + (A 2 - A 3)) ^ 2 +
        (u 0 * C.E 0 + u 1 * C.E 1 + u 2 * C.E 2 + u 3 * C.E 3) =
        (-(2 * A 0 * A 0) - 2 * A 0 * A 1 - 2 * A 0 * A 1 + 2 * A 0 * A 2 + 2 * A 0 * A 2
         + 2 * A 0 * A 3 + 2 * A 0 * A 3 - 2 * A 1 * A 1 + 2 * A 1 * A 2 + 2 * A 1 * A 2
         + 2 * A 1 * A 3 + 2 * A 1 * A 3 - 2 * A 2 * A 2 - 2 * A 2 * A 3 - 2 * A 2 * A 3
         - 2 * A 3 * A 3) - (
        (u 1 * C.E 0 + u 0 * C.E 1
          - (A 2 - A 3) * (A 0 - A 1 + A 2 - A 3)) +
        (u 2 * C.E 0 + u 0 * C.E 2
          - (A 1 - A 3) * (A 0 - A 2 + A 1 - A 3)) +
        (u 3 * C.E 0 + u 0 * C.E 3
          - (A 1 - A 2) * (A 0 - A 3 + A 1 - A 2)) +
        (u 2 * C.E 1 + u 1 * C.E 2
          - (A 0 - A 3) * (A 1 - A 2 + A 0 - A 3)) +
        (u 3 * C.E 1 + u 1 * C.E 3
          - (A 0 - A 2) * (A 1 - A 3 + A 0 - A 2)) +
        (u 3 * C.E 2 + u 2 * C.E 3
          - (A 0 - A 1) * (A 2 - A 3 + A 0 - A 1))) := by
      linear_combination (C.E 0 + C.E 1 + C.E 2 + C.E 3) * hsum
    rw [key]
    refine combinatorics_graph_lt_lem_520 ht hT ?_
    repeat' (with_reducible (first
      | exact hQ _ _
      | assumption
      | apply combinatorics_graph_prop_lem_894
      | apply combinatorics_graph_prop_lem_1280
      | apply combinatorics_graph_prop_lem_242))
  · push Not at h4
    obtain ⟨m, hm⟩ := h4
    have hm' : S.polynomial_rings_lt_lem_158 (u m) < norm_le_lem S.polynomial_rings_lt_lem_158 u := lt_of_le_of_ne (hle m) hm
    set ρ : Perm (Fin 4) := swap 3 m with h_step_hyp_49854
    have h_le_hyp_9498 : ρ 3 = m := swap_apply_left 3 m
    have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ i, i ≠ 3 → S.polynomial_rings_lt_lem_158 (u (ρ i)) = norm_le_lem S.polynomial_rings_lt_lem_158 u := fun i hi =>
      combinatorics_graph_ne_lem_4 hS m (ρ i) (fun h => hi (ρ.injective (h ▸ h_le_hyp_9498).symm)) hm'
    have matrix_linear_eq_lem_4104 := matrix_linear_mem_of_mvpoly_poly_lem_134 0 (by decide)
    have mvpoly_poly_eq_lem_1986 := matrix_linear_mem_of_mvpoly_poly_lem_134 1 (by decide)
    have polynomial_rings_eq_lem_4406 := matrix_linear_mem_of_mvpoly_poly_lem_134 2 (by decide)
    have prop_fld_212 : S.polynomial_rings_lt_lem_158 (u (ρ 3)) < norm_le_lem S.polynomial_rings_lt_lem_158 u := h_le_hyp_9498 ▸ hm'
    have hf : ∑ k ∈ Finset.univ.filter (fun k => S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u), u k * C.E k =
        u (ρ 0) * C.E (ρ 0) + u (ρ 1) * C.E (ρ 1) + u (ρ 2) * C.E (ρ 2) := by
      rw [Finset.sum_filter, ← Equiv.sum_comp ρ, Fin.sum_univ_four]
      simp only [matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, ite_true, prop_fld_212.ne, ite_false, add_zero]
    rw [hf]
    have hsr : u (ρ 0) + u (ρ 1) + u (ρ 2) + u (ρ 3) = 0 := by
      have := Equiv.sum_comp ρ u
      rw [hs.eq] at this
      simpa only [Fin.sum_univ_four] using this
    have hG : A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2 + A 3 ^ 2 =
        A (ρ 0) ^ 2 + A (ρ 1) ^ 2 + A (ρ 2) ^ 2 + A (ρ 3) ^ 2 := by
      have := Equiv.sum_comp ρ (fun i => A i ^ 2)
      simp only [Fin.sum_univ_four] at this
      exact this.symm
    have p1 := combinatorics_graph_prop_lem_378 hS hM C hA (ρ * swap 2 3) (ρ 0) (ρ 1) (ρ 3) (ρ 2)
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 0 = 0))
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 1 = 1))
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 2 = 3))
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 3 = 2))
      matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    have p2 := combinatorics_graph_prop_lem_378 hS hM C hA (ρ * (swap 1 2 * swap 2 3)) (ρ 0) (ρ 2) (ρ 3)
      (ρ 1)
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 0 = 0))
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 1 = 2))
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 2 = 3))
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 3 = 1))
      matrix_linear_eq_lem_4104 polynomial_rings_eq_lem_4406 mvpoly_poly_eq_lem_1986
    have core_arithmetic_ne_zero_lem_70 := combinatorics_graph_prop_lem_378 hS hM C hA (ρ * (swap 0 1 * swap 1 2 * swap 2 3)) (ρ 1)
      (ρ 2) (ρ 3) (ρ 0)
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 0 = 1))
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 1 = 2))
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 2 = 3))
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 3 = 0))
      mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 matrix_linear_eq_lem_4104
    have key : (A 0 - A 1 + (A 2 - A 3)) ^ 2 +
        (u (ρ 0) * C.E (ρ 0) + u (ρ 1) * C.E (ρ 1) + u (ρ 2) * C.E (ρ 2)) =
        ((-(2 * A 0 * A 1) + 2 * A 0 * A 2 - 2 * A 0 * A 3 - 2 * A 1 * A 2 + 2 * A 1 * A 3
          - 2 * A 2 * A 3) +
        (2 * A (ρ 0) * A (ρ 1) - 2 * A (ρ 1) * A (ρ 2) + 2 * A (ρ 1) * A (ρ 3)
          + 2 * A (ρ 2) * A (ρ 3)
         + 2 * A (ρ 2) * A (ρ 3) - 2 * A (ρ 3) * A (ρ 3)) - (
        (u (ρ 1) * C.E (ρ 0) + u (ρ 0) * C.E (ρ 1)
          - (A (ρ 3) - A (ρ 2)) * (A (ρ 0) - A (ρ 1) + A (ρ 3) - A (ρ 2))) +
        (u (ρ 2) * C.E (ρ 0) + u (ρ 0) * C.E (ρ 2)
          - (A (ρ 3) - A (ρ 1)) * (A (ρ 0) - A (ρ 2) + A (ρ 3) - A (ρ 1))) +
        (u (ρ 2) * C.E (ρ 1) + u (ρ 1) * C.E (ρ 2)
          - (A (ρ 3) - A (ρ 0)) * (A (ρ 1) - A (ρ 2) + A (ρ 3) - A (ρ 0))))) -
        (u (ρ 3) * C.E (ρ 0) + u (ρ 3) * C.E (ρ 1) + u (ρ 3) * C.E (ρ 2)) := by
      linear_combination hG + (C.E (ρ 0) + C.E (ρ 1) + C.E (ρ 2)) * hsr
    rw [key]
    refine combinatorics_graph_lt_lem_768 (combinatorics_graph_lt_lem_520 ht hT ?_) ?_
    · repeat' (with_reducible (first
        | exact hQ _ _
        | assumption
        | apply combinatorics_graph_prop_lem_894
        | apply combinatorics_graph_prop_lem_1280
        | apply combinatorics_graph_prop_lem_242))
    · exact combinatorics_graph_lt_lem_414 (combinatorics_graph_lt_lem_414
        (combinatorics_graph_lt_lem_440 S.polynomial_rings_lt_lem_158 hN he matrix_linear_eq_lem_4104 prop_fld_212 (prod_le_lem_226 hM C _))
        (combinatorics_graph_lt_lem_440 S.polynomial_rings_lt_lem_158 hN he mvpoly_poly_eq_lem_1986 prop_fld_212 (prod_le_lem_226 hM C _)))
        (combinatorics_graph_lt_lem_440 S.polynomial_rings_lt_lem_158 hN he polynomial_rings_eq_lem_4406 prop_fld_212 (prod_le_lem_226 hM C _))

theorem combinatorics_graph_eq_lem_5072 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a * b) = matrixLinearDef_900 a + matrixLinearDef_900 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem combinatorics_graph_eq_lem_4486 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (a * b) = IsPolynomialRingsIffPred48 a + IsPolynomialRingsIffPred48 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

theorem abs_ne_zero_lem_260 {a : Γ} (ha : a ≠ 0) (n : ℕ) : matrixLinearDef_900 (a ^ n) = n * matrixLinearDef_900 a := by
  induction n with
  | zero =>
    simp [matrixLinearDef_900]
    rfl
  | succ n ih =>
    rw [pow_succ, combinatorics_graph_eq_lem_5072 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem abs_ne_zero_lem_318 {a : Γ} (ha : a ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (a ^ n) = n * IsPolynomialRingsIffPred48 a := by
  induction n with
  | zero =>
    simp [IsPolynomialRingsIffPred48]
    rfl
  | succ n ih =>
    rw [pow_succ, combinatorics_graph_eq_lem_4486 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem combinatorics_graph_eq_lem_6048 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a / b) = matrixLinearDef_900 a - matrixLinearDef_900 b := by
  have h := combinatorics_graph_eq_lem_5072 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem combinatorics_graph_ne_zero_lem_274 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : matrixLinearDef_900 a ≤ matrixLinearDef_900 b := by
  have hb : b ≠ 0 := fun e => ha (le_antisymm (e ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem combinatorics_graph_lt_lem_450 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : IsPolynomialRingsIffPred48 a = IsPolynomialRingsIffPred48 b) (h : a < b) :
    matrixLinearDef_900 a < matrixLinearDef_900 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  rcases (Prod.Lex.lt_iff).mp hxy with h | ⟨_, h⟩
  · exact h
  · exact absurd ho (ne_of_lt h)

theorem abs_lt_lem_370 {a b : Γ} (hb : b ≠ 0) (h : matrixLinearDef_900 a < matrixLinearDef_900 b) : a < b := by
  rcases lt_or_ge a b with h' | h'
  · exact h'
  · exact absurd (combinatorics_graph_ne_zero_lem_274 hb h') (not_le.mpr h)

theorem combinatorics_graph_eq_lem_3936 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) {x y : F} (h : S.polynomial_rings_lt_lem_158 (x - y) < S.polynomial_rings_lt_lem_158 x)
    (d : S.Dir) : S.w d x = S.w d y := by
  by_cases hxy : x - y = 0
  · rw [sub_eq_zero.mp hxy]
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
  have hl := combinatorics_graph_lt_lem_450 ((S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hxy) ((S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hx)
    (by rw [S.prop_fld_810, S.prop_fld_810]) h
  rw [← S.size d, ← S.size d] at hl
  have hlt : S.w d (x - y) < S.w d x := by
    rcases lt_or_ge (S.w d (x - y)) (S.w d x) with h' | h'
    · exact h'
    · exact absurd (combinatorics_graph_ne_zero_lem_274 ((S.w d).ne_zero_iff.mpr hx) h') (not_le.mpr hl)
  have e : y = x - (x - y) := by ring
  rw [e, Valuation.map_sub_eq_of_lt_left _ hlt]

theorem combinatorics_graph_eq_zero_lem_228 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    c ≠ d →
      ((((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧ ((c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2))) ∨
        (((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) ∧ ((c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0)))) ∨
      ((((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∧ ((c = 1 ∧ d = 3) ∨ (c = 3 ∧ d = 1))) ∨
        (((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) ∧ ((c = 0 ∧ d = 2) ∨ (c = 2 ∧ d = 0)))) ∨
      ((((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) ∧ ((c = 2 ∧ d = 1) ∨ (c = 1 ∧ d = 2))) ∨
        (((a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) ∧ ((c = 0 ∧ d = 3) ∨ (c = 3 ∧ d = 0)))) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

theorem combinatorics_graph_ne_lem_78 (k l m : Fin 4) : ∃ n : Fin 4, n ≠ k ∧ n ≠ l ∧ n ≠ m := by
  have h : (({k, l, m} : Finset (Fin 4))ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl]
    have := Finset.card_le_three (a := k) (b := l) (c := m)
    simp only [Fintype.card_fin]
    omega
  obtain ⟨n, hn⟩ := h
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  exact ⟨n, hn⟩

theorem combinatorics_graph_eq_lem_4100 (k l m : Fin 4) (artin_galois_exists_lem_838 : k ≠ l) (artin_galois_eq_lem_8704 : k ≠ m) (hlm : l ≠ m) :
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ σ 3 = m := by
  obtain ⟨n, hnk, hnl, hnm⟩ := combinatorics_graph_ne_lem_78 k l m
  have hf : Function.Injective (![k, l, n, m] : Fin 4 → Fin 4) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hf), rfl, rfl, rfl⟩

theorem combinatorics_graph_eq_lem_3932 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) :
    ∃ i : Fin 3, polynomial_rings_eq_lem_2 D w (u ∘ τ) = polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i u) := by
  have t0 : coreArithmeticDef_2112 0 u = u := by
    funext x
    simp [coreArithmeticDef_2112]
  have t1 : ∀ j, coreArithmeticDef_2112 1 u j = u ((swap (1 : Fin 4) 2) j) := fun j => rfl
  have t2 : ∀ j, coreArithmeticDef_2112 2 u j = u ((swap (1 : Fin 4) 3) j) := fun j => rfl
  have e : ∀ v : Fin 4 → F, polynomial_rings_eq_lem_2 D w v = max (pp D w v 0 1) (pp D w v 2 3) := fun v => rfl
  have hτ : ∀ i j, i ≠ j → τ i ≠ τ j := fun i j h e => h (τ.injective e)
  have h := combinatorics_graph_eq_zero_lem_228 (τ 0) (τ 1) (τ 2) (τ 3) (hτ 0 1 (by decide)) (hτ 0 2 (by decide))
    (hτ 0 3 (by decide)) (hτ 1 2 (by decide)) (hτ 1 3 (by decide)) (hτ 2 3 (by decide))
  have s1 : (swap (1 : Fin 4) 2) 0 = 0 ∧ (swap (1 : Fin 4) 2) 1 = 2 ∧ (swap (1 : Fin 4) 2) 2 = 1 ∧
      (swap (1 : Fin 4) 2) 3 = 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [swap_apply_def]
  have s2 : (swap (1 : Fin 4) 3) 0 = 0 ∧ (swap (1 : Fin 4) 3) 1 = 3 ∧ (swap (1 : Fin 4) 3) 2 = 2 ∧
      (swap (1 : Fin 4) 3) 3 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [swap_apply_def]
  have combinatorics_graph_eq_lem_5482 : ∀ v : Fin 4 → F, ∀ a b c d : Fin 4, ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      pp D w v a b = pp D w v c d := by
    rintro v a b c d (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact combinatorics_graph_eq_lem_2536 D w v _ _
  have n1 : polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
    rw [e, show coreArithmeticDef_2112 1 u = u ∘ swap (1 : Fin 4) 2 from rfl, combinatorics_graph_eq_lem_1282, combinatorics_graph_eq_lem_1282, s1.1, s1.2.1,
      s1.2.2.1, s1.2.2.2]
  have polynomial_rings_not_lem_24 : polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 2 u) = max (pp D w u 0 3) (pp D w u 2 1) := by
    rw [e, show coreArithmeticDef_2112 2 u = u ∘ swap (1 : Fin 4) 3 from rfl, combinatorics_graph_eq_lem_1282, combinatorics_graph_eq_lem_1282, s2.1, s2.2.1,
      s2.2.2.1, s2.2.2.2]
  have n0 : polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 0 u) = max (pp D w u 0 1) (pp D w u 2 3) := by
    rw [t0]
    rfl
  have mvpoly_poly_eq_lem_1152 : polynomial_rings_eq_lem_2 D w (u ∘ τ) = max (pp D w u (τ 0) (τ 1)) (pp D w u (τ 2) (τ 3)) := by
    rw [e, combinatorics_graph_eq_lem_1282, combinatorics_graph_eq_lem_1282]
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact ⟨0, by rw [mvpoly_poly_eq_lem_1152, n0, combinatorics_graph_eq_lem_5482 u _ _ _ _ h1, combinatorics_graph_eq_lem_5482 u _ _ _ _ h2]⟩
  · exact ⟨0, by rw [mvpoly_poly_eq_lem_1152, n0, combinatorics_graph_eq_lem_5482 u _ _ _ _ h1, combinatorics_graph_eq_lem_5482 u _ _ _ _ h2, max_comm]⟩
  · exact ⟨1, by rw [mvpoly_poly_eq_lem_1152, n1, combinatorics_graph_eq_lem_5482 u _ _ _ _ h1, combinatorics_graph_eq_lem_5482 u _ _ _ _ h2]⟩
  · exact ⟨1, by rw [mvpoly_poly_eq_lem_1152, n1, combinatorics_graph_eq_lem_5482 u _ _ _ _ h1, combinatorics_graph_eq_lem_5482 u _ _ _ _ h2, max_comm]⟩
  · exact ⟨2, by rw [mvpoly_poly_eq_lem_1152, polynomial_rings_not_lem_24, combinatorics_graph_eq_lem_5482 u _ _ _ _ h1, combinatorics_graph_eq_lem_5482 u _ _ _ _ h2]⟩
  · exact ⟨2, by rw [mvpoly_poly_eq_lem_1152, polynomial_rings_not_lem_24, combinatorics_graph_eq_lem_5482 u _ _ _ _ h1, combinatorics_graph_eq_lem_5482 u _ _ _ _ h2, max_comm]⟩

theorem combinatorics_graph_not_lem_76 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ IsCombinatoricsGraphExistsPred20 D w u)
    (τ : Perm (Fin 4)) : ¬ MatrixLinearExpansionNs D w (u ∘ τ) := by
  rintro ⟨h, -⟩
  obtain ⟨i, hi⟩ := combinatorics_graph_eq_lem_3932 D w u τ
  rw [hi, combinatorics_graph_eq_lem_5428] at h
  exact hz ⟨i, h⟩

theorem combinatorics_graph_not_lem_70 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ IsCombinatoricsGraphExistsPred20 D w u)
    (τ : Perm (Fin 4)) (i : Fin 3) : ¬ MatrixLinearExpansionNs D w (coreArithmeticDef_2112 i (u ∘ τ)) :=
  combinatorics_graph_not_lem_76 D w u hz (τ * swap 1 i.succ)

theorem combinatorics_graph_lt_lem_618 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) {x y z t P o g e N : F}
    (hP : P = x * y * z * t) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (ht : t ≠ 0) (he : e ≠ 0)
    (hN : N ≠ 0) (hom : S.polynomial_rings_lt_lem_158 (x * y * o ^ 7) ≤ S.polynomial_rings_lt_lem_158 e * S.polynomial_rings_lt_lem_158 N ^ 2)
    (hg : S.polynomial_rings_lt_lem_158 g ^ 28 * S.polynomial_rings_lt_lem_158 P ^ 4 < S.polynomial_rings_lt_lem_158 e ^ 4 * S.polynomial_rings_lt_lem_158 N ^ 16) (h_le_hyp_13008 : S.polynomial_rings_lt_lem_158 z = S.polynomial_rings_lt_lem_158 N) :
    S.polynomial_rings_lt_lem_158 (P ^ 2 * (o * g / z) ^ 7 / t) < S.polynomial_rings_lt_lem_158 (e ^ 2) := by
  have hpos : 0 < S.polynomial_rings_lt_lem_158 (e ^ 2) := zero_lt_iff.mpr ((S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr (pow_ne_zero _ he))
  by_cases ho : o = 0
  · simpa [ho] using hpos
  by_cases hg0 : g = 0
  · simpa [hg0] using hpos
  have hP0 : P ≠ 0 := by
    rw [hP]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hz) ht
  have core_arithmetic_eq_lem_9530 : S.polynomial_rings_lt_lem_158 x ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hx
  have wittSubspaceDef_1018 : S.polynomial_rings_lt_lem_158 y ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hy
  have wz : S.polynomial_rings_lt_lem_158 z ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hz
  have wt : S.polynomial_rings_lt_lem_158 t ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr ht
  have core_arithmetic_eq_lem_15206 : S.polynomial_rings_lt_lem_158 e ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr he
  have h_mem_hyp_2182 : S.polynomial_rings_lt_lem_158 N ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hN
  have wo : S.polynomial_rings_lt_lem_158 o ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr ho
  have matrixDef_798 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hg0
  have mvpolyPolyMatrixDef_106 : S.polynomial_rings_lt_lem_158 P ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hP0
  have h1 := combinatorics_graph_ne_zero_lem_274 (by simp [core_arithmetic_eq_lem_9530, wittSubspaceDef_1018, wo]) hom
  have h2 := combinatorics_graph_lt_lem_450 (by simp [matrixDef_798, mvpolyPolyMatrixDef_106]) (by simp [core_arithmetic_eq_lem_15206, h_mem_hyp_2182])
    (by rw [← map_pow, ← map_pow, ← map_mul, ← map_pow, ← map_pow, ← map_mul, S.prop_fld_810, S.prop_fld_810]) hg
  have h3 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 P) = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 x) + matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 y) + matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 z) + matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 t) := by
    rw [hP, map_mul, map_mul, map_mul, combinatorics_graph_eq_lem_5072 (by simp [core_arithmetic_eq_lem_9530, wittSubspaceDef_1018, wz]) wt,
      combinatorics_graph_eq_lem_5072 (by simp [core_arithmetic_eq_lem_9530, wittSubspaceDef_1018]) wz, combinatorics_graph_eq_lem_5072 core_arithmetic_eq_lem_9530 wittSubspaceDef_1018]
  apply abs_lt_lem_370 (by simp [core_arithmetic_eq_lem_15206])
  simp only [map_mul, map_div₀, map_pow] at h1 ⊢
  rw [h_le_hyp_13008] at h3 ⊢
  simp (disch := simp [*]) only [combinatorics_graph_eq_lem_5072, abs_ne_zero_lem_260, combinatorics_graph_eq_lem_6048]
    at h1 h2 h3 ⊢
  push_cast at h1 h2 h3 ⊢
  linarith

theorem combinatorics_graph_exists_lem_76 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) {u : Fin 4 → F} (hs : CoreArithmeticOneNs D u) :
    ∃ e : F, e ≠ 0 ∧ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u = S.polynomial_rings_lt_lem_158 e ∧ ∃ a, norm_le_lem S.polynomial_rings_lt_lem_158 u = S.polynomial_rings_lt_lem_158 (u a) := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.polynomial_rings_lt_lem_158 (u k))
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D S.polynomial_rings_lt_lem_158 u c.1 c.2)
  have hna : norm_le_lem S.polynomial_rings_lt_lem_158 u = S.polynomial_rings_lt_lem_158 (u a) := ha
  have hep : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u = S.polynomial_rings_lt_lem_158 (u c.1 * u c.2 * artinGaloisDef_26 D (u c.1 / u c.2) ^ 7 / u a ^ 2) := by
    have e1 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u = pp D S.polynomial_rings_lt_lem_158 u c.1 c.2 := hc
    rw [e1, pp, hna, map_div₀, map_pow]
  refine ⟨_, ?_, hep, a, hna⟩
  intro h0
  obtain ⟨i, j, hij⟩ := hs.core_arithmetic_exists_lem_1016
  have hle : pp D S.polynomial_rings_lt_lem_158 u i j ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.polynomial_rings_lt_lem_158 u c.1 c.2) (Finset.mem_univ (i, j))
  rw [hep, h0, map_zero, le_zero_iff, pp, div_eq_zero_iff] at hle
  have hq : u i / u j ≠ 0 := div_ne_zero (hs.ne i) (hs.ne j)
  rcases hle with h | h
  · rw [(S.polynomial_rings_lt_lem_158).zero_iff] at h
    simp [artinGaloisDef_26, hs.ne, hij, hq] at h
  · rw [hna, pow_eq_zero_iff (by norm_num), (S.polynomial_rings_lt_lem_158).zero_iff] at h
    exact hs.ne a h

theorem combinatorics_graph_le_lem_862 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b : Fin 4) :
    w (u a * u b * artinGaloisDef_26 D (u a / u b) ^ 7) ≤ tensor_liouville_eq_lem D w u * norm_le_lem w u ^ 2 := by
  have hle : pp D w u a b ≤ tensor_liouville_eq_lem D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (a, b))
  have hN : 0 < norm_le_lem w u ^ 2 := by
    refine pow_pos (lt_of_lt_of_le (zero_lt_iff.mpr (w.ne_zero_iff.mpr (hu a))) ?_) 2
    exact Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ a)
  rw [pp, div_le_iff₀ hN] at hle
  exact hle

theorem combinatorics_graph_eq_lem_4236 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : artinGaloisDef_26 D (x / y) = artinGaloisDef_26 D x - artinGaloisDef_26 D y := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_4922 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (σ : Perm (Fin 4)) :
    artinGaloisDef_1432 D (u ∘ σ) = artinGaloisDef_1432 D u + 2 * artinGaloisDef_26 D (u (σ 0) / u 0) + 2 * artinGaloisDef_26 D (u (σ 2) / u 2) := by
  have hsum : ∑ i, artinGaloisDef_26 D (u (σ i)) = ∑ i, artinGaloisDef_26 D (u i) := Equiv.sum_comp σ (fun i => artinGaloisDef_26 D (u i))
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
  simp only [artinGaloisDef_1432, Function.comp_apply]
  rw [combinatorics_graph_eq_lem_4236 D (hu _) (hu _), combinatorics_graph_eq_lem_4236 D (hu _) (hu _),
    combinatorics_graph_eq_lem_4236 D (hu _) (hu _), combinatorics_graph_eq_lem_4236 D (hu _) (hu _),
    combinatorics_graph_eq_lem_4236 D (hu _) (hu _), combinatorics_graph_eq_lem_4236 D (hu _) (hu _)]
  linear_combination (-1 : F) * hsum

theorem combinatorics_graph_lt_lem_424 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) {a b c d o e N P : F}
    (hP : P = a * b * c * d) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hN : N ≠ 0) (hom : S.polynomial_rings_lt_lem_158 (a * b * o ^ 7) ≤ S.polynomial_rings_lt_lem_158 e * S.polynomial_rings_lt_lem_158 N ^ 2) (h_le_hyp_2026 : S.polynomial_rings_lt_lem_158 c ≤ S.polynomial_rings_lt_lem_158 N)
    (h_le_hyp_7720 : S.polynomial_rings_lt_lem_158 d ≤ S.polynomial_rings_lt_lem_158 N) (h2 : S.polynomial_rings_lt_lem_158 2 < 1) :
    S.polynomial_rings_lt_lem_158 (2 * o) ^ 28 * S.polynomial_rings_lt_lem_158 P ^ 4 < S.polynomial_rings_lt_lem_158 (e ^ 4 * N ^ 16) := by
  have hpos : 0 < S.polynomial_rings_lt_lem_158 (e ^ 4 * N ^ 16) :=
    zero_lt_iff.mpr ((S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ hN)))
  by_cases ho : 2 * o = 0
  · rw [ho, map_zero, zero_pow (by norm_num), zero_mul]
    exact hpos
  have h_le_hyp_11598 : (2 : F) ≠ 0 := left_ne_zero_of_mul ho
  have ho' : o ≠ 0 := right_ne_zero_of_mul ho
  have hP0 : P ≠ 0 := by
    rw [hP]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd
  have coreArithmeticDef_1110 : S.polynomial_rings_lt_lem_158 a ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr ha
  have IsFinrankHasSumSumExistsPred : S.polynomial_rings_lt_lem_158 b ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hb
  have cont_eq_lem_72 : S.polynomial_rings_lt_lem_158 c ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hc
  have wd : S.polynomial_rings_lt_lem_158 d ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hd
  have core_arithmetic_eq_lem_15206 : S.polynomial_rings_lt_lem_158 e ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr he
  have h_mem_hyp_2182 : S.polynomial_rings_lt_lem_158 N ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hN
  have wo : S.polynomial_rings_lt_lem_158 o ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr ho'
  have complexAnalyticDef_38 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr h_le_hyp_11598
  have mvpolyPolyMatrixDef_106 : S.polynomial_rings_lt_lem_158 P ≠ 0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hP0
  have h1 := combinatorics_graph_ne_zero_lem_274 (by simp [coreArithmeticDef_1110, IsFinrankHasSumSumExistsPred, wo]) hom
  have hc1 := combinatorics_graph_ne_zero_lem_274 cont_eq_lem_72 h_le_hyp_2026
  have core_arithmetic_eq_lem_3242 := combinatorics_graph_ne_zero_lem_274 wd h_le_hyp_7720
  have h21 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) < 0 := by
    have := combinatorics_graph_lt_lem_450 complexAnalyticDef_38 one_ne_zero (by rw [S.prop_fld_810, ← map_one S.polynomial_rings_lt_lem_158, S.prop_fld_810]) h2
    have l1 : matrixLinearDef_900 (1 : Γ) = 0 := by
      simp [matrixLinearDef_900]
      rfl
    rwa [l1] at this
  have h3 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 P) = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 a) + matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 b) + matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 c) + matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 d) := by
    rw [hP, map_mul, map_mul, map_mul, combinatorics_graph_eq_lem_5072 (by simp [coreArithmeticDef_1110, IsFinrankHasSumSumExistsPred, cont_eq_lem_72]) wd,
      combinatorics_graph_eq_lem_5072 (by simp [coreArithmeticDef_1110, IsFinrankHasSumSumExistsPred]) cont_eq_lem_72, combinatorics_graph_eq_lem_5072 coreArithmeticDef_1110 IsFinrankHasSumSumExistsPred]
  apply abs_lt_lem_370 (by simp [core_arithmetic_eq_lem_15206, h_mem_hyp_2182])
  simp only [map_mul, map_pow] at h1 ⊢
  simp (disch := simp [*]) only [combinatorics_graph_eq_lem_5072, abs_ne_zero_lem_260] at h1 ⊢
  push_cast at h1 ⊢
  nlinarith

theorem combinatorics_graph_lt_lem_494 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {c s : Γ}
    (hx : w x ^ 28 * c < s) (hy : w y ^ 28 * c < s) : w (x + y) ^ 28 * c < s := by
  rcases le_max_iff.mp (w.map_add x y) with h | h
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left' h 28) le_rfl) hx
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left' h 28) le_rfl) hy

theorem combinatorics_graph_le_lem_2350 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hz : ¬ IsCombinatoricsGraphExistsPred20 D w u) :
    tensor_liouville_eq_lem D w u ^ 14 ≤ PolynomialRingsNs1248 D w δ u := by
  unfold PolynomialRingsNs1248
  simp only [hz, ↓reduceDIte]
  exact pow_le_pow_left' (le_max_left _ _) 14

theorem prod_lt_lem_18 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I)
    (hg : S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u) ^ 28 * S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 4 < submodule_eq_lem_242 D S.polynomial_rings_lt_lem_158 u ∨ artinGaloisDef_1432 D u = 0)
    (σ : Perm (Fin 4)) : S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D (u ∘ σ)) ^ 28 * S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 4 < submodule_eq_lem_242 D S.polynomial_rings_lt_lem_158 u := by
  have hs := hS.2.1
  have hu := hs.ne
  obtain ⟨e, he, hep, a, hna⟩ := combinatorics_graph_exists_lem_76 S hs
  have h_step_hyp_190 : submodule_eq_lem_242 D S.polynomial_rings_lt_lem_158 u = S.polynomial_rings_lt_lem_158 (e ^ 4 * u a ^ 16) := by
    rw [submodule_eq_lem_242, hep, hna, map_mul, map_pow, map_pow]
  have hpos : 0 < S.polynomial_rings_lt_lem_158 (e ^ 4 * u a ^ 16) :=
    zero_lt_iff.mpr ((S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ (hu a))))
  have h2 : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by simpa using S.small
  have le : ∀ k, S.polynomial_rings_lt_lem_158 (u k) ≤ S.polynomial_rings_lt_lem_158 (u a) := fun k =>
    hna ▸ Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (u k)) (Finset.mem_univ k)
  have two : ∀ b c : Fin 4,
      S.polynomial_rings_lt_lem_158 (2 * artinGaloisDef_26 D (u b / u c)) ^ 28 * S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 4 < submodule_eq_lem_242 D S.polynomial_rings_lt_lem_158 u := by
    intro b c
    rw [h_step_hyp_190]
    by_cases hbc : b = c
    · subst hbc
      rw [div_self (hu b)]
      have : artinGaloisDef_26 D (1 : F) = 0 := by simp [artinGaloisDef_26]
      rw [this, mul_zero, map_zero, zero_pow (by norm_num), zero_mul]
      exact hpos
    obtain ⟨m, hmb, matrix_eq_lem_588, -⟩ := combinatorics_graph_ne_lem_78 b c b
    obtain ⟨τ, h0, h1, -⟩ := combinatorics_graph_eq_lem_4100 b c m hbc (Ne.symm hmb) (Ne.symm matrix_eq_lem_588)
    have hP : ∏ i, u i = u b * u c * u (τ 2) * u (τ 3) := by
      rw [← Equiv.prod_comp τ u, Fin.prod_univ_four, h0, h1]
    have hom := combinatorics_graph_le_lem_862 D S.polynomial_rings_lt_lem_158 u hu b c
    rw [hep, hna] at hom
    exact combinatorics_graph_lt_lem_424 S hP (hu _) (hu _) (hu _) (hu _) he (hu a) hom (le _) (le _) h2
  rw [combinatorics_graph_eq_lem_4922 D u hu σ]
  refine combinatorics_graph_lt_lem_494 S.polynomial_rings_lt_lem_158 (combinatorics_graph_lt_lem_494 S.polynomial_rings_lt_lem_158 ?_ (two _ _)) (two _ _)
  rcases hg with hg | hg
  · exact hg
  · rw [hg, map_zero, zero_pow (by norm_num), zero_mul, h_step_hyp_190]
    exact hpos

theorem combinatorics_graph_prop_of_prod_lem_4 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I) (hM : IsCombinatoricsGraphPropPred16 u S q0 I)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ σ : Perm (Fin 4),
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D (u ∘ σ)) ^ 28 * S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 4 < submodule_eq_lem_242 D S.polynomial_rings_lt_lem_158 u)
    {k l : Fin 4} (hk : k ∈ I) (h_le_hyp_13218 : S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (h_log_ne_zero_hyp : S.polynomial_rings_lt_lem_158 (u l) = norm_le_lem S.polynomial_rings_lt_lem_158 u)
    (artin_galois_exists_lem_838 : k ≠ l) : l ∈ I ∧ ∀ d, IsPolynomialRingsIffPred48 (S.w d (u k / u l)) = 0 := by
  have hs := hS.2.1
  have hu := hs.ne
  obtain ⟨hz, hB, hR, -, hK, -⟩ := hM
  obtain ⟨e, he, hep, a, hna⟩ := combinatorics_graph_exists_lem_76 S hs
  have le : ∀ j, S.polynomial_rings_lt_lem_158 (u j) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 u := fun j =>
    Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (u k)) (Finset.mem_univ j)
  obtain ⟨m, artin_galois_eq_lem_782, hml, hmN⟩ : ∃ m, m ≠ k ∧ m ≠ l ∧ S.polynomial_rings_lt_lem_158 (u m) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    obtain ⟨a, hak, matrix_linear_ne_zero_lem_686, -⟩ := combinatorics_graph_ne_lem_78 k l k
    obtain ⟨b, h_le_hyp_774, hbl, hba⟩ := combinatorics_graph_ne_lem_78 k l a
    by_cases ha : S.polynomial_rings_lt_lem_158 (u a) = norm_le_lem S.polynomial_rings_lt_lem_158 u
    · exact ⟨a, hak, matrix_linear_ne_zero_lem_686, ha⟩
    · exact ⟨b, h_le_hyp_774, hbl, combinatorics_graph_ne_lem_4 hS a b (Ne.symm hba) (lt_of_le_of_ne (le a) ha)⟩
  obtain ⟨σ, h0, h1, h3⟩ := combinatorics_graph_eq_lem_4100 k l m artin_galois_exists_lem_838 (Ne.symm artin_galois_eq_lem_782) (Ne.symm hml)
  set σ' : Perm (Fin 4) := σ * swap 0 1 with hσ'
  have schemes_curves_eq_lem_3942 : u ∘ ⇑σ' = u ∘ σ ∘ swap 0 1 := by
    rw [hσ', Perm.coe_mul]
  have h_deriv_hyp_28 : σ' 0 = l := by
    rw [hσ', Perm.mul_apply, swap_apply_left, h1]
  set P := ∏ i, u i with h_step_hyp_50862
  have h_step_hyp_23300 : ∀ τ : Perm (Fin 4), ∏ i, (u ∘ τ) i = P := fun τ => Equiv.prod_comp τ u
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  set MatrixLinearNs2412 := complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / u k with h_irred_hyp_62
  set CoreArithmeticNs2402 := complexAnalyticDef_2 D S.δ0 q0 (u ∘ ⇑σ') / u l with h_finite_hyp_214
  have h_step_hyp_54084 : IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ σ) MatrixLinearNs2412 := Or.inr ⟨combinatorics_graph_not_lem_70 D S.polynomial_rings_lt_lem_158 u hz σ,
    Or.inl ⟨by rw [Function.comp_apply, h0, combinatorics_graph_eq_lem_4110, h_le_hyp_13218], by rw [h_irred_hyp_62, Function.comp_apply, h0]⟩⟩
  have polynomial_rings_exists_lem_396 : IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ ⇑σ') CoreArithmeticNs2402 :=
    Or.inr ⟨combinatorics_graph_not_lem_70 D S.polynomial_rings_lt_lem_158 u hz _,
      Or.inl ⟨by rw [Function.comp_apply, h_deriv_hyp_28, combinatorics_graph_eq_lem_4110, h_log_ne_zero_hyp],
        by rw [h_finite_hyp_214, Function.comp_apply, h_deriv_hyp_28]⟩⟩
  set c := S.polynomial_rings_lt_lem_158 (P ^ 2 / u k) with hc
  have hΦ : ∀ x : F, S.polynomial_rings_lt_lem_158 (P ^ 2 * x ^ 7 / u k) = S.polynomial_rings_lt_lem_158 x ^ 7 * c := by
    intro x
    rw [hc, ← map_pow, ← map_mul]
    congr 1
    ring
  have h_eq_hyp_4420 : (S.polynomial_rings_lt_lem_158 MatrixLinearNs2412 ^ 7 * c) ^ 7 = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    have := (hB σ MatrixLinearNs2412 h_step_hyp_54084).1 (by rw [h0]; exact hk)
    rw [nu_2, h_step_hyp_23300, Function.comp_apply, h0, hΦ] at this
    exact this
  have h_eq_hyp_1778 := combinatorics_graph_le_lem_2350 D S.polynomial_rings_lt_lem_158 S.δ0 u hz
  have h_step_hyp_53190 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u ≠ 0 := by
    intro h0
    rw [h0, le_zero_iff, hep, ← map_pow, (S.polynomial_rings_lt_lem_158).zero_iff] at h_eq_hyp_1778
    exact he (pow_eq_zero_iff (by norm_num) |>.mp h_eq_hyp_1778)
  have h_abs_le_hyp_44 := hK σ (by rw [h0, h_le_hyp_13218]) (by rw [h1, h_log_ne_zero_hyp]) (by rw [h3, hmN])
  rw [h0, h1, h3] at h_abs_le_hyp_44
  set Y := artinGaloisDef_26 D (u (σ 2) / u m) * artinGaloisDef_1432 D (u ∘ σ) / u l with hY
  set X := complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / u k + u k * complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 - Y
    with hX
  have h_le_hyp_11880 : (S.polynomial_rings_lt_lem_158 X ^ 7 * c) ^ 7 < PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    rw [← hΦ]
    refine lt_of_le_of_lt h_abs_le_hyp_44 ?_
    have h2 : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by simpa using S.small
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr h_step_hyp_53190)
      (pow_lt_one₀ zero_le h2 (by norm_num))
  have h_le_hyp_1480 : (S.polynomial_rings_lt_lem_158 Y ^ 7 * c) ^ 7 < PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    rw [← hΦ]
    have hPx : P = u (σ 2) * u m * u l * u k := by
      rw [← h_step_hyp_23300 σ, Fin.prod_univ_four]
      simp only [Function.comp_apply, h0, h1, h3]
      ring
    have hom := combinatorics_graph_le_lem_862 D S.polynomial_rings_lt_lem_158 u hu (σ 2) m
    rw [hep, hna] at hom
    have hg := polynomial_rings_eq_of_mvpoly_poly_lem_560 σ
    rw [submodule_eq_lem_242, hep, hna] at hg
    have hb := combinatorics_graph_lt_lem_618 S (o := artinGaloisDef_26 D (u (σ 2) / u m)) (g := artinGaloisDef_1432 D (u ∘ σ)) hPx
      (hu _) (hu _) (hu _) (hu _) he (hu a) hom hg (by rw [h_log_ne_zero_hyp, hna])
    refine lt_of_lt_of_le (pow_lt_pow_left₀ hb zero_le (by norm_num)) ?_
    rw [map_pow, ← pow_mul, ← hep]
    exact h_eq_hyp_1778
  have IsConvexMeasureExistsPred82 : MatrixLinearNs2412 + u k / u l * CoreArithmeticNs2402 = X + Y := by
    rw [hX, h_irred_hyp_62, h_finite_hyp_214, schemes_curves_eq_lem_3942]
    field_simp
    ring
  have hmono : ∀ x y : F, S.polynomial_rings_lt_lem_158 x ≤ S.polynomial_rings_lt_lem_158 y → (S.polynomial_rings_lt_lem_158 x ^ 7 * c) ^ 7 ≤ (S.polynomial_rings_lt_lem_158 y ^ 7 * c) ^ 7 :=
    fun x y h => pow_le_pow_left' (mul_le_mul' (pow_le_pow_left' h 7) le_rfl) 7
  have h_le_hyp_776 : (S.polynomial_rings_lt_lem_158 (MatrixLinearNs2412 + u k / u l * CoreArithmeticNs2402) ^ 7 * c) ^ 7 < PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    rw [IsConvexMeasureExistsPred82]
    rcases le_max_iff.mp ((S.polynomial_rings_lt_lem_158).map_add X Y) with h | h
    · exact lt_of_le_of_lt (hmono _ _ h) h_le_hyp_11880
    · exact lt_of_le_of_lt (hmono _ _ h) h_le_hyp_1480
  have hlt : S.polynomial_rings_lt_lem_158 (MatrixLinearNs2412 + u k / u l * CoreArithmeticNs2402) < S.polynomial_rings_lt_lem_158 MatrixLinearNs2412 := by
    by_contra IsSumExistsPred28
    rw [not_lt] at IsSumExistsPred28
    exact absurd (lt_of_le_of_lt (hmono _ _ IsSumExistsPred28) h_le_hyp_776) (by rw [h_eq_hyp_4420]; exact lt_irrefl _)
  have h_ne_zero_hyp_80 : MatrixLinearNs2412 ≠ 0 := by
    intro h
    rw [h, map_zero, zero_pow (by norm_num), zero_mul, zero_pow (by norm_num)] at h_eq_hyp_4420
    exact h_step_hyp_53190 h_eq_hyp_4420.symm
  have hr1 : S.polynomial_rings_lt_lem_158 (u k / u l) = 1 := by
    rw [map_div₀, h_le_hyp_13218, h_log_ne_zero_hyp, div_self]
    rw [← h_le_hyp_13218]
    exact (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr (hu k)
  have h_step_hyp_50286 : S.polynomial_rings_lt_lem_158 (u k / u l * CoreArithmeticNs2402) = S.polynomial_rings_lt_lem_158 MatrixLinearNs2412 := by
    have e1 : u k / u l * CoreArithmeticNs2402 = (MatrixLinearNs2412 + u k / u l * CoreArithmeticNs2402) - MatrixLinearNs2412 := by ring
    rw [e1, Valuation.map_sub_eq_of_lt_right _ hlt]
  have h_step_hyp_63088 : S.polynomial_rings_lt_lem_158 CoreArithmeticNs2402 = S.polynomial_rings_lt_lem_158 MatrixLinearNs2412 := by
    rw [← h_step_hyp_50286, map_mul, hr1, one_mul]
  have h_step_hyp_28514 : l ∈ I := by
    by_contra hl
    have := (hB _ CoreArithmeticNs2402 polynomial_rings_exists_lem_396).2 (by rw [h_deriv_hyp_28]; exact hl)
    rw [nu_2, h_step_hyp_23300, Function.comp_apply, h_deriv_hyp_28] at this
    have e2 : S.polynomial_rings_lt_lem_158 (P ^ 2 * CoreArithmeticNs2402 ^ 7 / u l) = S.polynomial_rings_lt_lem_158 CoreArithmeticNs2402 ^ 7 * c := by
      rw [← hΦ, map_div₀, map_div₀, h_log_ne_zero_hyp, h_le_hyp_13218]
    rw [e2, h_step_hyp_63088, h_eq_hyp_4420] at this
    exact lt_irrefl _ this
  refine ⟨h_step_hyp_28514, fun d => ?_⟩
  have h_eq_hyp_8024 := ((hR σ MatrixLinearNs2412 h_step_hyp_54084 (by rw [h0]; exact hk)).1 d)
  have val_abs_le_lem_2 := ((hR _ CoreArithmeticNs2402 polynomial_rings_exists_lem_396 (by rw [h_deriv_hyp_28]; exact h_step_hyp_28514)).1 d)
  rw [h0] at h_eq_hyp_8024
  rw [h_deriv_hyp_28] at val_abs_le_lem_2
  have matrix_linear_mem_lem_1702 : S.w d MatrixLinearNs2412 = S.w d (-(u k / u l * CoreArithmeticNs2402)) := by
    refine combinatorics_graph_eq_lem_3936 S ?_ d
    rw [sub_neg_eq_add]
    exact hlt
  have h_ne_zero_hyp_1478 : CoreArithmeticNs2402 ≠ 0 := by
    intro h
    rw [h, map_zero] at h_step_hyp_63088
    exact h_ne_zero_hyp_80 ((S.polynomial_rings_lt_lem_158).zero_iff.mp h_step_hyp_63088.symm)
  have hr0 : u k / u l ≠ 0 := div_ne_zero (hu k) (hu l)
  have matrix_linear_eq_lem_9940 : S.w d (P ^ 2 * MatrixLinearNs2412 ^ 7 / u k) =
      S.w d (u k / u l) ^ 6 * S.w d (P ^ 2 * CoreArithmeticNs2402 ^ 7 / u l) := by
    have matrix_linear_eq_lem_662 : S.w d (P ^ 2 * MatrixLinearNs2412 ^ 7 / u k) = S.w d (P ^ 2 * (-(u k / u l * CoreArithmeticNs2402)) ^ 7 / u k) := by
      rw [map_div₀, map_mul, map_pow (S.w d) MatrixLinearNs2412, matrix_linear_mem_lem_1702, ← map_pow, ← map_mul, ← map_div₀]
    have matrix_linear_eq_lem_8308 : P ^ 2 * (-(u k / u l * CoreArithmeticNs2402)) ^ 7 / u k =
        -((u k / u l) ^ 6 * (P ^ 2 * CoreArithmeticNs2402 ^ 7 / u l)) := by
      field_simp
    rw [matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, Valuation.map_neg, map_mul, map_pow]
  have hQ : S.w d (P ^ 2 * CoreArithmeticNs2402 ^ 7 / u l) ≠ 0 :=
    (S.w d).ne_zero_iff.mpr (div_ne_zero (mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ h_ne_zero_hyp_1478))
      (hu l))
  have hrd : S.w d (u k / u l) ≠ 0 := (S.w d).ne_zero_iff.mpr hr0
  rw [matrix_linear_eq_lem_9940, combinatorics_graph_eq_lem_4486 (pow_ne_zero _ hrd) hQ, abs_ne_zero_lem_318 hrd, val_abs_le_lem_2] at h_eq_hyp_8024
  push_cast at h_eq_hyp_8024
  linarith

theorem combinatorics_graph_prop_of_prod_lem_10 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I) (hM : IsCombinatoricsGraphPropPred16 u S q0 I)
    (C : Choice u S q0 I)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ σ : Perm (Fin 4),
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D (u ∘ σ)) ^ 28 * S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 4 < submodule_eq_lem_242 D S.polynomial_rings_lt_lem_158 u)
    {m : Fin 4} (hm : m ∈ I) (hmN : S.polynomial_rings_lt_lem_158 (u m) < norm_le_lem S.polynomial_rings_lt_lem_158 u) : False := by
  have hs := hS.2.1
  have hu := hs.ne
  obtain ⟨hz, hB, -, -, -, -⟩ := hM
  obtain ⟨e, he, hep, a, hna⟩ := combinatorics_graph_exists_lem_76 S hs
  set σ := C.σ m with hσ
  have h0 : σ 0 = m := C.fix m
  have hE : IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ σ) (C.E m) := C.prop_fld_2022 m
  have h_eq_hyp_2426 := (hB σ (C.E m) hE).1 (by rw [h0]; exact hm)
  set P := ∏ i, u i with h_step_hyp_50862
  have h_step_hyp_23300 : ∀ τ : Perm (Fin 4), ∏ i, (u ∘ τ) i = P := fun τ => Equiv.prod_comp τ u
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have h_eq_hyp_1778 := combinatorics_graph_le_lem_2350 D S.polynomial_rings_lt_lem_158 S.δ0 u hz
  have h_step_hyp_53190 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u ≠ 0 := by
    intro h0
    rw [h0, le_zero_iff, hep, ← map_pow, (S.polynomial_rings_lt_lem_158).zero_iff] at h_eq_hyp_1778
    exact he (pow_eq_zero_iff (by norm_num) |>.mp h_eq_hyp_1778)
  rcases hE with ⟨h_step_hyp_47996, -⟩ | ⟨-, ⟨h_eq_hyp_6070, -⟩ | ⟨-, h2, h3, h_zmod_eq_hyp_14⟩⟩
  · exact combinatorics_graph_not_lem_76 D S.polynomial_rings_lt_lem_158 u hz σ h_step_hyp_47996
  · rw [Function.comp_apply, h0, combinatorics_graph_eq_lem_4110] at h_eq_hyp_6070
    exact absurd h_eq_hyp_6070 (ne_of_lt hmN)
  simp only [Function.comp_apply, combinatorics_graph_eq_lem_4110, h0] at h2 h3 h_zmod_eq_hyp_14
  have h_ne_hyp : σ 1 ≠ m := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
  have h1 : S.polynomial_rings_lt_lem_158 (u (σ 1)) = norm_le_lem S.polynomial_rings_lt_lem_158 u := combinatorics_graph_ne_lem_4 hS m (σ 1) (Ne.symm h_ne_hyp) hmN
  set σ' : Perm (Fin 4) := σ * swap 0 2 with hσ'
  have schemes_curves_eq_lem_3942 : u ∘ ⇑σ' = u ∘ σ ∘ swap 0 2 := by
    rw [hσ', Perm.coe_mul]
  have h_deriv_hyp_28 : σ' 0 = σ 2 := by
    rw [hσ', Perm.mul_apply, swap_apply_left]
  set E' := complexAnalyticDef_2 D S.δ0 q0 (u ∘ ⇑σ') / u (σ 2) with h_exp_le_hyp_114
  have is' : IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ ⇑σ') E' := Or.inr ⟨combinatorics_graph_not_lem_70 D S.polynomial_rings_lt_lem_158 u hz σ',
    Or.inl ⟨by rw [Function.comp_apply, h_deriv_hyp_28, combinatorics_graph_eq_lem_4110, h2], by rw [h_exp_le_hyp_114, Function.comp_apply, h_deriv_hyp_28]⟩⟩
  have h_step_hyp_30832 : nu_2 S.polynomial_rings_lt_lem_158 (u ∘ ⇑σ') E' ≤ PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    by_cases hI' : σ' 0 ∈ I
    · exact le_of_eq ((hB σ' E' is').1 hI')
    · exact le_of_lt ((hB σ' E' is').2 hI')
  rw [nu_2, h_step_hyp_23300, Function.comp_apply, h_deriv_hyp_28] at h_step_hyp_30832
  rw [nu_2, h_step_hyp_23300, Function.comp_apply, h0] at h_eq_hyp_2426
  set c := S.polynomial_rings_lt_lem_158 (P ^ 2 / u m) with hc
  have hΦ : ∀ x : F, S.polynomial_rings_lt_lem_158 (P ^ 2 * x ^ 7 / u m) = S.polynomial_rings_lt_lem_158 x ^ 7 * c := by
    intro x
    rw [hc, ← map_pow, ← map_mul]
    congr 1
    ring
  have hmono : ∀ x y : F, S.polynomial_rings_lt_lem_158 x ≤ S.polynomial_rings_lt_lem_158 y → (S.polynomial_rings_lt_lem_158 x ^ 7 * c) ^ 7 ≤ (S.polynomial_rings_lt_lem_158 y ^ 7 * c) ^ 7 :=
    fun x y h => pow_le_pow_left' (mul_le_mul' (pow_le_pow_left' h 7) le_rfl) 7
  have hu2 : u (σ 2) ≠ 0 := hu _
  have hum : u m ≠ 0 := hu m
  set T1 := u m / u (σ 2) * E' with val_fld_5822
  set MatrixLinearNs352 := artinGaloisDef_26 D (u (σ 1) / u (σ 3)) * artinGaloisDef_1432 D (u ∘ σ) / u (σ 2) with val_fld_6406
  have h_le_hyp_7238 : C.E m = T1 + MatrixLinearNs352 := by
    have h_eq_hyp_472 : (u ∘ ⇑σ) ∘ ⇑(swap (0 : Fin 4) 2) = u ∘ ⇑σ' := by
      rw [hσ', Perm.coe_mul]
      rfl
    rw [h_zmod_eq_hyp_14, val_fld_5822, val_fld_6406, h_exp_le_hyp_114, h_eq_hyp_472]
    field_simp
  have hr : S.polynomial_rings_lt_lem_158 (u m / u (σ 2)) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr (hu _))), h2]
    exact hmN
  have h_step_hyp_41748 : (S.polynomial_rings_lt_lem_158 T1 ^ 7 * c) ^ 7 < PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    rw [← hΦ]
    have e1 : P ^ 2 * T1 ^ 7 / u m = (u m / u (σ 2)) ^ 6 * (P ^ 2 * E' ^ 7 / u (σ 2)) := by
      rw [val_fld_5822]
      field_simp
    rw [e1, map_mul, mul_pow, map_pow, ← pow_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl h_step_hyp_30832) ?_
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr h_step_hyp_53190) (pow_lt_one₀ zero_le hr (by norm_num))
  have h_lt_hyp_1900 : (S.polynomial_rings_lt_lem_158 MatrixLinearNs352 ^ 7 * c) ^ 7 < PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    rw [← hΦ]
    have hPx : P = u (σ 1) * u (σ 3) * u (σ 2) * u m := by
      rw [← h_step_hyp_23300 σ, Fin.prod_univ_four]
      simp only [Function.comp_apply, h0]
      ring
    have hom := combinatorics_graph_le_lem_862 D S.polynomial_rings_lt_lem_158 u hu (σ 1) (σ 3)
    rw [hep, hna] at hom
    have hg := polynomial_rings_eq_of_mvpoly_poly_lem_560 σ
    rw [submodule_eq_lem_242, hep, hna] at hg
    have hb := combinatorics_graph_lt_lem_618 S (o := artinGaloisDef_26 D (u (σ 1) / u (σ 3))) (g := artinGaloisDef_1432 D (u ∘ σ)) hPx
      (hu _) (hu _) (hu _) (hu _) he (hu a) hom hg (by rw [h2, hna])
    refine lt_of_lt_of_le (pow_lt_pow_left₀ hb zero_le (by norm_num)) ?_
    rw [map_pow, ← pow_mul, ← hep]
    exact h_eq_hyp_1778
  have h_mem_hyp_680 : (S.polynomial_rings_lt_lem_158 (C.E m) ^ 7 * c) ^ 7 < PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    rw [h_le_hyp_7238]
    rcases le_max_iff.mp ((S.polynomial_rings_lt_lem_158).map_add T1 MatrixLinearNs352) with h | h
    · exact lt_of_le_of_lt (hmono _ _ h) h_step_hyp_41748
    · exact lt_of_le_of_lt (hmono _ _ h) h_lt_hyp_1900
  rw [hΦ] at h_eq_hyp_2426
  rw [h_eq_hyp_2426] at h_mem_hyp_680
  exact lt_irrefl _ h_mem_hyp_680

theorem combinatorics_graph_not_of_prod_lem {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I)
    (hI : I.Nonempty) (hM : IsCombinatoricsGraphPropPred16 u S q0 I) (C : Choice u S q0 I)
    (hg : S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u) ^ 28 * S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 4 < submodule_eq_lem_242 D S.polynomial_rings_lt_lem_158 u ∨ artinGaloisDef_1432 D u = 0) :
    False := by
  have hu := hS.2.1.ne
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := prod_lt_lem_18 hS hg
  have le : ∀ j, S.polynomial_rings_lt_lem_158 (u j) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 u := fun j =>
    Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (u k)) (Finset.mem_univ j)
  by_cases hA : ∃ k ∈ I, S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u
  · obtain ⟨linear_recurrence_eq_lem_476, core_arithmetic_exists_lem_758, h_step_hyp_63298⟩ := hA
    have allI : ∀ l, S.polynomial_rings_lt_lem_158 (u l) = norm_le_lem S.polynomial_rings_lt_lem_158 u → l ∈ I := fun l hl => by
      by_cases h : linear_recurrence_eq_lem_476 = l
      · exact h ▸ core_arithmetic_exists_lem_758
      · exact (combinatorics_graph_prop_of_prod_lem_4 hS hM polynomial_rings_eq_of_mvpoly_poly_lem_560 core_arithmetic_exists_lem_758 h_step_hyp_63298 hl h).1
    obtain ⟨i, j, hi, hc⟩ := hS.2.2.2.2.2.2.1
    have hpos : 0 < S.polynomial_rings_lt_lem_158 (u i) := zero_lt_iff.mpr ((S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr (hu i))
    by_cases hji : j = i
    · apply hc 1
      rw [hji, div_self (hu i), map_one, sub_self, map_zero]
      exact zero_lt_one
    by_cases hj : S.polynomial_rings_lt_lem_158 (u j) = norm_le_lem S.polynomial_rings_lt_lem_158 u
    · have hr := (combinatorics_graph_prop_of_prod_lem_4 hS hM polynomial_rings_eq_of_mvpoly_poly_lem_560 (allI j hj) hj hi hji).2
      have h1 : S.polynomial_rings_lt_lem_158 (u j / u i) = 1 := by
        rw [map_div₀, hj, ← hi, div_self hpos.ne']
      have coeff_ne_zero_of_val_lem : u j / u i ≠ 0 := div_ne_zero (hu j) (hu i)
      have hl : ∀ d, matrixLinearDef_900 (S.w d (u j / u i)) ≤ 0 := fun d => by
        rw [S.size, h1]
        simp [matrixLinearDef_900]
        rfl
      obtain ⟨c, hc'⟩ := S.regular (u j / u i) fun d =>
        abs_ne_zero_lem_118 ((S.w d).ne_zero_iff.mpr coeff_ne_zero_of_val_lem) (hl d) (hr d)
      exact hc c hc'
    · apply hc 0
      rw [map_zero, sub_zero, map_div₀, div_lt_one₀ hpos, hi]
      exact lt_of_le_of_ne (le j) hj
  · push Not at hA
    obtain ⟨m, hm⟩ := hI
    exact combinatorics_graph_prop_of_prod_lem_10 hS hM C polynomial_rings_eq_of_mvpoly_poly_lem_560 hm (lt_of_le_of_ne (le m) (hA m hm))

theorem combinatorics_graph_ne_zero_lem_196 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : matrixLinearDef_900 a ≤ matrixLinearDef_900 b := by
  have hb : b ≠ 0 := fun e => ha (le_antisymm (e ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem combinatorics_graph_ne_zero_lem_288 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) (hl : matrixLinearDef_900 b ≤ matrixLinearDef_900 a) : IsPolynomialRingsIffPred48 b ≤ IsPolynomialRingsIffPred48 a := by
  have hb : b ≠ 0 := fun e => ha (le_antisymm (e ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨_, h⟩
  · exact absurd h (not_lt.mpr hl)
  · exact neg_le_neg h

theorem combinatorics_graph_eq_lem_4568 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (a * b) = IsPolynomialRingsIffPred48 a + IsPolynomialRingsIffPred48 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

theorem combinatorics_graph_eq_of_abs_sum_lem {ι : Type} (f g : ι → ℤ) (m : ℤ) (hf : {d | f d ≠ 0}.Finite)
    (hg : {d | g d ≠ 0}.Finite) (sf : ∑ᶠ d, f d = 0) (sg : ∑ᶠ d, g d = 0)
    (h : ∀ d, f d ≤ m * g d) (d : ι) : f d = m * g d := by
  set s : Finset ι := insert d (hf.toFinset ∪ hg.toFinset) with hs
  rw [finsum_eq_sum_of_support_subset f (s := s) (fun e he => by
    have : f e ≠ 0 := he
    simp [hs, this])] at sf
  rw [finsum_eq_sum_of_support_subset g (s := s) (fun e he => by
    have : g e ≠ 0 := he
    simp [hs, this])] at sg
  have hz : ∑ e ∈ s, (f e - m * g e) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sf, sg]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonpos (fun e _ => sub_nonpos.mpr (h e))).mp hz d
    (Finset.mem_insert_self _ _)
  exact sub_eq_zero.mp this

theorem combinatorics_graph_le_lem_1666 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) {i : Fin 4}
    (hi : S.polynomial_rings_lt_lem_158 (u i) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (d : S.Dir) : IsPolynomialRingsIffPred48 (norm_le_lem (S.w d) u) ≤ IsPolynomialRingsIffPred48 (S.w d (u i)) := by
  refine combinatorics_graph_ne_zero_lem_288 ((S.w d).ne_zero_iff.mpr (hu i))
    (Finset.le_sup (f := fun k => S.w d (u k)) (Finset.mem_univ i)) ?_
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.w d (u k))
  have hk' : norm_le_lem (S.w d) u = S.w d (u k) := hk
  rw [hk', S.size, S.size, hi]
  exact combinatorics_graph_ne_zero_lem_196 (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (hu k))
    (Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (u k)) (Finset.mem_univ k))

theorem combinatorics_graph_exists_lem_140 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I)
    {x : F} (_hx : x ≠ 0) (m : ℕ) (hm : 0 < m) :
    ∃ d, (m : ℤ) * IsPolynomialRingsIffPred48 (norm_le_lem (S.w d) u) < IsPolynomialRingsIffPred48 (S.w d x) := by
  have hu : ∀ k, u k ≠ 0 := hS.2.1.ne
  obtain ⟨i, j, hi, hc⟩ := hS.2.2.2.2.2.2.1
  have hpos : 0 < S.polynomial_rings_lt_lem_158 (u i) := zero_lt_iff.mpr (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (hu i))
  have hji : S.polynomial_rings_lt_lem_158 (u j) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 u :=
    Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (u k)) (Finset.mem_univ j)
  have hle : S.polynomial_rings_lt_lem_158 (u j / u i) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hpos, hi]
    exact hji
  have hj : S.polynomial_rings_lt_lem_158 (u j) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    refine le_antisymm hji ?_
    have h0 := hc 0
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ hpos, not_lt, hi] at h0
    exact h0
  obtain ⟨d, hd⟩ := combinatorics_graph_exists_lem_506 S hle hc
  by_contra coeff_ne_zero_of_val_lem
  simp only [not_exists, not_lt] at coeff_ne_zero_of_val_lem
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have key : ∀ k, S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u → IsPolynomialRingsIffPred48 (S.w d x) = m * IsPolynomialRingsIffPred48 (S.w d (u k)) := fun k hk =>
    combinatorics_graph_eq_of_abs_sum_lem (fun e => IsPolynomialRingsIffPred48 (S.w e x)) (fun e => IsPolynomialRingsIffPred48 (S.w e (u k))) m (S.fin x)
      (S.fin (u k)) (S.sum x) (S.sum (u k))
      (fun e => (coeff_ne_zero_of_val_lem e).trans (mul_le_mul_of_nonneg_left (combinatorics_graph_le_lem_1666 S u hu hk e) hm'.le)) d
  have hij : IsPolynomialRingsIffPred48 (S.w d (u i)) = IsPolynomialRingsIffPred48 (S.w d (u j)) :=
    mul_left_cancel₀ hm'.ne' ((key i hi).symm.trans (key j hj))
  have hmul := combinatorics_graph_eq_lem_4568 ((S.w d).ne_zero_iff.mpr (div_ne_zero (hu j) (hu i)))
    ((S.w d).ne_zero_iff.mpr (hu i))
  rw [← map_mul, div_mul_cancel₀ _ (hu i)] at hmul
  omega

theorem combinatorics_graph_lt_lem_634 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : matrixLinearDef_900 a < matrixLinearDef_900 b) : a < b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem combinatorics_graph_lt_lem_806 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : matrixLinearDef_900 a = matrixLinearDef_900 b)
    (h : IsPolynomialRingsIffPred48 b < IsPolynomialRingsIffPred48 a) : a < b :=
  lt_of_not_ge fun hba => (combinatorics_graph_le_lem_1236 hb ha hl.symm hba).not_gt h

theorem combinatorics_graph_lt_lem_376 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : IsPolynomialRingsIffPred48 a = IsPolynomialRingsIffPred48 b)
    (h : a < b) : matrixLinearDef_900 a < matrixLinearDef_900 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  rcases Prod.Lex.lt_iff.mp hxy with h | ⟨_, h⟩
  · exact h
  · exact absurd ho (ne_of_lt h)

theorem combinatorics_graph_lt_lem_204 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {x y : F} (h : S.polynomial_rings_lt_lem_158 x < S.polynomial_rings_lt_lem_158 y) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact absurd h (not_lt.mpr zero_le)
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hy)
  refine combinatorics_graph_lt_lem_634 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) ?_
  rw [S.size, S.size]
  exact combinatorics_graph_lt_lem_376 (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr hx) (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr hy)
    (by rw [S.prop_fld_810, S.prop_fld_810]) h

theorem abs_eq_lem_224 {a : Γ} (ha : a ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (a ^ n) = n * IsPolynomialRingsIffPred48 a := by
  induction n with
  | zero =>
    have h := combinatorics_graph_eq_lem_4568 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at h
    simp only [pow_zero, CharP.cast_eq_zero, zero_mul]
    omega
  | succ n ih =>
    rw [pow_succ, combinatorics_graph_eq_lem_4568 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem combinatorics_graph_le_lem_1072 {a b : Γ} (h : a ^ 7 = b ^ 7) : a = b :=
  le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h.le)
    ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h.ge)

theorem combinatorics_graph_eq_lem_5324 {x y e : Γ} (hx : x ≤ e) (hy : y ≤ e) (h : x * y = e ^ 2) :
    x = e := by
  by_contra coeff_ne_zero_of_val_lem
  have hlt : x < e := lt_of_le_of_ne hx coeff_ne_zero_of_val_lem
  rcases eq_or_ne y 0 with h0 | h0
  · rw [h0, mul_zero] at h
    have he : e = 0 := (pow_eq_zero_iff (by norm_num)).mp h.symm
    rw [he] at hx coeff_ne_zero_of_val_lem
    exact coeff_ne_zero_of_val_lem (le_antisymm hx zero_le)
  · have h1 := (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr h0)).trans_le (mul_le_mul_right hy e)
    rw [h, sq] at h1
    exact lt_irrefl _ h1

theorem prod_le_lem_104 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    {i j : Fin 4} (hij : i ≠ j) : w (∏ k, u k) ≤ w (u i) * w (u j) * norm_le_lem w u ^ 2 := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) u hj, map_mul, map_mul, map_prod,
    ← mul_assoc]
  refine mul_le_mul_right ?_ _
  have hc : ((Finset.univ.erase i).erase j).card = 2 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  rw [← hc]
  exact Finset.prod_le_pow_card _ _ _ fun k _ =>
    Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ k)

theorem combinatorics_graph_exists_lem_206 : ∀ k l : Fin 4, k ≠ l →
    ∃ a b, k ≠ a ∧ k ≠ b ∧ l ≠ a ∧ l ≠ b ∧ a ≠ b := by
  decide

theorem combinatorics_graph_eq_lem_456 {k l a b : Fin 4} (h1 : k ≠ l) (h2 : k ≠ a) (h3 : k ≠ b)
    (h4 : l ≠ a) (h5 : l ≠ b) (core_arithmetic_eq_lem_23628 : a ≠ b) :
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ σ 2 = a ∧ σ 3 = b := by
  have hinj : Function.Injective ![k, l, a, b] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl, rfl⟩

theorem combinatorics_graph_not_lem_50 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {u : Fin 4 → F} (hz : ¬ IsCombinatoricsGraphExistsPred20 D w u)
    (ρ : Perm (Fin 4)) : ¬ MatrixLinearExpansionNs D w (u ∘ ρ) := by
  intro h
  refine hz (combinatorics_graph_prop_lem_152 D w u ρ ⟨0, ?_⟩)
  have e : coreArithmeticDef_2112 0 (u ∘ ρ) = u ∘ ρ := by
    funext x
    simp [coreArithmeticDef_2112]
  rw [e]
  exact h.1

theorem combinatorics_graph_ne_zero_lem_236 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (w : Valuation F Γ) {u : Fin 4 → F} (hs : CoreArithmeticOneNs D u) :
    tensor_liouville_eq_lem D w u ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hs.core_arithmetic_exists_lem_1016
  have hN : norm_le_lem w u ≠ 0 := by
    intro h
    have hle : w (u i) ≤ norm_le_lem w u := Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)
    rw [h] at hle
    exact (w.ne_zero_iff.mpr (hs.ne i)) (le_antisymm hle zero_le)
  have hq : u i / u j ≠ 0 := div_ne_zero (hs.ne i) (hs.ne j)
  have ho : artinGaloisDef_26 D (u i / u j) ≠ 0 := div_ne_zero hij hq
  have hp : pp D w u i j ≠ 0 := by
    rw [pp]
    refine div_ne_zero ?_ (pow_ne_zero _ hN)
    exact w.ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (hs.ne i) (hs.ne j)) (pow_ne_zero _ ho))
  have hle : pp D w u i j ≤ tensor_liouville_eq_lem D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  intro h
  rw [h] at hle
  exact hp (le_antisymm hle zero_le)

theorem combinatorics_graph_prop_of_sum_prod_lem_10 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I)
    (hM : IsCombinatoricsGraphPropPred16 u S q0 I) (C : Choice u S q0 I)
    (hg : ¬ S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u) ^ 28 * S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 4 < submodule_eq_lem_242 D S.polynomial_rings_lt_lem_158 u)
    (hsq : S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u),
      u k * C.E k) ^ 14 * S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 4 < submodule_eq_lem_242 D S.polynomial_rings_lt_lem_158 u)
    (d : S.Dir) (hd : 4 * IsPolynomialRingsIffPred48 (norm_le_lem (S.w d) u) < IsPolynomialRingsIffPred48 (S.w d ((∏ i, u i) * artinGaloisDef_1432 D u ^ 7))) :
    ∀ k ∈ I, S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u → IsPolynomialRingsIffPred48 (S.w d (u k)) = IsPolynomialRingsIffPred48 (norm_le_lem (S.w d) u) := by
  intro k hk h_le_hyp_13218
  by_contra coeff_ne_zero_of_val_lem
  have hs : CoreArithmeticOneNs D u := hS.2.1
  have hu : ∀ i, u i ≠ 0 := hs.ne
  obtain ⟨hz, hB, hR, hP, hK, matrix_eq_zero_lem_168⟩ := hM
  have val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 u ≠ 0 := by rw [← h_le_hyp_13218]; exact S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (hu k)
  have h_lt_hyp_628 : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 u := zero_lt_iff.mpr val_fld_4070
  have he0 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ≠ 0 := combinatorics_graph_ne_zero_lem_236 S.polynomial_rings_lt_lem_158 hs
  have hP0 : (∏ i, u i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have h_step_hyp_44336 : S.polynomial_rings_lt_lem_158 2 < 1 := by
    have := S.small
    simpa using this
  have h_eq_hyp_1778 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 14 := by
    rw [PolynomialRingsNs1248, dite_eq_right hz]
    exact congrArg (· ^ 14) (max_eq_left matrix_eq_zero_lem_168)
  have h_le_hyp_8336 : artinGaloisDef_1432 D u ≠ 0 := by
    intro h0
    apply hg
    rw [h0, map_zero, zero_pow (by norm_num), zero_mul, submodule_eq_lem_242]
    exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ he0) (pow_ne_zero _ val_fld_4070))
  have h_le_hyp_7930 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u * norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 4 ≤ S.polynomial_rings_lt_lem_158 ((∏ i, u i) * artinGaloisDef_1432 D u ^ 7) := by
    have h := not_lt.mp hg
    rw [submodule_eq_lem_242] at h
    refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
    rw [map_mul, map_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm (S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 4)]
    exact h
  have h_le_hyp_4510 : S.polynomial_rings_lt_lem_158 ((∏ i, u i) * artinGaloisDef_1432 D u ^ 7) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u * norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 4 := by
    by_contra hgt
    rw [not_le] at hgt
    have h_abs_hyp_36 : ∀ k' ∈ Finset.univ.filter (fun k => S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u),
        S.polynomial_rings_lt_lem_158 (u k' * C.E k') < S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u ^ 2) := by
      intro k' hk'
      rw [Finset.mem_filter] at hk'
      have h_eq_hyp_2426 : nu_2 S.polynomial_rings_lt_lem_158 (u ∘ C.σ k') (C.E k') ≤ PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
        by_cases h : C.σ k' 0 ∈ I
        · exact ((hB _ _ (C.prop_fld_2022 k')).1 h).le
        · exact ((hB _ _ (C.prop_fld_2022 k')).2 h).le
      simp only [nu_2, Function.comp_apply, C.fix, Equiv.prod_comp] at h_eq_hyp_2426
      rw [h_eq_hyp_1778] at h_eq_hyp_2426
      have IsConvexMeasureExistsPred82 : S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * C.E k' ^ 7 / u k') ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2 := by
        refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp ?_
        rw [← pow_mul]
        exact h_eq_hyp_2426
      have e1 : (u k' * C.E k') ^ 7 * (∏ i, u i) ^ 2 =
          u k' ^ 8 * ((∏ i, u i) ^ 2 * C.E k' ^ 7 / u k') := by
        field_simp [hu k']
      have e2 : ((∏ i, u i) * artinGaloisDef_1432 D u ^ 7) ^ 2 = (artinGaloisDef_1432 D u ^ 2) ^ 7 * (∏ i, u i) ^ 2 := by ring
      have h1 : S.polynomial_rings_lt_lem_158 ((u k' * C.E k') ^ 7 * (∏ i, u i) ^ 2) <
          S.polynomial_rings_lt_lem_158 ((artinGaloisDef_1432 D u ^ 2) ^ 7 * (∏ i, u i) ^ 2) := by
        rw [e1, ← e2, map_mul, map_pow S.polynomial_rings_lt_lem_158 (u k') 8, map_pow S.polynomial_rings_lt_lem_158 _ 2, hk'.2]
        calc norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 8 * S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * C.E k' ^ 7 / u k')
            ≤ norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2 := mul_le_mul_right IsConvexMeasureExistsPred82 _
          _ = (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u * norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 4) ^ 2 := by
            rw [mul_pow, ← pow_mul]
            exact mul_comm _ _
          _ < _ := pow_lt_pow_left₀ hgt zero_le (by norm_num)
      rw [map_mul, map_mul] at h1
      have h2 := lt_of_mul_lt_mul_right' h1
      rw [map_pow S.polynomial_rings_lt_lem_158 (u k' * C.E k') 7, map_pow S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u ^ 2) 7] at h2
      exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h2
    have hsum := S.polynomial_rings_lt_lem_158.map_sum_lt (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (pow_ne_zero 2 h_le_hyp_8336)) h_abs_hyp_36
    have matrix_linear_le_lem_250 := S.polynomial_rings_lt_lem_158.map_add_eq_of_lt_left hsum
    rw [matrix_linear_le_lem_250, map_pow S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u) 2, ← pow_mul] at hsq
    exact hg hsq
  have hom : ∀ i j, S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u i / u j)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [div_self (hu i)]
      simp [artinGaloisDef_26]
    by_contra hlt
    rw [not_le] at hlt
    have hpp : pp D S.polynomial_rings_lt_lem_158 u i j ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.polynomial_rings_lt_lem_158 u c.1 c.2) (Finset.mem_univ (i, j))
    rw [pp, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 val_fld_4070))] at hpp
    have h_abs_le_hyp_186 := prod_le_lem_104 S.polynomial_rings_lt_lem_158 u hij
    have hc : S.polynomial_rings_lt_lem_158 (u i) * S.polynomial_rings_lt_lem_158 (u j) * norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (hu i)) (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (hu j)))
        (pow_ne_zero 2 val_fld_4070)
    have key : S.polynomial_rings_lt_lem_158 (u i) * S.polynomial_rings_lt_lem_158 (u j) * norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 2 * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u i / u j)) ^ 7 <
        S.polynomial_rings_lt_lem_158 (u i) * S.polynomial_rings_lt_lem_158 (u j) * norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 2 * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u i / u j)) ^ 7 := by
      calc _ = S.polynomial_rings_lt_lem_158 (u i * u j * artinGaloisDef_26 D (u i / u j) ^ 7) * norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 2 := by
              rw [map_mul, map_mul, map_pow]
              ac_rfl
        _ ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u * norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 2 * norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 2 := mul_le_mul_left hpp _
        _ = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u * norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 4 := by
              rw [mul_assoc, ← pow_add]
        _ ≤ S.polynomial_rings_lt_lem_158 ((∏ i, u i) * artinGaloisDef_1432 D u ^ 7) := h_le_hyp_7930
        _ = S.polynomial_rings_lt_lem_158 (∏ i, u i) * S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u) ^ 7 := by rw [map_mul, map_pow]
        _ ≤ S.polynomial_rings_lt_lem_158 (u i) * S.polynomial_rings_lt_lem_158 (u j) * norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 2 * S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u) ^ 7 :=
              mul_le_mul_left h_abs_le_hyp_186 _
        _ < _ := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt zero_le (by norm_num))
              (zero_lt_iff.mpr hc)
    exact lt_irrefl _ key
  obtain ⟨l, h_diff_hyp_84, h_ne_zero_hyp_608⟩ := combinatorics_graph_exists_lem_264 S u hu d
  have hlt : IsPolynomialRingsIffPred48 (S.w d (u l)) < IsPolynomialRingsIffPred48 (S.w d (u k)) := by
    rw [← h_diff_hyp_84]
    exact lt_of_le_of_ne (combinatorics_graph_le_lem_1666 S u hu h_le_hyp_13218 d) (Ne.symm coeff_ne_zero_of_val_lem)
  have artin_galois_exists_lem_838 : k ≠ l := by
    rintro rfl
    exact lt_irrefl _ hlt
  obtain ⟨a, b, hka, abs_eq_lem_1206, hla, hlb, hab, h_le_hyp_5800⟩ : ∃ a b, k ≠ a ∧ k ≠ b ∧ l ≠ a ∧ l ≠ b ∧
      a ≠ b ∧ S.polynomial_rings_lt_lem_158 (u b) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    obtain ⟨a', b', h1, h2, h3, h4, h5⟩ := combinatorics_graph_exists_lem_206 k l artin_galois_exists_lem_838
    by_cases h : S.polynomial_rings_lt_lem_158 (u a') = norm_le_lem S.polynomial_rings_lt_lem_158 u
    · exact ⟨b', a', h2, h1, h4, h3, Ne.symm h5, h⟩
    · exact ⟨a', b', h1, h2, h3, h4, h5, combinatorics_graph_ne_lem_4 hS a' b' h5
        (lt_of_le_of_ne (Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (u k)) (Finset.mem_univ a')) h)⟩
  obtain ⟨σ, h0, h1, h2, h3⟩ := combinatorics_graph_eq_lem_456 artin_galois_exists_lem_838 hka abs_eq_lem_1206 hla hlb hab
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), τ = σ * swap (0 : Fin 4) 1 := ⟨_, rfl⟩
  have h_eq_hyp_6922 : τ 0 = l := by rw [hτ, Perm.mul_apply, swap_apply_left, h1]
  have hA : IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ σ) (complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / u k) := by
    refine Or.inr ⟨fun i => combinatorics_graph_not_lem_50 hz (σ * swap 1 i.succ), Or.inl ⟨?_, ?_⟩⟩
    · rw [Function.comp_apply, h0, combinatorics_graph_eq_lem_4110]
      exact h_le_hyp_13218
    · rw [Function.comp_apply, h0]
  have hB' : IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ ⇑τ)
      (complexAnalyticDef_2 D S.δ0 q0 (u ∘ ⇑τ) / u l) := by
    refine Or.inr ⟨fun i => combinatorics_graph_not_lem_50 hz (τ * swap 1 i.succ),
      Or.inl ⟨?_, ?_⟩⟩
    · rw [Function.comp_apply, h_eq_hyp_6922, combinatorics_graph_eq_lem_4110]
      exact h_ne_zero_hyp_608.symm
    · rw [Function.comp_apply, h_eq_hyp_6922]
  have h_step_hyp_5446 := (hB σ _ hA).1 (by rw [h0]; exact hk)
  simp only [nu_2, Function.comp_apply, h0, Equiv.prod_comp] at h_step_hyp_5446
  rw [h_eq_hyp_1778] at h_step_hyp_5446
  have val_fld_588 : S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * (complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / u k) ^ 7 / u k) =
      tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2 := by
    refine combinatorics_graph_le_lem_1072 ?_
    rw [h_step_hyp_5446, ← pow_mul]
  have h_step_hyp_55454 : IsPolynomialRingsIffPred48 (S.w d ((∏ i, u i) ^ 2 * (complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / u k) ^ 7 / u k)) = 0 := by
    have := (hR σ _ hA (by rw [h0]; exact hk)).1 d
    simpa only [h0] using this
  have h_step_hyp_52400 : nu_2 S.polynomial_rings_lt_lem_158 (u ∘ ⇑τ) (complexAnalyticDef_2 D S.δ0 q0 (u ∘ ⇑τ) / u l) ≤
      PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    by_cases h : τ 0 ∈ I
    · exact ((hB _ _ hB').1 h).le
    · exact ((hB _ _ hB').2 h).le
  simp only [nu_2, Function.comp_apply, h_eq_hyp_6922, Equiv.prod_comp] at h_step_hyp_52400
  rw [h_eq_hyp_1778] at h_step_hyp_52400
  have hZ2 : S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * (complexAnalyticDef_2 D S.δ0 q0 (u ∘ ⇑τ) / u l) ^ 7 / u l) ≤
      tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2 := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp ?_
    rw [← pow_mul]
    exact h_step_hyp_52400
  have h_step_hyp_6056 : S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * (complexAnalyticDef_2 D S.δ0 q0 (u ∘ ⇑τ) / u l) ^ 7 / u l) =
      tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2 → l ∈ I := by
    intro heq
    by_contra h_step_hyp_28514
    have := (hB _ _ hB').2 (by rw [h_eq_hyp_6922]; exact h_step_hyp_28514)
    simp only [nu_2, Function.comp_apply, h_eq_hyp_6922, Equiv.prod_comp] at this
    rw [heq, h_eq_hyp_1778, ← pow_mul] at this
    exact lt_irrefl _ this
  have h_mem_hyp_3920 : l ∈ I →
      IsPolynomialRingsIffPred48 (S.w d ((∏ i, u i) ^ 2 * (complexAnalyticDef_2 D S.δ0 q0 (u ∘ ⇑τ) / u l) ^ 7 / u l)) = 0 := by
    intro h_step_hyp_28514
    have := (hR _ _ hB' (by rw [h_eq_hyp_6922]; exact h_step_hyp_28514)).1 d
    simpa only [h_eq_hyp_6922] using this
  have h_abs_le_hyp_44 := hK σ (by rw [h0]; exact h_le_hyp_13218) (by rw [h1]; exact h_ne_zero_hyp_608.symm) (by rw [h3]; exact h_le_hyp_5800)
  have eB : complexAnalyticDef_2 D S.δ0 q0 (u ∘ ⇑σ ∘ ⇑(swap (0 : Fin 4) 1)) =
      complexAnalyticDef_2 D S.δ0 q0 (u ∘ ⇑τ) := by rw [hτ]; rfl
  rw [h0, h1, h2, h3, h_eq_hyp_1778, eB] at h_abs_le_hyp_44
  have h_le_hyp_7606 := hu k
  have hul := hu l
  have hua := hu a
  have combinatoricsGraphDef_132 := hu b
  set P := ∏ i, u i with h_step_hyp_50862
  set f1 := complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) with hf1
  set f2 := complexAnalyticDef_2 D S.δ0 q0 (u ∘ ⇑τ) with hf2
  set γ := artinGaloisDef_1432 D u with h_step_hyp_14522
  set h_step_hyp_9052 := artinGaloisDef_1432 D (u ∘ σ) with h_step_hyp_37422
  set O := artinGaloisDef_26 D (u a / u b) with h_step_hyp_53412
  have h_log_le_hyp_1170 : S.polynomial_rings_lt_lem_158 (P ^ 2 * (f1 / u k + u k * f2 / u l ^ 2 - O * h_step_hyp_9052 / u l) ^ 7 / u k) ≤
      S.polynomial_rings_lt_lem_158 2 ^ 7 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2 := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp ?_
    rw [mul_pow, ← pow_mul, ← pow_mul]
    exact h_abs_le_hyp_44
  have h_lt_hyp_52 : S.polynomial_rings_lt_lem_158 (P ^ 2 * (f1 / u k + u k * f2 / u l ^ 2 - O * h_step_hyp_9052 / u l) ^ 7 / u k) <
      S.polynomial_rings_lt_lem_158 (P ^ 2 * (f1 / u k) ^ 7 / u k) := by
    rw [val_fld_588]
    exact h_log_le_hyp_1170.trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 he0))
      (pow_lt_one₀ zero_le h_step_hyp_44336 (by norm_num)))
  simp only [mul_div_right_comm _ _ (u k)] at h_lt_hyp_52
  rw [map_mul, map_mul] at h_lt_hyp_52
  have hX := lt_of_mul_lt_mul_left' h_lt_hyp_52
  rw [map_pow S.polynomial_rings_lt_lem_158 _ 7, map_pow S.polynomial_rings_lt_lem_158 _ 7] at hX
  replace hX := (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hX
  have h_mem_hyp_2608 : S.polynomial_rings_lt_lem_158 (u l * (f1 / u k + u k * f2 / u l ^ 2 - O * h_step_hyp_9052 / u l)) <
      S.polynomial_rings_lt_lem_158 (u l * (f1 / u k)) := by
    rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_left hX (zero_lt_iff.mpr (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr hul))
  have h_tot_deg_le_hyp_96 := combinatorics_graph_lt_lem_204 S d h_mem_hyp_2608
  have eT : u l * (f1 / u k) = u l * (f1 / u k + u k * f2 / u l ^ 2 - O * h_step_hyp_9052 / u l) +
      -(u k * (f2 / u l)) + O * h_step_hyp_9052 := by
    field_simp
    ring
  have h_eq_hyp_1612 : artinGaloisDef_26 D (u k) + artinGaloisDef_26 D (u l) + artinGaloisDef_26 D (u a) + artinGaloisDef_26 D (u b) =
      artinGaloisDef_26 D (u 0) + artinGaloisDef_26 D (u 1) + artinGaloisDef_26 D (u 2) + artinGaloisDef_26 D (u 3) := by
    have := Equiv.sum_comp σ (fun i => artinGaloisDef_26 D (u i))
    rw [Fin.sum_univ_four, Fin.sum_univ_four, h0, h1, h2, h3] at this
    exact this
  have hγs : h_step_hyp_9052 - γ = 2 * (artinGaloisDef_26 D (u k / u 0) + artinGaloisDef_26 D (u a / u 2)) := by
    rw [h_step_hyp_37422, h_step_hyp_14522]
    simp only [artinGaloisDef_1432, Function.comp_apply, h0, h1, h2, h3]
    rw [combinatorics_graph_eq_lem_4314 D h_le_hyp_7606 hul, combinatorics_graph_eq_lem_4314 D hua combinatoricsGraphDef_132,
      combinatorics_graph_eq_lem_4314 D (hu 0) (hu 1), combinatorics_graph_eq_lem_4314 D (hu 2) (hu 3),
      combinatorics_graph_eq_lem_4314 D h_le_hyp_7606 (hu 0), combinatorics_graph_eq_lem_4314 D hua (hu 2)]
    linear_combination (-1 : F) * h_eq_hyp_1612
  have h_step_hyp_43054 : S.w d h_step_hyp_9052 = S.w d γ := by
    have h_deriv_hyp_28 : S.polynomial_rings_lt_lem_158 (h_step_hyp_9052 - γ) < S.polynomial_rings_lt_lem_158 γ := by
      rw [hγs, map_mul]
      calc S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u k / u 0) + artinGaloisDef_26 D (u a / u 2)) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 γ :=
            mul_le_mul_right (S.polynomial_rings_lt_lem_158.map_add_le (hom k 0) (hom a 2)) _
        _ < S.polynomial_rings_lt_lem_158 γ := mul_lt_of_lt_one_left (zero_lt_iff.mpr (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr h_le_hyp_8336)) h_step_hyp_44336
    exact (S.w d).map_eq_of_sub_lt (combinatorics_graph_lt_lem_204 S d h_deriv_hyp_28)
  have h_step_hyp_13724 : P = u k * u l * u a * u b := by
    rw [h_step_hyp_50862, ← Equiv.prod_comp σ u, Fin.prod_univ_four, h0, h1, h2, h3]
  have h_step_hyp_63284 : (u l * (f1 / u k)) ^ 7 * (P ^ 2 / (u k * u l ^ 7)) =
      P ^ 2 * (f1 / u k) ^ 7 / u k := by
    field_simp
  have h_step_hyp_6274 : (u k * (f2 / u l)) ^ 7 * (P ^ 2 / (u k * u l ^ 7)) =
      (u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l) := by
    field_simp
  have h_step_hyp_56254 : (O * γ) ^ 7 * (P ^ 2 / (u k * u l ^ 7)) =
      u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4) := by
    rw [h_step_hyp_13724]
    field_simp
  have hZne : P ^ 2 * (f1 / u k) ^ 7 / u k ≠ 0 := by
    intro h_deriv_hyp_28
    rw [h_deriv_hyp_28, map_zero] at val_fld_588
    exact pow_ne_zero 2 he0 val_fld_588.symm
  have val_fld_2760 : S.polynomial_rings_lt_lem_158 (P * γ ^ 7 / u l ^ 4) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u := by
    rw [map_div₀, map_pow, ← h_ne_zero_hyp_608, div_le_iff₀ (pow_pos h_lt_hyp_628 4)]
    exact h_le_hyp_4510
  have h_eq_hyp_2822 : S.polynomial_rings_lt_lem_158 (u a * u b * O ^ 7 / u l ^ 2) = pp D S.polynomial_rings_lt_lem_158 u a b := by
    rw [pp, h_ne_zero_hyp_608, map_div₀, map_pow S.polynomial_rings_lt_lem_158 (u l) 2]
  have h_eq_hyp_8954 : S.w d (u a * u b * O ^ 7 / u l ^ 2) = pp D (S.w d) u a b := by
    rw [pp, h_diff_hyp_84, map_div₀, map_pow (S.w d) (u l) 2]
  have h_le_hyp_5854 : pp D S.polynomial_rings_lt_lem_158 u a b ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.polynomial_rings_lt_lem_158 u c.1 c.2) (Finset.mem_univ (a, b))
  have h_ne_zero_hyp_604 : S.polynomial_rings_lt_lem_158 (u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4)) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2 := by
    rw [map_mul, h_eq_hyp_2822, sq]
    exact mul_le_mul' h_le_hyp_5854 val_fld_2760
  have hQ : S.w d (u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4)) <
      S.w d (P ^ 2 * (f1 / u k) ^ 7 / u k) := by
    rcases lt_or_eq_of_le h_ne_zero_hyp_604 with hlt' | heq
    · rw [← val_fld_588] at hlt'
      exact combinatorics_graph_lt_lem_204 S d hlt'
    · have h_step_hyp_48448 : u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4) ≠ 0 := by
        intro h_deriv_hyp_28
        rw [h_deriv_hyp_28, map_zero] at heq
        exact pow_ne_zero 2 he0 heq.symm
      obtain ⟨h_step_hyp_56424, h_step_hyp_55748⟩ := mul_ne_zero_iff.mp h_step_hyp_48448
      have h_step_hyp_33840 : pp D S.polynomial_rings_lt_lem_158 u a b = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u := by
        rw [map_mul, h_eq_hyp_2822] at heq
        exact combinatorics_graph_eq_lem_5324 h_le_hyp_5854 val_fld_2760 heq
      have hpd := hP a b h_step_hyp_33840 d
      have h_tot_deg_le_hyp_60 : P * γ ^ 7 ≠ 0 := mul_ne_zero hP0 (pow_ne_zero 7 h_le_hyp_8336)
      have h_step_hyp_49110 : IsPolynomialRingsIffPred48 (S.w d (P * γ ^ 7 / u l ^ 4)) =
          IsPolynomialRingsIffPred48 (S.w d (P * γ ^ 7)) - 4 * IsPolynomialRingsIffPred48 (S.w d (u l)) := by
        rw [map_div₀, combinatorics_graph_eq_lem_6388 ((S.w d).ne_zero_iff.mpr h_tot_deg_le_hyp_60)
          ((S.w d).ne_zero_iff.mpr (pow_ne_zero 4 hul)), map_pow,
          abs_eq_lem_224 ((S.w d).ne_zero_iff.mpr hul)]
        omega
      have h_lt_hyp_46 : 0 < IsPolynomialRingsIffPred48 (S.w d (u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4))) := by
        rw [map_mul, combinatorics_graph_eq_lem_4568 ((S.w d).ne_zero_iff.mpr h_step_hyp_56424)
          ((S.w d).ne_zero_iff.mpr h_step_hyp_55748), h_eq_hyp_8954, h_step_hyp_49110]
        rw [h_diff_hyp_84] at hd
        omega
      refine combinatorics_graph_lt_lem_806 ((S.w d).ne_zero_iff.mpr h_step_hyp_48448)
        ((S.w d).ne_zero_iff.mpr hZne) ?_ (by rw [h_step_hyp_55454]; exact h_lt_hyp_46)
      rw [S.size, S.size, heq, val_fld_588]
  have val_fld_5644 : S.w d (O * h_step_hyp_9052) < S.w d (u l * (f1 / u k)) := by
    have h7 : S.w d (O * h_step_hyp_9052) ^ 7 * S.w d (P ^ 2 / (u k * u l ^ 7)) <
        S.w d (u l * (f1 / u k)) ^ 7 * S.w d (P ^ 2 / (u k * u l ^ 7)) := by
      have matrix_linear_eq_lem_9940 : S.w d (O * h_step_hyp_9052) = S.w d (O * γ) := by rw [map_mul, map_mul, h_step_hyp_43054]
      rw [matrix_linear_eq_lem_9940, ← map_pow, ← map_pow, ← map_mul, ← map_mul, h_step_hyp_56254, h_step_hyp_63284]
      exact hQ
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp (lt_of_mul_lt_mul_right' h7)
  have val_fld_6406 : S.w d (u l * (f1 / u k)) ≤ S.w d (u k * (f2 / u l)) := by
    by_contra hc
    rw [not_le] at hc
    have h3 := (S.w d).map_add_lt ((S.w d).map_add_lt h_tot_deg_le_hyp_96
      (by rw [Valuation.map_neg]; exact hc)) val_fld_5644
    rw [← eT] at h3
    exact lt_irrefl _ h3
  have h_nat_deg_eq_hyp : S.w d (P ^ 2 * (f1 / u k) ^ 7 / u k) ≤
      S.w d ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l)) := by
    rw [← h_step_hyp_63284, ← h_step_hyp_6274, map_mul, map_mul, map_pow, map_pow]
    exact mul_le_mul_left (pow_le_pow_left₀ zero_le val_fld_6406 7) _
  have h_prod_ne_zero_hyp_6 : S.polynomial_rings_lt_lem_158 ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l)) =
      S.polynomial_rings_lt_lem_158 (P ^ 2 * (f2 / u l) ^ 7 / u l) := by
    rw [map_mul, map_pow S.polynomial_rings_lt_lem_158 (u k / u l) 6, map_div₀ S.polynomial_rings_lt_lem_158 (u k) (u l), h_le_hyp_13218, ← h_ne_zero_hyp_608,
      div_self val_fld_4070, one_pow, one_mul]
  have h_step_hyp_30074 : S.polynomial_rings_lt_lem_158 ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l)) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2 := by
    rw [h_prod_ne_zero_hyp_6]
    exact hZ2
  rcases lt_or_eq_of_le h_step_hyp_30074 with hlt' | heq
  · rw [← val_fld_588] at hlt'
    exact absurd h_nat_deg_eq_hyp (not_le.mpr (combinatorics_graph_lt_lem_204 S d hlt'))
  · have h_step_hyp_23826 : S.polynomial_rings_lt_lem_158 (P ^ 2 * (f2 / u l) ^ 7 / u l) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2 := by
      rw [← h_prod_ne_zero_hyp_6]
      exact heq
    have h_step_hyp_28514 := h_step_hyp_6056 h_step_hyp_23826
    have h_step_hyp_8862 : P ^ 2 * (f2 / u l) ^ 7 / u l ≠ 0 := by
      intro h_deriv_hyp_28
      rw [h_deriv_hyp_28, map_zero] at h_step_hyp_23826
      exact pow_ne_zero 2 he0 h_step_hyp_23826.symm
    have h_ne_zero_hyp_1362 : u k / u l ≠ 0 := div_ne_zero h_le_hyp_7606 hul
    have h_nonempty_hyp_16 : (u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 6 h_ne_zero_hyp_1362) h_step_hyp_8862
    have h_lt_hyp_1478 : 0 < IsPolynomialRingsIffPred48 (S.w d ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l))) := by
      rw [map_mul, combinatorics_graph_eq_lem_4568 ((S.w d).ne_zero_iff.mpr (pow_ne_zero 6 h_ne_zero_hyp_1362))
        ((S.w d).ne_zero_iff.mpr h_step_hyp_8862), h_mem_hyp_3920 h_step_hyp_28514, map_pow,
        abs_eq_lem_224 ((S.w d).ne_zero_iff.mpr h_ne_zero_hyp_1362), map_div₀,
        combinatorics_graph_eq_lem_6388 ((S.w d).ne_zero_iff.mpr h_le_hyp_7606) ((S.w d).ne_zero_iff.mpr hul)]
      omega
    exact absurd h_nat_deg_eq_hyp (not_le.mpr (combinatorics_graph_lt_lem_806 ((S.w d).ne_zero_iff.mpr h_nonempty_hyp_16)
      ((S.w d).ne_zero_iff.mpr hZne) (by rw [S.size, S.size, heq, val_fld_588])
      (by rw [h_step_hyp_55454]; exact h_lt_hyp_1478)))

theorem combinatorics_graph_iff_lem_302 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ matrixLinearDef_900 a < matrixLinearDef_900 b ∨ (matrixLinearDef_900 a = matrixLinearDef_900 b ∧ IsPolynomialRingsIffPred48 b < IsPolynomialRingsIffPred48 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_lt_coe,
    neg_lt_neg_iff]
  exact Prod.Lex.lt_iff

theorem combinatorics_graph_eq_lem_2428 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : matrixLinearDef_900 a = matrixLinearDef_900 b)
    (ho : IsPolynomialRingsIffPred48 a = IsPolynomialRingsIffPred48 b) : a = b := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · rcases (combinatorics_graph_iff_lem_302 ha hb).mp h with h | h
    · exact absurd hl (ne_of_lt h)
    · omega
  · rcases (combinatorics_graph_iff_lem_302 hb ha).mp h with h | h
    · exact absurd hl.symm (ne_of_lt h)
    · omega

theorem combinatorics_graph_eq_lem_4426 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a * b) = matrixLinearDef_900 a + matrixLinearDef_900 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem combinatorics_graph_eq_zero_lem_434 : matrixLinearDef_900 (1 : Γ) = 0 ∧ IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  have e : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [e]
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_one]
  exact ⟨rfl, by simp [ofLex_zero]⟩

theorem combinatorics_graph_eq_lem_4296 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a / b) = matrixLinearDef_900 a - matrixLinearDef_900 b := by
  have h := combinatorics_graph_eq_lem_4426 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem abs_ne_zero_lem_54 {a : Γ} (ha : a ≠ 0) (n : ℕ) : matrixLinearDef_900 (a ^ n) = n * matrixLinearDef_900 a := by
  induction n with
  | zero => simp [combinatorics_graph_eq_zero_lem_434.1]
  | succ n ih =>
    rw [pow_succ, combinatorics_graph_eq_lem_4426 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem abs_eq_lem_1534 {a : Γ} (ha : a ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (a ^ n) = n * IsPolynomialRingsIffPred48 a := by
  induction n with
  | zero => simp [combinatorics_graph_eq_zero_lem_434.2]
  | succ n ih =>
    rw [pow_succ, combinatorics_graph_eq_lem_4568 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

def combinatoricsGraphDef_504 (m : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem combinatorics_graph_ne_zero_lem_248 (m : ℤ) :
    combinatoricsGraphDef_504 m ≠ 0 ∧ matrixLinearDef_900 (combinatoricsGraphDef_504 m) = 0 ∧ IsPolynomialRingsIffPred48 (combinatoricsGraphDef_504 m) = m := by
  refine ⟨WithZero.coe_ne_zero, ?_, ?_⟩ <;>
    simp [combinatoricsGraphDef_504, matrixLinearDef_900, IsPolynomialRingsIffPred48]

theorem combinatorics_graph_lt_lem_370 {m m' : ℤ} (h : m < m') : combinatoricsGraphDef_504 m' < combinatoricsGraphDef_504 m := by
  obtain ⟨a0, a1, a2⟩ := combinatorics_graph_ne_zero_lem_248 m
  obtain ⟨matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := combinatorics_graph_ne_zero_lem_248 m'
  exact (combinatorics_graph_iff_lem_302 matrix_linear_eq_lem_4104 a0).mpr (Or.inr ⟨by rw [a1, mvpoly_poly_eq_lem_1986], by rw [a2, polynomial_rings_eq_lem_4406]; exact h⟩)

theorem combinatorics_graph_eq_lem_5154 : combinatoricsGraphDef_504 0 = 1 := by
  obtain ⟨a0, a1, a2⟩ := combinatorics_graph_ne_zero_lem_248 0
  exact combinatorics_graph_eq_lem_2428 a0 one_ne_zero (by rw [a1, combinatorics_graph_eq_zero_lem_434.1])
    (by rw [a2, combinatorics_graph_eq_zero_lem_434.2])

theorem combinatorics_graph_eq_lem_128 (m : ℤ) (n : ℕ) :
    combinatoricsGraphDef_504 m ^ n = combinatoricsGraphDef_504 (n * m) := by
  obtain ⟨a0, a1, a2⟩ := combinatorics_graph_ne_zero_lem_248 m
  obtain ⟨matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := combinatorics_graph_ne_zero_lem_248 (n * m)
  exact combinatorics_graph_eq_lem_2428 (pow_ne_zero _ a0) matrix_linear_eq_lem_4104
    (by rw [abs_ne_zero_lem_54 a0, a1, mvpoly_poly_eq_lem_1986, mul_zero])
    (by rw [abs_eq_lem_1534 a0, a2, polynomial_rings_eq_lem_4406])

theorem combinatorics_graph_le_lem_488 {a : Γ} (ha : a ≠ 0) (hl : matrixLinearDef_900 a = 0) {m : ℤ} (ho : m ≤ IsPolynomialRingsIffPred48 a) :
    a ≤ combinatoricsGraphDef_504 m := by
  obtain ⟨matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := combinatorics_graph_ne_zero_lem_248 m
  rcases ho.lt_or_eq with h | h
  · exact le_of_lt ((combinatorics_graph_iff_lem_302 ha matrix_linear_eq_lem_4104).mpr (Or.inr ⟨by rw [hl, mvpoly_poly_eq_lem_1986], by rw [polynomial_rings_eq_lem_4406]; exact h⟩))
  · exact le_of_eq (combinatorics_graph_eq_lem_2428 ha matrix_linear_eq_lem_4104 (by rw [hl, mvpoly_poly_eq_lem_1986]) (by rw [polynomial_rings_eq_lem_4406, h]))

def CombinatoricsGraphNs62 (a : Γ) : Prop := a = 0 ∨ matrixLinearDef_900 a < 0

theorem CombinatoricsGraphNs62.combinatorics_graph_lt_lem_474 {a : Γ} (h : CombinatoricsGraphNs62 a) (m : ℤ) :
    a < combinatoricsGraphDef_504 m := by
  obtain ⟨matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, -⟩ := combinatorics_graph_ne_zero_lem_248 m
  rcases h with h | h
  · rw [h]
    exact zero_lt_iff.mpr matrix_linear_eq_lem_4104
  · by_cases ha : a = 0
    · rw [ha]
      exact zero_lt_iff.mpr matrix_linear_eq_lem_4104
    · exact (combinatorics_graph_iff_lem_302 ha matrix_linear_eq_lem_4104).mpr (Or.inl (by rw [mvpoly_poly_eq_lem_1986]; exact h))

theorem CombinatoricsGraphNs62.combinatorics_graph_prop_lem_1010 {a b : Γ} (h : CombinatoricsGraphNs62 b) (hab : a ≤ b) :
    CombinatoricsGraphNs62 a := by
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  rcases h with h | h
  · exact absurd (le_antisymm (h ▸ hab) zero_le) ha
  · exact lt_of_le_of_lt (combinatorics_graph_ne_zero_lem_196 ha hab) h

theorem CombinatoricsGraphNs62.combinatorics_graph_prop_lem_408 {a b : Γ} (ha : CombinatoricsGraphNs62 a)
    (hb : CombinatoricsGraphNs62 b) :
    CombinatoricsGraphNs62 (max a b) := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem CombinatoricsGraphNs62.combinatorics_graph_lt_lem_640 {a : Γ} (h : CombinatoricsGraphNs62 a) : a < 1 := by
  have := h.combinatorics_graph_lt_lem_474 0
  rwa [combinatorics_graph_eq_lem_5154] at this

theorem CombinatoricsGraphNs62.combinatorics_graph_prop_lem_36 {a b : Γ} (ha : CombinatoricsGraphNs62 a) (hb : b ≤ 1) :
    CombinatoricsGraphNs62 (a * b) :=
  ha.combinatorics_graph_prop_lem_1010 (mul_le_of_le_one_right' hb)

theorem CombinatoricsGraphNs62.combinatorics_graph_prop_lem_750 {a : Γ} (ha : CombinatoricsGraphNs62 a) {n : ℕ}
    (hn : n ≠ 0) :
    CombinatoricsGraphNs62 (a ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ]
  exact (ha.combinatorics_graph_prop_lem_36 (pow_le_one' ha.combinatorics_graph_lt_lem_640.le k)).combinatorics_graph_prop_lem_1010
    (le_of_eq (mul_comm _ _))

theorem combinatorics_graph_prop_lem_336 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (d : S.Dir) {x y : F} (hy : y ≠ 0)
    (h : S.polynomial_rings_lt_lem_158 x < S.polynomial_rings_lt_lem_158 y) : CombinatoricsGraphNs62 (S.w d (x / y)) := by
  by_cases hx : x = 0
  · left
    simp [hx]
  right
  have hxy : x / y ≠ 0 := div_ne_zero hx hy
  rw [S.size]
  have h1 : S.polynomial_rings_lt_lem_158 (x / y) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr hy))]
    exact h
  rcases (combinatorics_graph_iff_lem_302 (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr hxy) one_ne_zero).mp h1 with h | h
  · rwa [combinatorics_graph_eq_zero_lem_434.1] at h
  · rw [S.prop_fld_810, combinatorics_graph_eq_zero_lem_434.2] at h
    exact absurd h.2 (lt_irrefl 0)

theorem combinatorics_graph_prop_lem_374 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (d : S.Dir) (c : K)
    (h : S.w d (algebraMap K F c) < 1) : CombinatoricsGraphNs62 (S.w d (algebraMap K F c)) := by
  by_cases hc : S.w d (algebraMap K F c) = 0
  · exact Or.inl hc
  right
  rcases (combinatorics_graph_iff_lem_302 hc one_ne_zero).mp h with h | h
  · rwa [combinatorics_graph_eq_zero_lem_434.1] at h
  · rw [S.const, combinatorics_graph_eq_zero_lem_434.2] at h
    exact absurd h.2 (lt_irrefl 0)

theorem combinatorics_graph_lt_lem_156 {a b c : Γ} (_hc : c ≠ 0) (h : a ^ 7 * c < b ^ 7 * c) : a < b := by
  have h1 : a ^ 7 < b ^ 7 := by
    by_contra h2
    exact absurd h (not_lt.mpr (mul_le_mul_of_nonneg_right (not_lt.mp h2) zero_le))
  exact lt_of_pow_lt_pow_left₀ 7 zero_le h1

theorem combinatorics_graph_le_lem_1446 {a b c : Γ} (hc : c ≠ 0) (h : a ^ 7 * c ≤ b ^ 7 * c) : a ≤ b := by
  by_contra h1
  exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (not_le.mp h1) zero_le
    (by norm_num)) (zero_lt_iff.mpr hc)))

theorem combinatorics_graph_ne_zero_lem_344 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I) (hM : IsCombinatoricsGraphPropPred16 u S q0 I) :
    PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 14 ∧ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ≠ 0 := by
  have hs : CoreArithmeticOneNs D u := hS.2.1
  have hsy := hS.1.2.1 K F D u hs S.polynomial_rings_lt_lem_158 S.δ0 q0 S.small S.matrix_linear_eq_lem_1908 hS.2.2.2.1
  have e : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 14 := by
    rw [PolynomialRingsNs1248, dif_neg hM.1]
    show max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u) ^ 14 = _
    rw [max_eq_left hM.2.2.2.2.2]
  refine ⟨e, fun h0 => hsy.1 ?_⟩
  rw [e, h0, zero_pow (by norm_num)]

theorem prod_lt_lem_60 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I) (hM : IsCombinatoricsGraphPropPred16 u S q0 I)
    (C : Choice u S q0 I) (k : Fin 4) :
    (k ∈ I → S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2) ∧
      (k ∉ I → S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2) := by
  have hB := hM.2.1 (C.σ k) (C.E k) (C.prop_fld_2022 k)
  have hp : ∏ i, (u ∘ C.σ k) i = ∏ i, u i := Equiv.prod_comp (C.σ k) u
  have e : nu_2 S.polynomial_rings_lt_lem_158 (u ∘ C.σ k) (C.E k) = S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) ^ 7 := by
    rw [nu_2, hp]
    simp [C.fix k]
  have e2 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 14 = (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2) ^ 7 := by rw [← pow_mul]
  rw [e, (combinatorics_graph_ne_zero_lem_344 hS hM).1, e2] at hB
  rw [C.fix k] at hB
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp (hB.1 hk)
  · exact lt_of_pow_lt_pow_left₀ 7 zero_le (hB.2 hk)

theorem combinatorics_graph_prop_of_sum_prod_lem_12 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I) (hM : IsCombinatoricsGraphPropPred16 u S q0 I)
    (C : Choice u S q0 I)
    (hg : ¬ S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u) ^ 28 * S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 4 < submodule_eq_lem_242 D S.polynomial_rings_lt_lem_158 u)
    (hsq : S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u),
      u k * C.E k) ^ 14 * S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 4 < submodule_eq_lem_242 D S.polynomial_rings_lt_lem_158 u) :
    ∃ linear_recurrence_eq_lem_476 ∈ I, S.polynomial_rings_lt_lem_158 (u linear_recurrence_eq_lem_476) = norm_le_lem S.polynomial_rings_lt_lem_158 u ∧
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u ^ 2) = S.polynomial_rings_lt_lem_158 (u linear_recurrence_eq_lem_476 * C.E linear_recurrence_eq_lem_476) ∧
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u),
        u k * C.E k) < S.polynomial_rings_lt_lem_158 (u linear_recurrence_eq_lem_476 * C.E linear_recurrence_eq_lem_476) ∧
      (∀ k, S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u → k ∉ I → S.polynomial_rings_lt_lem_158 (u k * C.E k) < S.polynomial_rings_lt_lem_158 (u linear_recurrence_eq_lem_476 * C.E linear_recurrence_eq_lem_476)) ∧
      (∀ k ∈ I, S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u → S.polynomial_rings_lt_lem_158 (u k * C.E k) = S.polynomial_rings_lt_lem_158 (u linear_recurrence_eq_lem_476 * C.E linear_recurrence_eq_lem_476)) ∧
      S.polynomial_rings_lt_lem_158 (u linear_recurrence_eq_lem_476 * C.E linear_recurrence_eq_lem_476) ^ 7 * S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 2 = norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2 := by
  have hs : CoreArithmeticOneNs D u := hS.2.1
  set P := ∏ i, u i with hP
  set N := norm_le_lem S.polynomial_rings_lt_lem_158 u with hN
  set e := tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u with he
  set L := Finset.univ.filter (fun k => S.polynomial_rings_lt_lem_158 (u k) = N) with hL
  set err := artinGaloisDef_1432 D u ^ 2 + ∑ k ∈ L, u k * C.E k with h_sum_hyp_8
  have hP0 : S.polynomial_rings_lt_lem_158 P ≠ 0 := S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hs.ne i)
  have hP2 : S.polynomial_rings_lt_lem_158 P ^ 2 ≠ 0 := pow_ne_zero _ hP0
  have val_fld_4070 : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (hs.ne 0)))
    (Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (u k)) (Finset.mem_univ 0)))
  have h_step_hyp_24042 : ∀ k, S.polynomial_rings_lt_lem_158 (u k) = N → S.polynomial_rings_lt_lem_158 (u k * C.E k) ^ 7 * S.polynomial_rings_lt_lem_158 P ^ 2 =
      N ^ 8 * S.polynomial_rings_lt_lem_158 (P ^ 2 * C.E k ^ 7 / u k) := by
    intro k hk
    have e1 : (u k * C.E k) ^ 7 * P ^ 2 = u k ^ 8 * (P ^ 2 * C.E k ^ 7 / u k) := by
      have := hs.ne k
      field_simp
    rw [← map_pow, ← map_pow, ← map_mul, e1, map_mul, map_pow, hk]
  have hX := prod_lt_lem_60 hS hM C
  have mvpoly_poly_supp_mem_lem_114 : submodule_eq_lem_242 D S.polynomial_rings_lt_lem_158 u = (N ^ 8 * e ^ 2) ^ 2 := by
    show e ^ 4 * N ^ 16 = (N ^ 8 * e ^ 2) ^ 2
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm]
  have h_step_hyp_30420 : S.polynomial_rings_lt_lem_158 err ^ 7 * S.polynomial_rings_lt_lem_158 P ^ 2 < N ^ 8 * e ^ 2 := by
    have h := hsq
    rw [mvpoly_poly_supp_mem_lem_114] at h
    have matrix_linear_eq_lem_9940 : S.polynomial_rings_lt_lem_158 err ^ 14 * S.polynomial_rings_lt_lem_158 P ^ 4 = (S.polynomial_rings_lt_lem_158 err ^ 7 * S.polynomial_rings_lt_lem_158 P ^ 2) ^ 2 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [matrix_linear_eq_lem_9940] at h
    exact lt_of_pow_lt_pow_left₀ 2 zero_le h
  have val_fld_1074 : N ^ 8 * e ^ 2 ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u ^ 2) ^ 7 * S.polynomial_rings_lt_lem_158 P ^ 2 := by
    by_contra h
    apply hg
    rw [mvpoly_poly_supp_mem_lem_114]
    have matrix_linear_eq_lem_9940 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u) ^ 28 * S.polynomial_rings_lt_lem_158 P ^ 4 = (S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u ^ 2) ^ 7 * S.polynomial_rings_lt_lem_158 P ^ 2) ^ 2 := by
      rw [map_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [matrix_linear_eq_lem_9940]
    exact pow_lt_pow_left₀ (not_le.mp h) zero_le (by norm_num)
  have h_step_hyp_15596 : ∀ k ∈ I, S.polynomial_rings_lt_lem_158 (u k) = N → S.polynomial_rings_lt_lem_158 (u k * C.E k) ^ 7 * S.polynomial_rings_lt_lem_158 P ^ 2 = N ^ 8 * e ^ 2 :=
    fun k hk hk' => by rw [h_step_hyp_24042 k hk', (hX k).1 hk]
  have h_step_hyp_9576 : ∀ k, S.polynomial_rings_lt_lem_158 (u k) = N → k ∉ I →
      S.polynomial_rings_lt_lem_158 (u k * C.E k) ^ 7 * S.polynomial_rings_lt_lem_158 P ^ 2 < N ^ 8 * e ^ 2 := fun k hk' hk => by
    rw [h_step_hyp_24042 k hk']
    exact mul_lt_mul_of_pos_left ((hX k).2 hk) (zero_lt_iff.mpr (pow_ne_zero _ val_fld_4070))
  have matrix_linear_eq_lem_662 : artinGaloisDef_1432 D u ^ 2 = err - ∑ k ∈ L, u k * C.E k := by rw [h_sum_hyp_8]; ring
  have hex : ∃ linear_recurrence_eq_lem_476 ∈ I, S.polynomial_rings_lt_lem_158 (u linear_recurrence_eq_lem_476) = N := by
    by_contra hno
    push Not at hno
    have hlt : ∀ k ∈ L, S.polynomial_rings_lt_lem_158 (u k * C.E k) < S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u ^ 2) := by
      intro k hk
      have hk' : S.polynomial_rings_lt_lem_158 (u k) = N := (Finset.mem_filter.mp hk).2
      exact combinatorics_graph_lt_lem_156 hP2 (lt_of_lt_of_le (h_step_hyp_9576 k hk' fun h => hno k h hk') val_fld_1074)
    have h_lt_hyp_302 : S.polynomial_rings_lt_lem_158 err < S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u ^ 2) :=
      combinatorics_graph_lt_lem_156 hP2 (lt_of_lt_of_le h_step_hyp_30420 val_fld_1074)
    have hsum : S.polynomial_rings_lt_lem_158 (∑ k ∈ L, u k * C.E k) < S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u ^ 2) :=
      Valuation.map_sum_lt _ (ne_of_gt (lt_of_le_of_lt zero_le h_lt_hyp_302)) hlt
    have h5 := S.polynomial_rings_lt_lem_158.map_sub err (∑ k ∈ L, u k * C.E k)
    rw [← matrix_linear_eq_lem_662] at h5
    exact absurd (lt_of_le_of_lt h5 (max_lt h_lt_hyp_302 hsum)) (lt_irrefl _)
  obtain ⟨linear_recurrence_eq_lem_476, h_mem_hyp_3142, core_arithmetic_exists_lem_758⟩ := hex
  have hA := h_step_hyp_15596 linear_recurrence_eq_lem_476 h_mem_hyp_3142 core_arithmetic_exists_lem_758
  have hAI : ∀ k ∈ I, S.polynomial_rings_lt_lem_158 (u k) = N → S.polynomial_rings_lt_lem_158 (u k * C.E k) = S.polynomial_rings_lt_lem_158 (u linear_recurrence_eq_lem_476 * C.E linear_recurrence_eq_lem_476) :=
    fun k hk hk' => le_antisymm (combinatorics_graph_le_lem_1446 hP2 (by rw [h_step_hyp_15596 k hk hk', hA]))
      (combinatorics_graph_le_lem_1446 hP2 (by rw [h_step_hyp_15596 k hk hk', hA]))
  have hAn : ∀ k, S.polynomial_rings_lt_lem_158 (u k) = N → k ∉ I → S.polynomial_rings_lt_lem_158 (u k * C.E k) < S.polynomial_rings_lt_lem_158 (u linear_recurrence_eq_lem_476 * C.E linear_recurrence_eq_lem_476) :=
    fun k hk' hk => combinatorics_graph_lt_lem_156 hP2 (by rw [hA]; exact h_step_hyp_9576 k hk' hk)
  have h_lt_hyp_450 : S.polynomial_rings_lt_lem_158 err < S.polynomial_rings_lt_lem_158 (u linear_recurrence_eq_lem_476 * C.E linear_recurrence_eq_lem_476) :=
    combinatorics_graph_lt_lem_156 hP2 (by rw [hA]; exact h_step_hyp_30420)
  refine ⟨linear_recurrence_eq_lem_476, h_mem_hyp_3142, core_arithmetic_exists_lem_758, le_antisymm ?_ (combinatorics_graph_le_lem_1446 hP2 (by rw [hA]; exact val_fld_1074)),
    h_lt_hyp_450, hAn, hAI, hA⟩
  rw [matrix_linear_eq_lem_662]
  refine S.polynomial_rings_lt_lem_158.map_sub_le h_lt_hyp_450.le (Valuation.map_sum_le _ fun k hk => ?_)
  have hk' : S.polynomial_rings_lt_lem_158 (u k) = N := (Finset.mem_filter.mp hk).2
  by_cases h_mem_hyp_2954 : k ∈ I
  · exact (hAI k h_mem_hyp_2954 hk').le
  · exact (hAn k hk' h_mem_hyp_2954).le

theorem combinatorics_graph_not_lem_28 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ IsCombinatoricsGraphExistsPred20 D w u) (ρ : Perm (Fin 4)) :
    ¬ MatrixLinearExpansionNs D w (u ∘ ρ) := by
  intro h
  apply hz
  apply combinatorics_graph_prop_lem_152 D w u ρ
  refine ⟨0, ?_⟩
  have e : coreArithmeticDef_2112 0 (u ∘ ρ) = u ∘ ρ := by
    funext x
    simp [coreArithmeticDef_2112]
  rw [e]
  exact h.1

theorem combinatorics_graph_iff_lem_262 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hz : ¬ IsCombinatoricsGraphExistsPred20 D w u) (ρ : Perm (Fin 4))
    (h0 : w (u (ρ 0)) = norm_le_lem w u) (E : F) :
    IsCombinatoricsGraphLtPred2 D w δ q (u ∘ ρ) E ↔ E = complexAnalyticDef_2 D δ q (u ∘ ρ) / u (ρ 0) := by
  have hN : ∀ i : Fin 3, ¬ MatrixLinearExpansionNs D w (coreArithmeticDef_2112 i (u ∘ ρ)) := fun i =>
    combinatorics_graph_not_lem_28 D w u hz (ρ * swap 1 i.succ)
  have h_deriv_hyp_28 : w ((u ∘ ρ) 0) = norm_le_lem w (u ∘ ρ) := by rw [combinatorics_graph_eq_lem_4110]; exact h0
  constructor
  · rintro (⟨hn, -⟩ | ⟨-, ⟨-, hE⟩ | ⟨hlt, -⟩⟩)
    · exact absurd hn (combinatorics_graph_not_lem_28 D w u hz ρ)
    · exact hE
    · exact absurd h_deriv_hyp_28 (ne_of_lt hlt)
  · intro hE
    exact Or.inr ⟨hN, Or.inl ⟨h_deriv_hyp_28, hE⟩⟩

theorem combinatorics_graph_prop_lem_768 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : CoreArithmeticOneNs D u) (σ : Perm (Fin 4)) : CoreArithmeticOneNs D (u ∘ σ) := by
  obtain ⟨i, j, hij⟩ := hs.core_arithmetic_exists_lem_1016
  exact ⟨(Equiv.sum_comp σ u).trans hs.eq, fun i => hs.ne _,
    fun i j h => hs.off _ _ (σ.injective.ne h), σ.symm i, σ.symm j, by simpa using hij⟩

theorem prod_le_lem_24 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I) (hM : IsCombinatoricsGraphPropPred16 u S q0 I)
    (ρ ρ' : Perm (Fin 4)) (hρ : ρ' 0 = ρ 0) (h0 : S.polynomial_rings_lt_lem_158 (u (ρ 0)) = norm_le_lem S.polynomial_rings_lt_lem_158 u) :
    S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * (complexAnalyticDef_2 D S.δ0 q0 (u ∘ ρ) / u (ρ 0) -
      complexAnalyticDef_2 D S.δ0 q0 (u ∘ ρ') / u (ρ 0)) ^ 7 / u (ρ 0)) ^ 7 ≤
      S.polynomial_rings_lt_lem_158 2 ^ 49 * PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
  have hs : CoreArithmeticOneNs D u := hS.2.1
  have artin_galois_eq_lem_4258 := combinatorics_graph_prop_lem_768 hs ρ
  have h_ne_zero_hyp_354 := hS.1.2.2.2.1 K F D (u ∘ ρ) artin_galois_eq_lem_4258 S.polynomial_rings_lt_lem_158 S.δ0 q0 S.small S.matrix_linear_eq_lem_1908 hS.2.2.2.1
  have hsy := hS.1.2.1 K F D u hs S.polynomial_rings_lt_lem_158 S.δ0 q0 S.small S.matrix_linear_eq_lem_1908 hS.2.2.2.1
  have hE := (combinatorics_graph_iff_lem_262 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u hM.1 ρ h0 _).mpr rfl
  have h_deriv_hyp_28 : S.polynomial_rings_lt_lem_158 (u (ρ' 0)) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by rw [hρ]; exact h0
  have h_exp_le_hyp_114 := (combinatorics_graph_iff_lem_262 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u hM.1 ρ' h_deriv_hyp_28 _).mpr rfl
  have e : (u ∘ ρ) ∘ ⇑(ρ⁻¹ * ρ') = u ∘ ρ' := by
    funext x
    simp
  have hτ : (ρ⁻¹ * ρ') 0 = 0 := by
    simp [Perm.mul_apply, hρ]
  have h2 := (h_ne_zero_hyp_354.2 _ hE).2 (ρ⁻¹ * ρ') _ hτ (by rw [e]; exact h_exp_le_hyp_114)
  rw [hsy.2.1 ρ, hρ] at h2
  have hp : ∏ i, (u ∘ ρ) i = ∏ i, u i := Equiv.prod_comp ρ u
  rw [nu_2, hp] at h2
  exact h2

theorem combinatorics_graph_eq_lem_686 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I) {k l : Fin 4} (artin_galois_exists_lem_838 : k ≠ l) :
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ S.polynomial_rings_lt_lem_158 (u (σ 3)) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
  have key : ∀ k l : Fin 4, k ≠ l →
      (swap 0 k * swap 1 (swap 0 k l)) 0 = k ∧ (swap 0 k * swap 1 (swap 0 k l)) 1 = l := by
    decide
  obtain ⟨a0, a1⟩ := key k l artin_galois_exists_lem_838
  set σ := swap 0 k * swap 1 (swap 0 k l)
  by_cases h3 : S.polynomial_rings_lt_lem_158 (u (σ 3)) = norm_le_lem S.polynomial_rings_lt_lem_158 u
  · exact ⟨σ, a0, a1, h3⟩
  · have s0 : (swap (2 : Fin 4) 3) 0 = 0 := by decide
    have s1 : (swap (2 : Fin 4) 3) 1 = 1 := by decide
    have matrix_linear_eq_lem_4104 : (σ * swap (2 : Fin 4) 3) 0 = k := by rw [Perm.mul_apply, s0]; exact a0
    have mvpoly_poly_eq_lem_1986 : (σ * swap (2 : Fin 4) 3) 1 = l := by rw [Perm.mul_apply, s1]; exact a1
    refine ⟨σ * swap 2 3, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, ?_⟩
    have hlt : S.polynomial_rings_lt_lem_158 (u (σ 3)) < norm_le_lem S.polynomial_rings_lt_lem_158 u :=
      lt_of_le_of_ne (Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (u k)) (Finset.mem_univ _)) h3
    have := combinatorics_graph_ne_lem_4 hS (σ 3) (σ 2) (σ.injective.ne (by decide)) hlt
    simpa using this

theorem combinatorics_graph_eq_lem_1450 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (σ : Perm (Fin 4)) :
    artinGaloisDef_1432 D (u ∘ σ) = artinGaloisDef_1432 D u + 2 * (artinGaloisDef_26 D (u (σ 0) / u 0) + artinGaloisDef_26 D (u (σ 2) / u 2)) := by
  have hsum : ∑ m, artinGaloisDef_26 D (u (σ m)) = ∑ m, artinGaloisDef_26 D (u m) := Equiv.sum_comp σ (fun m => artinGaloisDef_26 D (u m))
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
  simp only [artinGaloisDef_1432, Function.comp_apply]
  rw [combinatorics_graph_eq_lem_4314 D (hu (σ 0)) (hu (σ 1)), combinatorics_graph_eq_lem_4314 D (hu (σ 2)) (hu (σ 3)),
    combinatorics_graph_eq_lem_4314 D (hu 0) (hu 1), combinatorics_graph_eq_lem_4314 D (hu 2) (hu 3),
    combinatorics_graph_eq_lem_4314 D (hu (σ 0)) (hu 0), combinatorics_graph_eq_lem_4314 D (hu (σ 2)) (hu 2)]
  linear_combination (-1 : F) * hsum

theorem combinatorics_graph_le_lem_322 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I) (σ : Perm (Fin 4))
    (h0 : S.polynomial_rings_lt_lem_158 (u (σ 0)) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (h1 : S.polynomial_rings_lt_lem_158 (u (σ 1)) = norm_le_lem S.polynomial_rings_lt_lem_158 u) {a b : Fin 4}
    (hab : a ≠ b) : S.polynomial_rings_lt_lem_158 (u (σ 2)) * S.polynomial_rings_lt_lem_158 (u (σ 3)) ≤ S.polynomial_rings_lt_lem_158 (u a) * S.polynomial_rings_lt_lem_158 (u b) := by
  have hle : ∀ m, S.polynomial_rings_lt_lem_158 (u m) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 u := fun m =>
    Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (u k)) (Finset.mem_univ m)
  have key : ∀ a b : Fin 4, a ≠ b → S.polynomial_rings_lt_lem_158 (u b) < norm_le_lem S.polynomial_rings_lt_lem_158 u →
      S.polynomial_rings_lt_lem_158 (u (σ 2)) * S.polynomial_rings_lt_lem_158 (u (σ 3)) ≤ S.polynomial_rings_lt_lem_158 (u a) * S.polynomial_rings_lt_lem_158 (u b) := by
    intro a b hab hb
    have ha : S.polynomial_rings_lt_lem_158 (u a) = norm_le_lem S.polynomial_rings_lt_lem_158 u := combinatorics_graph_ne_lem_4 hS b a (Ne.symm hab) hb
    obtain ⟨m, rfl⟩ : ∃ m, σ m = b := ⟨σ.symm b, by simp⟩
    have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
    rcases hm with rfl | rfl | rfl | rfl
    · exact absurd h0 (ne_of_lt hb)
    · exact absurd h1 (ne_of_lt hb)
    · have h3 : S.polynomial_rings_lt_lem_158 (u (σ 3)) = norm_le_lem S.polynomial_rings_lt_lem_158 u :=
        combinatorics_graph_ne_lem_4 hS (σ 2) (σ 3) (σ.injective.ne (by decide)) hb
      rw [h3, ha, mul_comm]
    · have h2 : S.polynomial_rings_lt_lem_158 (u (σ 2)) = norm_le_lem S.polynomial_rings_lt_lem_158 u :=
        combinatorics_graph_ne_lem_4 hS (σ 3) (σ 2) (σ.injective.ne (by decide)) hb
      rw [h2, ha]
  by_cases hb : S.polynomial_rings_lt_lem_158 (u b) = norm_le_lem S.polynomial_rings_lt_lem_158 u
  · by_cases ha : S.polynomial_rings_lt_lem_158 (u a) = norm_le_lem S.polynomial_rings_lt_lem_158 u
    · rw [ha, hb]
      exact mul_le_mul' (hle _) (hle _)
    · have := key b a (Ne.symm hab) (lt_of_le_of_ne (hle a) ha)
      rwa [mul_comm (S.polynomial_rings_lt_lem_158 (u b))] at this
  · exact key a b hab (lt_of_le_of_ne (hle b) hb)

theorem combinatorics_graph_eq_lem_2970 {F : Type} [Field F] (w : Valuation F Γ) {P x y z : F} (hy : y ≠ 0)
    {N : Γ} (h_le_hyp_5110 : w y = N) (h_le_hyp_13008 : w z = N) :
    w (z * x) ^ 7 * w P ^ 2 = N ^ 8 * w (P ^ 2 * x ^ 7 / y) := by
  have e : (z * x) ^ 7 * P ^ 2 = z ^ 7 * y * (P ^ 2 * x ^ 7 / y) := by
    field_simp
  rw [← map_pow, ← map_pow, ← map_mul, e, map_mul, map_mul, map_pow, h_le_hyp_5110, h_le_hyp_13008, ← pow_succ]

theorem combinatorics_graph_le_lem_1408 {a t e : Γ} (h : a ^ 7 ≤ t ^ 49 * e ^ 14) : a ≤ t ^ 7 * e ^ 2 := by
  have h2 : t ^ 49 * e ^ 14 = (t ^ 7 * e ^ 2) ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [h2] at h
  exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h

theorem combinatorics_graph_le_lem_2594 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {c B : Γ}
    (hx : w x ^ 7 * c ≤ B) (hy : w y ^ 7 * c ≤ B) : w (x + y) ^ 7 * c ≤ B := by
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le (w.map_add x y) 7)
    zero_le) ?_
  rcases le_total (w x) (w y) with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem prod_le_lem_72 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I) (σ : Perm (Fin 4))
    (h0 : S.polynomial_rings_lt_lem_158 (u (σ 0)) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (h1 : S.polynomial_rings_lt_lem_158 (u (σ 1)) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (a b : Fin 4) :
    S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u (σ 2) / u (σ 3)) * artinGaloisDef_26 D (u a / u b)) ^ 7 * S.polynomial_rings_lt_lem_158 (∏ m, u m) ^ 2 ≤
      norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2 := by
  have hs : CoreArithmeticOneNs D u := hS.2.1
  have hu := hs.ne
  by_cases hab : a = b
  · subst hab
    rw [div_self (hu a)]
    simp [artinGaloisDef_26]
  set N := norm_le_lem S.polynomial_rings_lt_lem_158 u
  set e := tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u
  have val_fld_4070 : N ≠ 0 := by
    rw [← h0]
    exact S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (hu _)
  have hpp : ∀ i j, S.polynomial_rings_lt_lem_158 (u i) * S.polynomial_rings_lt_lem_158 (u j) * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u i / u j)) ^ 7 ≤ e * N ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.polynomial_rings_lt_lem_158 u c.1 c.2)
      (Finset.mem_univ (i, j))
    change pp D S.polynomial_rings_lt_lem_158 u i j ≤ e at h
    rw [pp, map_mul, map_mul, map_pow, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ val_fld_4070))] at h
    exact h
  have hP : S.polynomial_rings_lt_lem_158 (∏ m, u m) = N * N * (S.polynomial_rings_lt_lem_158 (u (σ 2)) * S.polynomial_rings_lt_lem_158 (u (σ 3))) := by
    rw [← Equiv.prod_comp σ u, Fin.prod_univ_four, map_mul, map_mul, map_mul, h0, h1, mul_assoc]
  have hq := combinatorics_graph_le_lem_322 hS σ h0 h1 hab
  set a1 := S.polynomial_rings_lt_lem_158 (u (σ 2)) * S.polynomial_rings_lt_lem_158 (u (σ 3))
  set a2 := S.polynomial_rings_lt_lem_158 (u a) * S.polynomial_rings_lt_lem_158 (u b)
  have hA1 : a1 * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u (σ 2) / u (σ 3))) ^ 7 ≤ e * N ^ 2 := hpp (σ 2) (σ 3)
  have hA2 : a2 * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u a / u b)) ^ 7 ≤ e * N ^ 2 := hpp a b
  have e1 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u (σ 2) / u (σ 3)) * artinGaloisDef_26 D (u a / u b)) ^ 7 * S.polynomial_rings_lt_lem_158 (∏ m, u m) ^ 2 =
      (a1 * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u (σ 2) / u (σ 3))) ^ 7) * (a1 * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u a / u b)) ^ 7) *
        (N ^ 2 * N ^ 2) := by
    rw [map_mul, mul_pow, hP]
    simp only [pow_two]
    ac_rfl
  rw [e1]
  calc (a1 * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u (σ 2) / u (σ 3))) ^ 7) * (a1 * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u a / u b)) ^ 7) *
        (N ^ 2 * N ^ 2) ≤ (a1 * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u (σ 2) / u (σ 3))) ^ 7) *
        (a2 * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u a / u b)) ^ 7) * (N ^ 2 * N ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hq zero_le) zero_le) zero_le
    _ ≤ (e * N ^ 2) * (e * N ^ 2) * (N ^ 2 * N ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul' hA1 hA2) zero_le
    _ = N ^ 8 * e ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl

theorem prod_eq_lem_28 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I) (hM : IsCombinatoricsGraphPropPred16 u S q0 I)
    (C : Choice u S q0 I) {k l : Fin 4} (artin_galois_exists_lem_838 : k ≠ l) (hk : S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u)
    (hl : S.polynomial_rings_lt_lem_158 (u l) = norm_le_lem S.polynomial_rings_lt_lem_158 u) :
    ∃ i j : Fin 4, (∏ m, u m) = u k * u l * u i * u j ∧
      (pp D S.polynomial_rings_lt_lem_158 u i j = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u → ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (pp D (S.w d) u i j)) ∧
      S.polynomial_rings_lt_lem_158 (u l * C.E k + u k * C.E l - artinGaloisDef_26 D (u i / u j) * artinGaloisDef_1432 D u) ^ 7 *
        S.polynomial_rings_lt_lem_158 (∏ m, u m) ^ 2 ≤ S.polynomial_rings_lt_lem_158 2 ^ 7 * (norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2) := by
  have hs : CoreArithmeticOneNs D u := hS.2.1
  have hu := hs.ne
  obtain ⟨σ, h0, h1, h3⟩ := combinatorics_graph_eq_lem_686 hS artin_galois_exists_lem_838
  have hR := (combinatorics_graph_ne_zero_lem_344 hS hM).1
  have h_deriv_hyp_28 : S.polynomial_rings_lt_lem_158 (u (σ 0)) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by rw [h0]; exact hk
  have h_eq_hyp_8490 : S.polynomial_rings_lt_lem_158 (u (σ 1)) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by rw [h1]; exact hl
  refine ⟨σ 2, σ 3, ?_, hM.2.2.2.1 _ _, ?_⟩
  · rw [← Equiv.prod_comp σ u, Fin.prod_univ_four, h0, h1]
  set N := norm_le_lem S.polynomial_rings_lt_lem_158 u
  set e := tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u
  set P := ∏ m, u m
  have h_exp_eq_hyp_8 : C.E k = complexAnalyticDef_2 D S.δ0 q0 (u ∘ C.σ k) / u k := by
    have := (combinatorics_graph_iff_lem_262 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u hM.1 (C.σ k) (by rw [C.fix k]; exact hk)
      _).mp (C.prop_fld_2022 k)
    rwa [C.fix k] at this
  have h_step_hyp_4898 : C.E l = complexAnalyticDef_2 D S.δ0 q0 (u ∘ C.σ l) / u l := by
    have := (combinatorics_graph_iff_lem_262 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u hM.1 (C.σ l) (by rw [C.fix l]; exact hl)
      _).mp (C.prop_fld_2022 l)
    rwa [C.fix l] at this
  have abelian_heights_le_lem_112 := prod_le_lem_24 hS hM (C.σ k) σ (by rw [h0, C.fix k])
    (by rw [C.fix k]; exact hk)
  rw [C.fix k, ← h_exp_eq_hyp_8, hR] at abelian_heights_le_lem_112
  have al := prod_le_lem_24 hS hM (C.σ l) (σ * swap 0 1) (by simp [h1, C.fix l])
    (by rw [C.fix l]; exact hl)
  have coreArithmeticDef_776 : complexAnalyticDef_2 D S.δ0 q0 (u ∘ ⇑(σ * swap (0 : Fin 4) 1)) = complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) := rfl
  rw [C.fix l, ← h_step_hyp_4898, hR, coreArithmeticDef_776] at al
  have hK : S.polynomial_rings_lt_lem_158 (P ^ 2 * (complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / u k +
          u k * complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 -
          artinGaloisDef_26 D (u (σ 2) / u (σ 3)) * artinGaloisDef_1432 D (u ∘ σ) / u l) ^ 7 / u k) ^ 7 ≤
        S.polynomial_rings_lt_lem_158 2 ^ 49 * e ^ 14 := by
    have := hM.2.2.2.2.1 σ h_deriv_hyp_28 h_eq_hyp_8490 h3
    rwa [h0, h1, hR] at this
  have fin : ∀ {x y z : F}, y ≠ 0 → S.polynomial_rings_lt_lem_158 y = N → S.polynomial_rings_lt_lem_158 z = N →
      S.polynomial_rings_lt_lem_158 (P ^ 2 * x ^ 7 / y) ^ 7 ≤ S.polynomial_rings_lt_lem_158 2 ^ 49 * e ^ 14 →
      S.polynomial_rings_lt_lem_158 (z * x) ^ 7 * S.polynomial_rings_lt_lem_158 P ^ 2 ≤ S.polynomial_rings_lt_lem_158 2 ^ 7 * (N ^ 8 * e ^ 2) := by
    intro x y z hy h_le_hyp_5110 h_le_hyp_13008 h
    rw [combinatorics_graph_eq_lem_2970 S.polynomial_rings_lt_lem_158 hy h_le_hyp_5110 h_le_hyp_13008, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (combinatorics_graph_le_lem_1408 h) zero_le
  have mvpoly_poly_eq_lem_1986 := fin (hu k) hk hl hK
  have polynomial_rings_eq_lem_4406 := fin (hu k) hk hl abelian_heights_le_lem_112
  have polynomial_rings_eq_lem_3516 := fin (hu l) hl hk al
  have two : ∀ a b : Fin 4, S.polynomial_rings_lt_lem_158 (2 * (artinGaloisDef_26 D (u (σ 2) / u (σ 3)) * artinGaloisDef_26 D (u a / u b))) ^ 7 *
      S.polynomial_rings_lt_lem_158 P ^ 2 ≤ S.polynomial_rings_lt_lem_158 2 ^ 7 * (N ^ 8 * e ^ 2) := by
    intro a b
    rw [map_mul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (prod_le_lem_72 hS σ h_deriv_hyp_28 h_eq_hyp_8490 a b) zero_le
  have polynomial_rings_exists_lem_690 := combinatorics_graph_le_lem_2594 S.polynomial_rings_lt_lem_158 (two (σ 0) 0) (two (σ 2) 2)
  have ident : u l * C.E k + u k * C.E l - artinGaloisDef_26 D (u (σ 2) / u (σ 3)) * artinGaloisDef_1432 D u =
      u l * (complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / u k +
          u k * complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 -
          artinGaloisDef_26 D (u (σ 2) / u (σ 3)) * artinGaloisDef_1432 D (u ∘ σ) / u l) +
        u l * (C.E k - complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / u k) +
        u k * (C.E l - complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l) +
        (2 * (artinGaloisDef_26 D (u (σ 2) / u (σ 3)) * artinGaloisDef_26 D (u (σ 0) / u 0)) +
          2 * (artinGaloisDef_26 D (u (σ 2) / u (σ 3)) * artinGaloisDef_26 D (u (σ 2) / u 2))) := by
    rw [combinatorics_graph_eq_lem_1450 D u hu σ]
    have := hu k
    have := hu l
    field_simp
    ring
  rw [ident]
  exact combinatorics_graph_le_lem_2594 S.polynomial_rings_lt_lem_158
    (combinatorics_graph_le_lem_2594 S.polynomial_rings_lt_lem_158 (combinatorics_graph_le_lem_2594 S.polynomial_rings_lt_lem_158 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406) polynomial_rings_eq_lem_3516) polynomial_rings_exists_lem_690

theorem combinatorics_graph_le_lem_1128 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {B : Γ}
    (hx : w x ^ 7 ≤ B) (hy : w y ^ 7 ≤ B) : w (x + y) ^ 7 ≤ B := by
  refine le_trans (pow_le_pow_left₀ zero_le (w.map_add x y) 7) ?_
  rcases le_total (w x) (w y) with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem combinatorics_graph_le_lem_2202 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {B : Γ}
    (hx : w x ^ 7 ≤ B) (hy : w y ^ 7 ≤ B) : w (x - y) ^ 7 ≤ B := by
  rw [sub_eq_add_neg]
  exact combinatorics_graph_le_lem_1128 w hx (by rwa [Valuation.map_neg])

theorem sum_le_lem_184 {F ι : Type} [Field F] (w : Valuation F Γ) (s : Finset ι) (f : ι → F)
    {B : Γ} (h : ∀ i ∈ s, w (f i) ^ 7 ≤ B) : w (∑ i ∈ s, f i) ^ 7 ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact combinatorics_graph_le_lem_1128 w (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem sum_mem_lem_1502 {F ι : Type} [Field F] (w : Valuation F Γ) (s : Finset ι)
    (f : ι → F) (h : ∀ i ∈ s, CombinatoricsGraphNs62 (w (f i))) :
    CombinatoricsGraphNs62 (w (∑ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [CombinatoricsGraphNs62]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((h a (Finset.mem_insert_self a s)).combinatorics_graph_prop_lem_408
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).combinatorics_graph_prop_lem_1010 (w.map_add _ _)

theorem combinatorics_graph_prop_lem_1282 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hx : CombinatoricsGraphNs62 (w x)) (hy : CombinatoricsGraphNs62 (w y)) :
    CombinatoricsGraphNs62 (w (x + y)) := (hx.combinatorics_graph_prop_lem_408 hy).combinatorics_graph_prop_lem_1010 (w.map_add _ _)

theorem combinatorics_graph_prop_lem_1242 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hx : CombinatoricsGraphNs62 (w x)) (hy : CombinatoricsGraphNs62 (w y)) :
    CombinatoricsGraphNs62 (w (x - y)) := (hx.combinatorics_graph_prop_lem_408 hy).combinatorics_graph_prop_lem_1010 (w.map_sub _ _)

theorem abs_le_lem_1388 {F : Type} [Field F] (w : Valuation F Γ) (m : ℕ) : w (m : F) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    exact w.map_add_le ih (by rw [map_one])

theorem combinatorics_graph_exists_lem_304 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (d : S.Dir) (h2 : CombinatoricsGraphNs62 (S.w d 2))
    {a y h_step_hyp_59176 : F} {c : K} {n : ℤ} (hn : 0 < n) (ha : S.w d a = 1)
    (hc : S.w d (algebraMap K F c) = 1) (hδ : CombinatoricsGraphNs62 (S.w d h_step_hyp_59176))
    (hy : y ^ 7 = a * (algebraMap K F c + h_step_hyp_59176))
    (hay : S.w d (a + y) ^ 7 ≤ combinatoricsGraphDef_504 n) :
    ∃ (κ : K) (η g r : F), a * y = algebraMap K F κ + η ^ 8 * g + r ∧ S.w d g ≤ 1 ∧
      S.w d η ^ 14 ≤ combinatoricsGraphDef_504 n ∧ CombinatoricsGraphNs62 (S.w d r) := by
  set v := S.w d
  set C := algebraMap K F c with hC
  have val_fld_5594 : C ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact zero_ne_one hc
  have h_lt_hyp_1036 : combinatoricsGraphDef_504 n < 1 := by
    rw [← combinatorics_graph_eq_lem_5154]
    exact combinatorics_graph_lt_lem_370 hn
  have hv1 : v (C + h_step_hyp_59176) = 1 := by
    rw [add_comm, v.map_add_eq_of_lt_right (by rw [hc]; exact hδ.combinatorics_graph_lt_lem_640), hc]
  have hy1 : v y = 1 := by
    have h7 : v y ^ 7 = 1 ^ 7 := by rw [← map_pow, hy, map_mul, ha, hv1, one_pow, one_mul]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h7
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hy1
    exact zero_ne_one hy1
  have core_arithmetic_eq_lem_18972 : y ^ 6 + C = (C * (a + y) + a * h_step_hyp_59176) / y := by
    field_simp
    linear_combination hy
  have core_arithmetic_eq_lem_23628 : v (y ^ 6 + C) ^ 7 ≤ combinatoricsGraphDef_504 n := by
    rw [core_arithmetic_eq_lem_18972, map_div₀, hy1, div_one]
    refine combinatorics_graph_le_lem_1128 v ?_ ?_
    · rw [map_mul, hc, one_mul]
      exact hay
    · rw [map_mul, ha, one_mul]
      exact (hδ.combinatorics_graph_prop_lem_750 (by norm_num)).combinatorics_graph_lt_lem_474 n |>.le
  obtain ⟨c', hc'⟩ := S.value d y (le_of_eq hy1)
  set cc := algebraMap K F c' with hcc
  set η := y - cc with hη
  have h_le_hyp_6070 : v η < 1 := hc'
  have h_step_hyp_44146 : v cc = 1 := by
    have : v (cc - y) < v y := by rw [v.map_sub_swap, hy1]; exact h_le_hyp_6070
    rw [v.map_eq_of_sub_lt this, hy1]
  have h_step_hyp_58692 : v cc ≤ 1 := le_of_eq h_step_hyp_44146
  have h_le_hyp_12562 : v η ≤ 1 := le_of_lt h_le_hyp_6070
  have hyc : y = cc + η := by rw [hη]; ring
  have hQ : ∀ (m : ℕ) (i j : ℕ), v ((m : F) * cc ^ i * η ^ j) ≤ 1 := by
    intro m i j
    rw [map_mul, map_mul, map_pow, map_pow]
    exact mul_le_one' (mul_le_one' (abs_le_lem_1388 v m) (pow_le_one' h_step_hyp_58692 i))
      (pow_le_one' h_le_hyp_12562 j)
  set T := cc ^ 4 * η ^ 2 + (cc ^ 2 * η ^ 4 + η ^ 6) with hT
  set Q := ((3 : ℕ) : F) * cc ^ 5 * η ^ 1 + ((7 : ℕ) : F) * cc ^ 4 * η ^ 2 +
    ((10 : ℕ) : F) * cc ^ 3 * η ^ 3 + ((7 : ℕ) : F) * cc ^ 2 * η ^ 4 +
    ((3 : ℕ) : F) * cc ^ 1 * η ^ 5 with h_step_hyp_55996
  have h_step_hyp_9322 : v Q ≤ 1 := by
    refine v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le ?_ ?_) ?_) ?_) ?_ <;>
      exact hQ _ _ _
  have h_step_hyp_45854 : y ^ 6 + C = (cc ^ 6 + C) + T + 2 * Q := by
    rw [hyc, hT, h_step_hyp_55996]
    push_cast
    ring
  have val_fld_6406 : v T = v η ^ 2 := by
    by_cases h_lt_hyp_1032 : η = 0
    · rw [hT, h_lt_hyp_1032]
      simp
    have hpos : 0 < v η := zero_lt_iff.mpr (v.ne_zero_iff.mpr h_lt_hyp_1032)
    have hlt : v (cc ^ 2 * η ^ 4 + η ^ 6) < v (cc ^ 4 * η ^ 2) := by
      rw [map_mul, map_pow, map_pow, h_step_hyp_44146, one_pow, one_mul]
      have h_step_hyp_3296 : v (cc ^ 2 * η ^ 4 + η ^ 6) ≤ v η ^ 4 :=
        v.map_add_le (by rw [map_mul, map_pow, map_pow, h_step_hyp_44146, one_pow, one_mul])
          (by rw [map_pow]; exact pow_le_pow_right_of_le_one' h_le_hyp_12562 (by norm_num))
      exact lt_of_le_of_lt h_step_hyp_3296 (pow_lt_pow_right_of_lt_one₀ hpos h_le_hyp_6070 (by norm_num))
    rw [hT, v.map_add_eq_of_lt_left hlt, map_mul, map_pow, map_pow, h_step_hyp_44146, one_pow, one_mul]
  have h_le_hyp_4116 : CombinatoricsGraphNs62 (v (2 * Q)) := by
    rw [map_mul]
    exact h2.combinatorics_graph_prop_lem_36 h_step_hyp_9322
  have schemes_curves_mem_lem_272 : CombinatoricsGraphNs62 (v (algebraMap K F (c' ^ 6 + c))) := by
    apply combinatorics_graph_prop_lem_374 S d
    have e1 : algebraMap K F (c' ^ 6 + c) = (y ^ 6 + C) - T - 2 * Q := by
      rw [h_step_hyp_45854, map_add, map_pow]
      ring
    rw [e1]
    refine lt_of_le_of_lt (v.map_sub _ _) (max_lt (lt_of_le_of_lt (v.map_sub _ _)
      (max_lt ?_ ?_)) h_le_hyp_4116.combinatorics_graph_lt_lem_640)
    · exact lt_of_pow_lt_pow_left₀ 7 zero_le (by rw [one_pow]; exact lt_of_le_of_lt core_arithmetic_eq_lem_23628 h_lt_hyp_1036)
    · rw [val_fld_6406]
      exact pow_lt_one₀ zero_le h_le_hyp_6070 (by norm_num)
  have h_le_hyp_514 : v η ^ 14 ≤ combinatoricsGraphDef_504 n := by
    have e1 : T = (y ^ 6 + C) - algebraMap K F (c' ^ 6 + c) - 2 * Q := by
      rw [h_step_hyp_45854, map_add, map_pow]
      ring
    have : v T ^ 7 ≤ combinatoricsGraphDef_504 n := by
      rw [e1]
      exact combinatorics_graph_le_lem_2202 v (combinatorics_graph_le_lem_2202 v core_arithmetic_eq_lem_23628
        ((schemes_curves_mem_lem_272.combinatorics_graph_prop_lem_750 (by norm_num)).combinatorics_graph_lt_lem_474 n).le)
        ((h_le_hyp_4116.combinatorics_graph_prop_lem_750 (by norm_num)).combinatorics_graph_lt_lem_474 n).le
    rw [val_fld_6406, ← pow_mul] at this
    exact this
  set CoreArithmeticNs2690 := ((4 : ℕ) : F) * cc ^ 7 * η ^ 1 + ((14 : ℕ) : F) * cc ^ 6 * η ^ 2 +
    ((28 : ℕ) : F) * cc ^ 5 * η ^ 3 + ((35 : ℕ) : F) * cc ^ 4 * η ^ 4 +
    ((28 : ℕ) : F) * cc ^ 3 * η ^ 5 + ((14 : ℕ) : F) * cc ^ 2 * η ^ 6 +
    ((4 : ℕ) : F) * cc ^ 1 * η ^ 7 with h_step_hyp_33192
  have h_le_hyp_4520 : v CoreArithmeticNs2690 ≤ 1 := by
    refine v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le
      (v.map_add_le ?_ ?_) ?_) ?_) ?_) ?_) ?_ <;> exact hQ _ _ _
  refine ⟨c' ^ 8 / c, η, C⁻¹, (2 * CoreArithmeticNs2690 - a * h_step_hyp_59176 * y) / C, ?_, ?_, h_le_hyp_514, ?_⟩
  · have witt_subspace_eq_lem_2668 : y ^ 8 = cc ^ 8 + η ^ 8 + 2 * CoreArithmeticNs2690 := by
      rw [hyc, h_step_hyp_33192]
      push_cast
      ring
    have h_step_hyp_2690 : a * y = (y ^ 8 - a * h_step_hyp_59176 * y) / C := by
      rw [eq_div_iff val_fld_5594]
      linear_combination (-y) * hy
    rw [map_div₀, map_pow, h_step_hyp_2690, witt_subspace_eq_lem_2668]
    ring
  · rw [map_inv₀, hc, inv_one]
  · rw [map_div₀, hc, div_one]
    refine combinatorics_graph_prop_lem_1242 v (by rw [map_mul]; exact h2.combinatorics_graph_prop_lem_36 h_le_hyp_4520) ?_
    rw [map_mul, map_mul, ha, hy1, one_mul, mul_one]
    exact hδ

theorem combinatorics_graph_eq_lem_114 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (d : S.Dir)
    {k : Fin 4} (hk : S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (ho : IsPolynomialRingsIffPred48 (S.w d (u k)) = IsPolynomialRingsIffPred48 (norm_le_lem (S.w d) u)) :
    S.w d (u k) = norm_le_lem (S.w d) u := by
  obtain ⟨a, ha, ha0⟩ := combinatorics_graph_exists_lem_264 S u hu d
  rw [ha] at ho ⊢
  refine combinatorics_graph_eq_lem_2428 ((S.w d).ne_zero_iff.mpr (hu k)) ((S.w d).ne_zero_iff.mpr (hu a))
    ?_ ho
  rw [S.size, S.size, hk, ha0]

theorem combinatorics_graph_eq_lem_2914 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (d : S.Dir) (c : K)
    (h : S.polynomial_rings_lt_lem_158 (algebraMap K F c) = 1) : S.w d (algebraMap K F c) = 1 := by
  have h0 : algebraMap K F c ≠ 0 := by
    intro h'
    rw [h', map_zero] at h
    exact zero_ne_one h
  refine combinatorics_graph_eq_lem_2428 ((S.w d).ne_zero_iff.mpr h0) one_ne_zero ?_ ?_
  · rw [S.size, h]
  · rw [S.const, combinatorics_graph_eq_zero_lem_434.2]

theorem combinatorics_graph_eq_lem_2146 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (d : S.Dir) {G U X : F} {e N : Γ} {n : ℤ}
    (he : e ≠ 0) (hN : N ≠ 0) (hG : S.polynomial_rings_lt_lem_158 G = e * N ^ 4) (hU : S.polynomial_rings_lt_lem_158 U = N) (hX : S.polynomial_rings_lt_lem_158 X = e ^ 2)
    (h_eq_hyp_7670 : IsPolynomialRingsIffPred48 (S.w d G) = 4 * IsPolynomialRingsIffPred48 (S.w d U) + n) (h_mem_hyp_2866 : IsPolynomialRingsIffPred48 (S.w d X) = 0) :
    S.w d (G ^ 2 / (U ^ 8 * X)) = combinatoricsGraphDef_504 (2 * n) := by
  have h_ne_zero_hyp_1506 : G ≠ 0 := fun h => by
    rw [h, map_zero] at hG
    exact mul_ne_zero he (pow_ne_zero _ hN) hG.symm
  have h_le_hyp_6554 : U ≠ 0 := fun h => by rw [h, map_zero] at hU; exact hN hU.symm
  have h_step_hyp_61424 : X ≠ 0 := fun h => by rw [h, map_zero] at hX; exact pow_ne_zero _ he hX.symm
  have IsConvexMeasureExistsPred82 : G ^ 2 / (U ^ 8 * X) ≠ 0 := div_ne_zero (pow_ne_zero _ h_ne_zero_hyp_1506)
    (mul_ne_zero (pow_ne_zero _ h_le_hyp_6554) h_step_hyp_61424)
  obtain ⟨t0, t1, t2⟩ := combinatorics_graph_ne_zero_lem_248 (2 * n)
  have h_step_hyp_41610 : S.polynomial_rings_lt_lem_158 (G ^ 2 / (U ^ 8 * X)) = 1 := by
    rw [map_div₀, map_mul, map_pow, map_pow, hG, hU, hX,
      div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ hN) (pow_ne_zero _ he)), mul_pow, ← pow_mul,
      mul_comm]
  have core_arithmetic_eq_lem_15176 : ∀ x : F, x ≠ 0 → S.w d x ≠ 0 := fun x hx => (S.w d).ne_zero_iff.mpr hx
  refine combinatorics_graph_eq_lem_2428 (core_arithmetic_eq_lem_15176 _ IsConvexMeasureExistsPred82) t0 ?_ ?_
  · rw [S.size, h_step_hyp_41610, combinatorics_graph_eq_zero_lem_434.1, t1]
  · rw [t2, map_div₀, combinatorics_graph_eq_lem_6388 (core_arithmetic_eq_lem_15176 _ (pow_ne_zero _ h_ne_zero_hyp_1506))
      (core_arithmetic_eq_lem_15176 _ (mul_ne_zero (pow_ne_zero _ h_le_hyp_6554) h_step_hyp_61424)), map_mul,
      combinatorics_graph_eq_lem_4568 (core_arithmetic_eq_lem_15176 _ (pow_ne_zero _ h_le_hyp_6554)) (core_arithmetic_eq_lem_15176 _ h_step_hyp_61424), map_pow, map_pow,
      abs_eq_lem_1534 (core_arithmetic_eq_lem_15176 _ h_ne_zero_hyp_1506), abs_eq_lem_1534 (core_arithmetic_eq_lem_15176 _ h_le_hyp_6554), h_eq_hyp_7670, h_mem_hyp_2866]
    push_cast
    ring

theorem combinatorics_graph_le_lem_2448 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (d : S.Dir) {Y H B X : F} {e : Γ} {n : ℤ}
    (he : e ≠ 0) (hY : S.polynomial_rings_lt_lem_158 Y ≤ e) (h_tot_deg_le_hyp_96 : S.polynomial_rings_lt_lem_158 Y = e → 0 ≤ IsPolynomialRingsIffPred48 (S.w d Y)) (hH : S.polynomial_rings_lt_lem_158 H = e)
    (h_step_hyp_52890 : IsPolynomialRingsIffPred48 (S.w d H) = n) (hB : S.polynomial_rings_lt_lem_158 B = 1) (h_step_hyp_16512 : S.w d B = 1) (hX : S.polynomial_rings_lt_lem_158 X = e ^ 2)
    (h_mem_hyp_2866 : IsPolynomialRingsIffPred48 (S.w d X) = 0) : S.w d (Y * H * B / X) ≤ combinatoricsGraphDef_504 n := by
  by_cases h_mem_hyp_2608 : Y = 0
  · rw [h_mem_hyp_2608, zero_mul, zero_mul, zero_div, map_zero]
    exact zero_le
  have h_ne_zero_hyp_280 : H ≠ 0 := fun h => by rw [h, map_zero] at hH; exact he hH.symm
  have hB0 : B ≠ 0 := fun h => by rw [h, map_zero] at hB; exact zero_ne_one hB
  have h_step_hyp_61424 : X ≠ 0 := fun h => by rw [h, map_zero] at hX; exact pow_ne_zero _ he hX.symm
  have core_arithmetic_eq_lem_15176 : ∀ x : F, x ≠ 0 → S.w d x ≠ 0 := fun x hx => (S.w d).ne_zero_iff.mpr hx
  have IsConvexMeasureExistsPred82 : Y * H * B / X ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero h_mem_hyp_2608 h_ne_zero_hyp_280) hB0) h_step_hyp_61424
  have h_step_hyp_41610 : S.polynomial_rings_lt_lem_158 (Y * H * B / X) = S.polynomial_rings_lt_lem_158 Y * e / e ^ 2 := by
    rw [map_div₀, map_mul, map_mul, hH, hB, hX, mul_one]
  have hle : S.polynomial_rings_lt_lem_158 (Y * H * B / X) ≤ 1 := by
    rw [h_step_hyp_41610, div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero _ he)), pow_two]
    exact mul_le_mul_of_nonneg_right hY zero_le
  rcases hle.lt_or_eq with hlt | heq
  · have := combinatorics_graph_prop_lem_336 S d one_ne_zero (x := Y * H * B / X) (by rwa [map_one])
    rw [div_one] at this
    exact (this.combinatorics_graph_lt_lem_474 n).le
  · have h_diff_on_diff_hyp_14 : S.polynomial_rings_lt_lem_158 Y = e := by
      rw [h_step_hyp_41610, div_eq_one_iff_eq (pow_ne_zero _ he), pow_two] at heq
      exact mul_right_cancel₀ he heq
    refine combinatorics_graph_le_lem_488 (core_arithmetic_eq_lem_15176 _ IsConvexMeasureExistsPred82) (by rw [S.size, heq, combinatorics_graph_eq_zero_lem_434.1]) ?_
    rw [map_div₀, combinatorics_graph_eq_lem_6388 (core_arithmetic_eq_lem_15176 _ (mul_ne_zero (mul_ne_zero h_mem_hyp_2608 h_ne_zero_hyp_280) hB0)) (core_arithmetic_eq_lem_15176 _ h_step_hyp_61424),
      map_mul, map_mul, combinatorics_graph_eq_lem_4568 (mul_ne_zero (core_arithmetic_eq_lem_15176 _ h_mem_hyp_2608) (core_arithmetic_eq_lem_15176 _ h_ne_zero_hyp_280)) (core_arithmetic_eq_lem_15176 _ hB0),
      combinatorics_graph_eq_lem_4568 (core_arithmetic_eq_lem_15176 _ h_mem_hyp_2608) (core_arithmetic_eq_lem_15176 _ h_ne_zero_hyp_280), h_step_hyp_16512, combinatorics_graph_eq_zero_lem_434.2, h_step_hyp_52890, h_mem_hyp_2866]
    have := h_tot_deg_le_hyp_96 h_diff_on_diff_hyp_14
    omega

theorem combinatorics_graph_eq_lem_1422 {F : Type} [Field F] (ul h_exists_hyp_138 MatrixLinearNs2678 SchemesCurvesNs264 P cl coreArithmeticDef_926 : F) (h1 : ul ≠ 0)
    (h2 : h_exists_hyp_138 ≠ 0) (h4 : SchemesCurvesNs264 ≠ 0) (h5 : P ≠ 0) (h7 : coreArithmeticDef_926 ≠ 0) :
    (MatrixLinearNs2678 / SchemesCurvesNs264) ^ 7 = ul / h_exists_hyp_138 * (cl / coreArithmeticDef_926 + ((P ^ 2 * MatrixLinearNs2678 ^ 7 / ul - cl) * coreArithmeticDef_926 -
      (P ^ 2 * SchemesCurvesNs264 ^ 7 / h_exists_hyp_138 - coreArithmeticDef_926) * cl) / ((P ^ 2 * SchemesCurvesNs264 ^ 7 / h_exists_hyp_138) * coreArithmeticDef_926)) := by
  field_simp
  ring

theorem combinatorics_graph_prop_lem_630 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I) (hM : IsCombinatoricsGraphPropPred16 u S q0 I)
    (C : Choice u S q0 I) (d : S.Dir) {linear_recurrence_eq_lem_476 l : Fin 4} (h_mem_hyp_3142 : linear_recurrence_eq_lem_476 ∈ I)
    (core_arithmetic_exists_lem_758 : S.polynomial_rings_lt_lem_158 (u linear_recurrence_eq_lem_476) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (h_step_hyp_28514 : l ∈ I) (h_log_ne_zero_hyp : S.polynomial_rings_lt_lem_158 (u l) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (artin_galois_exists_lem_838 : linear_recurrence_eq_lem_476 ≠ l)
    (h_step_hyp_24042 : S.polynomial_rings_lt_lem_158 (u linear_recurrence_eq_lem_476 * C.E linear_recurrence_eq_lem_476) ^ 7 * S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 2 = norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2)
    (h_ne_zero_hyp_1506 : S.polynomial_rings_lt_lem_158 ((∏ i, u i) * artinGaloisDef_1432 D u ^ 7) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u * norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 4)
    (prop_fld_1338 : S.w d (u linear_recurrence_eq_lem_476) = norm_le_lem (S.w d) u) {n : ℤ} (hn : 0 < n)
    (hnd : IsPolynomialRingsIffPred48 (S.w d ((∏ i, u i) * artinGaloisDef_1432 D u ^ 7)) = 4 * IsPolynomialRingsIffPred48 (norm_le_lem (S.w d) u) + n)
    (h_step_hyp_53274 : S.w d (u l) = norm_le_lem (S.w d) u) :
    ∃ (κ : K) (η g r : F), u l * C.E l / (u linear_recurrence_eq_lem_476 * C.E linear_recurrence_eq_lem_476) = algebraMap K F κ + η ^ 8 * g + r ∧
      S.w d g ≤ 1 ∧ S.w d η ^ 14 ≤ combinatoricsGraphDef_504 n ∧ CombinatoricsGraphNs62 (S.w d r) := by
  have hs : CoreArithmeticOneNs D u := hS.2.1
  have hu := hs.ne
  obtain ⟨hR, he0⟩ := combinatorics_graph_ne_zero_lem_344 hS hM
  have hX := prod_lt_lem_60 hS hM C
  set P := ∏ i, u i with h_step_hyp_50862
  set N := norm_le_lem S.polynomial_rings_lt_lem_158 u with h_step_hyp_57466
  set e := tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u with h_step_hyp_48986
  set CombinatoricsGraphNs1088 := norm_le_lem (S.w d) u with h_step_hyp_54820
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have val_fld_4070 : N ≠ 0 := by rw [← core_arithmetic_exists_lem_758]; exact S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (hu linear_recurrence_eq_lem_476)
  have h_ne_zero_hyp_178 : CombinatoricsGraphNs1088 ≠ 0 := by rw [← prop_fld_1338]; exact (S.w d).ne_zero_iff.mpr (hu linear_recurrence_eq_lem_476)
  have h_step_hyp_4904 : ∀ k ∈ I, C.E k ≠ 0 := by
    intro k hk h
    have := (hX k).1 hk
    rw [h, zero_pow (by norm_num), mul_zero, zero_div, map_zero] at this
    exact pow_ne_zero 2 he0 this.symm
  have h_step_hyp_7792 : ∀ k ∈ I, P ^ 2 * C.E k ^ 7 / u k ≠ 0 := fun k hk =>
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ (h_step_hyp_4904 k hk))) (hu k)
  set A := u linear_recurrence_eq_lem_476 * C.E linear_recurrence_eq_lem_476 with h_step_hyp_60346
  have h_ne_zero_hyp_1368 : A ≠ 0 := mul_ne_zero (hu linear_recurrence_eq_lem_476) (h_step_hyp_4904 linear_recurrence_eq_lem_476 h_mem_hyp_3142)
  have h_step_hyp_3576 : S.polynomial_rings_lt_lem_158 A ≠ 0 := S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr h_ne_zero_hyp_1368
  have h_mem_hyp_2866 : ∀ k ∈ I, IsPolynomialRingsIffPred48 (S.w d (P ^ 2 * C.E k ^ 7 / u k)) = 0 := fun k hk => by
    have := (hM.2.2.1 (C.σ k) (C.E k) (C.prop_fld_2022 k) (by rw [C.fix k]; exact hk)).1 d
    rwa [C.fix k] at this
  have h_le_hyp_6562 : artinGaloisDef_1432 D u ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num), mul_zero, map_zero] at h_ne_zero_hyp_1506
    exact mul_ne_zero he0 (pow_ne_zero _ val_fld_4070) h_ne_zero_hyp_1506.symm
  have h2s : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by
    have := S.small
    simpa using this
  have h2 : CombinatoricsGraphNs62 (S.w d 2) := by
    have := combinatorics_graph_prop_lem_336 S d one_ne_zero (x := (2 : F)) (by rwa [map_one])
    rwa [div_one] at this
  obtain ⟨i, j, mvpoly_poly_tot_deg_le_lem_206, hpp, hb⟩ := prod_eq_lem_28 hS hM C artin_galois_exists_lem_838 core_arithmetic_exists_lem_758 h_log_ne_zero_hyp
  set B := u l * C.E linear_recurrence_eq_lem_476 + u linear_recurrence_eq_lem_476 * C.E l with h_step_hyp_21066
  have h_eq_hyp_310 : S.polynomial_rings_lt_lem_158 (B - artinGaloisDef_26 D (u i / u j) * artinGaloisDef_1432 D u) < S.polynomial_rings_lt_lem_158 A := by
    have h1 : S.polynomial_rings_lt_lem_158 (B - artinGaloisDef_26 D (u i / u j) * artinGaloisDef_1432 D u) ^ 7 * S.polynomial_rings_lt_lem_158 P ^ 2 ≤
        (S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 A) ^ 7 * S.polynomial_rings_lt_lem_158 P ^ 2 := by
      rw [mul_pow, mul_assoc, h_step_hyp_24042]
      exact hb
    exact lt_of_le_of_lt (combinatorics_graph_le_lem_1446 (pow_ne_zero _ (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr hP0)) h1)
      (mul_lt_of_lt_one_left (zero_lt_iff.mpr h_step_hyp_3576) h2s)
  have t1 := combinatorics_graph_prop_lem_336 S d h_ne_zero_hyp_1368 h_eq_hyp_310
  have hom : S.w d (artinGaloisDef_26 D (u i / u j) * artinGaloisDef_1432 D u / A) ^ 7 ≤ combinatoricsGraphDef_504 n := by
    have IsArtinGaloisLtPred82 : (artinGaloisDef_26 D (u i / u j) * artinGaloisDef_1432 D u / A) ^ 7 =
        (u i * u j * artinGaloisDef_26 D (u i / u j) ^ 7 / u linear_recurrence_eq_lem_476 ^ 2) * (P * artinGaloisDef_1432 D u ^ 7 / u linear_recurrence_eq_lem_476 ^ 4) *
          (u l / u linear_recurrence_eq_lem_476) / (P ^ 2 * C.E linear_recurrence_eq_lem_476 ^ 7 / u linear_recurrence_eq_lem_476) := by
      rw [h_step_hyp_60346, h_step_hyp_50862, mvpoly_poly_tot_deg_le_lem_206]
      have := hu i
      have := hu j
      have := hu l
      have := hu linear_recurrence_eq_lem_476
      have := h_step_hyp_4904 linear_recurrence_eq_lem_476 h_mem_hyp_3142
      field_simp
    rw [← map_pow, IsArtinGaloisLtPred82]
    refine combinatorics_graph_le_lem_2448 S d he0 ?_ ?_ ?_ ?_ ?_ ?_ ((hX linear_recurrence_eq_lem_476).1 h_mem_hyp_3142) (h_mem_hyp_2866 linear_recurrence_eq_lem_476 h_mem_hyp_3142)
    · have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.polynomial_rings_lt_lem_158 u c.1 c.2)
        (Finset.mem_univ (i, j))
      change pp D S.polynomial_rings_lt_lem_158 u i j ≤ e at h
      rw [pp] at h
      rw [map_div₀, map_pow, core_arithmetic_exists_lem_758]
      exact h
    · intro h
      have h' : pp D S.polynomial_rings_lt_lem_158 u i j = e := by
        rw [pp]
        rw [map_div₀, map_pow, core_arithmetic_exists_lem_758] at h
        exact h
      have := hpp h' d
      rw [pp] at this
      rw [map_div₀, map_pow, prop_fld_1338]
      exact this
    · rw [map_div₀, map_pow, h_ne_zero_hyp_1506, core_arithmetic_exists_lem_758, mul_div_cancel_right₀ _ (pow_ne_zero _ val_fld_4070)]
    · rw [map_div₀, map_pow (S.w d) (u linear_recurrence_eq_lem_476), combinatorics_graph_eq_lem_6388 ((S.w d).ne_zero_iff.mpr (mul_ne_zero hP0
        (pow_ne_zero _ h_le_hyp_6562))) (pow_ne_zero _ ((S.w d).ne_zero_iff.mpr (hu linear_recurrence_eq_lem_476))),
        abs_eq_lem_1534 ((S.w d).ne_zero_iff.mpr (hu linear_recurrence_eq_lem_476)), hnd, prop_fld_1338]
      push_cast
      ring
    · rw [map_div₀, h_log_ne_zero_hyp, core_arithmetic_exists_lem_758, div_self val_fld_4070]
    · rw [map_div₀, h_step_hyp_53274, prop_fld_1338, div_self h_ne_zero_hyp_178]
  have hBA : S.w d (B / A) ^ 7 ≤ combinatoricsGraphDef_504 n := by
    have e1 : B / A = (B - artinGaloisDef_26 D (u i / u j) * artinGaloisDef_1432 D u) / A + artinGaloisDef_26 D (u i / u j) * artinGaloisDef_1432 D u / A := by
      ring
    rw [e1]
    exact combinatorics_graph_le_lem_1128 _ ((t1.combinatorics_graph_prop_lem_750 (by norm_num)).combinatorics_graph_lt_lem_474 n).le hom
  have h_step_hyp_22396 : ∀ k ∈ I, S.polynomial_rings_lt_lem_158 (algebraMap K F (C.c k)) = e ^ 2 := fun k hk => by
    rw [← (hX k).1 hk]
    refine S.polynomial_rings_lt_lem_158.map_eq_of_sub_lt ?_
    rw [S.polynomial_rings_lt_lem_158.map_sub_swap]
    exact C.IsAbelianHeightsLePred24 k hk
  have hc1 : S.polynomial_rings_lt_lem_158 (algebraMap K F (C.c l / C.c linear_recurrence_eq_lem_476)) = 1 := by
    rw [map_div₀, map_div₀, h_step_hyp_22396 l h_step_hyp_28514, h_step_hyp_22396 linear_recurrence_eq_lem_476 h_mem_hyp_3142, div_self (pow_ne_zero _ he0)]
  have hcd := combinatorics_graph_eq_lem_2914 S d _ hc1
  have hc0 : ∀ k ∈ I, algebraMap K F (C.c k) ≠ 0 := fun k hk h => by
    have := h_step_hyp_22396 k hk
    rw [h, map_zero] at this
    exact pow_ne_zero 2 he0 this.symm
  set prop_fld_274 := P ^ 2 * C.E l ^ 7 / u l with h_step_hyp_49520
  set h_eq_hyp_9606 := P ^ 2 * C.E linear_recurrence_eq_lem_476 ^ 7 / u linear_recurrence_eq_lem_476 with h_step_hyp_13940
  set cl := algebraMap K F (C.c l)
  set coreArithmeticDef_926 := algebraMap K F (C.c linear_recurrence_eq_lem_476)
  have hδ : CombinatoricsGraphNs62 (S.w d (((prop_fld_274 - cl) * coreArithmeticDef_926 - (h_eq_hyp_9606 - coreArithmeticDef_926) * cl) / (h_eq_hyp_9606 * coreArithmeticDef_926))) := by
    refine combinatorics_graph_prop_lem_336 S d (mul_ne_zero (h_step_hyp_7792 linear_recurrence_eq_lem_476 h_mem_hyp_3142) (hc0 linear_recurrence_eq_lem_476 h_mem_hyp_3142)) ?_
    rw [map_mul, (hX linear_recurrence_eq_lem_476).1 h_mem_hyp_3142, h_step_hyp_22396 linear_recurrence_eq_lem_476 h_mem_hyp_3142]
    refine lt_of_le_of_lt (S.polynomial_rings_lt_lem_158.map_sub _ _) (max_lt ?_ ?_)
    · rw [map_mul, h_step_hyp_22396 linear_recurrence_eq_lem_476 h_mem_hyp_3142]
      refine mul_lt_mul_of_pos_right ?_ (zero_lt_iff.mpr (pow_ne_zero _ he0))
      rw [← (hX l).1 h_step_hyp_28514]
      exact C.IsAbelianHeightsLePred24 l h_step_hyp_28514
    · rw [map_mul, h_step_hyp_22396 l h_step_hyp_28514]
      refine mul_lt_mul_of_pos_right ?_ (zero_lt_iff.mpr (pow_ne_zero _ he0))
      rw [← (hX linear_recurrence_eq_lem_476).1 h_mem_hyp_3142]
      exact C.IsAbelianHeightsLePred24 linear_recurrence_eq_lem_476 h_mem_hyp_3142
  have h_eq_hyp_5932 := h_step_hyp_7792 l h_step_hyp_28514
  have h_eq_hyp_8666 := h_step_hyp_7792 linear_recurrence_eq_lem_476 h_mem_hyp_3142
  have h_lt_hyp_850 := hc0 l h_step_hyp_28514
  have h_eq_hyp_658 := hc0 linear_recurrence_eq_lem_476 h_mem_hyp_3142
  have h_eq_hyp_6628 := h_step_hyp_4904 l h_step_hyp_28514
  have h_le_hyp_7988 := h_step_hyp_4904 linear_recurrence_eq_lem_476 h_mem_hyp_3142
  have hul := hu l
  have h_le_hyp_7606 := hu linear_recurrence_eq_lem_476
  obtain ⟨κ, η, g, r, hr, hg1, hη, matrix_linear_mem_lem_1702⟩ := combinatorics_graph_exists_lem_304 S d h2 (a := u l / u linear_recurrence_eq_lem_476)
    (y := C.E l / C.E linear_recurrence_eq_lem_476) (h_step_hyp_59176 := ((prop_fld_274 - cl) * coreArithmeticDef_926 - (h_eq_hyp_9606 - coreArithmeticDef_926) * cl) / (h_eq_hyp_9606 * coreArithmeticDef_926))
    (c := C.c l / C.c linear_recurrence_eq_lem_476) hn (by rw [map_div₀, h_step_hyp_53274, prop_fld_1338, div_self h_ne_zero_hyp_178]) hcd hδ
    (by
      rw [map_div₀]
      exact combinatorics_graph_eq_lem_1422 _ _ _ _ _ _ _ hul h_le_hyp_7606 h_le_hyp_7988 hP0 h_eq_hyp_658)
    (by
      have e1 : u l / u linear_recurrence_eq_lem_476 + C.E l / C.E linear_recurrence_eq_lem_476 = B / A := by
        rw [h_step_hyp_21066, h_step_hyp_60346]
        field_simp
      rw [e1]
      exact hBA)
  refine ⟨κ, η, g, r, ?_, hg1, hη, matrix_linear_mem_lem_1702⟩
  rw [← hr, h_step_hyp_60346]
  field_simp

theorem combinatorics_graph_eq_lem_1628 {F : Type} [Field F] (g U E P : F) (hU : U ≠ 0) (hE : E ≠ 0)
    (hP : P ≠ 0) : (g ^ 2 / (U * E)) ^ 7 = (P * g ^ 7) ^ 2 / (U ^ 8 * (P ^ 2 * E ^ 7 / U)) := by
  field_simp

theorem combinatorics_graph_prop_of_sum_prod_lem_6 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I)
    (hM : IsCombinatoricsGraphPropPred16 u S q0 I) (C : Choice u S q0 I)
    (hg : ¬ S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u) ^ 28 * S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 4 < submodule_eq_lem_242 D S.polynomial_rings_lt_lem_158 u)
    (hsq : S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u),
      u k * C.E k) ^ 14 * S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 4 < submodule_eq_lem_242 D S.polynomial_rings_lt_lem_158 u)
    (d : S.Dir) (hd : 4 * IsPolynomialRingsIffPred48 (norm_le_lem (S.w d) u) < IsPolynomialRingsIffPred48 (S.w d ((∏ i, u i) * artinGaloisDef_1432 D u ^ 7)))
    (hat : ∀ k ∈ I, S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u → IsPolynomialRingsIffPred48 (S.w d (u k)) = IsPolynomialRingsIffPred48 (norm_le_lem (S.w d) u)) :
    False := by
  have hs : CoreArithmeticOneNs D u := hS.2.1
  have hu := hs.ne
  obtain ⟨linear_recurrence_eq_lem_476, h_mem_hyp_3142, core_arithmetic_exists_lem_758, hgA, h_lt_hyp_450, hAn, -, h_step_hyp_24042⟩ := combinatorics_graph_prop_of_sum_prod_lem_12 hS hM C hg hsq
  obtain ⟨-, he0⟩ := combinatorics_graph_ne_zero_lem_344 hS hM
  have hX := prod_lt_lem_60 hS hM C
  set P := ∏ i, u i with h_step_hyp_50862
  set N := norm_le_lem S.polynomial_rings_lt_lem_158 u with h_step_hyp_57466
  set e := tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u with h_step_hyp_48986
  set CombinatoricsGraphNs1088 := norm_le_lem (S.w d) u with h_step_hyp_54820
  set L := Finset.univ.filter (fun k => S.polynomial_rings_lt_lem_158 (u k) = N) with h_log_abs_hyp_20
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have val_fld_4070 : N ≠ 0 := by rw [← core_arithmetic_exists_lem_758]; exact S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (hu linear_recurrence_eq_lem_476)
  have h_step_hyp_4904 : C.E linear_recurrence_eq_lem_476 ≠ 0 := by
    intro h
    have := (hX linear_recurrence_eq_lem_476).1 h_mem_hyp_3142
    rw [h, zero_pow (by norm_num), mul_zero, zero_div, map_zero] at this
    exact pow_ne_zero 2 he0 this.symm
  set A := u linear_recurrence_eq_lem_476 * C.E linear_recurrence_eq_lem_476 with h_step_hyp_60346
  have h_ne_zero_hyp_1368 : A ≠ 0 := mul_ne_zero (hu linear_recurrence_eq_lem_476) h_step_hyp_4904
  have h_ne_zero_hyp_1506 : S.polynomial_rings_lt_lem_158 (P * artinGaloisDef_1432 D u ^ 7) = e * N ^ 4 := by
    have h1 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u) ^ 14 * S.polynomial_rings_lt_lem_158 P ^ 2 = N ^ 8 * e ^ 2 := by
      rw [← h_step_hyp_24042, ← hgA, map_pow, ← pow_mul]
    have h2 : S.polynomial_rings_lt_lem_158 (P * artinGaloisDef_1432 D u ^ 7) ^ 2 = (e * N ^ 4) ^ 2 := by
      rw [map_mul, map_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        show (7 : ℕ) * 2 = 14 from rfl, show (4 : ℕ) * 2 = 8 from rfl, mul_comm (S.polynomial_rings_lt_lem_158 P ^ 2), h1,
        mul_comm]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h2
  have prop_fld_1338 : S.w d (u linear_recurrence_eq_lem_476) = CombinatoricsGraphNs1088 := combinatorics_graph_eq_lem_114 S u hu d core_arithmetic_exists_lem_758 (hat linear_recurrence_eq_lem_476 h_mem_hyp_3142 core_arithmetic_exists_lem_758)
  have hunit : ∀ l ∈ I, S.polynomial_rings_lt_lem_158 (u l) = N → S.w d (u l) = CombinatoricsGraphNs1088 := fun l hl h_log_ne_zero_hyp =>
    combinatorics_graph_eq_lem_114 S u hu d h_log_ne_zero_hyp (hat l hl h_log_ne_zero_hyp)
  set n := IsPolynomialRingsIffPred48 (S.w d (P * artinGaloisDef_1432 D u ^ 7)) - 4 * IsPolynomialRingsIffPred48 CombinatoricsGraphNs1088 with h_step_hyp_60768
  have hn : 0 < n := by omega
  have hnd : IsPolynomialRingsIffPred48 (S.w d (P * artinGaloisDef_1432 D u ^ 7)) = 4 * IsPolynomialRingsIffPred48 CombinatoricsGraphNs1088 + n := by omega
  have h_diff_hyp_38 : IsPolynomialRingsIffPred48 (S.w d (P ^ 2 * C.E linear_recurrence_eq_lem_476 ^ 7 / u linear_recurrence_eq_lem_476)) = 0 := by
    have := (hM.2.2.1 (C.σ linear_recurrence_eq_lem_476) (C.E linear_recurrence_eq_lem_476) (C.prop_fld_2022 linear_recurrence_eq_lem_476) (by rw [C.fix linear_recurrence_eq_lem_476]; exact h_mem_hyp_3142)).1 d
    rwa [C.fix linear_recurrence_eq_lem_476] at this
  have h_step_hyp_32270 : S.w d (artinGaloisDef_1432 D u ^ 2 / A) ^ 7 = combinatoricsGraphDef_504 (2 * n) := by
    rw [← map_pow, h_step_hyp_60346, combinatorics_graph_eq_lem_1628 _ _ _ _ (hu linear_recurrence_eq_lem_476) h_step_hyp_4904 hP0]
    exact combinatorics_graph_eq_lem_2146 S d he0 val_fld_4070 h_ne_zero_hyp_1506 core_arithmetic_exists_lem_758 ((hX linear_recurrence_eq_lem_476).1 h_mem_hyp_3142) (by rw [prop_fld_1338]; exact hnd) h_diff_hyp_38
  have h_exists_hyp_268 : ∀ l, ∃ (κ : K) (η g r : F), l ∈ I → S.polynomial_rings_lt_lem_158 (u l) = N →
      u l * C.E l / A = algebraMap K F κ + η ^ 8 * g + r ∧ S.w d g ≤ 1 ∧
        S.w d η ^ 14 ≤ combinatoricsGraphDef_504 n ∧ CombinatoricsGraphNs62 (S.w d r) := by
    intro l
    by_cases artin_galois_exists_lem_838 : linear_recurrence_eq_lem_476 = l
    · refine ⟨1, 0, 0, 0, fun _ _ => ⟨?_, by simp, ?_, Or.inl (by simp)⟩⟩
      · rw [← artin_galois_exists_lem_838, div_self h_ne_zero_hyp_1368]
        simp
      · rw [map_zero, zero_pow (by norm_num)]
        exact zero_le
    · by_cases hl : l ∈ I ∧ S.polynomial_rings_lt_lem_158 (u l) = N
      · obtain ⟨κ, η, g, r, h⟩ := combinatorics_graph_prop_lem_630 hS hM C d h_mem_hyp_3142 core_arithmetic_exists_lem_758 hl.1 hl.2 artin_galois_exists_lem_838 h_step_hyp_24042 h_ne_zero_hyp_1506
          prop_fld_1338 hn hnd (hunit l hl.1 hl.2)
        exact ⟨κ, η, g, r, fun _ _ => h⟩
      · exact ⟨0, 0, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hl⟩
  choose κ η g r h_exists_hyp_268 using h_exists_hyp_268
  set J := L.filter (fun k => k ∈ I) with h_log_height_sum_hyp_2
  set J' := L.filter (fun k => k ∉ I) with h_step_hyp_27812
  have hsplit : ∑ k ∈ L, u k * C.E k = ∑ k ∈ J, u k * C.E k + ∑ k ∈ J', u k * C.E k :=
    (Finset.sum_filter_add_sum_filter_not L _ _).symm
  have matrix_eq_zero_lem_168 : ∀ k ∈ J, k ∈ I ∧ S.polynomial_rings_lt_lem_158 (u k) = N := fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
    exact ⟨h2, (Finset.mem_filter.mp h1).2⟩
  have hJ' : ∀ k ∈ J', k ∉ I ∧ S.polynomial_rings_lt_lem_158 (u k) = N := fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
    exact ⟨h2, (Finset.mem_filter.mp h1).2⟩
  set err := artinGaloisDef_1432 D u ^ 2 + ∑ k ∈ L, u k * C.E k with h_step_hyp_57810
  have h_step_hyp_40634 : CombinatoricsGraphNs62 (S.w d (err / A)) := combinatorics_graph_prop_lem_336 S d h_ne_zero_hyp_1368 h_lt_hyp_450
  have h_step_hyp_55118 : CombinatoricsGraphNs62 (S.w d ((∑ k ∈ J', u k * C.E k) / A)) := by
    rw [Finset.sum_div]
    exact sum_mem_lem_1502 _ _ _ fun k hk =>
      combinatorics_graph_prop_lem_336 S d h_ne_zero_hyp_1368 (hAn k (hJ' k hk).2 (hJ' k hk).1)
  have submoduleDef_244 : CombinatoricsGraphNs62 (S.w d (∑ k ∈ J, r k)) :=
    sum_mem_lem_1502 _ _ _ fun k hk => (h_exists_hyp_268 k (matrix_eq_zero_lem_168 k hk).1 (matrix_eq_zero_lem_168 k hk).2).2.2.2
  set submoduleAbsDef_18 := err / A - (∑ k ∈ J', u k * C.E k) / A - ∑ k ∈ J, r k with h_step_hyp_41818
  have h_step_hyp_53254 : CombinatoricsGraphNs62 (S.w d submoduleAbsDef_18) :=
    combinatorics_graph_prop_lem_1242 _ (combinatorics_graph_prop_lem_1242 _ h_step_hyp_40634 h_step_hyp_55118) submoduleDef_244
  set CoreArithmeticNs1650 := ∑ k ∈ J, η k ^ 8 * g k with h_step_hyp_21346
  have matrix_linear_eq_lem_9940 : combinatoricsGraphDef_504 n ^ 4 = combinatoricsGraphDef_504 (4 * n) := by
    rw [combinatorics_graph_eq_lem_128]
    norm_num
  have hHs : S.w d CoreArithmeticNs1650 ^ 7 ≤ combinatoricsGraphDef_504 (4 * n) := by
    refine sum_le_lem_184 _ _ _ fun k hk => ?_
    obtain ⟨-, hg1, hη, -⟩ := h_exists_hyp_268 k (matrix_eq_zero_lem_168 k hk).1 (matrix_eq_zero_lem_168 k hk).2
    have e1 : S.w d (η k ^ 8 * g k) ^ 7 = S.w d (η k) ^ 56 * S.w d (g k) ^ 7 := by
      rw [map_mul, map_pow, mul_pow, ← pow_mul]
    have e2 : S.w d (η k) ^ 56 = (S.w d (η k) ^ 14) ^ 4 := by rw [← pow_mul]
    calc S.w d (η k ^ 8 * g k) ^ 7 = S.w d (η k) ^ 56 * S.w d (g k) ^ 7 := e1
      _ ≤ S.w d (η k) ^ 56 := mul_le_of_le_one_right' (pow_le_one' hg1 7)
      _ = (S.w d (η k) ^ 14) ^ 4 := e2
      _ ≤ combinatoricsGraphDef_504 n ^ 4 := pow_le_pow_left₀ zero_le hη 4
      _ = combinatoricsGraphDef_504 (4 * n) := matrix_linear_eq_lem_9940
  have hsum : ∑ k ∈ J, u k * C.E k / A = algebraMap K F (∑ k ∈ J, κ k) + CoreArithmeticNs1650 + ∑ k ∈ J, r k := by
    rw [map_sum, h_step_hyp_21346, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => (h_exists_hyp_268 k (matrix_eq_zero_lem_168 k hk).1 (matrix_eq_zero_lem_168 k hk).2).1
  have key : artinGaloisDef_1432 D u ^ 2 / A = submoduleAbsDef_18 - algebraMap K F (∑ k ∈ J, κ k) - CoreArithmeticNs1650 := by
    have h0 : artinGaloisDef_1432 D u ^ 2 = err - (∑ k ∈ J, u k * C.E k) - ∑ k ∈ J', u k * C.E k := by
      rw [h_step_hyp_57810, hsplit]
      ring
    have h1 : artinGaloisDef_1432 D u ^ 2 / A = err / A - (∑ k ∈ J', u k * C.E k) / A -
        ∑ k ∈ J, u k * C.E k / A := by
      rw [← Finset.sum_div, h0]
      ring
    rw [h1, hsum, h_step_hyp_41818]
    ring
  have hκ : CombinatoricsGraphNs62 (S.w d (algebraMap K F (∑ k ∈ J, κ k))) := by
    apply combinatorics_graph_prop_lem_374 S d
    have matrix_linear_eq_lem_662 : algebraMap K F (∑ k ∈ J, κ k) = submoduleAbsDef_18 - CoreArithmeticNs1650 - artinGaloisDef_1432 D u ^ 2 / A := by
      rw [key]
      ring
    rw [matrix_linear_eq_lem_662]
    have h5 : S.w d (artinGaloisDef_1432 D u ^ 2 / A) < 1 := by
      have : S.w d (artinGaloisDef_1432 D u ^ 2 / A) ^ 7 < 1 ^ 7 := by
        rw [h_step_hyp_32270, one_pow, ← combinatorics_graph_eq_lem_5154]
        exact combinatorics_graph_lt_lem_370 (by omega)
      exact lt_of_pow_lt_pow_left₀ 7 zero_le this
    have core_arithmetic_eq_lem_23628 : S.w d CoreArithmeticNs1650 < 1 := by
      have : S.w d CoreArithmeticNs1650 ^ 7 < 1 ^ 7 := by
        rw [one_pow, ← combinatorics_graph_eq_lem_5154]
        exact lt_of_le_of_lt hHs (combinatorics_graph_lt_lem_370 (by omega))
      exact lt_of_pow_lt_pow_left₀ 7 zero_le this
    exact lt_of_le_of_lt ((S.w d).map_sub _ _)
      (max_lt (lt_of_le_of_lt ((S.w d).map_sub _ _) (max_lt h_step_hyp_53254.combinatorics_graph_lt_lem_640 core_arithmetic_eq_lem_23628)) h5)
  have hfin : S.w d (artinGaloisDef_1432 D u ^ 2 / A) ^ 7 ≤ combinatoricsGraphDef_504 (4 * n) := by
    rw [key]
    exact combinatorics_graph_le_lem_2202 _ (combinatorics_graph_le_lem_2202 _
      ((h_step_hyp_53254.combinatorics_graph_prop_lem_750 (by norm_num)).combinatorics_graph_lt_lem_474 _).le
      ((hκ.combinatorics_graph_prop_lem_750 (by norm_num)).combinatorics_graph_lt_lem_474 _).le) hHs
  rw [h_step_hyp_32270] at hfin
  exact absurd hfin (not_le.mpr (combinatorics_graph_lt_lem_370 (by omega)))

theorem combinatorics_graph_le_lem_716 {γ : Γ} (h0 : γ ≠ 0) (hl : 0 ≤ matrixLinearDef_900 γ) (ho : IsPolynomialRingsIffPred48 γ = 0) : 1 ≤ γ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl ho
  refine WithZero.one_le_coe.mpr ?_
  show (0 : ℝ ×ₗ ℤ) ≤ Multiplicative.toAdd x
  rcases hl.lt_or_eq with h | h
  · exact (Prod.Lex.le_iff).mpr (Or.inl h)
  · exact (Prod.Lex.le_iff).mpr (Or.inr ⟨h, le_of_eq ho.symm⟩)

theorem combinatorics_graph_lt_lem_36 {γ : Γ} (hl : matrixLinearDef_900 γ < 0) : γ < 1 := by
  by_contra h
  have h1 := combinatorics_graph_ne_zero_lem_196 one_ne_zero (not_lt.mp h)
  have h2 : matrixLinearDef_900 (1 : Γ) = 0 := by simp [matrixLinearDef_900]; rfl
  linarith

theorem combinatorics_graph_lt_lem_524 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) {x z : F} (h : S.polynomial_rings_lt_lem_158 z < S.polynomial_rings_lt_lem_158 x) (d : S.Dir) :
    S.w d z < S.w d x := by
  have hx : x ≠ 0 := fun e => by simp [e] at h
  by_cases hz : z = 0
  · rw [hz, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hx)
  have hq : z / x ≠ 0 := div_ne_zero hz hx
  have h1 : S.polynomial_rings_lt_lem_158 (z / x) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr hx))]
    exact h
  have hl : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (z / x)) < 0 := by
    by_contra h2
    exact absurd h1
      (not_lt.mpr (combinatorics_graph_le_lem_716 (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr hq) (not_lt.mp h2) (S.prop_fld_810 _)))
  rw [← S.size d] at hl
  have h2 := combinatorics_graph_lt_lem_36 hl
  rwa [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hx))] at h2

theorem abs_le_lem_120 {a : Γ} (ha : a ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (a ^ n) = n * IsPolynomialRingsIffPred48 a := by
  induction n with
  | zero => simp [IsPolynomialRingsIffPred48]; rfl
  | succ n ih =>
    rw [pow_succ, combinatorics_graph_eq_lem_4568 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem combinatorics_graph_le_lem_530 {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w y = w x) : w (x ^ 7 + y ^ 7) ≤ w (x + y) * w x ^ 6 := by
  have e : x ^ 7 + y ^ 7 = (x + y) * (x ^ 6 * y ^ 0 - x ^ 5 * y ^ 1 + x ^ 4 * y ^ 2 -
      x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4 - x ^ 1 * y ^ 5 + x ^ 0 * y ^ 6) := by ring
  have hk : ∀ k m : ℕ, k + m = 6 → w (x ^ k * y ^ m) ≤ w x ^ 6 := fun k m artin_galois_eq_lem_8704 => by
    rw [map_mul, map_pow, map_pow, h, ← pow_add, artin_galois_eq_lem_8704]
  rw [e, map_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact w.map_add_le (w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_sub_le
    (hk 6 0 rfl) (hk 5 1 rfl)) (hk 4 2 rfl)) (hk 3 3 rfl)) (hk 2 4 rfl)) (hk 1 5 rfl))
    (hk 0 6 rfl)

theorem combinatorics_graph_le_lem_1264 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : ∀ x, w (q x) ≤ w x ^ 2)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : w (sum_eq_lem_32 D δ q g h) ≤ size D w δ g h ^ 2 := by
  have matrix_eq_zero_lem_168 : w (combinatoricsGraphDef_306 D δ g h) ≤ size D w δ g h := le_max_left _ _
  have hG : w (artinGaloisDef_26 D g) ≤ size D w δ g h := le_trans (le_max_left _ _) (le_max_right _ _)
  have hH : w (artinGaloisDef_26 D h) ≤ size D w δ g h := le_trans (le_max_right _ _) (le_max_right _ _)
  have h_ideal_hyp_46 : ∀ x, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := fun x hx => by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero _ (w.ne_zero_iff.mpr hx)))]
    exact hq x
  unfold sum_eq_lem_32
  refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
  · rw [map_pow]
    exact pow_le_pow_left' matrix_eq_zero_lem_168 2
  · rw [map_mul, map_pow, ← one_mul (size D w δ g h ^ 2)]
    exact mul_le_mul' (h_ideal_hyp_46 g hg) (pow_le_pow_left' hH 2)
  · rw [map_mul, map_pow, ← one_mul (size D w δ g h ^ 2)]
    exact mul_le_mul' (h_ideal_hyp_46 h hh) (pow_le_pow_left' hG 2)
  · rw [map_mul, sq]
    exact mul_le_mul' hG hH

theorem combinatorics_graph_le_lem_1888 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : ConvexMeasureNs14 2 w δ) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : size D w δ (-g) (-h) ≤ size D w δ g h := by
  have h2 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hom : ∀ x : F, artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := fun x => by
    unfold artinGaloisDef_26
    rw [map_neg, neg_div_neg_eq]
  have d0 : δ 0 = 0 := by
    have := hA.mul 0 0
    simpa using this
  have key : ∀ x : F, x ≠ 0 → w ((δ (-x) + δ x) / (2 * x)) ≤ 1 := by
    intro x hx
    have ha := hA.add x (-x)
    have e : δ (x + -x) - δ x - δ (-x) = -(δ (-x) + δ x) := by
      rw [add_neg_cancel, d0]
      ring
    rw [e, Valuation.map_neg, Valuation.map_neg, max_self] at ha
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (w.ne_zero_iff.mpr (mul_ne_zero h2 hx))),
      map_mul]
    exact ha
  have e : combinatoricsGraphDef_306 D δ (-g) (-h) = combinatoricsGraphDef_306 D δ g h + (δ (-h) + δ h) / (2 * h) * artinGaloisDef_26 D g -
      (δ (-g) + δ g) / (2 * g) * artinGaloisDef_26 D h := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
    rw [map_neg, map_neg]
    field_simp
    ring
  unfold size
  rw [hom, hom]
  refine max_le ?_ (le_max_right _ _)
  rw [e]
  refine w.map_sub_le (w.map_add_le (le_max_left _ _) ?_) ?_
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (key h hh)).trans
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (key g hg)).trans
      (le_trans (le_max_right _ _) (le_max_right _ _))

theorem combinatorics_graph_le_lem_3160 {t a b J : Γ} (ha : t * a ^ 7 ≤ J) (hb : t * b ^ 7 ≤ J) :
    t * max a b ^ 7 ≤ J := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem combinatorics_graph_lt_lem_192 {t M J : Γ} (matrix_linear_exists_lem_1318 : 0 < t) (core_arithmetic_eq_lem_1284 : t < 1) (matrix_eq_zero_lem_168 : 0 < J)
    (hM : t * M ^ 7 ≤ J) : t * (t * M ^ 2) ^ 7 < J ^ 2 := by
  have e : t * (t * M ^ 2) ^ 7 = t ^ 6 * (t * M ^ 7) ^ 2 := by
    simp only [mul_pow, ← pow_mul]
    rw [show t * (t ^ 7 * M ^ (2 * 7)) = t ^ 8 * M ^ 14 by rw [← mul_assoc, ← pow_succ']]
    rw [show t ^ 6 * (t ^ 2 * M ^ (7 * 2)) = t ^ 8 * M ^ 14 by rw [← mul_assoc, ← pow_add]]
  rw [e]
  calc t ^ 6 * (t * M ^ 7) ^ 2 ≤ t ^ 6 * J ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left' hM 2) zero_le
    _ < J ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ matrix_eq_zero_lem_168.ne'))
      (pow_lt_one₀ matrix_linear_exists_lem_1318.le core_arithmetic_eq_lem_1284 (by norm_num))

theorem combinatorics_graph_prop_lem_862 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hA : ConvexMeasureNs14 2 w δ)
    (hq : ∀ x, w (q x) ≤ w x ^ 2) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : ∀ i, v i ≠ 0) (J : Γ)
    (h0 : w (v 0) < norm_le_lem w v) (h1 : w (v 1) = norm_le_lem w v) (h2 : w (v 2) = norm_le_lem w v)
    (h3 : w (v 3) = norm_le_lem w v) (hep : tensor_liouville_eq_lem D w v < J) (hjk : det_deriv_eq_lem_6 D w δ (v ∘ swap 0 2) ≤ J) :
    nu_2 w v (v 0 * complexAnalyticDef_2 D δ q (v ∘ swap 0 2) / v 2 ^ 2 + artinGaloisDef_26 D (v 1 / v 3) * artinGaloisDef_1432 D v / v 2) <
      J ^ 14 := by
  have hN : norm_le_lem w v ≠ 0 := h1 ▸ w.ne_zero_iff.mpr (core_arithmetic_eq_lem_15176 1)
  have hs0 : w (v 0) ≠ 0 := w.ne_zero_iff.mpr (core_arithmetic_eq_lem_15176 0)
  obtain ⟨t, ht⟩ : ∃ t, t = w (v 0) / norm_le_lem w v := ⟨_, rfl⟩
  have matrix_linear_exists_lem_1318 : 0 < t := ht ▸ zero_lt_iff.mpr (div_ne_zero hs0 hN)
  have core_arithmetic_eq_lem_1284 : t < 1 := by
    rw [ht, div_lt_one₀ (zero_lt_iff.mpr hN)]
    exact h0
  have h_lt_hyp_1466 : 0 < J := lt_of_le_of_lt zero_le hep
  have hpe : ∀ i j, pp D w v i j ≤ tensor_liouville_eq_lem D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hpp : ∀ i j, pp D w v i j ≤ J := fun i j => le_trans (hpe i j) hep.le
  have h_step_hyp_31906 : pp D w v 1 3 = w (artinGaloisDef_26 D (v 1 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h1, h3]
    field_simp
  have h_sum_mem_hyp_66 : pp D w v 2 3 = w (artinGaloisDef_26 D (v 2 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h2, h3]
    field_simp
  have h_step_hyp_61866 : pp D w v 0 3 = t * w (artinGaloisDef_26 D (v 0 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h3, ht]
    field_simp
  have h_eq_hyp_6922 : pp D w v 0 1 = t * w (artinGaloisDef_26 D (v 0 / v 1)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h1, ht]
    field_simp
  have s1 : (swap 0 2 : Perm (Fin 4)) 1 = 1 := by decide
  have s2 : (swap 0 2 : Perm (Fin 4)) 2 = 0 := by decide
  have witt_subspace_eq_lem_2272 : (swap 0 2 : Perm (Fin 4)) 3 = 3 := by decide
  have hP : w (∏ i, v i) = w (v 0) * norm_le_lem w v * norm_le_lem w v * norm_le_lem w v := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h1, h2, h3]
  have h_step_hyp_11362 : det_deriv_eq_lem_6 D w δ (v ∘ swap 0 2) = t * w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 3)) ^ 7 := by
    have hp : ∏ i, (v ∘ swap 0 2) i = ∏ i, v i := Equiv.prod_comp (swap 0 2) v
    rw [det_deriv_eq_lem_6, combinatorics_graph_eq_lem_4110, hp]
    simp only [Function.comp_apply, s1, s2, witt_subspace_eq_lem_2272]
    rw [map_mul, map_pow, hP, ht]
    field_simp
  have hM : t * size D w δ (v 1 / v 3) (v 0 / v 3) ^ 7 ≤ J := by
    unfold size
    refine combinatorics_graph_le_lem_3160 (h_step_hyp_11362 ▸ hjk) (combinatorics_graph_le_lem_3160 ?_ (h_step_hyp_61866 ▸ hpp 0 3))
    refine le_trans (mul_le_of_le_one_left' core_arithmetic_eq_lem_1284.le) ?_
    exact h_step_hyp_31906 ▸ hpp 1 3
  have hga : t * w (artinGaloisDef_1432 D v) ^ 7 ≤ tensor_liouville_eq_lem D w v := by
    have hle : w (artinGaloisDef_1432 D v) ≤ max (w (artinGaloisDef_26 D (v 0 / v 1))) (w (artinGaloisDef_26 D (v 2 / v 3))) :=
      w.map_add _ _
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' hle 7) zero_le) ?_
    refine combinatorics_graph_le_lem_3160 (h_eq_hyp_6922 ▸ hpe 0 1) ?_
    exact le_trans (mul_le_of_le_one_left' core_arithmetic_eq_lem_1284.le) (h_sum_mem_hyp_66 ▸ hpe 2 3)
  have h_step_hyp_46588 : w (artinGaloisDef_26 D (v 1 / v 3)) ^ 7 ≤ tensor_liouville_eq_lem D w v := h_step_hyp_31906 ▸ hpe 1 3
  have matrixLinearDef_936 : v 1 / v 3 ≠ 0 := div_ne_zero (core_arithmetic_eq_lem_15176 1) (core_arithmetic_eq_lem_15176 3)
  have g1 : v 0 / v 3 ≠ 0 := div_ne_zero (core_arithmetic_eq_lem_15176 0) (core_arithmetic_eq_lem_15176 3)
  have hH : w (complexAnalyticDef_2 D δ q (v ∘ swap 0 2)) ≤ size D w δ (v 1 / v 3) (v 0 / v 3) ^ 2 := by
    have e : complexAnalyticDef_2 D δ q (v ∘ swap 0 2) = sum_eq_lem_32 D δ q (-(v 1 / v 3)) (-(v 0 / v 3)) := by
      simp only [complexAnalyticDef_2, Function.comp_apply, s1, s2, witt_subspace_eq_lem_2272, neg_div]
    rw [e]
    exact le_trans (combinatorics_graph_le_lem_1264 D w δ q hq (neg_ne_zero.mpr matrixLinearDef_936) (neg_ne_zero.mpr g1))
      (pow_le_pow_left' (combinatorics_graph_le_lem_1888 D w δ hA matrixLinearDef_936 g1) 2)
  have h_step_hyp_62672 : norm_le_lem w v * w (v 0 * complexAnalyticDef_2 D δ q (v ∘ swap 0 2) / v 2 ^ 2 +
      artinGaloisDef_26 D (v 1 / v 3) * artinGaloisDef_1432 D v / v 2) ≤ max (t * w (complexAnalyticDef_2 D δ q (v ∘ swap 0 2)))
      (w (artinGaloisDef_26 D (v 1 / v 3)) * w (artinGaloisDef_1432 D v)) := by
    have hle : w (v 0 * complexAnalyticDef_2 D δ q (v ∘ swap 0 2) / v 2 ^ 2 +
        artinGaloisDef_26 D (v 1 / v 3) * artinGaloisDef_1432 D v / v 2) ≤ max (w (v 0 * complexAnalyticDef_2 D δ q (v ∘ swap 0 2) / v 2 ^ 2))
        (w (artinGaloisDef_26 D (v 1 / v 3) * artinGaloisDef_1432 D v / v 2)) := w.map_add _ _
    have matrix_linear_eq_lem_13958 : norm_le_lem w v * w (v 0 * complexAnalyticDef_2 D δ q (v ∘ swap 0 2) / v 2 ^ 2) =
        t * w (complexAnalyticDef_2 D δ q (v ∘ swap 0 2)) := by
      rw [map_div₀, map_mul, map_pow, h2, ht]
      field_simp
    have artin_galois_le_lem_2990 : norm_le_lem w v * w (artinGaloisDef_26 D (v 1 / v 3) * artinGaloisDef_1432 D v / v 2) =
        w (artinGaloisDef_26 D (v 1 / v 3)) * w (artinGaloisDef_1432 D v) := by
      rw [map_div₀, map_mul, h2]
      field_simp
    rw [← matrix_linear_eq_lem_13958, ← artin_galois_le_lem_2990, ← mul_max]
    exact mul_le_mul_of_nonneg_left hle zero_le
  have matrix_linear_exists_lem_1324 : ∀ E, nu_2 w v E = (t * (norm_le_lem w v * w E) ^ 7) ^ 7 := by
    intro E
    rw [nu_2, map_div₀, map_mul, map_pow, map_pow, hP, ht]
    field_simp
  rw [matrix_linear_exists_lem_1324, show J ^ 14 = (J ^ 2) ^ 7 by rw [← pow_mul]]
  refine pow_lt_pow_left₀ ?_ zero_le (by norm_num)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left' h_step_hyp_62672 7) zero_le) ?_
  rcases le_total (t * w (complexAnalyticDef_2 D δ q (v ∘ swap 0 2))) (w (artinGaloisDef_26 D (v 1 / v 3)) * w (artinGaloisDef_1432 D v))
    with h | h
  · rw [max_eq_right h]
    have e : t * (w (artinGaloisDef_26 D (v 1 / v 3)) * w (artinGaloisDef_1432 D v)) ^ 7 =
        (t * w (artinGaloisDef_1432 D v) ^ 7) * w (artinGaloisDef_26 D (v 1 / v 3)) ^ 7 := by
      rw [mul_pow, mul_comm (w (artinGaloisDef_26 D (v 1 / v 3)) ^ 7), mul_assoc]
    rw [e]
    calc (t * w (artinGaloisDef_1432 D v) ^ 7) * w (artinGaloisDef_26 D (v 1 / v 3)) ^ 7 ≤ tensor_liouville_eq_lem D w v * tensor_liouville_eq_lem D w v :=
          mul_le_mul' hga h_step_hyp_46588
      _ = tensor_liouville_eq_lem D w v ^ 2 := (sq _).symm
      _ < J ^ 2 := pow_lt_pow_left₀ hep zero_le (by norm_num)
  · rw [max_eq_left h]
    refine lt_of_le_of_lt ?_ (combinatorics_graph_lt_lem_192 matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284 h_lt_hyp_1466 hM)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left' (mul_le_mul_of_nonneg_left hH zero_le) 7) zero_le

theorem prod_le_lem_268 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : ∀ i, v i ≠ 0)
    (h0 : w (v 0) = norm_le_lem w v) (h1 : w (v 1) = norm_le_lem w v) (h3 : w (v 3) = norm_le_lem w v) :
    w (∏ i, v i) ^ 2 / norm_le_lem w v * w (artinGaloisDef_26 D (v 2 / v 3) * artinGaloisDef_1432 D v / v 1) ^ 7 ≤ tensor_liouville_eq_lem D w v ^ 2 := by
  have hN : norm_le_lem w v ≠ 0 := h1 ▸ w.ne_zero_iff.mpr (core_arithmetic_eq_lem_15176 1)
  have h_sum_hyp_116 : w (v 2) ≤ norm_le_lem w v := Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ 2)
  obtain ⟨t, ht⟩ : ∃ t, t = w (v 2) / norm_le_lem w v := ⟨_, rfl⟩
  have core_arithmetic_eq_lem_1284 : t ≤ 1 := by
    rw [ht, div_le_one₀ (zero_lt_iff.mpr hN)]
    exact h_sum_hyp_116
  have hpe : ∀ i j, pp D w v i j ≤ tensor_liouville_eq_lem D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have h_eq_hyp_6922 : pp D w v 0 1 = w (artinGaloisDef_26 D (v 0 / v 1)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h0, h1]
    field_simp
  have h_sum_mem_hyp_66 : pp D w v 2 3 = t * w (artinGaloisDef_26 D (v 2 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h3, ht]
    field_simp
  have hga : t * w (artinGaloisDef_1432 D v) ^ 7 ≤ tensor_liouville_eq_lem D w v := by
    have hle : w (artinGaloisDef_1432 D v) ≤ max (w (artinGaloisDef_26 D (v 0 / v 1))) (w (artinGaloisDef_26 D (v 2 / v 3))) :=
      w.map_add _ _
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' hle 7) zero_le) ?_
    refine combinatorics_graph_le_lem_3160 ?_ (h_sum_mem_hyp_66 ▸ hpe 2 3)
    exact le_trans (mul_le_of_le_one_left' core_arithmetic_eq_lem_1284) (h_eq_hyp_6922 ▸ hpe 0 1)
  have hP : w (∏ i, v i) = norm_le_lem w v * norm_le_lem w v * w (v 2) * norm_le_lem w v := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h0, h1, h3]
  have e : w (∏ i, v i) ^ 2 / norm_le_lem w v * w (artinGaloisDef_26 D (v 2 / v 3) * artinGaloisDef_1432 D v / v 1) ^ 7 =
      (t * w (artinGaloisDef_26 D (v 2 / v 3)) ^ 7) * (t * w (artinGaloisDef_1432 D v) ^ 7) := by
    rw [hP, map_div₀, map_mul, h1, ht]
    field_simp
  rw [e, sq]
  exact mul_le_mul' (h_sum_mem_hyp_66 ▸ hpe 2 3) hga

theorem combinatorics_graph_lt_lem_270 {F : Type} [Field F] (w : Valuation F Γ) {x y c c' : F}
    (hx : w x = 1) (hy : w y = 1) (hc : w (x - c) < 1) (hc' : w (y - c') < 1) :
    w (x / y - c / c') < 1 := by
  have h_step_hyp_22396 : w c = 1 := by
    have e : c = x - (x - c) := by ring
    rw [e, w.map_sub_eq_of_lt_left (by rw [hx]; exact hc), hx]
  have h_step_hyp_3396 : w c' = 1 := by
    have e : c' = y - (y - c') := by ring
    rw [e, w.map_sub_eq_of_lt_left (by rw [hy]; exact hc'), hy]
  have sumDef_200 : y ≠ 0 := fun e => by simp [e] at hy
  have c0 : c' ≠ 0 := fun e => by simp [e] at h_step_hyp_3396
  have e : x / y - c / c' = ((x - c) * c' - c * (y - c')) / (y * c') := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, hy, h_step_hyp_3396, mul_one, div_one]
  refine w.map_sub_lt ?_ ?_
  · rw [map_mul, h_step_hyp_3396, mul_one]
    exact hc
  · rw [map_mul, h_step_hyp_22396, one_mul]
    exact hc'

theorem combinatorics_graph_ne_lem_60 : ∀ (k a : Fin 4), k ≠ a →
    ∃ x y : Fin 4, x ≠ y ∧ x ≠ k ∧ x ≠ a ∧ y ≠ k ∧ y ≠ a := by
  decide

theorem combinatorics_graph_eq_lem_4552 : ∀ (k a c : Fin 4), k ≠ a → k ≠ c → a ≠ c →
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = a ∧ σ 3 = c := by
  decide

theorem combinatorics_graph_prop_lem_674 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I)
    (hI : I.Nonempty) (hz : ¬ IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u)
    (hB : ∀ (σ : Perm (Fin 4)) E, IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ σ) E →
      (σ 0 ∈ I → nu_2 S.polynomial_rings_lt_lem_158 (u ∘ σ) E = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u) ∧
        (σ 0 ∉ I → nu_2 S.polynomial_rings_lt_lem_158 (u ∘ σ) E < PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u))
    (hR : ∀ (σ : Perm (Fin 4)) E, IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ σ) E → σ 0 ∈ I →
      (∀ d, IsPolynomialRingsIffPred48 (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
        ∃ c : K, S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
          S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)))
    (hP : ∀ i j, pp D S.polynomial_rings_lt_lem_158 u i j = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u → ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (pp D (S.w d) u i j))
    (hK : ∀ σ : Perm (Fin 4), S.polynomial_rings_lt_lem_158 (u (σ 0)) = norm_le_lem S.polynomial_rings_lt_lem_158 u → S.polynomial_rings_lt_lem_158 (u (σ 1)) = norm_le_lem S.polynomial_rings_lt_lem_158 u →
      S.polynomial_rings_lt_lem_158 (u (σ 3)) = norm_le_lem S.polynomial_rings_lt_lem_158 u →
      S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * (complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / u (σ 0) +
        u (σ 0) * complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
        artinGaloisDef_26 D (u (σ 2) / u (σ 3)) * artinGaloisDef_1432 D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
        S.polynomial_rings_lt_lem_158 2 ^ 49 * PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u) (matrix_eq_zero_lem_168 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u < combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u) : False := by
  have hs : CoreArithmeticOneNs D u := hS.2.1
  have core_arithmetic_eq_lem_15176 : ∀ i, u i ≠ 0 := hs.ne
  have hsy := hS.1.2.1 K F D u hs S.polynomial_rings_lt_lem_158 S.δ0 q0 S.small S.matrix_linear_eq_lem_1908 hS.2.2.2.1
  have hnl := hS.1.2.2.2.1 K F D u hs S.polynomial_rings_lt_lem_158 S.δ0 q0 S.small S.matrix_linear_eq_lem_1908 hS.2.2.2.1
  have hq : ∀ x, S.polynomial_rings_lt_lem_158 (q0 x) ≤ S.polynomial_rings_lt_lem_158 x ^ 2 := hS.2.2.2.1.bound
  have hle : ∀ i, S.polynomial_rings_lt_lem_158 (u i) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 u := fun i =>
    Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (u k)) (Finset.mem_univ i)
  have val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 u ≠ 0 := fun h =>
    (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (core_arithmetic_eq_lem_15176 0)) (le_antisymm (h ▸ hle 0) zero_le)
  have h_lt_hyp_1466 : 0 < combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u := lt_of_le_of_lt zero_le matrix_eq_zero_lem_168
  have h_eq_hyp_1778 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u = combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ^ 14 := by
    rw [PolynomialRingsNs1248, dite_eq_right hz]
    show max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u) ^ 14 = _
    rw [max_eq_right matrix_eq_zero_lem_168.le]
  have hjk : ∀ ρ : Perm (Fin 4), det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ ρ) ≤ combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    intro ρ
    have hR : combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ^ 14 =
        max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (u ∘ ρ)) (combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ ρ)) ^ 14 := by
      rw [← h_eq_hyp_1778, ← hsy.2.1 ρ, PolynomialRingsNs1248, dite_eq_right fun h => hz (combinatorics_graph_prop_lem_152 D S.polynomial_rings_lt_lem_158 u ρ h)]
      rfl
    have hm : max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (u ∘ ρ)) (combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ ρ)) ≤ combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u :=
      (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (14 : ℕ) ≠ 0)).mp hR.ge
    refine le_trans ?_ (le_trans (le_max_right _ _) hm)
    have := Finset.le_sup (f := fun k : Fin 4 => det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 ((u ∘ ρ) ∘ Equiv.swap 0 k))
      (Finset.mem_univ 0)
    simp only [swap_self, Equiv.coe_refl, Function.comp_id] at this
    exact this
  have h_step_hyp_47996 : ∀ ρ : Perm (Fin 4), ¬ MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 (u ∘ ρ) := by
    intro ρ h
    apply hz
    apply combinatorics_graph_prop_lem_152 D S.polynomial_rings_lt_lem_158 u ρ
    refine ⟨0, ?_⟩
    have e : coreArithmeticDef_2112 0 (u ∘ ρ) = u ∘ ρ := by
      funext x
      simp [coreArithmeticDef_2112]
    rw [e]
    exact h.1
  have h_step_hyp_16944 : ∀ ρ : Perm (Fin 4), S.polynomial_rings_lt_lem_158 (u (ρ 0)) = norm_le_lem S.polynomial_rings_lt_lem_158 u →
      IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ ρ) (complexAnalyticDef_2 D S.δ0 q0 (u ∘ ρ) / u (ρ 0)) := by
    intro ρ h
    refine Or.inr ⟨fun i => ?_, Or.inl ⟨?_, rfl⟩⟩
    · have := h_step_hyp_47996 (ρ * swap 1 i.succ)
      rw [Perm.coe_mul, ← Function.comp_assoc] at this
      show ¬ MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 ((u ∘ ⇑ρ) ∘ ⇑(swap 1 i.succ))
      exact this
    · rw [combinatorics_graph_eq_lem_4110]
      exact h
  have h_eq_hyp_2426 : ∀ (ρ : Perm (Fin 4)) E, nu_2 S.polynomial_rings_lt_lem_158 (u ∘ ρ) E =
      (S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 2 * S.polynomial_rings_lt_lem_158 E ^ 7 / S.polynomial_rings_lt_lem_158 (u (ρ 0))) ^ 7 := by
    intro ρ E
    have hp : ∏ i, (u ∘ ρ) i = ∏ i, u i := Equiv.prod_comp ρ u
    rw [nu_2, map_div₀, map_mul, map_pow, map_pow, hp]
    rfl
  have h_step_hyp_47216 : ∀ k, S.polynomial_rings_lt_lem_158 (u k) < norm_le_lem S.polynomial_rings_lt_lem_158 u → k ∉ I := by
    intro k hk h_mem_hyp_2954
    obtain ⟨σ, E, hσ, hE⟩ := hnl.1 k
    have hk' : S.polynomial_rings_lt_lem_158 (u (σ 0)) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by rw [hσ]; exact hk
    have h_exp_le_hyp_114 := (hB σ E hE).1 (by rw [hσ]; exact h_mem_hyp_2954)
    rcases hE with ⟨hn, -⟩ | ⟨-, ⟨h0, -⟩ | ⟨-, h2, h3, rfl⟩⟩
    · exact h_step_hyp_47996 σ hn
    · rw [combinatorics_graph_eq_lem_4110] at h0
      exact (ne_of_lt hk') h0
    · have h1 : S.polynomial_rings_lt_lem_158 (u (σ 1)) = norm_le_lem S.polynomial_rings_lt_lem_158 u :=
        combinatorics_graph_ne_lem_4 hS (σ 0) (σ 1) (σ.injective.ne (by decide)) hk'
      rw [combinatorics_graph_eq_lem_4110] at h2 h3
      have hj2 := hjk (σ * swap 0 2)
      rw [Perm.coe_mul, ← Function.comp_assoc] at hj2
      have hb := combinatorics_graph_prop_lem_862 D S.polynomial_rings_lt_lem_158 S.δ0 q0 S.matrix_linear_eq_lem_1908 hq (u ∘ σ) (fun i => core_arithmetic_eq_lem_15176 _)
        (combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u) (by rw [combinatorics_graph_eq_lem_4110]; exact hk') (by rw [combinatorics_graph_eq_lem_4110]; exact h1)
        (by rw [combinatorics_graph_eq_lem_4110]; exact h2) (by rw [combinatorics_graph_eq_lem_4110]; exact h3) (by rw [combinatorics_graph_eq_lem_5428]; exact matrix_eq_zero_lem_168) hj2
      rw [h_exp_le_hyp_114, h_eq_hyp_1778] at hb
      exact lt_irrefl _ hb
  have h_step_hyp_18170 : ∀ σ : Perm (Fin 4), S.polynomial_rings_lt_lem_158 (u (σ 0)) = norm_le_lem S.polynomial_rings_lt_lem_158 u →
      S.polynomial_rings_lt_lem_158 (u (σ 1)) = norm_le_lem S.polynomial_rings_lt_lem_158 u → S.polynomial_rings_lt_lem_158 (u (σ 3)) = norm_le_lem S.polynomial_rings_lt_lem_158 u → σ 0 ∈ I →
      σ 1 ∈ I ∧ ∀ d, IsPolynomialRingsIffPred48 (S.w d (u (σ 0) / u (σ 1))) = 0 := by
    intro σ h0 h1 h3 hI0
    have hP0 : S.polynomial_rings_lt_lem_158 (∏ i, u i) ≠ 0 :=
      S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => core_arithmetic_eq_lem_15176 i)
    have hc0 : 0 < S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 2 / norm_le_lem S.polynomial_rings_lt_lem_158 u :=
      zero_lt_iff.mpr (div_ne_zero (pow_ne_zero _ hP0) val_fld_4070)
    have artin_galois_ne_zero_lem_828 : (σ * swap 0 1 : Perm (Fin 4)) 0 = σ 1 := by simp [Perm.mul_apply]
    have h_mem_hyp_2988 := h_step_hyp_16944 σ h0
    have h_mem_hyp_680 := h_step_hyp_16944 (σ * swap 0 1) (by rw [artin_galois_ne_zero_lem_828]; exact h1)
    rw [artin_galois_ne_zero_lem_828, Perm.coe_mul] at h_mem_hyp_680
    obtain ⟨IsAbsIffPred42, h_step_hyp_59070⟩ : ∃ IsAbsIffPred42, IsAbsIffPred42 = complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / u (σ 0) := ⟨_, rfl⟩
    obtain ⟨MatrixLinearNs2122, h_step_hyp_52368⟩ : ∃ MatrixLinearNs2122, MatrixLinearNs2122 = complexAnalyticDef_2 D S.δ0 q0 (u ∘ ⇑σ ∘ ⇑(swap 0 1)) / u (σ 1) := ⟨_, rfl⟩
    rw [← h_step_hyp_59070] at h_mem_hyp_2988
    rw [← h_step_hyp_52368] at h_mem_hyp_680
    have hQ : ∀ ρ : Perm (Fin 4), S.polynomial_rings_lt_lem_158 (u (ρ 0)) = norm_le_lem S.polynomial_rings_lt_lem_158 u → ∀ E, nu_2 S.polynomial_rings_lt_lem_158 (u ∘ ρ) E =
        (S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 2 / norm_le_lem S.polynomial_rings_lt_lem_158 u * S.polynomial_rings_lt_lem_158 E ^ 7) ^ 7 := by
      intro ρ hρ E
      rw [h_eq_hyp_2426, hρ, mul_div_right_comm]
    have hKs := hK σ h0 h1 h3
    have zmodDef_180 : complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / u (σ 0) +
        u (σ 0) * complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
        artinGaloisDef_26 D (u (σ 2) / u (σ 3)) * artinGaloisDef_1432 D (u ∘ σ) / u (σ 1) =
        IsAbsIffPred42 + u (σ 0) / u (σ 1) * MatrixLinearNs2122 - artinGaloisDef_26 D (u (σ 2) / u (σ 3)) * artinGaloisDef_1432 D (u ∘ σ) / u (σ 1) := by
      rw [h_step_hyp_59070, h_step_hyp_52368]
      ring
    rw [zmodDef_180, map_div₀, map_mul, map_pow, map_pow, h0, h_eq_hyp_1778,
      mul_div_right_comm (S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 2)] at hKs
    have h2 : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by simpa using S.small
    have hX : S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 2 / norm_le_lem S.polynomial_rings_lt_lem_158 u *
        S.polynomial_rings_lt_lem_158 (IsAbsIffPred42 + u (σ 0) / u (σ 1) * MatrixLinearNs2122 - artinGaloisDef_26 D (u (σ 2) / u (σ 3)) * artinGaloisDef_1432 D (u ∘ σ) /
          u (σ 1)) ^ 7 < combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ^ 2 := by
      refine lt_of_pow_lt_pow_left' 7 (lt_of_le_of_lt hKs ?_)
      rw [← pow_mul]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ h_lt_hyp_1466.ne'))
        (pow_lt_one₀ zero_le h2 (by norm_num))
    have hY : S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 2 / norm_le_lem S.polynomial_rings_lt_lem_158 u *
        S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u (σ 2) / u (σ 3)) * artinGaloisDef_1432 D (u ∘ σ) / u (σ 1)) ^ 7 <
        combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ^ 2 := by
      have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
      have := prod_le_lem_268 D S.polynomial_rings_lt_lem_158 (u ∘ σ) (fun i => core_arithmetic_eq_lem_15176 _) (by rw [combinatorics_graph_eq_lem_4110]; exact h0)
        (by rw [combinatorics_graph_eq_lem_4110]; exact h1) (by rw [combinatorics_graph_eq_lem_4110]; exact h3)
      rw [hp, combinatorics_graph_eq_lem_4110, combinatorics_graph_eq_lem_5428] at this
      exact lt_of_le_of_lt this (pow_lt_pow_left₀ matrix_eq_zero_lem_168 zero_le (by norm_num))
    have hsum : S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 2 / norm_le_lem S.polynomial_rings_lt_lem_158 u * S.polynomial_rings_lt_lem_158 (IsAbsIffPred42 + u (σ 0) / u (σ 1) * MatrixLinearNs2122) ^ 7 <
        combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ^ 2 := by
      have e : IsAbsIffPred42 + u (σ 0) / u (σ 1) * MatrixLinearNs2122 =
          (IsAbsIffPred42 + u (σ 0) / u (σ 1) * MatrixLinearNs2122 - artinGaloisDef_26 D (u (σ 2) / u (σ 3)) * artinGaloisDef_1432 D (u ∘ σ) / u (σ 1)) +
            artinGaloisDef_26 D (u (σ 2) / u (σ 3)) * artinGaloisDef_1432 D (u ∘ σ) / u (σ 1) := by ring
      rw [e]
      refine lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (pow_le_pow_left' (S.polynomial_rings_lt_lem_158.map_add _ _) 7) zero_le) ?_
      rcases le_total (S.polynomial_rings_lt_lem_158 (IsAbsIffPred42 + u (σ 0) / u (σ 1) * MatrixLinearNs2122 -
        artinGaloisDef_26 D (u (σ 2) / u (σ 3)) * artinGaloisDef_1432 D (u ∘ σ) / u (σ 1)))
        (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u (σ 2) / u (σ 3)) * artinGaloisDef_1432 D (u ∘ σ) / u (σ 1))) with h | h
      · rw [max_eq_right h]
        exact hY
      · rw [max_eq_left h]
        exact hX
    have hnA := (hB σ IsAbsIffPred42 h_mem_hyp_2988).1 hI0
    rw [hQ σ h0, h_eq_hyp_1778, show combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ^ 14 = (combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ^ 2) ^ 7 by
      rw [← pow_mul]] at hnA
    have hQa : S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 2 / norm_le_lem S.polynomial_rings_lt_lem_158 u * S.polynomial_rings_lt_lem_158 IsAbsIffPred42 ^ 7 = combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ^ 2 :=
      le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp
        hnA.le) ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp hnA.ge)
    have h_ne_zero_hyp_856 : S.polynomial_rings_lt_lem_158 IsAbsIffPred42 ≠ 0 := by
      intro h
      rw [h, zero_pow (by norm_num), mul_zero] at hQa
      exact (pow_ne_zero _ h_lt_hyp_1466.ne') hQa.symm
    have hlt : S.polynomial_rings_lt_lem_158 (IsAbsIffPred42 + u (σ 0) / u (σ 1) * MatrixLinearNs2122) < S.polynomial_rings_lt_lem_158 IsAbsIffPred42 := by
      by_contra IsSumExistsPred28
      refine (lt_irrefl (combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ^ 2)) (lt_of_le_of_lt ?_ hsum)
      rw [← hQa]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left' (not_lt.mp IsSumExistsPred28) 7) zero_le
    have hr : S.polynomial_rings_lt_lem_158 (u (σ 0) / u (σ 1)) = 1 := by
      rw [map_div₀, h0, h1, div_self val_fld_4070]
    have h_step_hyp_42850 : S.polynomial_rings_lt_lem_158 (u (σ 0) / u (σ 1) * MatrixLinearNs2122) = S.polynomial_rings_lt_lem_158 IsAbsIffPred42 := by
      have e : u (σ 0) / u (σ 1) * MatrixLinearNs2122 = (IsAbsIffPred42 + u (σ 0) / u (σ 1) * MatrixLinearNs2122) - IsAbsIffPred42 := by ring
      rw [e, S.polynomial_rings_lt_lem_158.map_sub_eq_of_lt_right hlt]
    have h_step_hyp_49188 : S.polynomial_rings_lt_lem_158 MatrixLinearNs2122 = S.polynomial_rings_lt_lem_158 IsAbsIffPred42 := by
      rw [← h_step_hyp_42850, map_mul, hr, one_mul]
    have h_eq_hyp_5670 : σ 1 ∈ I := by
      by_contra hb
      have polynomial_rings_le_of_mvpoly_poly_lem_152 := (hB (σ * swap 0 1) MatrixLinearNs2122 (by rw [Perm.coe_mul]; exact h_mem_hyp_680)).2
        (by rw [artin_galois_ne_zero_lem_828]; exact hb)
      rw [hQ (σ * swap 0 1) (by rw [artin_galois_ne_zero_lem_828]; exact h1), h_step_hyp_49188, hQa, h_eq_hyp_1778,
        show combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ^ 14 = (combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ^ 2) ^ 7 by rw [← pow_mul]] at polynomial_rings_le_of_mvpoly_poly_lem_152
      exact lt_irrefl _ polynomial_rings_le_of_mvpoly_poly_lem_152
    refine ⟨h_eq_hyp_5670, fun d => ?_⟩
    have h_abs_le_hyp_136 := (hR σ IsAbsIffPred42 h_mem_hyp_2988 hI0).1 d
    have h_eq_hyp_9796 := (hR (σ * swap 0 1) MatrixLinearNs2122 (by rw [Perm.coe_mul]; exact h_mem_hyp_680)
      (by rw [artin_galois_ne_zero_lem_828]; exact h_eq_hyp_5670)).1 d
    rw [artin_galois_ne_zero_lem_828] at h_eq_hyp_9796
    have hu0 := core_arithmetic_eq_lem_15176 (σ 0)
    have hu1 := core_arithmetic_eq_lem_15176 (σ 1)
    have h_mem_hyp_3346 : (∏ i, u i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => core_arithmetic_eq_lem_15176 i
    have h_ne_zero_hyp_1028 : IsAbsIffPred42 ≠ 0 := fun h => h_ne_zero_hyp_856 (by rw [h, map_zero])
    have h_ne_zero_hyp_1042 : MatrixLinearNs2122 ≠ 0 := fun h => h_ne_zero_hyp_856 (by rw [← h_step_hyp_49188, h, map_zero])
    have complexAnalyticDef_58 : (∏ i, u i) ^ 2 * IsAbsIffPred42 ^ 7 / u (σ 0) +
        (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * MatrixLinearNs2122 ^ 7 / u (σ 1)) =
        (∏ i, u i) ^ 2 * (IsAbsIffPred42 ^ 7 + (u (σ 0) / u (σ 1) * MatrixLinearNs2122) ^ 7) / u (σ 0) := by
      field_simp
    have h_step_hyp_21172 : S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * IsAbsIffPred42 ^ 7 / u (σ 0) +
        (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * MatrixLinearNs2122 ^ 7 / u (σ 1))) <
        S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * IsAbsIffPred42 ^ 7 / u (σ 0)) := by
      rw [complexAnalyticDef_58, map_div₀, map_mul, map_div₀, map_mul, map_pow, map_pow, h0,
        mul_div_right_comm, mul_div_right_comm (S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 2)]
      refine mul_lt_mul_of_pos_left ?_ hc0
      refine lt_of_le_of_lt (combinatorics_graph_le_lem_530 S.polynomial_rings_lt_lem_158 _ _ h_step_hyp_42850) ?_
      rw [pow_succ' (S.polynomial_rings_lt_lem_158 IsAbsIffPred42) 6]
      exact mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ h_ne_zero_hyp_856))
    have h_diff_hyp_86 := combinatorics_graph_lt_lem_524 S h_step_hyp_21172 d
    have h_finrank_le_hyp_74 : S.w d ((u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * MatrixLinearNs2122 ^ 7 / u (σ 1))) =
        S.w d ((∏ i, u i) ^ 2 * IsAbsIffPred42 ^ 7 / u (σ 0)) := by
      have e : (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * MatrixLinearNs2122 ^ 7 / u (σ 1)) =
          ((∏ i, u i) ^ 2 * IsAbsIffPred42 ^ 7 / u (σ 0) +
            (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * MatrixLinearNs2122 ^ 7 / u (σ 1))) -
          (∏ i, u i) ^ 2 * IsAbsIffPred42 ^ 7 / u (σ 0) := by ring
      rw [e, (S.w d).map_sub_eq_of_lt_right h_diff_hyp_86]
    have hr0 : S.w d (u (σ 0) / u (σ 1)) ≠ 0 := (S.w d).ne_zero_iff.mpr (div_ne_zero hu0 hu1)
    have polynomial_rings_eq_lem_496 : S.w d ((∏ i, u i) ^ 2 * MatrixLinearNs2122 ^ 7 / u (σ 1)) ≠ 0 := (S.w d).ne_zero_iff.mpr
      (div_ne_zero (mul_ne_zero (pow_ne_zero _ h_mem_hyp_3346) (pow_ne_zero _ h_ne_zero_hyp_1042)) hu1)
    have ho := congrArg IsPolynomialRingsIffPred48 h_finrank_le_hyp_74
    rw [map_mul, combinatorics_graph_eq_lem_4568 (by rw [map_pow]; exact pow_ne_zero _ hr0) polynomial_rings_eq_lem_496, h_eq_hyp_9796, h_abs_le_hyp_136,
      map_pow, abs_le_lem_120 hr0] at ho
    omega
  obtain ⟨k, h_mem_hyp_2954⟩ := hI
  have h_le_hyp_13218 : S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    by_contra h
    exact h_step_hyp_47216 k (lt_of_le_of_ne (hle k) h) h_mem_hyp_2954
  have matrix_linear_le_lem_796 : ∀ a, S.polynomial_rings_lt_lem_158 (u a) = norm_le_lem S.polynomial_rings_lt_lem_158 u → ∃ c : K,
      S.polynomial_rings_lt_lem_158 (u k / u a - algebraMap K F c) < 1 := by
    intro a ha
    by_cases hka : k = a
    · refine ⟨1, ?_⟩
      rw [hka, div_self (core_arithmetic_eq_lem_15176 a), map_one, sub_self, map_zero]
      exact zero_lt_one
    obtain ⟨x, y, hxy, hxk, hxa, hyk, hya⟩ := combinatorics_graph_ne_lem_60 k a hka
    obtain ⟨c', h_step_hyp_20866, h_step_hyp_27120, hc'⟩ : ∃ c', c' ≠ k ∧ c' ≠ a ∧ S.polynomial_rings_lt_lem_158 (u c') = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
      by_cases hx : S.polynomial_rings_lt_lem_158 (u x) = norm_le_lem S.polynomial_rings_lt_lem_158 u
      · exact ⟨x, hxk, hxa, hx⟩
      · exact ⟨y, hyk, hya, combinatorics_graph_ne_lem_4 hS x y hxy (lt_of_le_of_ne (hle x) hx)⟩
    obtain ⟨σ, e0, e1, matrix_linear_eq_lem_9940⟩ := combinatorics_graph_eq_lem_4552 k a c' hka (Ne.symm h_step_hyp_20866) (Ne.symm h_step_hyp_27120)
    have hp := h_step_hyp_18170 σ (by rw [e0]; exact h_le_hyp_13218) (by rw [e1]; exact ha) (by rw [matrix_linear_eq_lem_9940]; exact hc')
      (by rw [e0]; exact h_mem_hyp_2954)
    rw [e0, e1] at hp
    have h_val_hyp_138 : ∀ d, S.w d (u k / u a) ≤ 1 := fun d =>
      abs_ne_zero_lem_118 ((S.w d).ne_zero_iff.mpr (div_ne_zero (core_arithmetic_eq_lem_15176 k) (core_arithmetic_eq_lem_15176 a)))
        (by rw [S.size, map_div₀, h_le_hyp_13218, ha, div_self val_fld_4070]; exact abs_ne_zero_lem_18 one_ne_zero le_rfl)
        (hp.2 d)
    exact S.regular _ h_val_hyp_138
  obtain ⟨i, j, hi, hc⟩ := hS.2.2.2.2.2.2.1
  by_cases hj : S.polynomial_rings_lt_lem_158 (u j) = norm_le_lem S.polynomial_rings_lt_lem_158 u
  · obtain ⟨ci, hci⟩ := matrix_linear_le_lem_796 i hi
    obtain ⟨val_lt_lem_128, hcj⟩ := matrix_linear_le_lem_796 j hj
    apply hc (ci / val_lt_lem_128)
    have hx : S.polynomial_rings_lt_lem_158 (u k / u j) = 1 := by rw [map_div₀, h_le_hyp_13218, hj, div_self val_fld_4070]
    have hy : S.polynomial_rings_lt_lem_158 (u k / u i) = 1 := by rw [map_div₀, h_le_hyp_13218, hi, div_self val_fld_4070]
    have := combinatorics_graph_lt_lem_270 S.polynomial_rings_lt_lem_158 hy hx hci hcj
    have e : u k / u i / (u k / u j) = u j / u i := by
      have := core_arithmetic_eq_lem_15176 i
      have := core_arithmetic_eq_lem_15176 j
      have := core_arithmetic_eq_lem_15176 k
      field_simp
    rw [map_div₀ (algebraMap K F), ← e]
    exact this
  · apply hc 0
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ (zero_lt_iff.mpr (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr (core_arithmetic_eq_lem_15176 i))),
      hi]
    exact lt_of_le_of_ne (hle j) hj

theorem combinatorics_graph_prop_lem_1624 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I)
    (hI : I.Nonempty) (hz : ¬ IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u)
    (hB : ∀ (σ : Perm (Fin 4)) E, IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ σ) E →
      (σ 0 ∈ I → nu_2 S.polynomial_rings_lt_lem_158 (u ∘ σ) E = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u) ∧
        (σ 0 ∉ I → nu_2 S.polynomial_rings_lt_lem_158 (u ∘ σ) E < PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u))
    (hR : ∀ (σ : Perm (Fin 4)) E, IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ σ) E → σ 0 ∈ I →
      (∀ d, IsPolynomialRingsIffPred48 (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
        ∃ c : K, S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
          S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)))
    (hP : ∀ i j, pp D S.polynomial_rings_lt_lem_158 u i j = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u → ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (pp D (S.w d) u i j))
    (hK : ∀ σ : Perm (Fin 4), S.polynomial_rings_lt_lem_158 (u (σ 0)) = norm_le_lem S.polynomial_rings_lt_lem_158 u → S.polynomial_rings_lt_lem_158 (u (σ 1)) = norm_le_lem S.polynomial_rings_lt_lem_158 u →
      S.polynomial_rings_lt_lem_158 (u (σ 3)) = norm_le_lem S.polynomial_rings_lt_lem_158 u →
      S.polynomial_rings_lt_lem_158 ((∏ i, u i) ^ 2 * (complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / u (σ 0) +
        u (σ 0) * complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
        artinGaloisDef_26 D (u (σ 2) / u (σ 3)) * artinGaloisDef_1432 D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
        S.polynomial_rings_lt_lem_158 2 ^ 49 * PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u) (matrix_eq_zero_lem_168 : combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) : False := by
  have hM : IsCombinatoricsGraphPropPred16 u S q0 I := ⟨hz, hB, hR, hP, hK, matrix_eq_zero_lem_168⟩
  obtain ⟨C⟩ := combinatorics_graph_nonempty_lem_18 hS hM
  have hsq := sum_prod_lt_lem hS hM C
  by_cases hg : S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u) ^ 28 * S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 4 < submodule_eq_lem_242 D S.polynomial_rings_lt_lem_158 u ∨ artinGaloisDef_1432 D u = 0
  · exact combinatorics_graph_not_of_prod_lem hS hI hM C hg
  rw [not_or] at hg
  have hx : (∏ i, u i) * artinGaloisDef_1432 D u ^ 7 ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hS.2.1.ne i) (pow_ne_zero _ hg.2)
  have hg' : ¬ S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u) ^ 28 * S.polynomial_rings_lt_lem_158 (∏ i, u i) ^ 4 < submodule_eq_lem_242 D S.polynomial_rings_lt_lem_158 u := hg.1
  obtain ⟨d, hd⟩ := combinatorics_graph_exists_lem_140 hS hx 4 (by norm_num)
  have hd' : 4 * IsPolynomialRingsIffPred48 (norm_le_lem (S.w d) u) < IsPolynomialRingsIffPred48 (S.w d ((∏ i, u i) * artinGaloisDef_1432 D u ^ 7)) := by
    exact_mod_cast hd
  exact combinatorics_graph_prop_of_sum_prod_lem_6 hS hM C hg' hsq d hd' (combinatorics_graph_prop_of_sum_prod_lem_10 hS hM C hg' hsq d hd')


theorem combinatorics_graph_not_lem_18 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : MatrixLinearNs708 u S q0 q I)
    (hI : I.Nonempty) (hz : ¬ IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u) : False := by
  have hB := fun σ E hE => combinatorics_graph_lt_lem_654 hS σ E hE
  have hR := fun σ E hE hk => prod_lt_lem_14 hS σ E hE hk
  have hP := fun i j h d => combinatorics_graph_le_lem_2216 hS i j h d
  have hK := fun σ h0 h1 h3 => prod_prop_lem_38 hS hz σ h0 h1 h3
  rcases lt_or_ge (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u) with matrix_eq_zero_lem_168 | matrix_eq_zero_lem_168
  · exact combinatorics_graph_prop_lem_674 hS hI hz hB hR hP hK matrix_eq_zero_lem_168
  · exact combinatorics_graph_prop_lem_1624 hS hI hz hB hR hP hK matrix_eq_zero_lem_168

theorem combinatorics_graph_eq_lem_3372 (hL : Loc) : IsCombinatoricsGraphIffPred10 := by
  intro K F _ _ _ _ _ D u hs S q0 q hb core_arithmetic_eq_zero_lem_46 hf I hT hM hE i hi
  have hS : MatrixLinearNs708 u S q0 q I := ⟨hL, hs, hb, core_arithmetic_eq_zero_lem_46, hf, hT, hM, hE⟩
  have key : ∀ ρ : Perm (Fin 4), polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (u ∘ ρ) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u → ρ 0 ∈ I → ρ 1 ∈ I := by
    intro ρ hρ h0
    have := combinatorics_graph_mem_lem_172 (combinatorics_graph_prop_lem_594 hS ρ) (by rwa [combinatorics_graph_eq_lem_5428]) (by simpa using h0)
    simpa using this
  set τ : Perm (Fin 4) := swap 1 i.succ with hτ
  have h_step_hyp_514 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (u ∘ τ) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u := hi
  have matrix_linear_eq_lem_13028 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (u ∘ ⇑(τ * swap (0 : Fin 4) 1)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u := by
    have e : u ∘ ⇑(τ * swap (0 : Fin 4) 1) = (u ∘ ⇑τ) ∘ ⇑(swap (0 : Fin 4) 1) := rfl
    rw [e, combinatorics_graph_eq_lem_4764]
    exact h_step_hyp_514
  have hz2 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (u ∘ ⇑(τ * combinatoricsGraphDef_478)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u := by
    have e : u ∘ ⇑(τ * combinatoricsGraphDef_478) = (u ∘ τ) ∘ combinatoricsGraphDef_478 := rfl
    rw [e, combinatorics_graph_eq_lem_800]
    exact h_step_hyp_514
  have hz3 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (u ∘ ⇑(τ * combinatoricsGraphDef_478 * swap (0 : Fin 4) 1)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u := by
    have e : u ∘ ⇑(τ * combinatoricsGraphDef_478 * swap (0 : Fin 4) 1) =
        (u ∘ ⇑(τ * combinatoricsGraphDef_478)) ∘ ⇑(swap (0 : Fin 4) 1) := rfl
    rw [e, combinatorics_graph_eq_lem_4764]
    exact hz2
  have a := key τ h_step_hyp_514
  have b := key _ matrix_linear_eq_lem_13028
  have c := key _ hz2
  have d := key _ hz3
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_right] at b c d
  have p0 : combinatoricsGraphDef_478 0 = 2 := by decide
  have p1 : combinatoricsGraphDef_478 1 = 3 := by decide
  rw [p0, p1] at c d
  exact ⟨⟨a, b⟩, ⟨c, d⟩⟩

theorem combinatorics_graph_eq_lem_2358 (hL : Loc) : IsCombinatoricsGraphLePred12 := by
  intro K F _ _ _ _ _ D u hs S q0 q hb core_arithmetic_eq_zero_lem_46 hf I hI hT hM hE
  by_contra hz
  exact combinatorics_graph_not_lem_18 ⟨hL, hs, hb, core_arithmetic_eq_zero_lem_46, hf, hT, hM, hE⟩ hI hz

end CombinatoricsGraphNs404

theorem CombinatoricsGraphNs404 : IsWittSubspaceEqPred1498 := by
  intro hL
  exact CombinatoricsGraphNs404.schemes_curves_mem_lem_314 (CombinatoricsGraphNs404.combinatorics_graph_eq_lem_2358 hL) (CombinatoricsGraphNs404.combinatorics_graph_eq_lem_3372 hL)

end Arithmetic2.LevelSeven
