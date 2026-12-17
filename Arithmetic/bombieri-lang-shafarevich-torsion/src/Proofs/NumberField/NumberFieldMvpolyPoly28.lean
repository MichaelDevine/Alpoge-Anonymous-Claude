import Proofs.NumberField.NumberFieldMvpolyMatrixDefs2
import Proofs.NumberField.NumberFieldPlacePoly3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AuxNs604.AuxStruct23
open Polynomial NumberField Height Module Filter Topology
open scoped Classical

section Defs
variable {K : Type} [Field K] {de : ℕ}

def auxDef_3596 (v : Fin 2 → K) : Option K := if v 1 = 0 then none else some (v 0 / v 1)

def aux_sym_4418 (f : AuxNs2124 K de) (x : Option K) : Option K := auxDef_3596 (f.aux_sym_47 (aux_sym_8458 x))

def aux_sym_3151 (F : MvPolynomial (Fin 2) K) : K[X] := MvPolynomial.aeval ![X, 1] F

variable [NumberField K]

def aux_sym_6589 (f : AuxNs2124 K de) (v : Fin 2 → K) : ℝ :=
  limUnder atTop fun n : ℕ => logHeight (f.aux_sym_47^[n] v) / (de : ℝ) ^ n

def aux_decl_53 (f : AuxNs2124 K de) : ℝ := finrank ℚ K + mvpolyDef_161 de ![f.F, f.G]

theorem eq_of_option_lem_40 (f : AuxNs2124 K de) (x : Option K) : filterDef_7 f x = aux_sym_6589 f (aux_sym_8458 x) := rfl

end Defs

def aux_sym_67 : Prop := ∀ (K : Type) [Field K] (de : ℕ) (f : AuxNs2124 K de),
  (aux_sym_3151 f.F).natDegree ≤ de ∧ (aux_sym_3151 f.G).natDegree ≤ de ∧ IsCoprime (aux_sym_3151 f.F) (aux_sym_3151 f.G) ∧
  ((aux_sym_3151 f.F).coeff de ≠ 0 ∨ (aux_sym_3151 f.G).coeff de ≠ 0) ∧
  (∀ k : Fin (de + 1), coeffDef_3 de ![f.F, f.G] (0, k) = (aux_sym_3151 f.F).coeff k ∧
    coeffDef_3 de ![f.F, f.G] (1, k) = (aux_sym_3151 f.G).coeff k) ∧
  (∀ v i, f.aux_sym_47 v i = ∑ k : Fin (de + 1), coeffDef_3 de ![f.F, f.G] (i, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) ∧
  (∀ x, f.aux_sym_47 ![x, 1] = ![(aux_sym_3151 f.F).eval x, (aux_sym_3151 f.G).eval x]) ∧
  (∀ v, v ≠ 0 → f.aux_sym_47 v ≠ 0) ∧ ∀ (c : K) v, f.aux_sym_47 (c • v) = c ^ de • f.aux_sym_47 v

def aux_sym_1090 : Prop := ∀ (K L ι : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Fintype ι] (s : K →+* L)
  (x : ι → K), finrank ℚ K * logHeight (fun i => s (x i)) = finrank ℚ L * logHeight x

def AuxNs358 : Prop := ∀ de, 1 ≤ de → ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs2124 K de) (v : Fin 2 → K),
  v ≠ 0 → |logHeight (f.aux_sym_47 v) - de * logHeight v| ≤ C * aux_decl_53 f

def aux_sym_7414 : Prop := ∀ de, 2 ≤ de → ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs2124 K de)
  (v : Fin 2 → K), v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.aux_sym_47^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (aux_sym_6589 f v)) ∧
    0 ≤ aux_sym_6589 f v ∧ |aux_sym_6589 f v - logHeight v| ≤ C * aux_decl_53 f ∧ aux_sym_6589 f (f.aux_sym_47 v) = de * aux_sym_6589 f v ∧
    (∀ c : K, c ≠ 0 → aux_sym_6589 f (c • v) = aux_sym_6589 f v) ∧ aux_sym_6589 f (aux_sym_8458 (auxDef_3596 v)) = aux_sym_6589 f v

def aux_sym_9823 : Prop := ∀ de, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs2124 K de) (u : GL (Fin 2) K),
  ∃ g : AuxNs2124 K de, aux_decl_53 g = finrank ℚ K + mvpolyDef_161 de (mvpolyMatrixDef_16 u f.F f.G) ∧ size g = size f ∧
    ∀ v, g.aux_sym_47 (u.1.mulVec v) = u.1.mulVec (f.aux_sym_47 v) ∧ (v ≠ 0 → aux_sym_6589 g (u.1.mulVec v) = aux_sym_6589 f v)

def AuxNs693 : Prop := ∀ (K : Type) [Field K] (de n : ℕ) (f : AuxNs2124 K de),
  ∃ g : AuxNs2124 K (de ^ n), ∀ v, g.aux_sym_47 v = f.aux_sym_47^[n] v

def AuxNs2628 : Prop := ∀ (L : Type) [Field L] [NumberField L] (n : ℕ) (g : AuxNs2124 L n) (U : ℝ) (A : Set L), 1 ≤ n →
  (∀ x ∈ A, logHeight₁ x + logHeight (g.aux_sym_47 ![x, 1]) ≤ 2 * U) → AuxNs5479 U n A

def AuxNs1031 {K L : Type} [Field K] [Field L] {de : ℕ} (s : K →+* L) (f : AuxNs2124 K de) (g : AuxNs2124 L de) : Prop :=
  ∃ c : L, c ≠ 0 ∧ g.F = MvPolynomial.C c * f.F.map s ∧ g.G = MvPolynomial.C c * f.G.map s

def numberFieldRingHomDef_10 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (s : K →+* L) (de : ℕ)
  (f : AuxNs2124 K de), ∃ g : AuxNs2124 L de, AuxNs1031 s f g

def numberFieldFinrankRingHomDef_44 : Prop := ∀ de, 2 ≤ de → ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (s : K →+* L)
  (f : AuxNs2124 K de) (g : AuxNs2124 L de), AuxNs1031 s f g →
    finrank ℚ K * aux_decl_53 g = finrank ℚ L * aux_decl_53 f ∧ finrank ℚ K * size g ≤ finrank ℚ L * size f ∧
    ∀ v : Fin 2 → K, v ≠ 0 → finrank ℚ K * aux_sym_6589 g (fun i => s (v i)) = finrank ℚ L * aux_sym_6589 f v ∧
      ∀ n, ∃ c : L, c ≠ 0 ∧ g.aux_sym_47^[n] (fun i => s (v i)) = c • fun i => s (f.aux_sym_47^[n] v i)

def AuxNs2680 (de : ℕ) (C : ℝ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs2124 K de) (U : ℝ),
  C * aux_decl_53 f ≤ U * finrank ℚ K →
  (∀ i : ℕ, 1 ≤ i → AuxNs5479 (U * finrank ℚ K) (de ^ i) {x : K | (de ^ i : ℕ) * aux_sym_6589 f ![x, 1] ≤ U * finrank ℚ K}) ∧
  ∀ (P : aux_sym_5591) (i₀ i₁ J : ℕ) (X : Finset K), P.s₀ = de ^ i₀ → P.s₁ = de ^ i₁ → P.E = de ^ J →
    (∀ x ∈ X, f.aux_sym_47^[J] ![x, 1] 1 ≠ 0 ∧ P.E * P.s₀ * aux_sym_6589 f ![x, 1] ≤ U * finrank ℚ K) →
    ∀ (L : Type) [Field L] [NumberField L] (s : K →+* L), ∃ A : AuxNs421 L P (U * finrank ℚ L),
      A.AuxNs1035 s X fun x => f.aux_sym_47^[J] ![x, 1] 0 / f.aux_sym_47^[J] ![x, 1] 1

def aux_sym_6446 : Prop := ∀ de, 2 ≤ de → ∃ C : ℝ, 1 ≤ C ∧ AuxNs2680 de C

def numberFieldRingHomFinsetDef_2 : Prop := ∀ (K' K : Type) [Field K'] [NumberField K'] [Field K] [NumberField K] (s : K' →+* K) (de : ℕ)
  (g : AuxNs2124 K de) (T : Finset (Option K')), 2 * de < T.card →
  (∀ x ∈ T, ∃ y : Option K', aux_sym_4418 g (x.map s) = y.map s) → ∃ f : AuxNs2124 K' de, AuxNs1031 s f g

def finsetCardOptionDef : Prop := ∀ (K : Type) [Field K] (de : ℕ) (f : AuxNs2124 K de) (y : Option K) (T : Finset (Option K)), 1 ≤ de →
  (∀ x ∈ T, aux_sym_4418 f x = y) → T.card ≤ de

def aux_sym_5369 : Prop := ∀ (K L : Type) [Field K] [Field L] (σ σ' : K →+* L) (a b c e : L) (X : Finset K), 3 ≤ X.card →
  ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0) → (∀ x ∈ X, a * σ x * σ' x + b * σ x + c * σ' x + e = 0) →
  ∃ u : GL (Fin 2) K, ∀ x ∈ X, ∀ t, auxDef_3596 (u.1.mulVec ![x, 1]) = some t → σ t = σ' t

def aux_sym_4354 : Prop := ∀ W : ℕ, 1024 ≤ W → ∃ P : aux_sym_5591, P.D = W ^ 2 ∧ P.Q = W ^ 5 ∧ P.s₀ = W ^ 9 ∧ P.s₁ = W ^ 247 ∧
  P.E = W ^ 413 ∧ P.p₀ = W ^ 513 ∧ 2 * P.m * P.N ≤ W ^ 670

def numberFieldFinrankRingHomDef_5 : Prop := ∀ (de : ℕ) (C : ℝ), 2 ≤ de → 1 ≤ C → AuxNs2680 de C → aux_sym_6058 de → ∃ c₀ : ℕ,
  ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs2124 K de) (T : Finset (Option K)) (i W : ℕ), W = de ^ i →
    c₀ * finrank ℚ K ≤ W → aux_decl_53 f ≤ 2 * size f → (∀ x ∈ T, filterDef_7 f x ≤ size f / W ^ 1000) →
    (∀ σ σ' : K →+* aux_sym_4014, σ ≠ σ' → ¬ AuxNs5263 σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5)) → T.card ≤ W ^ 1041

def auxDef_2504 : Prop := ∀ (de : ℕ) (C : ℝ), 2 ≤ de → 1 ≤ C → AuxNs2680 de C →
  ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs2124 K de) (T : Finset (Option K)) (i W : ℕ) (σ σ' : K →+* aux_sym_4014),
    W = de ^ i → 1024 * finrank ℚ K ≤ W → aux_decl_53 f ≤ 2 * size f → (∀ x ∈ T, filterDef_7 f x ≤ size f / W ^ 1000) →
    σ ≠ σ' → AuxNs5263 σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5) →
    T.card ≤ W ^ 673 ∨ ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (f' : AuxNs2124 K' de) (T' : Finset (Option K')),
      2 * finrank ℚ K' ≤ finrank ℚ K ∧ T.card ≤ T'.card + W ^ 672 ∧
      ∀ η : ℝ, 0 ≤ η → (∀ x ∈ T, filterDef_7 f x ≤ η * size f) → ∀ x ∈ T', filterDef_7 f' x ≤ η * size f'

def numberFieldFinrankFinsetDef_32 : Prop := ∀ de, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs2124 K de) (T : Finset (Option K)),
  (finrank ℚ K : ℝ) ≤ size f ∧ ∃ (g : AuxNs2124 K de) (T' : Finset (Option K)), size g = size f ∧ aux_decl_53 g ≤ 2 * size g ∧
    T'.card = T.card ∧ ∀ x' ∈ T', ∃ x ∈ T, filterDef_7 g x' = filterDef_7 f x

structure AuxStruct105 : Prop where
  m0 : aux_sym_67
  m1 : aux_sym_1090
  aux_sym_1112 : aux_sym_8862 → aux_sym_67 → AuxNs358
  aux_sym_9946 : aux_sym_67 → AuxNs358 → aux_sym_7414
  aux_sym_3185 : aux_sym_67 → aux_sym_7414 → aux_sym_9823
  aux_sym_8362 : AuxNs693
  aux_sym_4723 : aux_sym_67 → AuxNs2628
  aux_sym_7018 : numberFieldRingHomDef_10
  aux_sym_7996 : aux_sym_67 → aux_sym_1090 → aux_sym_7414 → numberFieldFinrankRingHomDef_44
  aux_sym_9427 : aux_sym_67 → aux_sym_7414 → AuxNs693 → AuxNs2628 → numberFieldRingHomDef_10 → numberFieldFinrankRingHomDef_44 → aux_sym_6446
  aux_sym_5558 : aux_sym_67 → numberFieldRingHomFinsetDef_2
  aux_sym_8388 : aux_sym_67 → finsetCardOptionDef
  f1 : aux_sym_5369
  f2 : aux_sym_4354
  aux_sym_3321 : aux_sym_10220 → aux_sym_7618 → numberFieldFinrankFinsetDef_32 → numberFieldFinrankRingHomDef_5
  aux_sym_9966 : AuxNs411 → aux_sym_67 → aux_sym_7414 → aux_sym_9823 → AuxNs693 → numberFieldFinrankRingHomDef_44 → numberFieldRingHomFinsetDef_2 → finsetCardOptionDef → aux_sym_5369 → aux_sym_4354 → numberFieldFinrankFinsetDef_32 → auxDef_2504
  aux_sym_5754 : aux_sym_7414 → aux_sym_9823 → numberFieldFinrankFinsetDef_32
  aux_sym_2616 : aux_sym_6446 → numberFieldFinrankRingHomDef_5 → auxDef_2504 → numberFieldFinrankFinsetDef_32 → ∀ de, AuxNs4199 de

theorem aux_lem_9043 (h : AuxNs6619) (t : AuxStruct105) (de : ℕ) : AuxNs4199 de := by
  obtain ⟨aux_sym_9482, aux_sym_4813, key⟩ := h.aux_sym_4991
  have aux_sym_9946 := t.aux_sym_9946 t.m0 (t.aux_sym_1112 h.aux_sym_10046 t.m0)
  have aux_sym_3185 := t.aux_sym_3185 t.m0 aux_sym_9946
  have aux_sym_6905 := t.aux_sym_7996 t.m0 t.m1 aux_sym_9946
  have c := t.aux_sym_5754 aux_sym_9946 aux_sym_3185
  exact t.aux_sym_2616 (t.aux_sym_9427 t.m0 aux_sym_9946 t.aux_sym_8362 (t.aux_sym_4723 t.m0) t.aux_sym_7018 aux_sym_6905) (t.aux_sym_3321 aux_sym_9482 aux_sym_4813 c)
    (t.aux_sym_9966 key t.m0 aux_sym_9946 aux_sym_3185 t.aux_sym_8362 aux_sym_6905 (t.aux_sym_5558 t.m0) (t.aux_sym_8388 t.m0) t.f1 t.f2 c) c de

end AuxNs604.AuxStruct23
