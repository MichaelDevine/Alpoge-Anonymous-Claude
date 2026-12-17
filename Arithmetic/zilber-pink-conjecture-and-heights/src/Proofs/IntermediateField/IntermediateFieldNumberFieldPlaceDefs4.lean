module
public import Proofs.Convex.ConvexMvpolyMatrix8
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField8

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs3002
open Module Real NumberField Matrix aux_sym_4157
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}

def size (v : InfinitePlace K ⊕ FinitePlace K) (a : K) : ℝ := v.elim (fun v => v a ^ v.mult) fun w => w a

structure AuxStruct2 (K : Type) [Field K] [NumberField K] (n : ℕ) where
  A : InfinitePlace K ⊕ FinitePlace K → Matrix (Fin n) (Fin n) K
  y : InfinitePlace K ⊕ FinitePlace K → Fin n → ℝ
  aux_sym_8781 : ∀ v, (A v).det ≠ 0
  finite : {v | A v ≠ 1 ∨ y v ≠ 0}.Finite

namespace AuxStruct2
variable (g : AuxStruct2 K n)
def aux_decl_136 (x : Fin n → K) : ℝ := (∑ᶠ v, log (⨆ j, size v ((g.A v *ᵥ x) j) * exp (g.y v j))) / finrank ℚ K
def aux_sym_10069 : ℝ := (∑ᶠ v, (log (size v (g.A v).det) + ∑ j, g.y v j)) / finrank ℚ K
def aux_sym_127 : ℝ := (∑ᶠ (w : FinitePlace K) (_ : g.y (.inr w) ≠ 0), log (Ideal.absNorm w.maximalIdeal.asIdeal)) / finrank ℚ K
def aux_sym_388 (κ : ℝ) : Prop :=
  (∑ᶠ v, (log (⨆ p : Fin n × Fin n, max 1 (max (size v (g.A v p.1 p.2)) (size v ((g.A v)⁻¹ p.1 p.2)))) +
    ∑ j, |g.y v j|)) / finrank ℚ K ≤ κ ∧ g.aux_sym_127 ≤ κ ∧ IntermediateField.adjoin ℚ {a : K | ht a ≤ κ} = ⊤
def Over (g' : AuxStruct2 K' n) (ι : K →+* K') : Prop := ∀ v', ∃ (v : InfinitePlace K ⊕ FinitePlace K) (e : ℕ),
  (∀ a, size v' (ι a) = size v a ^ e) ∧ g'.A v' = (g.A v).map ι ∧ g'.y v' = e • g.y v
def Dual (g' : AuxStruct2 K n) : Prop := ∀ v, g'.A v = (g.A v)⁻¹ᵀ ∧ g'.y v = -g.y v
def numberFieldFinrankLinIndepDef_3 (r T : ℕ) (κ b : ℝ) : Prop := ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (ι : K →+* K')
  (g' : AuxStruct2 K' n) (x : Fin r → Fin n → K'), finrank ℚ K' ≤ T ∧ g.Over g' ι ∧ g'.aux_sym_388 κ ∧
    LinearIndependent K' x ∧ (∀ a j, ht (x a j) ≤ κ) ∧ ∑ a, g'.aux_decl_136 (x a) ≤ b
end AuxStruct2

def numberFieldLogDef_9 : Prop := ∀ n, 0 < n → ∀ (K : Type) [Field K] [NumberField K] (g : AuxStruct2 K n),
  ∃ x ≠ 0, g.aux_decl_136 x ≤ g.aux_sym_10069 / n + g.aux_sym_127 + log |(discr K : ℝ)| + 2
def intermediateFieldNumberFieldRingHomDef_4 : Prop := ∀ (n : ℕ) (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K']
  (ι : K →+* K') (g : AuxStruct2 K n), (∃ g', g.Over g' ι) ∧ ∀ g', g.Over g' ι → g'.aux_sym_10069 = g.aux_sym_10069 ∧
    (∀ x, x ≠ 0 → g'.aux_decl_136 (ι ∘ x) = g.aux_decl_136 x) ∧
    ∀ κ, g.aux_sym_388 κ → IntermediateField.adjoin ℚ {a : K' | ht a ≤ κ} = ⊤ → g'.aux_sym_388 κ
def numberFieldFinrankLinIndepDef : Prop := ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (g : AuxStruct2 K n),
  (∀ x (c : K), x ≠ 0 → c ≠ 0 → g.aux_decl_136 (c • x) = g.aux_decl_136 x) ∧
  (∀ κ x, g.aux_sym_388 κ → x ≠ 0 → |g.aux_decl_136 x - Height.logHeight x / finrank ℚ K| ≤ κ + n) ∧
  (∀ x : Fin n → Fin n → K, LinearIndependent K x → g.aux_sym_10069 ≤ ∑ a, g.aux_decl_136 (x a) + n ^ 2) ∧
  ∃ g', g.Dual g' ∧ g'.aux_sym_10069 = -g.aux_sym_10069 ∧ ∀ κ, g.aux_sym_388 κ → g'.aux_sym_388 κ
def numberFieldDef_172 : Prop := ∀ n, ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (g g' : AuxStruct2 K (n + 1))
  (l : Fin (n + 1) → K) (κ : ℝ), 1 ≤ κ → g.Dual g' → l ≠ 0 → g.aux_sym_388 κ → (∀ j, ht (l j) ≤ κ) →
    ∃ e : AuxStruct2 K n, e.aux_sym_388 (C * κ) ∧ e.aux_sym_10069 = g.aux_sym_10069 + g'.aux_decl_136 l ∧
      ∀ T κ' b, κ ≤ κ' → e.numberFieldFinrankLinIndepDef_3 1 T κ' b → g.numberFieldFinrankLinIndepDef_3 1 T (C * κ') (b + C)
def numberFieldFinrankDef_56 (n : ℕ) : Prop := ∀ δ > (0 : ℝ), ∀ (C : ℝ) (d : ℕ), ∃ (T : ℕ) (C' J₀ : ℝ), ∀ J ≥ J₀,
  ∀ (K : Type) [Field K] [NumberField K] (g : AuxStruct2 K n), finrank ℚ K ≤ d → g.aux_sym_388 (C * J) →
    g.numberFieldFinrankLinIndepDef_3 1 T (C' * J) (g.aux_sym_10069 / n + δ * J)
def numberFieldLinIndepSumDef : Prop := ∀ n, 0 < n → ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (g : AuxStruct2 K n)
  (x : Fin n → Fin n → K) (κ : ℝ), 1 ≤ κ → g.aux_sym_388 κ → LinearIndependent K x → (∀ a j, ht (x a j) ≤ κ) →
    ∃ e : AuxStruct2 K n, e.aux_sym_388 (C * κ) ∧ e.aux_sym_10069 = g.aux_sym_10069 - ∑ a, g.aux_decl_136 (x a) ∧
      ∀ T κ' b, κ ≤ κ' → e.numberFieldFinrankLinIndepDef_3 1 T κ' b → g.numberFieldFinrankLinIndepDef_3 n T κ' (∑ a, g.aux_decl_136 (x a) + b + C)
def numberFieldFinrankDef_33 : Prop := ∀ n, ∀ δ > (0 : ℝ), ∀ (C : ℝ) (d : ℕ), ∃ (T : ℕ) (C' J₀ : ℝ), ∀ J ≥ J₀,
  ∀ (K : Type) [Field K] [NumberField K] (g : AuxStruct2 K n), finrank ℚ K ≤ d → g.aux_sym_388 (C * J) →
    g.numberFieldFinrankLinIndepDef_3 n T (C' * J) (g.aux_sym_10069 + δ * J)
def placeMatrixDetDef {r t : ℕ} (y : InfinitePlace K ⊕ FinitePlace K → Fin t → ℝ) (B : Fin r → Fin t → K) : ℝ :=
  (∑ᶠ v, log (⨆ s : Fin r ↪ Fin t, size v (Matrix.of fun a e => B a (s e)).det * exp (-∑ e, y v (s e)))) / finrank ℚ K
def numberFieldPlaceLinIndepDef : Prop := ∀ t, ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K]
  (y : InfinitePlace K ⊕ FinitePlace K → Fin t → ℝ), (Function.support y).Finite → ∀ (a b c : ℕ)
  (P : Fin a → Fin t → K) (Q : Fin b → Fin t → K) (R : Fin c → Fin t → K),
    LinearIndependent K (Fin.append (Fin.append P Q) R) →
    placeMatrixDetDef y (Fin.append (Fin.append P Q) R) + placeMatrixDetDef y P ≤
      placeMatrixDetDef y (Fin.append P Q) + placeMatrixDetDef y (Fin.append P R) + C

def auxDef_1807 : Prop := numberFieldLogDef_9 → intermediateFieldNumberFieldRingHomDef_4 → numberFieldFinrankLinIndepDef → AuxNs5392.AuxNs287 → numberFieldFinrankDef_56 2
def auxDef_2660 : Prop := intermediateFieldNumberFieldRingHomDef_4 → numberFieldFinrankLinIndepDef → numberFieldDef_172 → numberFieldFinrankDef_56 2 → ∀ n, 0 < n → numberFieldFinrankDef_56 n
def auxDef_9836 : Prop := intermediateFieldNumberFieldRingHomDef_4 → numberFieldFinrankLinIndepDef → numberFieldLinIndepSumDef → (∀ n, 0 < n → numberFieldFinrankDef_56 n) → numberFieldFinrankDef_33
def AuxNs1515 : Prop := intermediateFieldNumberFieldRingHomDef_4 → numberFieldFinrankLinIndepDef → numberFieldFinrankDef_33 → numberFieldPlaceLinIndepDef → AuxNs85

end aux_sym_5167.AuxNs3002
