module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticPred32Part2
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs3738Part2
public import Proofs.CoreArithmetic.PlaquetteModelsInjAbsLe

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure CoreArithmeticNs1872 where
  (T' l T H π b CombinatoricsGraphNs470 ArtinGaloisNs2632 matrix_linear_prop_lem_860 k₀ : ℕ)
  ε : BitHypercube T' × BitHypercube (l + 1) ≃+ BitHypercube T
  (IsMatrixLinearExistsPred280 CoreArithmeticNs428 PolynomialRingsNs1906 : Type)
  [core_arithmetic_le_lem_4728 : Fintype IsMatrixLinearExistsPred280] [core_arithmetic_le_lem_2850 : Fintype CoreArithmeticNs428] [core_arithmetic_le_lem_3670 : Fintype PolynomialRingsNs1906]
  ψ : (BitHypercube T × Fin (H + 1) × Fin π → Fin b → F) → BitHypercube T × Fin (H + 1) × Fin π →
    BitHypercube T × (Fin (H + 1) × Fin π ⊕ Fin CombinatoricsGraphNs470)
  cn : Fin (H + 1) × Fin π ⊕ Fin ArtinGaloisNs2632 × Bool ⊕ Fin matrix_linear_prop_lem_860 ↪ BitHypercube T
attribute [instance] CoreArithmeticNs1872.core_arithmetic_le_lem_4728 CoreArithmeticNs1872.core_arithmetic_le_lem_2850 CoreArithmeticNs1872.core_arithmetic_le_lem_3670

namespace CoreArithmeticNs1872
variable (𝓛 : CoreArithmeticNs1872)
abbrev coreArithmeticDef_1170 := Fin (𝓛.H + 1) × Fin 𝓛.π
abbrev MatrixLinearNs1586 := BitHypercube 𝓛.T × (𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.ArtinGaloisNs2632 × Bool ⊕ Fin 𝓛.matrix_linear_prop_lem_860)
abbrev coreArithmeticDef_770 := BitHypercube 𝓛.T × Fin (𝓛.H + 1) × 𝓛.IsMatrixLinearExistsPred280
abbrev WittSubspaceNs754 := Fin 𝓛.T ⊕ Fin 𝓛.T
abbrev coreArithmeticDef_2472 := Fin 𝓛.CombinatoricsGraphNs470 ⊕ Fin 𝓛.ArtinGaloisNs2632 ⊕ Fin 𝓛.matrix_linear_prop_lem_860
abbrev MatrixLinearNs2282 := 𝓛.IsMatrixLinearExistsPred280 × 𝓛.PolynomialRingsNs1906 ⊕ Fin 𝓛.π ⊕ Fin 𝓛.CombinatoricsGraphNs470 ⊕ Fin 𝓛.ArtinGaloisNs2632 × Bool ⊕ Fin 𝓛.matrix_linear_prop_lem_860
abbrev CoreArithmeticNs966 := 𝓛.IsMatrixLinearExistsPred280 × 𝓛.CoreArithmeticNs428 ⊕ 𝓛.MatrixLinearNs2282 × (Bool ⊕ 𝓛.WittSubspaceNs754)
abbrev ConvexMeasureNs1758 := 𝓛.CoreArithmeticNs966 ⊕ 𝓛.coreArithmeticDef_2472 × BitHypercube (𝓛.l + 1) ⊕ Bool × Fin 𝓛.π × BitHypercube 𝓛.l
abbrev MatrixLinearNs1762 := Fin 𝓛.H × Fin 𝓛.π × BitHypercube 𝓛.l
abbrev MatrixLinearNs1282 := BitHypercube 𝓛.T → 𝓛.coreArithmeticDef_1170 × BitHypercube 𝓛.l → F
abbrev coreArithmeticDef_1790 := BitHypercube 𝓛.T → Fin 𝓛.π × BitHypercube 𝓛.l → F
abbrev MatrixLinearNs556 := BitHypercube 𝓛.T → Fin 𝓛.k₀ ⊕ 𝓛.coreArithmeticDef_2472 × BitHypercube (𝓛.l + 1) → F
abbrev CoreArithmeticNs226 := BitHypercube (𝓛.l + 1) × (𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.matrix_linear_prop_lem_860)
abbrev coreArithmeticDef_382 := 𝓛.CoreArithmeticNs428 ⊕ 𝓛.PolynomialRingsNs1906 × BitHypercube (𝓛.l + 1)

def coreArithmeticDef_2722 (c : Fin (𝓛.H + 1)) : 𝓛.MatrixLinearNs1282 ≃ 𝓛.coreArithmeticDef_1790 × (BitHypercube 𝓛.T → 𝓛.MatrixLinearNs1762 → F) where
  toFun s := (fun g p => s g ((c, p.1), p.2), fun g p => s g ((c.succAbove p.1, p.2.1), p.2.2))
  invFun u g p := (finSuccEquiv' c p.1.1).elim (u.1 g (p.1.2, p.2)) fun k => u.2 g (k, p.1.2, p.2)
  left_inv s := by
    funext g ⟨⟨d, p⟩, j⟩
    rcases eq_or_ne d c with rfl | h
    · simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h; simp
  right_inv u := by ext <;> simp
def tensorLiouvilleDef_16 (n : 𝓛.MatrixLinearNs1586) : 𝓛.WittSubspaceNs754 → F := Sum.elim n.1 (𝓛.cn n.2)
def coreArithmeticDef_1086 (x : BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) (o : BitHypercube 𝓛.T × (𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.matrix_linear_prop_lem_860)) : ArtinGaloisJoinNs (𝓛.l + 1) :=
  fun j => x (𝓛.ε ((𝓛.ε.symm o.1).1, j)) ((𝓛.ε.symm o.1).2, o.2)
def det_eq_lem_278 (s : F) (x : BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) : 𝓛.MatrixLinearNs1282 := fun g p => 𝓛.coreArithmeticDef_1086 x (g, .inl p.1) (Fin.cons s p.2)
def IsInjAbsLePred4 : Prop := ∀ k, (∀ γ : Fin (𝓛.H + 1), #{o | matrixDef_726 (k o) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
  (∀ o, matrixDef_726 (k o) < 𝓛.H + 1) → (𝓛.ψ k).Injective ∧ ∀ o g p, 𝓛.ψ k o = (g, .inl p) → matrixDef_726 (k o) = p.1
def AbsStruct58 (c : ℕ) : Prop := ∀ (Kv : Type) [Fintype Kv],
  ∃ Θ : (BitHypercube 𝓛.T → 𝓛.coreArithmeticDef_1170 × Fin 𝓛.b ⊕ (𝓛.coreArithmeticDef_1170 ⊕ 𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.CombinatoricsGraphNs470) × Kv → F) → ConvexMeasureNs1494,
    @TensorLiouvilleNs180 Val.witt_subspace_exists_lem_2 _ _ (c * card 𝓛.coreArithmeticDef_1170 * (card Kv + (𝓛.T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170 | matrixDef_726 (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170, matrixDef_726 (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = propIndicator (∀ g p v, x g (.inr (.inr p, v)) = IsSumEqZeroPred6 (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p))

def coreArithmeticDef_1004 (x : 𝓛.ConvexMeasureNs1758 → F) (sl : (𝓛.IsMatrixLinearExistsPred280 × 𝓛.PolynomialRingsNs1906) × BitHypercube (𝓛.l + 1) → F) (i : 𝓛.MatrixLinearNs2282) (j : BitHypercube (𝓛.l + 1)) : F :=
  i.elim (fun s => sl (s, j)) (Sum.elim (fun p => x (.inr (.inr (decide (j 0 = 1), p, Fin.tail j))))
    fun u => x (.inr (.inl (u.map id (Sum.map Prod.fst id), j))))
def abelianHeightsDef_4 (Φ : (BitHypercube 𝓛.T → 𝓛.IsMatrixLinearExistsPred280 × 𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494) (x : BitHypercube 𝓛.T → 𝓛.ConvexMeasureNs1758 → F) : ConvexMeasureNs1494 :=
  ∑ sl : BitHypercube 𝓛.T → (𝓛.IsMatrixLinearExistsPred280 × 𝓛.PolynomialRingsNs1906) × BitHypercube (𝓛.l + 1) → F,
    propIndicator (∀ g s j, x g (.inl (.inr (.inl s, .inl true))) = 0 → sl g (s, j) = 0) *
    (coreArithmeticDef_1132 (fun g (p : 𝓛.MatrixLinearNs2282 × ((Bool ⊕ 𝓛.WittSubspaceNs754) ⊕ BitHypercube (𝓛.l + 1))) =>
      p.2.elim (fun k => x g (.inl (.inr (p.1, k)))) (𝓛.coreArithmeticDef_1004 (x g) (sl g) p.1)) *
    Φ fun g p => p.2.elim (fun k => x g (.inl (.inl (p.1, k)))) fun s => sl g ((p.1, s.1), s.2))
end CoreArithmeticNs1872

def prodDef_24 {T : ℕ} {J coreArithmeticDef_382 : Type} [Fintype J] (E : (coreArithmeticDef_382 → F) → ConvexMeasureNs1494) (x : BitHypercube T → J × coreArithmeticDef_382 → F) : ConvexMeasureNs1494 :=
  ∏ g, ∏ j, E fun k => x g (j, k)

structure WittSubspaceNs422 (𝓛 : CoreArithmeticNs1872) where
  artin_galois_le_lem_820 : 𝓛.coreArithmeticDef_770 → 𝓛.CoreArithmeticNs428 → F
  src : 𝓛.coreArithmeticDef_770 → 𝓛.PolynomialRingsNs1906 → Option 𝓛.MatrixLinearNs1586

namespace WittSubspaceNs422
variable {𝓛 : CoreArithmeticNs1872} (p : WittSubspaceNs422 𝓛)
def IsCoreArithmeticExistsPred54 (n : 𝓛.MatrixLinearNs1586) : Option (Fin (𝓛.H + 1)) :=
  if h : ∃ s : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906, p.src s.1 s.2 = some n then some h.choose.1.2.1 else none
def sum_eq_lem_20 (o : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170) : Fin 𝓛.b → F := normDef_18 𝓛.b ((p.IsCoreArithmeticExistsPred54 (o.1, .inl o.2)).elim 0 Fin.val)
def ConvexMeasureSitesNs2 : Prop := (∀ n j s j' s', p.src j s = some n → p.src j' s' = some n → j = j' ∧ s = s') ∧
  (∀ g q, p.IsCoreArithmeticExistsPred54 (g, .inl q) ≠ none) ∧ (∀ g a, p.IsCoreArithmeticExistsPred54 (g, .inr (.inr a)) ≠ none) ∧
  (∀ g r, p.IsCoreArithmeticExistsPred54 (g, .inr (.inl (r, false))) = none ↔ p.IsCoreArithmeticExistsPred54 (g, .inr (.inl (r, true))) = none) ∧
  ∀ c, #{o : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170 | p.IsCoreArithmeticExistsPred54 (o.1, .inl o.2) = some c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T
def val (E : (𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494) (w : BitHypercube 𝓛.T × (𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.matrix_linear_prop_lem_860) → ArtinGaloisJoinNs (𝓛.l + 1)) : ConvexMeasureNs1494 :=
  ∑ y : BitHypercube 𝓛.T × Fin 𝓛.ArtinGaloisNs2632 → ArtinGaloisJoinNs (𝓛.l + 1),
    propIndicator (∀ t, p.IsCoreArithmeticExistsPred54 (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (Sum.elim (p.artin_galois_le_lem_820 j) fun s =>
      (p.src j s.1).elim 0 (fun n => n.2.elim (fun q => w (n.1, .inl q))
        (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))) s.2)
def coreArithmeticDef_64 (c : Fin (𝓛.H + 1)) (g : BitHypercube 𝓛.T) : 𝓛.MatrixLinearNs2282 → Option 𝓛.MatrixLinearNs1586 :=
  Sum.elim (fun s => p.src (g, c, s.1) s.2) (Sum.elim
    (fun q => if h : ∃ o, 𝓛.ψ p.sum_eq_lem_20 o = (g, .inl (c, q)) then some (h.choose.1, .inl h.choose.2) else none) (Sum.elim
    (fun r => if h : ∃ o, 𝓛.ψ p.sum_eq_lem_20 o = (g, .inr r) ∧ p.IsCoreArithmeticExistsPred54 (o.1, .inl o.2) = some c
      then some (h.choose.1, .inl h.choose.2) else none)
    fun u => if p.IsCoreArithmeticExistsPred54 (g, .inr u) = some c then some (g, .inr u) else none))
def matrix_linear_prop_of_val_lem_8 (c : Fin (𝓛.H + 1)) (g : BitHypercube 𝓛.T) : 𝓛.CoreArithmeticNs966 → F :=
  Sum.elim (fun k => p.artin_galois_le_lem_820 (g, c, k.1) k.2) fun k => k.2.elim
    (fun a => propIndicator (p.coreArithmeticDef_64 c g k.1 ≠ none ∧ (a = true ∨ k.1.isLeft))) ((p.coreArithmeticDef_64 c g k.1).elim 0 𝓛.tensorLiouvilleDef_16)
def IsCoreArithmeticEqPred1894 (s : F) (γ : 𝓛.MatrixLinearNs556) (x sg : 𝓛.MatrixLinearNs1282) : ConvexMeasureNs1494 :=
  propIndicator (∀ g j, (∀ q, sg g (q, j) = IsSumEqZeroPred6 (fun _ => 1) (𝓛.ψ p.sum_eq_lem_20) (fun o => x o.1 (o.2, j)) (g, .inl q)) ∧
    ∀ r, γ g (.inr (.inl r, Fin.cons s j)) = IsSumEqZeroPred6 (fun _ => 1) (𝓛.ψ p.sum_eq_lem_20) (fun o => x o.1 (o.2, j)) (g, .inr r))
def IsCoreArithmeticEqZeroPred50 (γ : 𝓛.MatrixLinearNs556) (w : BitHypercube 𝓛.T × Fin 𝓛.matrix_linear_prop_lem_860 → ArtinGaloisJoinNs (𝓛.l + 1)) : ConvexMeasureNs1494 :=
  propIndicator (∀ g j, (∀ r, p.IsCoreArithmeticExistsPred54 (g, .inr (.inl (r, false))) = none → γ g (.inr (.inr (.inl r), j)) = 0) ∧
    ∀ a, γ g (.inr (.inr (.inr a), j)) = w (g, a) j)
def IsNormLePred22 (c : Fin (𝓛.H + 1)) (z : 𝓛.MatrixLinearNs556 × 𝓛.coreArithmeticDef_1790 × 𝓛.coreArithmeticDef_1790) (g : BitHypercube 𝓛.T) : 𝓛.ConvexMeasureNs1758 → F :=
  Sum.elim (p.matrix_linear_prop_of_val_lem_8 c g) (Sum.elim (fun k => z.1 g (.inr k)) fun k => cond k.1 z.2.2 z.2.1 g k.2)
def coreArithmeticDef_102 (g : BitHypercube 𝓛.T) : (Fin (𝓛.H + 1) × 𝓛.IsMatrixLinearExistsPred280) × (𝓛.CoreArithmeticNs428 ⊕ 𝓛.PolynomialRingsNs1906 × Option 𝓛.WittSubspaceNs754) ⊕
    (𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.ArtinGaloisNs2632 × Bool ⊕ Fin 𝓛.matrix_linear_prop_lem_860) × Option (Fin 𝓛.b) → F :=
  Sum.elim (fun k => k.2.elim (p.artin_galois_le_lem_820 (g, k.1)) fun s => (p.src (g, k.1) s.1).elim 0 fun n => s.2.elim 1 (𝓛.tensorLiouvilleDef_16 n))
    fun k => (p.IsCoreArithmeticExistsPred54 (g, k.1)).elim 0 fun c => k.2.elim 1 (normDef_18 𝓛.b c)
end WittSubspaceNs422

structure CoreArithmeticNs204 (𝓛 : CoreArithmeticNs1872) (x : ℕ) where
  good : (BitHypercube 𝓛.T → Fin 𝓛.k₀ → F) → Prop
  sum_exists_of_abs_lem : (BitHypercube 𝓛.T → Fin 𝓛.k₀ → F) → WittSubspaceNs422 𝓛
  ok : ∀ κ, good κ → (sum_exists_of_abs_lem κ).ConvexMeasureSitesNs2
  fn : CoreArithmeticNs2252 (x * 2 ^ 𝓛.T) fun (κ : BitHypercube 𝓛.T × Fin 𝓛.k₀ → F) (y : BitHypercube 𝓛.T × Option _) =>
    propIndicator (good fun g k => κ (g, k)) * y.2.elim 1 ((sum_exists_of_abs_lem fun g k => κ (g, k)).coreArithmeticDef_102 y.1)

def CoreArithmeticNs204.sum_eq_lem_32 {𝓛 : CoreArithmeticNs1872} {x : ℕ} (P : CoreArithmeticNs204 𝓛 x) (w : BitHypercube 𝓛.T × Fin 𝓛.matrix_linear_prop_lem_860 → ArtinGaloisJoinNs (𝓛.l + 1))
    (LinearRecurrenceNs142 : Fin (𝓛.H + 1) → (BitHypercube 𝓛.T → 𝓛.ConvexMeasureNs1758 → F) → (BitHypercube 𝓛.T → 𝓛.MatrixLinearNs1762 → F) → (BitHypercube 𝓛.T → 𝓛.MatrixLinearNs1762 → F) → ConvexMeasureNs1494)
    (xl matrixLinearDef_1328 : 𝓛.MatrixLinearNs1282) : ConvexMeasureNs1494 :=
  poly_eq_lem_2 𝓛.coreArithmeticDef_2722 (fun (γ : 𝓛.MatrixLinearNs556) x s => propIndicator (P.good fun g k => γ g (.inl k)) *
      ((P.sum_exists_of_abs_lem fun g k => γ g (.inl k)).IsCoreArithmeticEqZeroPred50 γ w * (P.sum_exists_of_abs_lem fun g k => γ g (.inl k)).IsCoreArithmeticEqPred1894 0 γ x s))
    (fun γ x s => (P.sum_exists_of_abs_lem fun g k => γ g (.inl k)).IsCoreArithmeticEqPred1894 1 γ x s)
    (fun c z => LinearRecurrenceNs142 c ((P.sum_exists_of_abs_lem fun g k => z.1 g (.inl k)).IsNormLePred22 c z)) xl matrixLinearDef_1328

end
end PlacedTensorLiouville.PlaquetteModels
