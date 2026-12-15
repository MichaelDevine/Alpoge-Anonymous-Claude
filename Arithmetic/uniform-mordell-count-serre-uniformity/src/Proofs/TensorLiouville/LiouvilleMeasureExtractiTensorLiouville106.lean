module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiAbsNeZero

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

instance : core_arithmetic_prop_lem_2590.NeBot := ⟨fun h => by
  have h0 : ∀ᶠ _p in core_arithmetic_prop_lem_2590, False := h ▸ eventually_bot
  obtain ⟨_, h1⟩ := (eventually_curry_iff.1 h0).exists
  exact h1.exists.elim fun _ h2 => h2⟩

def tensorLiouvilleDef_106 : Ultrafilter (ℕ × ℕ) := Ultrafilter.of core_arithmetic_prop_lem_2590

structure TensorLiouvilleAuxNs (F : Flat) (I : Finset matrixDef_658) (E : Finset ℝ) where
  Φ : ℕ × ℕ → CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)
  sum_eq_lem_1440 : ∀ p, 0 < p.1 → (Φ p).G = Flat.PolynomialRingsNs1990 (absDef_260 E p.2 p.1)
  combinatorics_graph_le_lem_808 : ∀ p S, (Φ p).g S = F.g fun v : S => absDef_260 E p.2 p.1 v
  le : ∀ p {X : CombinatoricsGraphStruct42 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
    (Φ p).val T ≤ F.val (core_arithmetic_eq_lem_4396 T (absDef_260 E p.2 p.1))
  bdd : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 matrixDef_658 ρ κ), s.CoreArithmeticModelNs (Local2 I E) →
    ∃ K : ℝ, ∀ᶠ p in core_arithmetic_prop_lem_2590, |combinatoricsGraphDef_650 (Φ p) s I p.2 p.1| ≤ K

open Classical in
def TensorLiouvilleAuxNs.q {F : Flat} {I : Finset matrixDef_658} {E : Finset ℝ} (Φ : TensorLiouvilleAuxNs F I E) : MatrixStruct66 matrixDef_658 := fun {ρ κ} s =>
  if h : Finite ρ ∧ Finite κ then
    haveI := @Fintype.ofFinite ρ h.1
    haveI := @Fintype.ofFinite κ h.2
    limUnder (tensorLiouvilleDef_106 : Filter (ℕ × ℕ)) fun p => combinatoricsGraphDef_650 (Φ.Φ p) s I p.2 p.1
  else 0

theorem TensorLiouvilleAuxNs.tendsto_eq_lem_118 {F : Flat} {I : Finset matrixDef_658} {E : Finset ℝ} (Φ : TensorLiouvilleAuxNs F I E) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (hs : s.CoreArithmeticModelNs (Local2 I E)) :
    Tendsto (fun p => combinatoricsGraphDef_650 (Φ.Φ p) s I p.2 p.1) tensorLiouvilleDef_106 (𝓝 (Φ.q s)) := by
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  have hmem : ∀ᶠ p in (tensorLiouvilleDef_106 : Filter (ℕ × ℕ)), combinatoricsGraphDef_650 (Φ.Φ p) s I p.2 p.1 ∈ Set.Icc (-K) K :=
    (hK.mono fun _ h => abs_le.1 h).filter_mono (Ultrafilter.of_le _)
  obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (tensorLiouvilleDef_106.map _) (le_principal_iff.2 hmem)
  have hfin : Finite ρ ∧ Finite κ := ⟨inferInstance, inferInstance⟩
  rw [TensorLiouvilleAuxNs.q, dite_eq_left hfin, Subsingleton.elim (@Fintype.ofFinite ρ hfin.1) ‹_›,
    Subsingleton.elim (@Fintype.ofFinite κ hfin.2) ‹_›]
  exact tendsto_nhds_limUnder ⟨a, ha⟩

section witt_subspace_eq_of_mvpoly_poly_lem_350
variable (I : Finset matrixDef_658) (E : Finset ℝ) (f : MatrixStruct66 matrixDef_658)

def IsMatrixNeZeroPred10 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ)
  (q : Matrix κ κ' ℤ), s.CoreArithmeticModelNs (Local2 I E) → s'.CoreArithmeticModelNs (Local2 I E) → p * p' = 1 → p' * p = 1 → s'.v = p * s.v * q →
  (∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) → f s' ≤ f s

def IsMatrixLePred8 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (u : Matrix ρ κ' ℤ) (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'), s.CoreArithmeticModelNs (Local2 I E) →
  s'.CoreArithmeticModelNs (Local2 I E) → (s.core_arithmetic_prop_of_matrix_lem u s').CoreArithmeticModelNs (Local2 I E) → f (s.core_arithmetic_prop_lem_8 s') ≤ f (s.core_arithmetic_prop_of_matrix_lem u s')

def TensorLiouvilleStruct52 (ℓ : ℕ) : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (i : κ), s.CoreArithmeticModelNs (Local2 I E) → (s.combinatorics_graph_eq_lem_4342 i ℓ 1).CoreArithmeticModelNs (Local2 I E) → f (s.combinatorics_graph_eq_lem_4342 i ℓ 1) = f s

def IsTensorLiouvilleEqPred76 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ') (g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)), s.CoreArithmeticModelNs (Local2 I E) →
  s'.CoreArithmeticModelNs (Local2 I E) → Renaming g I → f ((s.convexMeasureDef_724 (ConvexMeasureNs406.move g)).core_arithmetic_prop_lem_8 s') = f (s.core_arithmetic_prop_lem_8 s')

def IsDisjointSubsetPred2 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ') (I₁ I₂ : Finset matrixDef_658) (x' : ConvexMeasureNs406 matrixDef_658),
  s.CoreArithmeticModelNs (Local2 I E) → s'.CoreArithmeticModelNs (Local2 I E) → s.ArtinGaloisNs2186 I₁ → Local2 I E x' → x'.ConvexMeasureNs1992 I₂ → Disjoint I₁ I₂ →
  I₁ ⊆ I → I₂ ⊆ I → f ((s.convexMeasureDef_724 fun x => x.add x').core_arithmetic_prop_lem_8 s') = f (s.core_arithmetic_prop_lem_8 s')

def IsCardEqPred6 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ') (c : ℝ), s.CoreArithmeticModelNs (Local2 I E) → s'.CoreArithmeticModelNs (Local2 I E) →
  f ((s.convexMeasureDef_232 fun i => s.β i + c).core_arithmetic_prop_lem_8 s') = f (s.core_arithmetic_prop_lem_8 s') + Fintype.card ρ * c

def IsTensorLiouvilleLePred6 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'), s.CoreArithmeticModelNs (Local2 I E) → s'.CoreArithmeticModelNs (Local2 I E) →
  f (s.core_arithmetic_prop_lem_8 s') ≤ f s + f s'

def TensorLiouvilleStruct20 : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 matrixDef_658 ρ κ),
  s.CoreArithmeticModelNs (Local2 I E) → f (s.core_arithmetic_prop_lem_8 s) = 2 * f s

def IsTensorLiouvilleEqPred54 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'), s.CoreArithmeticModelNs (Local2 I E) → s'.CoreArithmeticModelNs (Local2 I E) →
  f (s.core_arithmetic_prop_lem_8 s') = f s + f s'

def SumStruct120 : Prop := ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (x : ρ → ConvexMeasureNs406 matrixDef_658) (β : ρ → ℝ),
  (∀ j, Local2 I E (x j)) → f (WittSubspaceNs1120.prod_eq_lem_8 x β) = ∑ j, β j

def TensorLiouvilleStruct4 (J : MatrixStruct66 matrixDef_658) : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 matrixDef_658 ρ κ),
  s.CoreArithmeticModelNs (Local2 I E) → f s ≤ J s

def LogSumStruct8 (J : MatrixStruct66 matrixDef_658) (P : Finset ℕ) (Δ : ℕ → MatrixStruct66 matrixDef_658) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 matrixDef_658 ρ κ), s.CoreArithmeticModelNs (Local2 I E) →
    ∀ ε > 0, ∃ sh w, IsSumLePred8 J s sh ∧ MatrixStruct68 s.v sh w ∧
      ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) ≤ matrixDef_120 s.v w + ε

structure TensorLiouvilleStruct6 (J : MatrixStruct66 matrixDef_658) (ℓ : ℕ) : Prop where
  mono : IsMatrixNeZeroPred10 I E f
  det_eq_lem_342 : IsMatrixLePred8 I E f
  prime : TensorLiouvilleStruct52 I E f ℓ
  move : IsTensorLiouvilleEqPred76 I E f
  context : IsDisjointSubsetPred2 I E f
  raise : IsCardEqPred6 I E f
  le : TensorLiouvilleStruct4 I E f J
end witt_subspace_eq_of_mvpoly_poly_lem_350

end PlacedTensorLiouville.LiouvilleMeasureExtraction
