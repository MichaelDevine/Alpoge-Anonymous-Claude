module
public import Proofs.WittSubspace.FieldWittSubspaceExists
public import Proofs.CoreArithmetic.CoreArithmeticNs786PPConvexMeasureEqPart2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

structure CoreArithmeticNs3028 (T : Closed2) (ω : Module.Basis D ℤ O) (u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) (f : ℕ) where
  T' : Closed2
  J : ∀ (κ : Type) [Fintype κ], T'.Sub κ ↪o T.Sub (κ × D)
  prop_fld_1138 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)),
    S ∈ Set.range (J κ) ↔ IsMatrixLePred38 T ω S
  prop_fld_1316 : ∀ {κ : Type} [Fintype κ] (A B : T'.Sub κ), T.rel (J κ A) (J κ B) = (f : ℝ≥0∞) * T'.rel A B
  prop_fld_88 : ∀ (κ : Type) [Fintype κ], J κ (T'.o.pow κ) = u κ
  core_arithmetic_eq_zero_lem_1004 : ∀ {κ : Type} [Fintype κ] (S : T'.Sub κ), S ∈ T'.C κ ↔ J κ S ∈ T.C (κ × D) ∧
    Tendsto (fun φ : ℝ => T.rel (J κ S) (T.tensorPower (-φ) (u κ))) atTop (𝓝 0)
  combinatorics_graph_mem_lem_310 : ∀ (r : ℝ) {κ : Type} [Fintype κ], ∀ S ∈ T'.C κ, J κ (T'.tensorPower r S) = T.tensorPower r (J κ S)
  abs_lt_lem_276 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ),
    J κ' (S.map t) = matrixMatrixDef_244 T ω (toCoreArithmeticNs16 t) (J κ S)
  matrix_fld_28 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ'),
    J κ (S.tensorLiouvilleDef_10 t) = matrixDef_162 T ω (toCoreArithmeticNs16 t) (J κ' S)

namespace CoreArithmeticNs3028
variable {T : Closed2} {ω : Module.Basis D ℤ O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ}
  (IsPrimePropPred36 : CoreArithmeticNs3028 T ω u f)

open Classical in
def core_arithmetic_eq_lem_90 {κ : Type} [Fintype κ] (S : T.Sub (κ × D)) : IsPrimePropPred36.T'.Sub κ :=
  if h : ∃ A, IsPrimePropPred36.J κ A = S then h.choose else ⊥

theorem core_arithmetic_eq_lem_84 {κ : Type} [Fintype κ] {S : T.Sub (κ × D)} (h : ∃ A, IsPrimePropPred36.J κ A = S) : IsPrimePropPred36.J κ (IsPrimePropPred36.core_arithmetic_eq_lem_90 S) = S := by
  simp only [core_arithmetic_eq_lem_90, h, ↓reduceDIte]
  exact h.choose_spec

theorem core_arithmetic_eq_lem_14918 {κ : Type} [Fintype κ] [DecidableEq κ] (A : IsPrimePropPred36.T'.Sub κ) : IsMatrixLePred38 T ω (IsPrimePropPred36.J κ A) :=
  (IsPrimePropPred36.prop_fld_1138 _).1 ⟨A, rfl⟩

theorem core_arithmetic_prop_lem_1722 {κ : Type} [Fintype κ] [DecidableEq κ] {S S' : T.Sub (κ × D)} (h : IsMatrixLePred38 T ω S)
    (h' : IsMatrixLePred38 T ω S') : IsMatrixLePred38 T ω (S ⊔ S') := fun c => by
  have h1 := h c
  have h2 := h' c
  simp only [matrixDef_708, matrixMatrixDef_244] at h1 h2 ⊢
  rw [CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2]
  exact sup_le_sup h1 h2

theorem core_arithmetic_prop_lem_3450 {κ : Type} [Fintype κ] [DecidableEq κ] {S S' : T.Sub (κ × D)} (h : IsMatrixLePred38 T ω S)
    (h' : IsMatrixLePred38 T ω S') : IsMatrixLePred38 T ω (S ⊓ S') := fun c => by
  have h1 := h c
  have h2 := h' c
  simp only [matrixDef_708, matrixMatrixDef_244] at h1 h2 ⊢
  exact le_inf ((CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_left).trans h1) ((CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_right).trans h2)

theorem core_arithmetic_eq_lem_650 {κ : Type} [Fintype κ] (A B : IsPrimePropPred36.T'.Sub κ) : IsPrimePropPred36.J κ (A ⊔ B) = IsPrimePropPred36.J κ A ⊔ IsPrimePropPred36.J κ B := by
  classical
  obtain ⟨W, hW⟩ := (IsPrimePropPred36.prop_fld_1138 (IsPrimePropPred36.J κ A ⊔ IsPrimePropPred36.J κ B)).2 (core_arithmetic_prop_lem_1722 (IsPrimePropPred36.core_arithmetic_eq_lem_14918 A) (IsPrimePropPred36.core_arithmetic_eq_lem_14918 B))
  have hA : A ≤ W := (IsPrimePropPred36.J κ).le_iff_le.1 (by rw [hW]; exact le_sup_left)
  have hB : B ≤ W := (IsPrimePropPred36.J κ).le_iff_le.1 (by rw [hW]; exact le_sup_right)
  refine le_antisymm ?_ (sup_le ((IsPrimePropPred36.J κ).monotone le_sup_left) ((IsPrimePropPred36.J κ).monotone le_sup_right))
  rw [← hW]
  exact (IsPrimePropPred36.J κ).monotone (sup_le hA hB)

theorem core_arithmetic_eq_lem_17202 {κ : Type} [Fintype κ] (A B : IsPrimePropPred36.T'.Sub κ) : IsPrimePropPred36.J κ (A ⊓ B) = IsPrimePropPred36.J κ A ⊓ IsPrimePropPred36.J κ B := by
  classical
  obtain ⟨W, hW⟩ := (IsPrimePropPred36.prop_fld_1138 (IsPrimePropPred36.J κ A ⊓ IsPrimePropPred36.J κ B)).2 (core_arithmetic_prop_lem_3450 (IsPrimePropPred36.core_arithmetic_eq_lem_14918 A) (IsPrimePropPred36.core_arithmetic_eq_lem_14918 B))
  have hA : W ≤ A := (IsPrimePropPred36.J κ).le_iff_le.1 (by rw [hW]; exact inf_le_left)
  have hB : W ≤ B := (IsPrimePropPred36.J κ).le_iff_le.1 (by rw [hW]; exact inf_le_right)
  refine le_antisymm (le_inf ((IsPrimePropPred36.J κ).monotone inf_le_left) ((IsPrimePropPred36.J κ).monotone inf_le_right)) ?_
  rw [← hW]
  exact (IsPrimePropPred36.J κ).monotone (le_inf hA hB)

variable {P : Nat.Primes} {ε : ℕ → O} {Γ : Type} [Group Γ]

theorem core_arithmetic_mem_lem_628 (hT : T.MatrixLinearNs P) (hε : IsIdealMemPred8 P ε) (hu : CoreArithmeticStruct310 T ω ε u) (a : T.ConvexMeasureNs1594 Γ) (g : Γ)
    {κ : Type} [Fintype κ] {S : IsPrimePropPred36.T'.Sub κ} (hS : S ∈ IsPrimePropPred36.T'.C κ) :
    IsPrimePropPred36.J κ (IsPrimePropPred36.core_arithmetic_eq_lem_90 (a.app g (IsPrimePropPred36.J κ S))) = a.app g (IsPrimePropPred36.J κ S) ∧ IsPrimePropPred36.core_arithmetic_eq_lem_90 (a.app g (IsPrimePropPred36.J κ S)) ∈ IsPrimePropPred36.T'.C κ := by
  classical
  obtain ⟨hC, hlim⟩ := (IsPrimePropPred36.core_arithmetic_eq_zero_lem_1004 S).1 hS
  have hst : IsMatrixLePred38 T ω (a.app g (IsPrimePropPred36.J κ S)) := fun c => by
    have h1 := IsPrimePropPred36.core_arithmetic_eq_lem_14918 S c
    simp only [matrixDef_708, matrixMatrixDef_244] at h1 ⊢
    have hm : (IsPrimePropPred36.J κ S).map (matrixDef_8 ω (c • (1 : Matrix κ κ O))) ∈ T.C (κ × D) := T.matrix_mem_fld_2 _ _ hC
    rw [← a.map g _ _ hC]
    exact (a.val_iff_lem g hm hC).2 h1
  have matrix_eq_zero_lem_168 : IsPrimePropPred36.J κ (IsPrimePropPred36.core_arithmetic_eq_lem_90 (a.app g (IsPrimePropPred36.J κ S))) = a.app g (IsPrimePropPred36.J κ S) := IsPrimePropPred36.core_arithmetic_eq_lem_84 ((IsPrimePropPred36.prop_fld_1138 _).2 hst)
  refine ⟨matrix_eq_zero_lem_168, (IsPrimePropPred36.core_arithmetic_eq_zero_lem_1004 _).2 ⟨?_, ?_⟩⟩
  · rw [matrix_eq_zero_lem_168]
    exact a.mem g _ hC
  · rw [matrix_eq_zero_lem_168]
    have h_submodule_mem_hyp_40 : u κ ∈ T.C (κ × D) := (hu κ).1
    have h_eq_hyp_9734 : (fun φ : ℝ => T.rel (a.app g (IsPrimePropPred36.J κ S)) (T.tensorPower (-φ) (u κ))) =
        fun φ : ℝ => T.rel (IsPrimePropPred36.J κ S) (T.tensorPower (-φ) (u κ)) := by
      funext φ
      have h1 : a.app g (T.tensorPower (-φ) (u κ)) = T.tensorPower (-φ) (u κ) := by
        rw [a.tensorPower g (-φ) _ h_submodule_mem_hyp_40, witt_subspace_eq_of_prime_lem_48 T ω hT hε hu a g]
      calc T.rel (a.app g (IsPrimePropPred36.J κ S)) (T.tensorPower (-φ) (u κ))
          = T.rel (a.app g (IsPrimePropPred36.J κ S)) (a.app g (T.tensorPower (-φ) (u κ))) := by rw [h1]
        _ = T.rel (IsPrimePropPred36.J κ S) (T.tensorPower (-φ) (u κ)) := a.rel g _ hC _ (T.submodule_lt_lem_10 (-φ) _ h_submodule_mem_hyp_40)
    rw [h_eq_hyp_9734]
    exact hlim

open Classical in
def coreArithmeticDef_272 (a : T.ConvexMeasureNs1594 Γ) (g : Γ) {κ : Type} [Fintype κ] (S : IsPrimePropPred36.T'.Sub κ) : IsPrimePropPred36.T'.Sub κ :=
  if S ∈ IsPrimePropPred36.T'.C κ then IsPrimePropPred36.core_arithmetic_eq_lem_90 (a.app g (IsPrimePropPred36.J κ S)) else S

theorem core_arithmetic_eq_lem_15118 (a : T.ConvexMeasureNs1594 Γ) (g : Γ) {κ : Type} [Fintype κ] {S : IsPrimePropPred36.T'.Sub κ} (hS : S ∈ IsPrimePropPred36.T'.C κ) :
    IsPrimePropPred36.coreArithmeticDef_272 a g S = IsPrimePropPred36.core_arithmetic_eq_lem_90 (a.app g (IsPrimePropPred36.J κ S)) := by
  unfold coreArithmeticDef_272
  split_ifs
  rfl

theorem core_arithmetic_eq_lem_10396 (a : T.ConvexMeasureNs1594 Γ) (g : Γ) {κ : Type} [Fintype κ] {S : IsPrimePropPred36.T'.Sub κ}
    (hS : S ∉ IsPrimePropPred36.T'.C κ) : IsPrimePropPred36.coreArithmeticDef_272 a g S = S := by
  unfold coreArithmeticDef_272
  split_ifs
  rfl

variable (hT : T.MatrixLinearNs P) (hε : IsIdealMemPred8 P ε) (hu : CoreArithmeticStruct310 T ω ε u) (a : T.ConvexMeasureNs1594 Γ)
include hT hε hu

theorem core_arithmetic_eq_lem_2156 (g : Γ) {κ : Type} [Fintype κ] {S : IsPrimePropPred36.T'.Sub κ} (hS : S ∈ IsPrimePropPred36.T'.C κ) :
    IsPrimePropPred36.J κ (IsPrimePropPred36.coreArithmeticDef_272 a g S) = a.app g (IsPrimePropPred36.J κ S) := by
  rw [IsPrimePropPred36.core_arithmetic_eq_lem_15118 a g hS]
  exact (IsPrimePropPred36.core_arithmetic_mem_lem_628 hT hε hu a g hS).1

theorem core_arithmetic_mem_lem_990 (g : Γ) {κ : Type} [Fintype κ] {S : IsPrimePropPred36.T'.Sub κ} (hS : S ∈ IsPrimePropPred36.T'.C κ) :
    IsPrimePropPred36.coreArithmeticDef_272 a g S ∈ IsPrimePropPred36.T'.C κ := by
  rw [IsPrimePropPred36.core_arithmetic_eq_lem_15118 a g hS]
  exact (IsPrimePropPred36.core_arithmetic_mem_lem_628 hT hε hu a g hS).2

theorem core_arithmetic_eq_lem_13636 (g : Γ) {κ : Type} [Fintype κ] {S S' : IsPrimePropPred36.T'.Sub κ} (hS : S ∈ IsPrimePropPred36.T'.C κ)
    (hS' : S' ∈ IsPrimePropPred36.T'.C κ) : IsPrimePropPred36.coreArithmeticDef_272 a g (S ⊔ S') = IsPrimePropPred36.coreArithmeticDef_272 a g S ⊔ IsPrimePropPred36.coreArithmeticDef_272 a g S' := by
  apply (IsPrimePropPred36.J κ).injective
  rw [IsPrimePropPred36.core_arithmetic_eq_lem_2156 hT hε hu a g (Sublattice.sup_mem hS hS'), IsPrimePropPred36.core_arithmetic_eq_lem_650, IsPrimePropPred36.core_arithmetic_eq_lem_650,
    IsPrimePropPred36.core_arithmetic_eq_lem_2156 hT hε hu a g hS, IsPrimePropPred36.core_arithmetic_eq_lem_2156 hT hε hu a g hS']
  exact a.sup g _ ((IsPrimePropPred36.core_arithmetic_eq_zero_lem_1004 S).1 hS).1 _ ((IsPrimePropPred36.core_arithmetic_eq_zero_lem_1004 S').1 hS').1

theorem core_arithmetic_eq_of_matrix_lem_702 (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : IsPrimePropPred36.T'.Sub ι}
    (hS : S ∈ IsPrimePropPred36.T'.C ι) : IsPrimePropPred36.coreArithmeticDef_272 a g (S.map t) = (IsPrimePropPred36.coreArithmeticDef_272 a g S).map t := by
  apply (IsPrimePropPred36.J κ).injective
  rw [IsPrimePropPred36.core_arithmetic_eq_lem_2156 hT hε hu a g (IsPrimePropPred36.T'.matrix_mem_fld_2 t S hS), IsPrimePropPred36.abs_lt_lem_276, IsPrimePropPred36.abs_lt_lem_276, IsPrimePropPred36.core_arithmetic_eq_lem_2156 hT hε hu a g hS]
  simp only [matrixMatrixDef_244]
  exact a.map g _ _ ((IsPrimePropPred36.core_arithmetic_eq_zero_lem_1004 S).1 hS).1

theorem core_arithmetic_eq_of_matrix_lem_28 (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : IsPrimePropPred36.T'.Sub ι}
    (hS : S ∈ IsPrimePropPred36.T'.C ι) {B : IsPrimePropPred36.T'.Sub κ} (hB : B ∈ IsPrimePropPred36.T'.C κ) :
    IsPrimePropPred36.coreArithmeticDef_272 a g (S ⊓ B.tensorLiouvilleDef_10 t) = IsPrimePropPred36.coreArithmeticDef_272 a g S ⊓ (IsPrimePropPred36.coreArithmeticDef_272 a g B).tensorLiouvilleDef_10 t := by
  apply (IsPrimePropPred36.J ι).injective
  rw [IsPrimePropPred36.core_arithmetic_eq_lem_2156 hT hε hu a g (IsPrimePropPred36.T'.convex_measure_prop_of_matrix_lem_4 t S hS B hB), IsPrimePropPred36.core_arithmetic_eq_lem_17202, IsPrimePropPred36.core_arithmetic_eq_lem_17202, IsPrimePropPred36.matrix_fld_28, IsPrimePropPred36.matrix_fld_28,
    IsPrimePropPred36.core_arithmetic_eq_lem_2156 hT hε hu a g hS, IsPrimePropPred36.core_arithmetic_eq_lem_2156 hT hε hu a g hB]
  simp only [matrixDef_162]
  exact a.convex_measure_prop_of_matrix_lem_4 g _ _ ((IsPrimePropPred36.core_arithmetic_eq_zero_lem_1004 S).1 hS).1 _ ((IsPrimePropPred36.core_arithmetic_eq_zero_lem_1004 B).1 hB).1

theorem core_arithmetic_eq_lem_24432 (g : Γ) (r : ℝ) {κ : Type} [Fintype κ] {S : IsPrimePropPred36.T'.Sub κ} (hS : S ∈ IsPrimePropPred36.T'.C κ) :
    IsPrimePropPred36.coreArithmeticDef_272 a g (IsPrimePropPred36.T'.tensorPower r S) = IsPrimePropPred36.T'.tensorPower r (IsPrimePropPred36.coreArithmeticDef_272 a g S) := by
  apply (IsPrimePropPred36.J κ).injective
  rw [IsPrimePropPred36.core_arithmetic_eq_lem_2156 hT hε hu a g (IsPrimePropPred36.T'.submodule_lt_lem_10 r S hS), IsPrimePropPred36.combinatorics_graph_mem_lem_310 r S hS,
    IsPrimePropPred36.combinatorics_graph_mem_lem_310 r _ (IsPrimePropPred36.core_arithmetic_mem_lem_990 hT hε hu a g hS), IsPrimePropPred36.core_arithmetic_eq_lem_2156 hT hε hu a g hS]
  exact a.tensorPower g r _ ((IsPrimePropPred36.core_arithmetic_eq_zero_lem_1004 S).1 hS).1

theorem core_arithmetic_eq_lem_15098 (g : Γ) {κ : Type} [Fintype κ] {S S' : IsPrimePropPred36.T'.Sub κ} (hS : S ∈ IsPrimePropPred36.T'.C κ)
    (hS' : S' ∈ IsPrimePropPred36.T'.C κ) : IsPrimePropPred36.T'.rel (IsPrimePropPred36.coreArithmeticDef_272 a g S) (IsPrimePropPred36.coreArithmeticDef_272 a g S') = IsPrimePropPred36.T'.rel S S' := by
  have key : (f : ℝ≥0∞) * IsPrimePropPred36.T'.rel (IsPrimePropPred36.coreArithmeticDef_272 a g S) (IsPrimePropPred36.coreArithmeticDef_272 a g S') = (f : ℝ≥0∞) * IsPrimePropPred36.T'.rel S S' := by
    rw [← IsPrimePropPred36.prop_fld_1316, ← IsPrimePropPred36.prop_fld_1316, IsPrimePropPred36.core_arithmetic_eq_lem_2156 hT hε hu a g hS, IsPrimePropPred36.core_arithmetic_eq_lem_2156 hT hε hu a g hS']
    exact a.rel g _ ((IsPrimePropPred36.core_arithmetic_eq_zero_lem_1004 S).1 hS).1 _ ((IsPrimePropPred36.core_arithmetic_eq_zero_lem_1004 S').1 hS').1
  rcases Nat.eq_zero_or_pos f with hf | hf
  · subst hf
    have hsub : ∀ A B : IsPrimePropPred36.T'.Sub κ, A = B := fun A B => by
      apply (IsPrimePropPred36.J κ).injective
      apply le_antisymm
      · exact T.strict (by rw [IsPrimePropPred36.prop_fld_1316]; simp)
      · exact T.strict (by rw [IsPrimePropPred36.prop_fld_1316]; simp)
    rw [hsub (IsPrimePropPred36.coreArithmeticDef_272 a g S) S, hsub (IsPrimePropPred36.coreArithmeticDef_272 a g S') S']
  · have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
    have htop : (f : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top f
    have := congrArg (fun z => (f : ℝ≥0∞)⁻¹ * z) key
    simpa [← mul_assoc, ENNReal.inv_mul_cancel h0 htop] using this

def arithmeticAction : IsPrimePropPred36.T'.ConvexMeasureNs1594 Γ where
  app g := IsPrimePropPred36.coreArithmeticDef_272 a g
  mem := by
    intro g ι _ S hS
    exact IsPrimePropPred36.core_arithmetic_mem_lem_990 hT hε hu a g hS
  one := by
    intro ι _ S hS
    apply (IsPrimePropPred36.J ι).injective
    rw [IsPrimePropPred36.core_arithmetic_eq_lem_2156 hT hε hu a 1 hS]
    exact a.one _ ((IsPrimePropPred36.core_arithmetic_eq_zero_lem_1004 S).1 hS).1
  mul := by
    intro g h ι _ S hS
    apply (IsPrimePropPred36.J ι).injective
    rw [IsPrimePropPred36.core_arithmetic_eq_lem_2156 hT hε hu a (g * h) hS, IsPrimePropPred36.core_arithmetic_eq_lem_2156 hT hε hu a g (IsPrimePropPred36.core_arithmetic_mem_lem_990 hT hε hu a h hS),
      IsPrimePropPred36.core_arithmetic_eq_lem_2156 hT hε hu a h hS]
    exact a.mul g h _ ((IsPrimePropPred36.core_arithmetic_eq_zero_lem_1004 S).1 hS).1
  rel := by
    intro g ι _ S hS S' hS'
    exact IsPrimePropPred36.core_arithmetic_eq_lem_15098 hT hε hu a g hS hS'
  o := by
    intro g ι _
    by_cases h : IsPrimePropPred36.T'.o.pow ι ∈ IsPrimePropPred36.T'.C ι
    · apply (IsPrimePropPred36.J ι).injective
      rw [IsPrimePropPred36.core_arithmetic_eq_lem_2156 hT hε hu a g h, IsPrimePropPred36.prop_fld_88]
      classical
      exact witt_subspace_eq_of_prime_lem_48 T ω hT hε hu a g
    · exact IsPrimePropPred36.core_arithmetic_eq_lem_10396 a g h
  sup := by
    intro g ι _ S hS S' hS'
    exact IsPrimePropPred36.core_arithmetic_eq_lem_13636 hT hε hu a g hS hS'
  map := by
    intro g ι κ _ _ t S hS
    exact IsPrimePropPred36.core_arithmetic_eq_of_matrix_lem_702 hT hε hu a g t hS
  convex_measure_prop_of_matrix_lem_4 := by
    intro g ι κ _ _ t S hS B hB
    exact IsPrimePropPred36.core_arithmetic_eq_of_matrix_lem_28 hT hε hu a g t hS hB
  convex_measure_eq_lem_4092 := by
    intro g ι κ _ _ S hS B hB
    classical
    have h1 : S.map (Matrix.fromRows (1 : Matrix ι ι ℤ) (0 : Matrix κ ι ℤ)) ∈ IsPrimePropPred36.T'.C (ι ⊕ κ) :=
      IsPrimePropPred36.T'.matrix_mem_fld_2 _ S hS
    have h2 : B.map (Matrix.fromRows (0 : Matrix ι κ ℤ) (1 : Matrix κ κ ℤ)) ∈ IsPrimePropPred36.T'.C (ι ⊕ κ) :=
      IsPrimePropPred36.T'.matrix_mem_fld_2 _ B hB
    rw [CoreArithmeticNs786.matrix_eq_lem_1318, CoreArithmeticNs786.matrix_eq_lem_1318, IsPrimePropPred36.core_arithmetic_eq_lem_13636 hT hε hu a g h1 h2, IsPrimePropPred36.core_arithmetic_eq_of_matrix_lem_702 hT hε hu a g _ hS,
      IsPrimePropPred36.core_arithmetic_eq_of_matrix_lem_702 hT hε hu a g _ hB]
  tensorPower := by
    intro g r ι _ S hS
    exact IsPrimePropPred36.core_arithmetic_eq_lem_24432 hT hε hu a g r hS

end CoreArithmeticNs3028

theorem core_arithmetic_mem_of_prime_lem_2 {T : Closed2} {ω : Module.Basis D ℤ O} {P : Nat.Primes} (hT : T.MatrixLinearNs P)
    {ε : ℕ → O} (hε : IsIdealMemPred8 P ε) {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : CoreArithmeticStruct310 T ω ε u) {f : ℕ} (IsPrimePropPred36 : CoreArithmeticNs3028 T ω u f) {Γ : Type} [Group Γ] (a : T.ConvexMeasureNs1594 Γ) :
    ∃ a' : IsPrimePropPred36.T'.ConvexMeasureNs1594 Γ, ∀ (g : Γ) {κ : Type} [Fintype κ], ∀ S ∈ IsPrimePropPred36.T'.C κ, IsPrimePropPred36.J κ (a'.app g S) = a.app g (IsPrimePropPred36.J κ S) :=
  ⟨IsPrimePropPred36.arithmeticAction hT hε hu a, fun g _ _ _ hS => IsPrimePropPred36.core_arithmetic_eq_lem_2156 hT hε hu a g hS⟩

end AnalyticZeroFree.Field
