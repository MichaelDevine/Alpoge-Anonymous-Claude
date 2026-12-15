module

public import Proofs.CoreArithmetic.TensorLiouvilleNs140UnitCoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs662CoreArithmeticEqPart2
import Proofs.CoreArithmetic.CombinatoricsGraphNs770CoreArithmeticEq
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticLe

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs140
open CoreArithmeticNs662
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset matrixDef_658} {j : ℕ}
  (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E))

abbrev IsCoreArithmeticExistsPred372 (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)) (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (I : Finset matrixDef_658) (j : ℕ) : ℝ :=
  φ.IsAbsExistsPred88 (absDef_114 s I E j) (absDef_148 s I E j)

theorem combinatorics_graph_exists_lem_68 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) : ∃ u, (coreArithmeticDef_950 s I E j).c u ≠ 0 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
  exact ⟨(r, i, (CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hj).some), Int.cast_ne_zero.2 hi⟩

theorem core_arithmetic_ne_zero_lem_288 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) : absDef_114 s I E j ≠ 0 := by
  obtain ⟨⟨r, i, ω⟩, hu⟩ := combinatorics_graph_exists_lem_68 (E := E) h hj
  exact Function.ne_iff.2 ⟨absDef_214 s I E j r i ω, (CombinatoricsGraphNs770.core_arithmetic_eq_lem_12320 r i ω).symm ▸ hu⟩

omit [Fintype ρ] [Fintype κ] in
theorem core_arithmetic_ne_zero_lem_190 [DecidableEq ρ] [Nonempty ρ] {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {Q : ConvexMeasureNs406 matrixDef_658 → Prop} (hs : s.CoreArithmeticModelNs Q) :
    s.v ≠ 0 := fun h => by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  simpa [h] using hi r

theorem core_arithmetic_eq_of_inj_lem_6 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {σ : WittSubspaceNs1120 matrixDef_658 ρ' κ'} {f : ρ → ρ'} {g : κ → κ'} (hf : Function.Injective f)
    (hg : Function.Injective g) (core_arithmetic_eq_lem_15176 : ∀ r i, σ.v (f r) (g i) = s.v r i)
    (h0 : ∀ r i, σ.v r i ≠ 0 → r ∈ Set.range f ∧ i ∈ Set.range g) (hx : ∀ i, σ.x (g i) = s.x i)
    (hβ : ∀ i, σ.β (g i) = s.β i) (hs : s.v ≠ 0) (hj : #I ≤ j) : IsCoreArithmeticExistsPred372 φ σ I j = IsCoreArithmeticExistsPred372 φ s I j := by
  rw [IsCoreArithmeticExistsPred372, IsCoreArithmeticExistsPred372, ← core_arithmetic_eq_lem_25142, ← core_arithmetic_eq_lem_25142]
  refine (CoreArithmeticCatNs.core_arithmetic_eq_lem_8024 (N := coreArithmeticDef_950 σ I E j) (N' := coreArithmeticDef_950 s I E j) φ _ (fun u => (f u.1, g u.2.1, u.2.2))
    ?_ (fun u => congrArg Int.cast (core_arithmetic_eq_lem_15176 _ _)) ?_ (combinatorics_graph_exists_lem_68 hs hj) ?_).symm
  · rintro ⟨r, i, ω⟩ hu
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨⟨r, rfl⟩, i, rfl⟩ := h0 r i (Int.cast_ne_zero.1 coeff_ne_zero_of_val_lem)
    exact hu ⟨(r, i, ω), rfl⟩
  · rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ ((_ | _) | a) <;> simp [coreArithmeticDef_950, absDef_214, hf.eq_iff, hg.eq_iff, hx]
  · rintro ⟨r, i, ω⟩
    simp [coreArithmeticDef_950, absDef_214, absDef_148, hx, hβ]

def disjointDef (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ') (v : Matrix ρ κ ℤ) (v' : Matrix ρ' κ' ℤ) :
    WittSubspaceNs1120 matrixDef_658 (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks v 0 0 v', (s.core_arithmetic_prop_lem_8 s').x, (s.core_arithmetic_prop_lem_8 s').β⟩

theorem core_arithmetic_eq_lem_12082 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ') (hs : s.v ≠ 0) (hj : #I ≤ j) :
    IsCoreArithmeticExistsPred372 φ (disjointDef s s' s.v 0) I j = IsCoreArithmeticExistsPred372 φ s I j := by
  refine core_arithmetic_eq_of_inj_lem_6 φ Sum.inl_injective Sum.inl_injective (fun _ _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) hs hj
  rintro (r | r) (i | i) <;> simp [disjointDef]

theorem core_arithmetic_eq_lem_12450 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (hs : s'.v ≠ 0) (hj : #I ≤ j) :
    IsCoreArithmeticExistsPred372 φ (disjointDef s s' 0 s'.v) I j = IsCoreArithmeticExistsPred372 φ s' I j := by
  refine core_arithmetic_eq_of_inj_lem_6 φ Sum.inr_injective Sum.inr_injective (fun _ _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) hs hj
  rintro (r | r) (i | i) <;> simp [disjointDef]

private theorem core_arithmetic_eq_lem_13738 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ') :
    absDef_114 (s.core_arithmetic_prop_lem_8 s') I E j = absDef_114 (disjointDef s s' s.v 0) I E j + absDef_114 (disjointDef s s' 0 s'.v) I E j := by
  funext z
  simp only [absDef_114, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ?_
  by_cases h : z = absDef_214 (s.core_arithmetic_prop_lem_8 s') I E j r i ω
  · rw [ite_eq_left h, ite_eq_left (by exact h), ite_eq_left (by exact h)]
    rcases r with r | r <;> rcases i with i | i <;> simp [disjointDef, WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem]
  · rw [ite_eq_right h, ite_eq_right (by exact h), ite_eq_right (by exact h), add_zero]

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
theorem core_arithmetic_ne_zero_lem_480 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (h : s.v ≠ 0 ∨ s'.v ≠ 0) : (s.core_arithmetic_prop_lem_8 s').v ≠ 0 := fun h0 => by
  have h1 := Matrix.fromBlocks_inj.1 (h0.trans Matrix.fromBlocks_zero.symm)
  exact h.elim (· h1.1) (· h1.2.2.2)

theorem exp_le_lem_468 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (hs : s.v ≠ 0) (hs' : s'.v ≠ 0) (hj : #I ≤ j)
    (hG : 0 < φ.G) : Real.exp (IsCoreArithmeticExistsPred372 φ (s.core_arithmetic_prop_lem_8 s') I j / φ.G) ≤
      Real.exp (IsCoreArithmeticExistsPred372 φ s I j / φ.G) + Real.exp (IsCoreArithmeticExistsPred372 φ s' I j / φ.G) := by
  classical
  set T : Bool → _ := fun b => if b then absDef_114 (disjointDef s s' s.v 0) I E j else absDef_114 (disjointDef s s' 0 s'.v) I E j
  have hT : ∑ b, T b = absDef_114 (s.core_arithmetic_prop_lem_8 s') I E j := by simp [T, core_arithmetic_eq_lem_13738]
  have h := φ.exp_sum_ne_zero_lem_4 T (absDef_148 (s.core_arithmetic_prop_lem_8 s') I E j) le_rfl hG (hT ▸ core_arithmetic_ne_zero_lem_288 (core_arithmetic_ne_zero_lem_480 (.inl hs)) hj)
  rw [hT] at h
  refine h.trans ((sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le).trans_eq ?_)
  rw [Fintype.sum_bool, ← core_arithmetic_eq_lem_12082 φ s' hs hj, ← core_arithmetic_eq_lem_12450 φ s hs' hj]
  rfl

theorem log_card_eq_lem_34 {M : Type} [Fintype M] {S : Finset (CombinatoricsGraphStruct42 E)} (ho : .inl false ∈ S) (m₀ : M)
    {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    (coreArithmeticDef_2096 ho m₀ (coreArithmeticDef_950 s I E j)).val φ (.inl false) (fun a => absDef_148 s I E j (.inl false) a.1) =
      IsCoreArithmeticExistsPred372 φ s I j + φ.g S * Real.log (Fintype.card M) :=
  (log_card_eq_lem_36 φ ho m₀ (combinatorics_graph_exists_lem_68 hs hj) _).trans (congrArg (· + _) (core_arithmetic_eq_lem_25142 φ s))

theorem log_eq_lem_56 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    IsCoreArithmeticExistsPred372 φ (s.core_arithmetic_prop_lem_8 s) I j = IsCoreArithmeticExistsPred372 φ s I j + φ.g univ * Real.log 2 := by
  have h := log_card_eq_lem_34 φ (mem_univ _) false hs hj
  rw [Fintype.card_bool, Nat.cast_ofNat] at h
  rw [← h, IsCoreArithmeticExistsPred372, ← core_arithmetic_eq_lem_25142]
  refine (CoreArithmeticCatNs.core_arithmetic_eq_lem_8024 (N := coreArithmeticDef_950 (s.core_arithmetic_prop_lem_8 s) I E j) (N' := coreArithmeticDef_2096 (mem_univ _) false (coreArithmeticDef_950 s I E j)) φ _
    (fun u => if u.2 then (.inl u.1.1, .inl u.1.2.1, u.1.2.2) else (.inr u.1.1, .inr u.1.2.1, u.1.2.2))
    ?_ ?_ ?_ ((combinatorics_graph_exists_lem_68 hs hj).elim fun u hu => ⟨(u, false), hu⟩) ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨((r, i, ω), true), rfl⟩ hu
    · exact Int.cast_zero
    · exact Int.cast_zero
    · exact absurd ⟨((r, i, ω), false), rfl⟩ hu
  · rintro ⟨u, _ | _⟩ <;> rfl
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ ⟨⟨r', i', ω'⟩, _ | _⟩ ((_ | _) | a) <;>
      simp [coreArithmeticDef_2096, coreArithmeticDef_950, absDef_214, WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem]
  · rintro ⟨u, _ | _⟩ <;> rfl

private def IsMatrixAbsLePred : CombinatoricsGraphStruct42 E → AbsStruct24 (ρ ⊕ ρ') (κ ⊕ κ') I j → ℕ
  | .inl false, (.inl (.inr _), _) => 1
  | .inl true, (.inr (.inl _), _) => 1
  | _, _ => 0

theorem core_arithmetic_le_of_matrix_lem_90 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (u : Matrix ρ κ' ℤ) (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ') (hs : (s.core_arithmetic_prop_lem_8 s').v ≠ 0) (hj : #I ≤ j) :
    IsCoreArithmeticExistsPred372 φ (s.core_arithmetic_prop_lem_8 s') I j ≤ IsCoreArithmeticExistsPred372 φ (s.core_arithmetic_prop_of_matrix_lem u s') I j := by
  refine core_arithmetic_le_of_sum_lem_58 φ IsMatrixAbsLePred 1 (fun x hx => ?_) (fun x => ?_) (core_arithmetic_ne_zero_lem_288 hs hj) _
  · obtain ⟨r, i, ω, rfl, core_arithmetic_eq_lem_15176⟩ := CombinatoricsGraphNs770.core_arithmetic_exists_lem_96 hx
    rcases r with r | r <;> rcases i with i | i <;>
      simp [Fintype.sum_sum_type, IsMatrixAbsLePred, absDef_214, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem] at core_arithmetic_eq_lem_15176 ⊢
  by_cases hx : ∃ r i ω, x = absDef_214 (s.core_arithmetic_prop_lem_8 s') I E j r i ω
  · obtain ⟨r, i, ω, rfl⟩ := hx
    rw [CombinatoricsGraphNs770.core_arithmetic_eq_lem_12320, show absDef_114 (s.core_arithmetic_prop_of_matrix_lem u s') I E j (absDef_214 (s.core_arithmetic_prop_lem_8 s') I E j r i ω) = _ from
      CombinatoricsGraphNs770.core_arithmetic_eq_lem_12320 r i ω]
    rcases r with r | r <;> rcases i with i | i <;>
      simp [Fintype.sum_sum_type, IsMatrixAbsLePred, absDef_214, WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem]
  · have h0 (w : Matrix ρ κ' ℤ) : absDef_114 (s.core_arithmetic_prop_of_matrix_lem w s') I E j x = 0 := by_contra fun h =>
      let ⟨r, i, ω, h1, _⟩ := CombinatoricsGraphNs770.core_arithmetic_exists_lem_96 h
      hx ⟨r, i, ω, h1⟩
    rw [h0 u, ite_self]
    exact h0 0

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs140
