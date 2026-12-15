module

public import Proofs.CoreArithmetic.TensorLiouvilleNs140UnitCoreArithmeticLePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs662CoreArithmeticEqPart4
import Proofs.CoreArithmetic.CombinatoricsGraphNs770CoreArithmeticEqPart2
import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCoreArithmeticLe

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs140
open CoreArithmeticNs662
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ}
  {I : Finset matrixDef_658} {j : ℕ}
  (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E))

abbrev IsCoreArithmeticExistsPred372 (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)) (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (I : Finset matrixDef_658) (j : ℕ) : ℝ :=
  φ.IsAbsExistsPred88 (absDef_114 s I E j) (absDef_148 s I E j)

theorem combinatorics_graph_exists_lem_68 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) :
    ∃ u, (coreArithmeticDef_950 s I E j).c u ≠ 0 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
  obtain ⟨ω⟩ := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hj
  exact ⟨(r, i, ω), by simpa [coreArithmeticDef_950] using hi⟩

theorem core_arithmetic_ne_zero_lem_288 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) : absDef_114 s I E j ≠ 0 := by
  obtain ⟨⟨r, i, ω⟩, hu⟩ := combinatorics_graph_exists_lem_68 (E := E) h hj
  exact Function.ne_iff.2 ⟨_, (CombinatoricsGraphNs770.core_arithmetic_eq_lem_12320 r i ω).trans_ne hu⟩

omit [Fintype ρ] [Fintype κ] in
theorem core_arithmetic_ne_zero_lem_190 [DecidableEq ρ] [Nonempty ρ] {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {Q : ConvexMeasureNs406 matrixDef_658 → Prop}
    (hs : s.CoreArithmeticModelNs Q) :
    s.v ≠ 0 := fun h0 => by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  simpa [h0] using hi r

theorem core_arithmetic_eq_of_inj_lem_6 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {σ : WittSubspaceNs1120 matrixDef_658 ρ' κ'} {f : ρ → ρ'} {g : κ → κ'}
    (hf : Function.Injective f)
    (hg : Function.Injective g) (core_arithmetic_eq_lem_15176 : ∀ r i, σ.v (f r) (g i) = s.v r i)
    (h0 : ∀ r i, σ.v r i ≠ 0 → r ∈ Set.range f ∧ i ∈ Set.range g) (hx : ∀ i, σ.x (g i) = s.x i)
    (hβ : ∀ i, σ.β (g i) = s.β i) (hs : s.v ≠ 0) (hj : #I ≤ j) :
    IsCoreArithmeticExistsPred372 φ σ I j = IsCoreArithmeticExistsPred372 φ s I j := by
  simp only [IsCoreArithmeticExistsPred372, ← core_arithmetic_eq_lem_25142]
  refine .symm (CoreArithmeticCatNs.core_arithmetic_eq_lem_8024 φ (.inl false)
    (fun u : ρ × κ × CMFieldProperties I j => (f u.1, g u.2.1, u.2.2)) ?_ ?_ ?_ (combinatorics_graph_exists_lem_68 hs hj) ?_)
  · rintro ⟨r, i, ω⟩ hu
    by_contra hc
    obtain ⟨⟨r, rfl⟩, ⟨i, rfl⟩⟩ := h0 r i (by simpa [coreArithmeticDef_950] using hc)
    exact hu ⟨(r, i, ω), rfl⟩
  · rintro ⟨r, i, ω⟩
    simp [coreArithmeticDef_950, core_arithmetic_eq_lem_15176]
  · rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ ((_ | _) | a) <;>
      simp [coreArithmeticDef_950, absDef_214, hf.eq_iff, hg.eq_iff, hx]
  · rintro ⟨r, i, ω⟩
    simp [coreArithmeticDef_950, absDef_214, absDef_148, hx, hβ]

def disjointDef (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ') (v : Matrix ρ κ ℤ) (v' : Matrix ρ' κ' ℤ) :
    WittSubspaceNs1120 matrixDef_658 (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks v 0 0 v', (s.core_arithmetic_prop_lem_8 s').x, (s.core_arithmetic_prop_lem_8 s').β⟩

theorem core_arithmetic_eq_lem_12082 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ') (hs : s.v ≠ 0) (hj : #I ≤ j) :
    IsCoreArithmeticExistsPred372 φ (disjointDef s s' s.v 0) I j = IsCoreArithmeticExistsPred372 φ s I j :=
  core_arithmetic_eq_of_inj_lem_6 φ Sum.inl_injective Sum.inl_injective
    (fun _ _ => rfl) (by rintro (r | r) (i | i) h <;> simp_all [disjointDef])
    (fun _ => rfl) (fun _ => rfl) hs hj

theorem core_arithmetic_eq_lem_12450 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (hs : s'.v ≠ 0) (hj : #I ≤ j) :
    IsCoreArithmeticExistsPred372 φ (disjointDef s s' 0 s'.v) I j = IsCoreArithmeticExistsPred372 φ s' I j :=
  core_arithmetic_eq_of_inj_lem_6 φ Sum.inr_injective Sum.inr_injective
    (fun _ _ => rfl) (by rintro (r | r) (i | i) h <;> simp_all [disjointDef])
    (fun _ => rfl) (fun _ => rfl) hs hj

private theorem core_arithmetic_eq_lem_13738 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ') :
    absDef_114 (s.core_arithmetic_prop_lem_8 s') I E j = absDef_114 (disjointDef s s' s.v 0) I E j + absDef_114 (disjointDef s s' 0 s'.v) I E j := by
  funext z
  simp only [absDef_114, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ?_
  have hl (v v') :
      absDef_214 (disjointDef s s' v v') I E j r i ω = absDef_214 (s.core_arithmetic_prop_lem_8 s') I E j r i ω := rfl
  rw [hl, hl]
  split_ifs <;> rcases r with r | r <;> rcases i with i | i <;> simp [disjointDef, WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem]

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
theorem core_arithmetic_ne_zero_lem_480 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (h : s.v ≠ 0 ∨ s'.v ≠ 0) :
    (s.core_arithmetic_prop_lem_8 s').v ≠ 0 := by
  change Matrix.fromBlocks s.v 0 0 s'.v ≠ 0
  rw [← Matrix.fromBlocks_zero, Ne, Matrix.fromBlocks_inj]
  exact fun h' => h.elim (· h'.1) (· h'.2.2.2)

theorem exp_le_lem_468 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (hs : s.v ≠ 0) (hs' : s'.v ≠ 0)
    (hj : #I ≤ j)
    (hG : 0 < φ.G) : Real.exp (IsCoreArithmeticExistsPred372 φ (s.core_arithmetic_prop_lem_8 s') I j / φ.G) ≤
      Real.exp (IsCoreArithmeticExistsPred372 φ s I j / φ.G) + Real.exp (IsCoreArithmeticExistsPred372 φ s' I j / φ.G) := by
  have h := φ.exp_sum_ne_zero_lem_4
    (fun b => bif b then absDef_114 (disjointDef s s' s.v 0) I E j else absDef_114 (disjointDef s s' 0 s'.v) I E j)
    (absDef_148 (s.core_arithmetic_prop_lem_8 s') I E j) le_rfl hG
  simp only [Fintype.sum_bool, cond_true, cond_false, ← core_arithmetic_eq_lem_13738] at h
  rw [← core_arithmetic_eq_lem_12082 φ s' hs hj, ← core_arithmetic_eq_lem_12450 φ s hs' hj]
  exact ((h (core_arithmetic_ne_zero_lem_288 (core_arithmetic_ne_zero_lem_480 (.inl hs)) hj)).trans
    (sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le)).trans_eq (Fintype.sum_bool _)

theorem log_card_eq_lem_34 {M : Type} [Fintype M] {S : Finset (CombinatoricsGraphStruct42 E)} (ho : .inl false ∈ S)
    (m₀ : M)
    {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    (coreArithmeticDef_2096 ho m₀ (coreArithmeticDef_950 s I E j)).val φ (.inl false)
      (fun a => absDef_148 s I E j (.inl false) a.1) =
      IsCoreArithmeticExistsPred372 φ s I j + φ.g S * Real.log (Fintype.card M) := by
  rw [log_card_eq_lem_36 φ ho m₀ (combinatorics_graph_exists_lem_68 hs hj) (absDef_148 s I E j (.inl false)), core_arithmetic_eq_lem_25142]

theorem log_eq_lem_56 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    IsCoreArithmeticExistsPred372 φ (s.core_arithmetic_prop_lem_8 s) I j = IsCoreArithmeticExistsPred372 φ s I j + φ.g univ * Real.log 2 := by
  have h := log_card_eq_lem_34 φ (S := univ) (mem_univ _) true hs hj
  rw [Fintype.card_bool, Nat.cast_ofNat] at h
  rw [← h, IsCoreArithmeticExistsPred372, ← core_arithmetic_eq_lem_25142]
  refine .symm (CoreArithmeticCatNs.core_arithmetic_eq_lem_8024 φ (.inl false)
    (fun p : (ρ × κ × CMFieldProperties I j) × Bool => bif p.2 then (Sum.inl p.1.1, Sum.inl p.1.2.1, p.1.2.2)
      else (Sum.inr p.1.1, Sum.inr p.1.2.1, p.1.2.2)) ?_ ?_ ?_
    ((combinatorics_graph_exists_lem_68 hs hj).elim fun u hu => ⟨(u, true), hu⟩) ?_)
  · rintro ⟨r | r, i | i, ω⟩ hu
    on_goal 4 => exact absurd ⟨((r, i, ω), false), rfl⟩ hu
    on_goal 1 => exact absurd ⟨((r, i, ω), true), rfl⟩ hu
    all_goals simp [coreArithmeticDef_950, WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem]
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ <;> rfl
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ ⟨⟨r', i', ω'⟩, _ | _⟩ ((_ | _) | a) <;>
      simp [coreArithmeticDef_950, coreArithmeticDef_2096, absDef_214, WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem]
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ <;> rfl

private def IsMatrixAbsLePred : CombinatoricsGraphStruct42 E → AbsStruct24 (ρ ⊕ ρ') (κ ⊕ κ') I j → ℕ
  | .inl false, (.inl (.inr _), _) => 1
  | .inl true, (.inr (.inl _), _) => 1
  | _, _ => 0

theorem core_arithmetic_le_of_matrix_lem_90 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (u : Matrix ρ κ' ℤ) (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ')
    (hs : (s.core_arithmetic_prop_lem_8 s').v ≠ 0) (hj : #I ≤ j) :
    IsCoreArithmeticExistsPred372 φ (s.core_arithmetic_prop_lem_8 s') I j ≤ IsCoreArithmeticExistsPred372 φ (s.core_arithmetic_prop_of_matrix_lem u s') I j := by
  refine core_arithmetic_le_of_sum_lem_58 φ IsMatrixAbsLePred 1 (fun x hx => ?_) (fun x => ?_) (core_arithmetic_ne_zero_lem_288 hs hj) _
  · obtain ⟨r, i, ω, rfl, h⟩ := CombinatoricsGraphNs770.core_arithmetic_exists_lem_96 hx
    rcases r with r | r <;> rcases i with i | i <;>
      simp_all [Fintype.sum_sum_type, IsMatrixAbsLePred, absDef_214, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem]
  by_cases hx : ∃ r i ω, x = absDef_214 (s.core_arithmetic_prop_lem_8 s') I E j r i ω
  · obtain ⟨r, i, ω, rfl⟩ := hx
    rw [CombinatoricsGraphNs770.core_arithmetic_eq_lem_12320, show absDef_214 (s.core_arithmetic_prop_lem_8 s') I E j r i ω =
      absDef_214 (s.core_arithmetic_prop_of_matrix_lem u s') I E j r i ω from rfl, CombinatoricsGraphNs770.core_arithmetic_eq_lem_12320]
    rcases r with r | r <;> rcases i with i | i <;>
      simp [Fintype.sum_sum_type, IsMatrixAbsLePred, absDef_214, WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem]
  rw [show absDef_114 (s.core_arithmetic_prop_of_matrix_lem u s') I E j x = 0 from ?_, show absDef_114 (s.core_arithmetic_prop_lem_8 s') I E j x = 0 from ?_,
    ite_self]
    <;> by_contra h
    <;> obtain ⟨r, i, ω, e, -⟩ := CombinatoricsGraphNs770.core_arithmetic_exists_lem_96 h
    <;> exact hx ⟨r, i, ω, e⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs140
