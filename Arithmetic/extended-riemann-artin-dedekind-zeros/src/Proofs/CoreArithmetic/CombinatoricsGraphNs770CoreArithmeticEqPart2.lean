module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmetic476
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs770LogAbsExistsPart2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs770
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset matrixDef_658} {E : Finset ℝ} {j n : ℕ}
  {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem core_arithmetic_eq_of_inj_lem_46 {r r' : ρ} {i i' : κ} {ω ω' : CMFieldProperties I j}
    (h : absDef_214 s I E j r i ω = absDef_214 s I E j r' i' ω') :
    r = r' ∧ i = i' ∧ ω = ω' := by
  have h0 := congrFun h (.inl false)
  have h1 := congrFun h (.inl true)
  simp only [absDef_214, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h0 h1
  exact ⟨h1.1, h0.1, CMFieldProperties.inj_le_lem_50 h0.2⟩

theorem core_arithmetic_eq_lem_12320 (r : ρ) (i : κ) (ω : CMFieldProperties I j) :
    absDef_114 s I E j (absDef_214 s I E j r i ω) = s.v r i := by
  classical
  have key : ∀ r' i' ω', absDef_214 s I E j r i ω = absDef_214 s I E j r' i' ω' ↔
      r = r' ∧ i = i' ∧ ω = ω' :=
    fun _ _ _ => ⟨core_arithmetic_eq_of_inj_lem_46, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  simp [absDef_114, key, ite_and]

theorem core_arithmetic_exists_lem_96 {z : CombinatoricsGraphStruct42 E → AbsStruct24 ρ κ I j} (h : absDef_114 s I E j z ≠ 0) :
    ∃ r i ω, z = absDef_214 s I E j r i ω ∧ s.v r i ≠ 0 := by
  obtain ⟨r, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨ω, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨r, i, ω, by_contra fun hz => h (if_neg hz), fun e => h (by simp [e])⟩

theorem abs_eq_lem_1242 : Integral (absDef_114 s I E j) := by
  intro z
  by_cases h : absDef_114 s I E j z = 0
  · exact ⟨0, by simp [h]⟩
  obtain ⟨r, i, ω, rfl, -⟩ := core_arithmetic_exists_lem_96 h
  exact ⟨_, core_arithmetic_eq_lem_12320 r i ω⟩

def IsArtinGaloisLtPred2 (r : ρ) (i : κ) : CombinatoricsGraphStruct42 E → κ ⊕ ρ
  | .inl false => .inl i
  | .inl true => .inr r
  | .inr _ => .inl i

def wittSubspaceDef_20 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (E : Finset ℝ) (r : Fin n → ρ) (i : Fin n → κ) (ω : Fin n → CMFieldProperties I j)
    (v : CombinatoricsGraphStruct42 E) (k : Fin n) : AbsStruct24 ρ κ I j :=
  absDef_214 s I E j (r k) (i k) (ω k) v

structure CoreArithmeticNs1458 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ) (r : Fin n → ρ) (i : Fin n → κ) :
    Prop where
  type : ∀ v, card_le_of_mvpoly_poly_lem_20 (fun a => a) (fun k => IsArtinGaloisLtPred2 (r k) (i k) v) = τ v
  ne : ∀ k, s.v (r k) (i k) ≠ 0

variable {r : Fin n → ρ} {i : Fin n → κ}

omit [Fintype ρ] [Fintype κ] in
theorem core_arithmetic_eq_lem_16214 (ω : Fin n → CMFieldProperties I j) (v : CombinatoricsGraphStruct42 E) :
    card_le_of_mvpoly_poly_lem_20 (fun a => a.1) (wittSubspaceDef_20 s E r i ω v) = card_le_of_mvpoly_poly_lem_20 (fun a => a) fun k => IsArtinGaloisLtPred2 (r k) (i k) v := by
  funext l
  exact combinatorics_graph_eq_lem_4646 fun k => by rcases v with (_ | _) | _ <;> exact Iff.rfl

theorem CoreArithmeticNs1458.prod_eq_lem_172 (h : CoreArithmeticNs1458 s τ r i) (ω : Fin n → CMFieldProperties I j) :
    coreArithmeticDef_476 s I E j n τ (wittSubspaceDef_20 s E r i ω) = ∏ k, (s.v (r k) (i k) : ℚ) :=
  (core_arithmetic_eq_lem_2220 _ _ fun v => (core_arithmetic_eq_lem_16214 ω v).trans (h.type v)).trans
    (prod_congr rfl fun k _ => core_arithmetic_eq_lem_12320 _ _ _)

theorem CoreArithmeticNs1458.core_arithmetic_ne_zero_lem_814 (h : CoreArithmeticNs1458 s τ r i) (ω : Fin n → CMFieldProperties I j) :
    coreArithmeticDef_476 s I E j n τ (wittSubspaceDef_20 s E r i ω) ≠ 0 := by
  rw [h.prod_eq_lem_172]
  exact prod_ne_zero_iff.2 fun k _ => Int.cast_ne_zero.2 (h.ne k)

theorem core_arithmetic_exists_lem_582 {z : CombinatoricsGraphStruct42 E → Fin n → AbsStruct24 ρ κ I j} (h : coreArithmeticDef_476 s I E j n τ z ≠ 0) :
    ∃ r i ω, CoreArithmeticNs1458 s τ r i ∧ z = wittSubspaceDef_20 s E r i ω := by
  choose r i ω hz core_arithmetic_eq_lem_15176 using fun k =>
    core_arithmetic_exists_lem_96 (prod_ne_zero_iff.1 (sum_ne_zero_lem_68 h) k (mem_univ k))
  obtain rfl : z = wittSubspaceDef_20 s E r i ω := funext fun v => funext fun k => congrFun (hz k) v
  exact ⟨r, i, ω, ⟨fun v => (core_arithmetic_eq_lem_16214 ω v).symm.trans (core_arithmetic_eq_lem_23474 h v), core_arithmetic_eq_lem_15176⟩, rfl⟩

theorem core_arithmetic_exists_lem_798 (h : coreArithmeticDef_476 s I E j n τ ≠ 0) :
    ∃ (r : Fin n → ρ) (i : Fin n → κ) (_ : Fin n → CMFieldProperties I j), CoreArithmeticNs1458 s τ r i := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  obtain ⟨r, i, ω, ho, -⟩ := core_arithmetic_exists_lem_582 hz
  exact ⟨r, i, ω, ho⟩

theorem abs_eq_lem_1452 : Integral (coreArithmeticDef_476 s I E j n τ) := by
  intro z
  by_cases h : coreArithmeticDef_476 s I E j n τ z = 0
  · exact ⟨0, by simp [h]⟩
  obtain ⟨r, i, ω, ho, rfl⟩ := core_arithmetic_exists_lem_582 h
  exact ⟨_, (ho.prod_eq_lem_172 ω).trans (Int.cast_prod _ _).symm⟩

omit [Fintype ρ] [Fintype κ] in
theorem CoreArithmeticNs1458.suppSumDef (h : CoreArithmeticNs1458 s τ r i) : card_le_of_mvpoly_poly_lem_20 (fun a => a) i = coreArithmeticDef_958 τ := by
  funext l
  exact (combinatorics_graph_eq_lem_4646 fun k => Sum.inl_injective.eq_iff.symm).trans (congrFun (h.type (.inl false)) _)

omit [Fintype ρ] [Fintype κ] in
theorem CoreArithmeticNs1458.row (h : CoreArithmeticNs1458 s τ r i) : card_le_of_mvpoly_poly_lem_20 (fun a => a) r = coreArithmeticDef_404 τ := by
  funext l
  exact (combinatorics_graph_eq_lem_4646 fun k => Sum.inr_injective.eq_iff.symm).trans (congrFun (h.type (.inl true)) _)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs770
