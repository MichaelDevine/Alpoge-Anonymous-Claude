module

public import Proofs.CoreArithmetic.MatrixLinearNs116CoreArithmeticLt
public import Proofs.CoreArithmetic.CoreArithmeticNs1186CombinatoricsGraphLe
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ArtinDedekindLSeries.Local2.CoreArithmeticNs3248.CombinatoricsGraphNs254

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 AnalyticZeroFree.Field ArtinDedekindLSeries.Local2.CoreArithmeticNs3248

variable {S : CoreArithmeticNs3722} {D : Type} [Fintype D] [DecidableEq D]

abbrev CombinatoricsGraphStruct34 (S : CoreArithmeticNs3722) (D : Type) : Type := convexMeasureDef_696 D S.cardSumZmodDef × ((j : Fin S.r) → convexMeasureDef_696 D (S.N (j + 1)))

def IsCombinatoricsGraphEqZeroPred6 (p : CombinatoricsGraphStruct34 S D) (j : ℕ) (c : D) : ℤ :=
  if h0 : j = 0 then (S.Ω : ℤ) * ((p.1 c).val : ℤ)
  else if h : j ≤ S.r then ((p.2 ⟨j - 1, by omega⟩ c).val : ℤ) else 0

def zmodDef_244 (p : CombinatoricsGraphStruct34 S D) : (j : Fin S.r) → convexMeasureDef_696 D (S.IsSubmoduleIffPred60 j) := fun j c =>
  ((IsCombinatoricsGraphEqZeroPred6 p j c / S.P + IsCombinatoricsGraphEqZeroPred6 p (j + 1) c : ℤ) : ZMod (S.IsSubmoduleIffPred60 j))

theorem combinatorics_graph_eq_lem_2902 : S.N S.r = S.w * S.P ^ (S.r + S.a) := by
  simp only [CoreArithmeticNs3722.N, CoreArithmeticNs3722.Ω, Nat.sub_self, zero_mul, add_zero]
  ring

def artin_galois_eq_lem_9474 (p : CombinatoricsGraphStruct34 S D) : D → Fin (S.P ^ (S.r + S.a)) := fun c =>
  ⟨(p.2 ⟨S.r - 1, by have := S.prop_fld_2116; omega⟩ c).val / S.w, by
    refine (Nat.div_lt_iff_lt_mul S.prop_fld_66).2 ?_
    have h1 : (p.2 ⟨S.r - 1, by have := S.prop_fld_2116; omega⟩ c).val < S.N (S.r - 1 + 1) := ZMod.val_lt _
    have h2 : S.r - 1 + 1 = S.r := by have := S.prop_fld_2116; omega
    have h3 : S.N (S.r - 1 + 1) = S.w * S.P ^ (S.r + S.a) := by rw [h2, combinatorics_graph_eq_lem_2902]
    rw [mul_comm]
    exact h1.trans_eq h3⟩

def IsPolyCoeffNatDegNeZeroPred (S : CoreArithmeticNs3722) (D : Type) [Fintype D] [DecidableEq D] (p : CombinatoricsGraphStruct34 S D) :
    ((j : Fin S.r) → convexMeasureDef_696 D (S.IsSubmoduleIffPred60 j)) × Fin (Fintype.card (D → Fin (S.P ^ (S.r + S.a)))) :=
  (zmodDef_244 p, Fintype.equivFin _ (artin_galois_eq_lem_9474 p))

theorem inj_eq_lem_190 : Function.Injective (IsPolyCoeffNatDegNeZeroPred S D) := by
  intro p p' h
  simp only [IsPolyCoeffNatDegNeZeroPred, Prod.mk.injEq] at h
  obtain ⟨hH, hT⟩ := h
  have hT' := (Fintype.equivFin _).injective hT
  have key : ∀ c, ∀ j ≤ S.r, IsCombinatoricsGraphEqZeroPred6 p j c = IsCombinatoricsGraphEqZeroPred6 p' j c := by
    intro c
    refine CoreArithmeticNs1186.combinatorics_graph_le_lem_650 S (fun j => IsCombinatoricsGraphEqZeroPred6 p j c) (fun j => IsCombinatoricsGraphEqZeroPred6 p' j c) ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨((p.1 c).val : ℤ), Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _, by simp [IsCombinatoricsGraphEqZeroPred6]⟩
    · exact ⟨((p'.1 c).val : ℤ), Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _, by simp [IsCombinatoricsGraphEqZeroPred6]⟩
    · intro j h1 h2
      have hj0 : j ≠ 0 := by omega
      have e : j - 1 + 1 = j := by omega
      simp only [IsCombinatoricsGraphEqZeroPred6, hj0, h2, dif_neg, dif_pos, not_false_eq_true]
      refine ⟨Int.natCast_nonneg _, ?_⟩
      have := ZMod.val_lt (p.2 ⟨j - 1, by omega⟩ c)
      have e2 : S.N (j - 1 + 1) = S.N j := by rw [e]
      exact_mod_cast this.trans_eq e2
    · intro j h1 h2
      have hj0 : j ≠ 0 := by omega
      have e : j - 1 + 1 = j := by omega
      simp only [IsCombinatoricsGraphEqZeroPred6, hj0, h2, dif_neg, dif_pos, not_false_eq_true]
      refine ⟨Int.natCast_nonneg _, ?_⟩
      have := ZMod.val_lt (p'.2 ⟨j - 1, by omega⟩ c)
      have e2 : S.N (j - 1 + 1) = S.N j := by rw [e]
      exact_mod_cast this.trans_eq e2
    · intro j hj
      exact congrFun (congrFun hH ⟨j, hj⟩) c
    · have hr0 : S.r ≠ 0 := by have := S.prop_fld_2116; omega
      have hq := congrArg Fin.val (congrFun hT' c)
      simp only [artin_galois_eq_lem_9474] at hq
      simp only [IsCombinatoricsGraphEqZeroPred6, hr0, le_refl, dif_neg, dif_pos, not_false_eq_true]
      rw [← Int.natCast_div, ← Int.natCast_div, hq]
  refine Prod.ext (funext fun c => ?_) (funext fun i => funext fun c => ?_)
  · have h0 := key c 0 (Nat.zero_le _)
    simp only [IsCombinatoricsGraphEqZeroPred6, dif_pos] at h0
    have h_step_hyp_61992 : (S.Ω : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne S.Ω
    exact ZMod.val_injective _ (by exact_mod_cast mul_left_cancel₀ h_step_hyp_61992 h0)
  · have h1 := key c (i + 1) (by omega)
    have matrix_linear_eq_zero_lem_1390 : (i : ℕ) + 1 ≠ 0 := by omega
    have hir : (i : ℕ) + 1 ≤ S.r := by omega
    simp only [IsCombinatoricsGraphEqZeroPred6, matrix_linear_eq_zero_lem_1390, hir, dif_neg, dif_pos, not_false_eq_true, Nat.add_sub_cancel] at h1
    exact ZMod.val_injective _ (by exact_mod_cast h1)

theorem card_eq_lem_10 : Fintype.card (CombinatoricsGraphStruct34 S D) =
    Fintype.card (((j : Fin S.r) → convexMeasureDef_696 D (S.IsSubmoduleIffPred60 j)) × Fin (Fintype.card (D → Fin (S.P ^ (S.r + S.a))))) := by
  have hN : ∀ j, S.N j = S.P * S.IsSubmoduleIffPred60 j := MatrixLinearNs116.core_arithmetic_lt_lem_248 S
  have h0 : ∏ j : Fin S.r, S.N j = S.P ^ S.r * ∏ j : Fin S.r, S.IsSubmoduleIffPred60 j := by
    simp only [hN, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : (∏ j : Fin S.r, S.N j) * S.N S.r = S.N 0 * ∏ j : Fin S.r, S.N (j + 1) := by
    have a := Fin.prod_univ_castSucc (fun j : Fin (S.r + 1) => S.N j)
    have b := Fin.prod_univ_succ (fun j : Fin (S.r + 1) => S.N j)
    simp only [Fin.coe_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ] at a b
    rw [← a, b]
  rw [MatrixLinearNs116.core_arithmetic_eq_lem_10904, combinatorics_graph_eq_lem_2902, h0] at h1
  have hpos : 0 < S.P ^ S.r * S.w := Nat.mul_pos (pow_pos (MatrixLinearNs116.core_arithmetic_lt_lem_72 S) _) S.prop_fld_66
  have hbase : S.cardSumZmodDef * ∏ j : Fin S.r, S.N (j + 1) = (∏ j : Fin S.r, S.IsSubmoduleIffPred60 j) * S.P ^ (S.r + S.a) := by
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    calc S.P ^ S.r * S.w * (S.cardSumZmodDef * ∏ j : Fin S.r, S.N (j + 1))
        = S.Ω * S.cardSumZmodDef * ∏ j : Fin S.r, S.N (j + 1) := by simp only [CoreArithmeticNs3722.Ω]; ring
      _ = S.P ^ S.r * (∏ j : Fin S.r, S.IsSubmoduleIffPred60 j) * (S.w * S.P ^ (S.r + S.a)) := h1.symm
      _ = S.P ^ S.r * S.w * ((∏ j : Fin S.r, S.IsSubmoduleIffPred60 j) * S.P ^ (S.r + S.a)) := by ring
  simp only [CombinatoricsGraphStruct34, Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simp only [Finset.prod_const, Finset.card_univ]
  rw [Finset.prod_pow, Finset.prod_pow, ← mul_pow, ← pow_mul, pow_mul, ← mul_pow, hbase]

def cardDef_22 (S : CoreArithmeticNs3722) (D : Type) [Fintype D] [DecidableEq D] :
    CombinatoricsGraphStruct34 S D ≃ ((j : Fin S.r) → convexMeasureDef_696 D (S.IsSubmoduleIffPred60 j)) × Fin (Fintype.card (D → Fin (S.P ^ (S.r + S.a)))) :=
  Equiv.ofBijective (IsPolyCoeffNatDegNeZeroPred S D) ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj_eq_lem_190, card_eq_lem_10⟩)

variable (L : CoreArithmeticNs2822 S D)

theorem combinatorics_graph_eq_lem_276 : MatrixLinearNs1134 fun ω => (L.V ω, L.A ω) := by
  have h1 := convex_measure_eq_lem_7358 (E := fun ω => L.IsAbsLePred26 ω) (E' := fun ω => (L.V ω, L.A ω, L.U ω)) L.deriv_norm_eventually_lem
  have h2 := convex_measure_eq_lem_4042 h1 (Equiv.prodAssoc _ _ _).symm
  exact convex_measure_eq_lem_6298 (E := fun ω => (L.V ω, L.A ω)) (E' := fun ω => L.U ω) h2

theorem combinatorics_graph_eq_lem_5142 (ω : towerBound) : cardDef_22 S D (L.V ω, L.A ω) =
    ((fun j : Fin S.r => L.H j ω), Fintype.equivFin _ (artin_galois_eq_lem_9474 (L.V ω, L.A ω))) :=
  rfl

theorem core_arithmetic_exists_lem_1200 : MatrixLinearNs1134 fun ω (j : Fin S.r) => L.H j ω := by
  have h := convex_measure_eq_lem_4042 (combinatorics_graph_eq_lem_276 L) (cardDef_22 S D)
  simp only [combinatorics_graph_eq_lem_5142] at h
  exact convex_measure_eq_lem_6298 h

theorem core_arithmetic_exists_lem_1018 : ∃ (m : ℕ) (C : towerBound → Fin m),
    MatrixLinearNs1134 (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) ∧ IsConvexMeasureEqPred184 C (fun ω => (L.V ω, L.A ω)) ∧
      IsConvexMeasureEqPred184 (fun ω => (L.V ω, L.A ω)) (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) := by
  have h := convex_measure_eq_lem_4042 (combinatorics_graph_eq_lem_276 L) (cardDef_22 S D)
  simp only [combinatorics_graph_eq_lem_5142] at h
  refine ⟨_, fun ω => Fintype.equivFin _ (artin_galois_eq_lem_9474 (L.V ω, L.A ω)), h,
    convex_measure_exists_lem_434 (fun ω => (L.V ω, L.A ω)) (fun p => Fintype.equivFin _ (artin_galois_eq_lem_9474 p)), ?_⟩
  intro ω ω' e
  refine (cardDef_22 S D).injective ?_
  rw [combinatorics_graph_eq_lem_5142, combinatorics_graph_eq_lem_5142]
  exact e

end ArtinDedekindLSeries.Local2.CoreArithmeticNs3248.CombinatoricsGraphNs254
