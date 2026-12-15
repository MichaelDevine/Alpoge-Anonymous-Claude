module
public import Proofs.CoreArithmetic.FieldCombinatoricsGraphEq
public import Proofs.CoreArithmetic.FieldZmodEq1158
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ArtinGaloisExists

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace CoreArithmeticNs512
open CoreArithmeticNs2578
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c)

def fourCycleEndpoints (MatrixLinearNs972 : ℕ) : Fin G.n ⊕ Fin 1 → ℕ := Sum.elim (fun k => G.CoreArithmeticNs3984 k) (fun _ => MatrixLinearNs972)

instance h_step_hyp_49328 (MatrixLinearNs972 : ℕ) [NeZero MatrixLinearNs972] (α : Fin G.n ⊕ Fin 1) : NeZero (fourCycleEndpoints G MatrixLinearNs972 α) := by
  rcases α with k | _
  · exact G.val_fld_3210 k
  · exact (inferInstance : NeZero MatrixLinearNs972)

def IsCardAbsSumLePred2 {MatrixLinearNs972 : ℕ} (T : towerBound → convexMeasureDef_696 D MatrixLinearNs972) : (α : Fin G.n ⊕ Fin 1) → towerBound → convexMeasureDef_696 D (fourCycleEndpoints G MatrixLinearNs972 α)
  | Sum.inl k => G.X k
  | Sum.inr _ => T

def coreArithmeticDef_646 {MatrixLinearNs972 : ℕ} (T : towerBound → convexMeasureDef_696 D MatrixLinearNs972) (j : ℕ) : towerBound → 𝓞 L :=
  if j < G.n then fun ω => core_arithmetic_iff_lem_206 b (G.X j ω) else fun ω => core_arithmetic_iff_lem_206 b (T ω)

def coreArithmeticDef_2490 (MatrixLinearNs972 : ℕ) : ((k : Fin G.n) → convexMeasureDef_696 D (G.CoreArithmeticNs3984 k)) × convexMeasureDef_696 D MatrixLinearNs972 →+
    ((α : Fin G.n ⊕ Fin 1) → convexMeasureDef_696 D (fourCycleEndpoints G MatrixLinearNs972 α)) where
  toFun p α := match α with
    | Sum.inl k => p.1 k
    | Sum.inr _ => p.2
  map_zero' := by funext α; rcases α with k | _ <;> rfl
  map_add' x y := by funext α; rcases α with k | _ <;> rfl

theorem surj_abs_eq_zero_lem (MatrixLinearNs972 : ℕ) : Function.Surjective (coreArithmeticDef_2490 G MatrixLinearNs972) := by
  intro f
  refine ⟨(fun k => f (Sum.inl k), f (Sum.inr 0)), ?_⟩
  funext α
  rcases α with k | i
  · rfl
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl

theorem core_arithmetic_eq_lem_14764 {MatrixLinearNs972 : ℕ} [NeZero MatrixLinearNs972] (T : towerBound → convexMeasureDef_696 D MatrixLinearNs972)
    (hT : MatrixLinearNs1134 fun ω => ((fun k : Fin G.n => G.X k ω), T ω)) :
    MatrixLinearNs1134 fun ω α => IsCardAbsSumLePred2 G T α ω := by
  have h := MatrixLinearNs1134.comp hT (convex_measure_prop_of_surj_lem_8 (coreArithmeticDef_2490 G MatrixLinearNs972) (surj_abs_eq_zero_lem G MatrixLinearNs972))
  have e : (fun ω α => IsCardAbsSumLePred2 G T α ω) = (coreArithmeticDef_2490 G MatrixLinearNs972) ∘ (fun ω => ((fun k : Fin G.n => G.X k ω), T ω)) := by
    funext ω α
    rcases α with k | _ <;> rfl
  rw [e]
  exact h

def coreArithmeticDef_916 : ((k : Fin G.n) → convexMeasureDef_696 D (G.CoreArithmeticNs3984 k)) × convexMeasureDef_696 D G.B₀ × convexMeasureDef_696 D G.PolynomialRingsNs134 × (Fin G.N → convexMeasureDef_696 D G.PolynomialRingsNs134 × convexMeasureDef_696 D G.B₀) →+
    ((k : Fin G.n) → convexMeasureDef_696 D (G.CoreArithmeticNs3984 k)) × convexMeasureDef_696 D G.B₀ where
  toFun p := (p.1, p.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

def coreArithmeticDef_1076 : ((k : Fin G.n) → convexMeasureDef_696 D (G.CoreArithmeticNs3984 k)) × convexMeasureDef_696 D G.B₀ × convexMeasureDef_696 D G.PolynomialRingsNs134 × (Fin G.N → convexMeasureDef_696 D G.PolynomialRingsNs134 × convexMeasureDef_696 D G.B₀) →+
    ((k : Fin G.n) → convexMeasureDef_696 D (G.CoreArithmeticNs3984 k)) × convexMeasureDef_696 D G.PolynomialRingsNs134 where
  toFun p := (p.1, p.2.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem core_arithmetic_eq_lem_21258 : MatrixLinearNs1134 fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω) :=
  MatrixLinearNs1134.comp G.deriv_norm_eventually_lem (convex_measure_prop_of_surj_lem_8 (coreArithmeticDef_916 G) (by rintro ⟨x, z⟩; exact ⟨(x, z, 0, 0), rfl⟩))

theorem core_arithmetic_le_lem_3954 : MatrixLinearNs1134 fun ω => ((fun k : Fin G.n => G.X k ω), G.R ω) :=
  MatrixLinearNs1134.comp G.deriv_norm_eventually_lem (convex_measure_prop_of_surj_lem_8 (coreArithmeticDef_1076 G) (by rintro ⟨x, z⟩; exact ⟨(x, 0, z, 0), rfl⟩))

theorem card_exists_lem_106 (k : ℕ) : G.B₀ ≤ G.CoreArithmeticNs3984 k := Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)

theorem card_ne_lem_28 {MatrixLinearNs972 : ℕ} [NeZero MatrixLinearNs972] (T : towerBound → convexMeasureDef_696 D MatrixLinearNs972)
    (hT : MatrixLinearNs1134 fun ω => ((fun k : Fin G.n => G.X k ω), T ω)) (m : ℕ) [NeZero m] (h_abs_le_hyp_60 : m ≤ G.B₀)
    (h_le_hyp_11174 : m ≤ MatrixLinearNs972) :
    ∃ F : towerBound → (Fin (G.n + 1) → convexMeasureDef_696 D m), MatrixLinearNs1134 F ∧ ∀ j : Fin (G.n + 1),
      card_abs_prod_le_lem (fun ω => F ω j ≠ zmodDef_370 b m (coreArithmeticDef_646 G T j ω)) ≤
        if (j : ℕ) < G.n then (Fintype.card D : ℝ) * m / G.B₀ else (Fintype.card D : ℝ) * m / MatrixLinearNs972 := by
  have hX := core_arithmetic_eq_lem_14764 G T hT
  have hm : ∀ α, m ≤ fourCycleEndpoints G MatrixLinearNs972 α := by
    rintro (k | _)
    · exact le_trans h_abs_le_hyp_60 (card_exists_lem_106 G k)
    · exact h_le_hyp_11174
  obtain ⟨F', Q, hu, -, he⟩ := core_arithmetic_exists_lem_980 (fun _ => b) hX (ConvexMeasureNs72.measurable_abs_eq_lem_2 ()) (ConvexMeasureNs72.convex_measure_eq_lem_6748 hX.1) hm
  beta_reduce at he
  let e : ((α : Fin G.n ⊕ Fin 1) → convexMeasureDef_696 D m × (D → Fin (fourCycleEndpoints G MatrixLinearNs972 α / m))) ≃
      ((Fin G.n ⊕ Fin 1) → convexMeasureDef_696 D m) × ((α : Fin G.n ⊕ Fin 1) → (D → Fin (fourCycleEndpoints G MatrixLinearNs972 α / m))) :=
    { toFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      invFun := fun p α => (p.1 α, p.2 α)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hF' : MatrixLinearNs1134 fun o α => F' α o :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := fun o α => Q α o) (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hu e)
  have absDef_164 : ∀ α, card_abs_prod_le_lem (fun o => F' α o ≠ zmodDef_370 b m (core_arithmetic_iff_lem_206 b (IsCardAbsSumLePred2 G T α o))) ≤
      Fintype.card D * (m : ℝ) / fourCycleEndpoints G MatrixLinearNs972 α := by
    intro α
    refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 ?_) (he α)
    intro o coeff_ne_zero_of_val_lem heq
    apply coeff_ne_zero_of_val_lem
    rw [heq, combinatorics_graph_eq_lem_3650, zmod_eq_zero_lem_72, add_zero, zmod_eq_lem_198]
  refine ⟨fun ω j => F' (finSumFinEquiv.symm j) ω,
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hF' (Equiv.arrowCongr finSumFinEquiv (Equiv.refl _)), ?_⟩
  rintro ⟨j, hj⟩
  simp only [Fin.val_mk]
  by_cases hjn : j < G.n
  · have hs : finSumFinEquiv.symm (⟨j, hj⟩ : Fin (G.n + 1)) = Sum.inl ⟨j, hjn⟩ :=
      finSumFinEquiv_symm_apply_castAdd (⟨j, hjn⟩ : Fin G.n)
    have hl : coreArithmeticDef_646 G T j = fun ω => core_arithmetic_iff_lem_206 b (IsCardAbsSumLePred2 G T (Sum.inl ⟨j, hjn⟩) ω) := by
      unfold coreArithmeticDef_646
      rw [ite_eq_left hjn]
      rfl
    rw [ite_eq_left hjn, hs, hl]
    refine le_trans (absDef_164 _) (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast G.core_arithmetic_lt_lem_826) ?_)
    exact_mod_cast card_exists_lem_106 G j
  · obtain rfl : j = G.n := by omega
    have hs : finSumFinEquiv.symm (⟨G.n, hj⟩ : Fin (G.n + 1)) = Sum.inr 0 :=
      finSumFinEquiv_symm_apply_natAdd (0 : Fin 1)
    have hl : coreArithmeticDef_646 G T G.n = fun ω => core_arithmetic_iff_lem_206 b (IsCardAbsSumLePred2 G T (Sum.inr 0) ω) := by
      unfold coreArithmeticDef_646
      rw [ite_eq_right (lt_irrefl _)]
      rfl
    rw [ite_eq_right (lt_irrefl _), hs, hl]
    exact absDef_164 _

theorem core_arithmetic_lt_of_sum_lem_4 (n : ℕ) (A B : ℝ) :
    ∑ j : Fin (n + 1), (if (j : ℕ) < n then A else B) = n * A + B := by
  rw [Fin.sum_univ_castSucc]
  simp [Fin.val_last]

end CoreArithmeticNs512
end AnalyticZeroFree.Field
