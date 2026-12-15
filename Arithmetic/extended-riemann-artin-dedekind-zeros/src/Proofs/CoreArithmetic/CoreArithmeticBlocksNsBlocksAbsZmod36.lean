module

public import Proofs.CoreArithmetic.CoreArithmeticBlocksNsBlocksCoreArithmeticStruct18

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticBlocksNs

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs810

section Blocks

variable {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_hyp_49496]
  [DecidableEq h_step_hyp_49496] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)


variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

def absZmodDef_36 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (F : ∀ α, ConvexMeasureNs1988 w (ZMod (Q α))) : ∀ β, ConvexMeasureNs1988 w (WittSubspaceNs122 e Q β)
  | .inl π => ConvexMeasureNs1988.coreArithmeticDef_34 fun α => F (inj e π α)
  | .inr i => F (e (Sum.inr i))


theorem convex_measure_eq_lem_936 {Γ ι : Type} [Fintype Γ] [Fintype ι] (F : ι → ConvexMeasureNs1988 w Γ) (X : towerBound → Γ) :
    (sum_le_of_fin_place_lem_28 F).Y X = core_arithmetic_prop_lem_1546 Finset.univ fun i => (F i).Y X := by
  unfold sum_le_of_fin_place_lem_28 core_arithmetic_prop_lem_1546
  generalize (Finset.univ : Finset ι).toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih]
    rfl

omit [DecidableEq σ] [DecidableEq Pl] [DecidableEq h_step_hyp_49496] in
theorem sum_eq_lem_288 {M : Type} [AddCommMonoid M] (f : σ → M) :
    ∑ α, f α = ∑ β : Pl ⊕ h_step_hyp_49496, Sum.elim (fun π => ∑ α₂ : CoreArithmeticStruct18, f (inj e π α₂)) (fun i => f (e (Sum.inr i))) β := by
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 1

theorem core_arithmetic_eq_of_zmod_lem_176 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (F : ∀ α, ConvexMeasureNs1988 w (ZMod (Q α))) (X : towerBound → Box Q)
    (hX : MatrixLinearNs1134 X) : (ConvexMeasureNs1988.coreArithmeticDef_34 F).Y X = (ConvexMeasureNs1988.coreArithmeticDef_34 (absZmodDef_36 e F)).Y fun o => combinatorics_graph_eq_lem_20 e Q (X o) := by
  have hU := (convex_measure_iff_lem_316 (E := fun α o => X o α)).mp hX
  obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 hU.2 (x := fun α => (F α).Y fun o => X o α)
    fun α => ⟨convex_measure_eq_lem_3976 ((F α).mean _ (hU.1 α)), (F α).fix _ (hU.1 α)⟩
  have core_arithmetic_eq_lem_15176 : ∀ β, (absZmodDef_36 e F β).Y (fun o => combinatorics_graph_eq_lem_20 e Q (X o) β) =
      Sum.elim (fun π => core_arithmetic_prop_lem_1546 Finset.univ fun α₂ : CoreArithmeticStruct18 => (F (inj e π α₂)).Y fun o => X o (inj e π α₂))
        (fun i => (F (e (Sum.inr i))).Y fun o => X o (e (Sum.inr i))) β := by
    rintro (π | i) <;> rfl
  show core_arithmetic_prop_lem_1546 Finset.univ (fun α => (F α).Y fun o => X o α) =
    core_arithmetic_prop_lem_1546 Finset.univ fun β => (absZmodDef_36 e F β).Y fun o => combinatorics_graph_eq_lem_20 e Q (X o) β
  rw [funext core_arithmetic_eq_lem_15176]
  refine hK.core_arithmetic_eq_of_sum_lem_12 (fun α _ => hmem α) ?_ ?_
  · rintro (π | i) _
    · exact AnalyticZeroFree.core_arithmetic_mem_lem_690 hK _ fun α₂ _ => hmem _
    · exact hmem _
  · intro z hz
    rw [sum_eq_lem_288 e]
    refine Finset.sum_congr rfl ?_
    rintro (π | i) _
    · exact (CombinatoricsGraphVarNs.sum_mem_lem_1902 hK hz fun α₂ _ => hmem _).symm
    · rfl

def zmodDef_122 (a : ℕ) (Q : σ → ℕ) (π : Pl) (Y : Box (e₂.matrix_linear_prop_lem_860 a (AlgebraicNumbers e Q π))) : ZMod (e.matrix_linear_prop_lem_860 a Q (e.up π)) :=
  ((Y (.inl ((), 0))).val : ZMod (e.matrix_linear_prop_lem_860 a Q (e.up π)))

def zmodDef_378 {m n : ℕ} [NeZero m] [NeZero n] (h : m = n) : ZMod m ≃ ZMod n where
  toFun x := (x.val : ZMod n)
  invFun y := (y.val : ZMod m)
  left_inv x := by
    subst h
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
  right_inv y := by
    subst h
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]

theorem core_arithmetic_prop_lem_676 {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ'] {f : Γ → Δ}
    (hf : CoreArithmeticNs118 f) (g : Δ ≃ Δ') : CoreArithmeticNs118 (g ∘ f) := by
  intro c
  have h1 := hf (g.symm c)
  have h2 : Nat.card {x // (g ∘ f) x = c} = Nat.card {x // f x = g.symm c} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [Equiv.eq_symm_apply])
  rw [h2, ← Fintype.card_congr g, h1]

theorem core_arithmetic_prop_lem_1320 (a : ℕ) (Q : σ → ℕ) [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (π : Pl) :
    CoreArithmeticNs118 (zmodDef_122 e a Q π) := by
  have h : zmodDef_122 e a Q π = zmodDef_378 (core_arithmetic_eq_lem_23236 e Q a π (Sum.inl ((), 0))).symm ∘ proj (Sum.inl ((), 0)) := rfl
  rw [h]
  exact core_arithmetic_prop_lem_676 (core_arithmetic_prop_lem_1512 _) _

def IsAbsZmodEqPred6 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (ha : e.MatrixLinearNs364 a Q)
    (J' : ∀ α, ConvexMeasureNs1988 w (ZMod (e.matrix_linear_prop_lem_860 a Q α))) (h_step_hyp_48312 : ∀ π, ConvexMeasureNs1988 w (ZMod (Q (e.lo π)))) : ∀ β, ConvexMeasureNs1988 w (AbsZmodStruct4 e a Q β)
  | .inl π => add (tensorLiouvilleDef_10 (zmodDef_122 e a Q π) (core_arithmetic_prop_lem_1320 e a Q π) (J' (e.up π)))
      (tensorLiouvilleDef_10 (e₂.IsZmodEqPred38 a) (e₂.convex_measure_prop_lem_1780 (core_arithmetic_eq_lem_8276 e ha π)) (h_step_hyp_48312 π))
  | .inr i => J' (e (Sum.inr i))


omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_hyp_49496] [DecidableEq h_step_hyp_49496] in
theorem zmod_eq_lem_896 {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) (x : ZMod n) :
    (((x.val : ZMod m)).val : ZMod n) = x := by
  subst h; simp

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_hyp_49496] [DecidableEq h_step_hyp_49496] in
theorem zmod_eq_lem_86 {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) (x : ZMod n) :
    ((x.val : ZMod m)).val = x.val := by
  subst h; simp

theorem core_arithmetic_eq_lem_23412 {Q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (π : Pl) (x : Box (e.matrix_linear_prop_lem_860 a Q)) :
    zmodDef_122 e a Q π (absZmodDef_28 e a Q x (.inl π)) = x (e.up π) :=
  zmod_eq_lem_896 (core_arithmetic_eq_lem_23236 e Q a π (.inl ((), 0))) (x (e.up π))

theorem core_arithmetic_eq_lem_24896 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (π : Pl)
    (x : Box (e.matrix_linear_prop_lem_860 a Q)) :
    e₂.IsZmodEqPred38 a (absZmodDef_28 e a Q x (.inl π) : Box (e₂.matrix_linear_prop_lem_860 a (AlgebraicNumbers e Q π))) = zmodDef_90 e a π x := by
  have h1 : ((absZmodDef_28 e a Q x (.inl π) : Box (e₂.matrix_linear_prop_lem_860 a (AlgebraicNumbers e Q π))) (e₂.up ())).val = (x (e.up π)).val :=
    zmod_eq_lem_86 (core_arithmetic_eq_lem_23236 e Q a π (.inl ((), 0))) (x (e.up π))
  have h2 : ((absZmodDef_28 e a Q x (.inl π) : Box (e₂.matrix_linear_prop_lem_860 a (AlgebraicNumbers e Q π))) (e₂.lo ())).val = (x (e.lo π)).val :=
    zmod_eq_lem_86 (core_arithmetic_eq_lem_23236 e Q a π (.inl ((), 1))) (x (e.lo π))
  have h3 : e₂.convexMeasureDef_160 a (absZmodDef_28 e a Q x (.inl π) : Box (e₂.matrix_linear_prop_lem_860 a (AlgebraicNumbers e Q π))) () = e.convexMeasureDef_160 a x π := by
    simp only [CombinatoricsGraphPairNs.convexMeasureDef_160, h1, h2]
  show ((e₂.convexMeasureDef_160 a (absZmodDef_28 e a Q x (.inl π) : Box (e₂.matrix_linear_prop_lem_860 a (AlgebraicNumbers e Q π))) () : ℕ) : ZMod (Q (e.lo π))) = _
  rw [h3]
  rfl

theorem core_arithmetic_eq_of_zmod_lem_78 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (ha : e.MatrixLinearNs364 a Q)
    (J' : ∀ α, ConvexMeasureNs1988 w (ZMod (e.matrix_linear_prop_lem_860 a Q α))) (h_step_hyp_48312 : ∀ π, ConvexMeasureNs1988 w (ZMod (Q (e.lo π)))) (X' : towerBound → Box (e.matrix_linear_prop_lem_860 a Q))
    (hX' : MatrixLinearNs1134 X') : (zmodDef_262 e ha J' h_step_hyp_48312).Y X' = (ConvexMeasureNs1988.coreArithmeticDef_34 (IsAbsZmodEqPred6 e ha J' h_step_hyp_48312)).Y fun o => absZmodDef_28 e a Q (X' o) := by
  have hW : MatrixLinearNs1134 fun o => absZmodDef_28 e a Q (X' o) := convex_measure_eq_lem_5558 (MatrixLinearNs370.convex_measure_eq_lem_4216 (IsCoreArithmeticPropPred40 e a Q)) X' hX'
  have hU := (convex_measure_iff_lem_316 (E := fun β o => absZmodDef_28 e a Q (X' o) β)).mp hW
  set x : Pl ⊕ h_step_hyp_49496 → w.A.M.F := fun β => (IsAbsZmodEqPred6 e ha J' h_step_hyp_48312 β).Y fun o => absZmodDef_28 e a Q (X' o) β with hx
  obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 hU.2 (x := x)
    fun β => ⟨convex_measure_eq_lem_3976 ((IsAbsZmodEqPred6 e ha J' h_step_hyp_48312 β).mean _ (hU.1 β)), (IsAbsZmodEqPred6 e ha J' h_step_hyp_48312 β).fix _ (hU.1 β)⟩
  have matrix_linear_eq_lem_8968 : ∀ π, (add (tensorLiouvilleDef_10 (proj (e.up π)) (core_arithmetic_prop_lem_1512 _) (J' (e.up π)))
      (tensorLiouvilleDef_10 (zmodDef_90 e a π) (core_arithmetic_prop_lem_2238 e ha π) (h_step_hyp_48312 π))).Y X' = x (.inl π) := by
    intro π
    show (J' (e.up π)).Y (fun o => X' o (e.up π)) ⊞₂ (h_step_hyp_48312 π).Y (fun o => zmodDef_90 e a π (X' o)) =
      (J' (e.up π)).Y (fun o => zmodDef_122 e a Q π (absZmodDef_28 e a Q (X' o) (.inl π))) ⊞₂
        (h_step_hyp_48312 π).Y (fun o => e₂.IsZmodEqPred38 a (absZmodDef_28 e a Q (X' o) (.inl π) : Box (e₂.matrix_linear_prop_lem_860 a (AlgebraicNumbers e Q π))))
    simp only [core_arithmetic_eq_lem_23412, core_arithmetic_eq_lem_24896]
  have hA : core_arithmetic_prop_lem_1546 Finset.univ (fun π => x (.inl π)) ∈ K := AnalyticZeroFree.core_arithmetic_mem_lem_690 hK _ fun π _ => hmem _
  have hB : core_arithmetic_prop_lem_1546 Finset.univ (fun i => x (.inr i)) ∈ K := AnalyticZeroFree.core_arithmetic_mem_lem_690 hK _ fun i _ => hmem _
  have h2 := MatrixLinearNs370.core_arithmetic_eq_lem_11726 ![core_arithmetic_prop_lem_1546 Finset.univ (fun π => x (.inl π)), core_arithmetic_prop_lem_1546 Finset.univ (fun i => x (.inr i))]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  calc (zmodDef_262 e ha J' h_step_hyp_48312).Y X'
      = core_arithmetic_prop_lem_1546 Finset.univ (fun π => x (.inl π)) ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ (fun i => x (.inr i)) := by
        show (sum_le_of_fin_place_lem_28 _).Y X' ⊞₂ (sum_le_of_fin_place_lem_28 _).Y X' = _
        rw [convex_measure_eq_lem_936, convex_measure_eq_lem_936]
        congr 1
        · congr 1
          funext π
          exact matrix_linear_eq_lem_8968 π
    _ = core_arithmetic_prop_lem_1546 Finset.univ x := by
        rw [← h2]
        refine hK.core_arithmetic_eq_of_sum_lem_12 ?_ (fun β _ => hmem β) ?_
        · intro j _
          fin_cases j
          · exact hA
          · exact hB
        · intro z hz
          rw [Fin.sum_univ_two, Fintype.sum_sum_type]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [CombinatoricsGraphVarNs.sum_mem_lem_1902 hK hz fun π _ => hmem _, CombinatoricsGraphVarNs.sum_mem_lem_1902 hK hz fun i _ => hmem _]


end Blocks

end ArtinDedekindLSeries.CoreArithmeticBlocksNs
