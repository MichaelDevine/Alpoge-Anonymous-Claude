module

public import Proofs.CoreArithmetic.CoreArithmeticNs810SumLeFin
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs128CardEq632
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72
public import Proofs.CoreArithmetic.AnalyticZeroFreeSumEq394
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticMem
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticBlocksNs

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs810

abbrev CoreArithmeticStruct18 : Type := (Unit × Fin 2) ⊕ Empty

def e₂ : CombinatoricsGraphPairNs Unit Empty CoreArithmeticStruct18 := Equiv.refl _

section Blocks

variable {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_hyp_49496]
  [DecidableEq h_step_hyp_49496] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

def inj (π : Pl) (α : CoreArithmeticStruct18) : σ :=
  e (Sum.elim (fun p : Unit × Fin 2 => (Sum.inl (π, p.2) : (Pl × Fin 2) ⊕ h_step_hyp_49496)) (fun x : Empty => x.elim) α)

abbrev AlgebraicNumbers (Q : σ → ℕ) (π : Pl) : CoreArithmeticStruct18 → ℕ := fun α => Q (inj e π α)

theorem core_arithmetic_eq_lem_23236 (Q : σ → ℕ) (a : ℕ) (π : Pl) (α : CoreArithmeticStruct18) :
    e.matrix_linear_prop_lem_860 a Q (inj e π α) = e₂.matrix_linear_prop_lem_860 a (AlgebraicNumbers e Q π) α := by
  rcases α with ⟨u, i⟩ | x
  · simp [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860, inj, e₂, AlgebraicNumbers]
  · exact x.elim

instance h_step_hyp_3326 (Q : σ → ℕ) (a : ℕ) [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (π : Pl) (α : CoreArithmeticStruct18) :
    NeZero (e₂.matrix_linear_prop_lem_860 a (AlgebraicNumbers e Q π) α) :=
  ⟨by rw [← core_arithmetic_eq_lem_23236]; exact NeZero.ne _⟩

def WittSubspaceNs122 (Q : σ → ℕ) : Pl ⊕ h_step_hyp_49496 → Type :=
  Sum.elim (fun π => Box (AlgebraicNumbers e Q π)) (fun i => ZMod (Q (e (Sum.inr i))))

def AbsZmodStruct4 (a : ℕ) (Q : σ → ℕ) : Pl ⊕ h_step_hyp_49496 → Type :=
  Sum.elim (fun π => Box (e₂.matrix_linear_prop_lem_860 a (AlgebraicNumbers e Q π))) (fun i => ZMod (e.matrix_linear_prop_lem_860 a Q (e (Sum.inr i))))

instance h_step_hyp_284 (Q : σ → ℕ) [∀ α, NeZero (Q α)] : ∀ β, Fintype (WittSubspaceNs122 e Q β)
  | .inl _ => inferInstanceAs (Fintype (Box _))
  | .inr _ => inferInstanceAs (Fintype (ZMod _))

instance h_step_hyp_6518 (a : ℕ) (Q : σ → ℕ) [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] : ∀ β, Fintype (AbsZmodStruct4 e a Q β)
  | .inl _ => inferInstanceAs (Fintype (Box _))
  | .inr _ => inferInstanceAs (Fintype (ZMod _))

def combinatorics_graph_eq_lem_20 (Q : σ → ℕ) (X : Box Q) : ∀ β, WittSubspaceNs122 e Q β
  | .inl π => fun α => X (inj e π α)
  | .inr i => X (e (Sum.inr i))

def IsAbsZmodEqPred4 (Q : σ → ℕ) (Z : ∀ β, WittSubspaceNs122 e Q β) : Box Q := fun α =>
  match e.symm α with
  | .inl (π, i) => (((Z (.inl π) : Box (AlgebraicNumbers e Q π)) (.inl ((), i))).val : ZMod (Q α))
  | .inr i => ((Z (.inr i) : ZMod (Q (e (Sum.inr i)))).val : ZMod (Q α))

def IsCoreArithmeticPropPred4 (Q : σ → ℕ) [∀ α, NeZero (Q α)] : Box Q ≃ ∀ β, WittSubspaceNs122 e Q β where
  toFun := combinatorics_graph_eq_lem_20 e Q
  invFun := IsAbsZmodEqPred4 e Q
  left_inv := by
    intro X
    funext α
    obtain ⟨p, rfl⟩ := e.surjective α
    rcases p with ⟨π, i⟩ | i
    · simp only [IsAbsZmodEqPred4, combinatorics_graph_eq_lem_20, inj, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val _
    · simp only [IsAbsZmodEqPred4, combinatorics_graph_eq_lem_20, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val _
  right_inv := by
    intro Z
    funext β
    rcases β with π | i
    · funext α
      rcases α with ⟨⟨⟩, i⟩ | x
      · simp only [IsAbsZmodEqPred4, combinatorics_graph_eq_lem_20, inj, Sum.elim_inl, Equiv.symm_apply_apply]
        exact ZMod.natCast_zmod_val (Z (Sum.inl π) (Sum.inl ((), i)) : ZMod (Q (e (Sum.inl (π, i)))))
      · exact x.elim
    · simp only [IsAbsZmodEqPred4, combinatorics_graph_eq_lem_20, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val (Z (Sum.inr i) : ZMod (Q (e (Sum.inr i))))

theorem abs_zmod_eq_lem_14 {n m : ℕ} (h : n = m) (x : ZMod n) : ((x.val : ZMod m)).val = x.val := by
  subst h
  rw [ZMod.val_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : NeZero n := ⟨hn.ne'⟩
    exact Nat.mod_eq_of_lt (ZMod.val_lt x)

def absZmodDef_28 (a : ℕ) (Q : σ → ℕ) (X' : Box (e.matrix_linear_prop_lem_860 a Q)) : ∀ β, AbsZmodStruct4 e a Q β
  | .inl π => fun α => ((X' (inj e π α)).val : ZMod (e₂.matrix_linear_prop_lem_860 a (AlgebraicNumbers e Q π) α))
  | .inr i => X' (e (Sum.inr i))

def IsAbsZmodEqPred (a : ℕ) (Q : σ → ℕ) (Z : ∀ β, AbsZmodStruct4 e a Q β) : Box (e.matrix_linear_prop_lem_860 a Q) := fun α =>
  match e.symm α with
  | .inl (π, i) => (((Z (.inl π) : Box (e₂.matrix_linear_prop_lem_860 a (AlgebraicNumbers e Q π))) (.inl ((), i))).val : ZMod (e.matrix_linear_prop_lem_860 a Q α))
  | .inr i => ((Z (.inr i) : ZMod (e.matrix_linear_prop_lem_860 a Q (e (Sum.inr i)))).val : ZMod (e.matrix_linear_prop_lem_860 a Q α))

def IsCoreArithmeticPropPred40 (a : ℕ) (Q : σ → ℕ) [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] : Box (e.matrix_linear_prop_lem_860 a Q) ≃ ∀ β, AbsZmodStruct4 e a Q β where
  toFun := absZmodDef_28 e a Q
  invFun := IsAbsZmodEqPred e a Q
  left_inv := by
    intro X
    funext α
    obtain ⟨p, rfl⟩ := e.surjective α
    rcases p with ⟨π, i⟩ | i
    · simp only [IsAbsZmodEqPred, absZmodDef_28, Equiv.symm_apply_apply]
      rw [abs_zmod_eq_lem_14 (core_arithmetic_eq_lem_23236 e Q a π (Sum.inl ((), i)))]
      exact ZMod.natCast_zmod_val _
    · simp only [IsAbsZmodEqPred, absZmodDef_28, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val _
  right_inv := by
    intro Z
    funext β
    rcases β with π | i
    · funext α
      rcases α with ⟨⟨⟩, i⟩ | x
      · have h := abs_zmod_eq_lem_14 (core_arithmetic_eq_lem_23236 e Q a π (Sum.inl ((), i))).symm
          (Z (Sum.inl π) (Sum.inl ((), i)) : ZMod (e₂.matrix_linear_prop_lem_860 a (AlgebraicNumbers e Q π) (Sum.inl ((), i))))
        show ((IsAbsZmodEqPred e a Q Z (e (Sum.inl (π, i)))).val : ZMod (e₂.matrix_linear_prop_lem_860 a (AlgebraicNumbers e Q π) (Sum.inl ((), i)))) = _
        simp only [IsAbsZmodEqPred, Equiv.symm_apply_apply]
        erw [h]
        exact ZMod.natCast_zmod_val _
      · exact x.elim
    · simp only [IsAbsZmodEqPred, absZmodDef_28, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val (Z (Sum.inr i) : ZMod (e.matrix_linear_prop_lem_860 a Q (e (Sum.inr i))))

theorem core_arithmetic_eq_lem_8276 {Q : σ → ℕ} {a : ℕ} (ha : e.MatrixLinearNs364 a Q) (π : Pl) : e₂.MatrixLinearNs364 a (AlgebraicNumbers e Q π) := by
  exact ⟨ha.1, fun _ => ha.2 π⟩

theorem core_arithmetic_eq_lem_16696 (Q : σ → ℕ) (v : ℤ) (X : Box Q) (π : Pl) :
    combinatorics_graph_eq_lem_20 e Q (e.wittSubspaceDef_454 v X) (.inl π) = e₂.wittSubspaceDef_454 v (combinatorics_graph_eq_lem_20 e Q X (.inl π) : Box (AlgebraicNumbers e Q π)) := by
  funext α
  rcases α with ⟨⟨⟩, i⟩ | x
  · show e.absZmodDef v X (e (Sum.inl (π, i))) = e₂.absZmodDef v (combinatorics_graph_eq_lem_20 e Q X (Sum.inl π)) (Sum.inl ((), i))
    simp only [CombinatoricsGraphPairNs.absZmodDef, Equiv.symm_apply_apply, e₂, Equiv.refl_symm, Equiv.refl_apply]
    rfl
  · exact x.elim

theorem core_arithmetic_eq_lem_1644 (Q : σ → ℕ) (v : ℤ) (X : Box Q) (i : h_step_hyp_49496) :
    combinatorics_graph_eq_lem_20 e Q (e.wittSubspaceDef_454 v X) (.inr i) = combinatorics_graph_eq_lem_20 e Q X (.inr i) := by
  show e.absZmodDef v X (e (Sum.inr i)) = X (e (Sum.inr i))
  simp only [CombinatoricsGraphPairNs.absZmodDef, Equiv.symm_apply_apply]

theorem core_arithmetic_eq_lem_1418 (a : ℕ) (Q : σ → ℕ) (X' : Box (e.matrix_linear_prop_lem_860 a Q)) (π : Pl) (α : CoreArithmeticStruct18) :
    ((absZmodDef_28 e a Q X' (.inl π) : Box (e₂.matrix_linear_prop_lem_860 a (AlgebraicNumbers e Q π))) α).val = (X' (inj e π α)).val :=
  abs_zmod_eq_lem_14 (core_arithmetic_eq_lem_23236 e Q a π α) _

theorem core_arithmetic_eq_lem_20914 (a : ℕ) (Q : σ → ℕ) (X' : Box (e.matrix_linear_prop_lem_860 a Q)) (π : Pl) :
    e₂.convexMeasureDef_160 a (absZmodDef_28 e a Q X' (.inl π) : Box (e₂.matrix_linear_prop_lem_860 a (AlgebraicNumbers e Q π))) () = e.convexMeasureDef_160 a X' π := by
  unfold CombinatoricsGraphPairNs.convexMeasureDef_160
  rw [core_arithmetic_eq_lem_1418, core_arithmetic_eq_lem_1418]
  rfl

theorem core_arithmetic_eq_lem_25730 (a : ℕ) (Q : σ → ℕ) (wi : ℤ) (X' : Box (e.matrix_linear_prop_lem_860 a Q)) (π : Pl) :
    e₂.convexMeasureDef_702 a wi (absZmodDef_28 e a Q X' (.inl π) : Box (e₂.matrix_linear_prop_lem_860 a (AlgebraicNumbers e Q π))) () = e.convexMeasureDef_702 a wi X' π := by
  unfold CombinatoricsGraphPairNs.convexMeasureDef_702
  rw [core_arithmetic_eq_lem_20914, core_arithmetic_eq_lem_1418, core_arithmetic_eq_lem_1418]
  rfl

theorem core_arithmetic_eq_lem_19528 (Q : σ → ℕ) [∀ α, NeZero (Q α)] (a : ℕ) (wi : ℤ) (X' : Box (e.matrix_linear_prop_lem_860 a Q)) (π : Pl) :
    combinatorics_graph_eq_lem_20 e Q (e.ex a wi X') (.inl π) = e₂.ex a wi (absZmodDef_28 e a Q X' (.inl π) : Box (e₂.matrix_linear_prop_lem_860 a (AlgebraicNumbers e Q π))) := by
  funext α
  rcases α with ⟨⟨⟩, i⟩ | x
  · show e.ex a wi X' (e (Sum.inl (π, i))) = e₂.ex a wi (absZmodDef_28 e a Q X' (Sum.inl π)) (Sum.inl ((), i))
    have hs : e₂.symm (Sum.inl ((), i)) = Sum.inl ((), i) := rfl
    simp only [CombinatoricsGraphPairNs.ex, Equiv.symm_apply_apply, hs]
    rw [core_arithmetic_eq_lem_25730, core_arithmetic_eq_lem_20914]
    rfl
  · exact x.elim

theorem zmod_eq_lem_724 (Q : σ → ℕ) (a : ℕ) (wi : ℤ) (X' : Box (e.matrix_linear_prop_lem_860 a Q)) (i : h_step_hyp_49496) :
    combinatorics_graph_eq_lem_20 e Q (e.ex a wi X') (.inr i) =
      (((absZmodDef_28 e a Q X' (.inr i) : ZMod (e.matrix_linear_prop_lem_860 a Q (e (Sum.inr i))))).val : ZMod (Q (e (Sum.inr i)))) := by
  show e.ex a wi X' (e (Sum.inr i)) = _
  simp only [CombinatoricsGraphPairNs.ex, Equiv.symm_apply_apply]
  rfl

end Blocks

end ArtinDedekindLSeries.CoreArithmeticBlocksNs
