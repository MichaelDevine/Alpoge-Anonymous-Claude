module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart44

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

export PlacedTensorLiouville.MatrixLinearNs370 (towerBound CoreArithmeticInjNs2 Loc card_abs_prod_le_lem MatrixLinearNs1134 Indep convex_measure_eq_lem_1760)
abbrev SchemesCurvesNs400 := PlacedTensorLiouville.SchemesCurvesNs400 CombinatoricsGraphNs16
noncomputable def absMeasurableDef {α : Type*} [MeasurableSpace α] (p q : Measure α) : ℝ := ⨆ A : Set α, |p.real A - q.real A|
noncomputable def expDef_50 (z : ℝ) : Measure ℤ := ProbabilityTheory.uniformOn (Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋)

structure ConvexMeasureNs2052 where
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  J : ℕ → ℝ
  matrix_eq_zero_lem_168 : Tendsto J atTop atTop
  n : ℕ

noncomputable def ConvexMeasureNs2052.P₀ (R : ConvexMeasureNs2052) (i : ℕ) : ℕ := ⌈R.J i ^ 10⌉₊
noncomputable def ConvexMeasureNs2052.logDef_22 (R : ConvexMeasureNs2052) (i : ℕ) : ℝ := Real.log (R.J i) ^ 2

abbrev convexMeasureDef_416 := ℕ → towerBound → ℤ
abbrev ProjectiveVarieties := ℕ → SchemesCurvesNs400
abbrev convexMeasureDef_58 := ℕ → ℤ

@[simp] theorem convex_measure_eq_lem_7034 (u : convexMeasureDef_58) (Z : convexMeasureDef_416) (i : ℕ) (ω : towerBound) : (u • Z) i ω = u i * Z i ω := rfl
instance : MulAction ProjectiveVarieties convexMeasureDef_416 where
  smul g Z i := convex_measure_eq_lem_1760 (g i) (Z i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
abbrev IsAbelianHeightsLePred24 (u : ℕ → ℕ) : convexMeasureDef_58 := fun i => (u i : ℤ)
instance (P : Nat.Primes) : Fact (P : ℕ).Prime := ⟨P.2⟩
instance (P : Nat.Primes) (n : ℕ) : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩

namespace ConvexMeasureNs2052
variable (R : ConvexMeasureNs2052)

noncomputable def convexMeasureDef_2 (f : ℕ → ℝ) : ℝ := limUnder (R.U : Filter ℕ) f
def ConvexMeasureNs178 (δ : ℕ → ℝ) : Prop := δ =O[(R.U : Filter ℕ)] fun i => 1 / R.J i
def ConvexMeasureNs834 (Z Z' : convexMeasureDef_416) : Prop := R.ConvexMeasureNs178 fun i => CoreArithmeticInjNs2.real {ω | Z i ω ≠ Z' i ω}
def ConvexMeasureNs752 {σ : Type} [Fintype σ] (Z Z' : σ → convexMeasureDef_416) : Prop :=
  R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω α => Z α i ω) (CoreArithmeticInjNs2.map fun ω α => Z' α i ω)
noncomputable def matrix_linear_le_lem_4 (z : ℕ → ℝ) : ℝ := R.convexMeasureDef_2 fun i => z i / R.J i
def ConvexMeasureNs764 (z : ℕ → ℝ) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), R.logDef_22 i ≤ z i) ∧ ∃ c < 2, ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i
def ConvexMeasureNs52 {σ : Type} [Fintype σ] (Z : σ → convexMeasureDef_416) (z : σ → ℕ → ℝ) : Prop :=
  (∀ α i, Loc (Z α i)) ∧ (∀ α, R.ConvexMeasureNs764 (z α)) ∧
    R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω α => Z α i ω) (Measure.pi fun α => expDef_50 (z α i))
def ConvexMeasureNs40 (Z : convexMeasureDef_416) (z : ℕ → ℝ) : Prop := R.ConvexMeasureNs52 (fun _ : Unit => Z) fun _ => z
def IsConvexMeasureEqPred190 {σ : Type} [Fintype σ] (Z : σ → convexMeasureDef_416) (Q : σ → ℕ → ℕ) : Prop :=
  R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω α => Z α i ω % Q α i)
    (Measure.pi fun α => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (Q α i)))
def ConvexMeasureNs88 (u : convexMeasureDef_58) : Prop := ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i)
def Below (Y : convexMeasureDef_416) (N : ℕ → ℝ) : Prop := R.ConvexMeasureNs178 fun i => CoreArithmeticInjNs2.real {ω | N i < |(Y i ω : ℝ)|}

noncomputable def coreArithmeticDef_804 (i : ℕ) : Finset ℕ := (Finset.Icc (R.P₀ i) ⌊2 * R.J i ^ 10⌋₊).filter Nat.Prime
noncomputable def tendstoCardNcardDef (A : Set (ℕ × ℕ)) (i : ℕ) : ℝ :=
  (({P | P ∈ R.coreArithmeticDef_804 i ∧ (i, P) ∉ A} : Set ℕ).ncard : ℝ) / (R.coreArithmeticDef_804 i).card
theorem tendsto_subset_lem : Tendsto (R.tendstoCardNcardDef Set.univ) (R.U : Filter ℕ) (𝓝 0) := by
  have h0 : R.tendstoCardNcardDef Set.univ = fun _ => 0 := by
    funext i
    simp [tendstoCardNcardDef]
  rw [h0]
  exact tendsto_const_nhds
theorem tendsto_prop_lem_50 {A B : Set (ℕ × ℕ)} (h : Tendsto (R.tendstoCardNcardDef A) (R.U : Filter ℕ) (𝓝 0)) (hAB : A ⊆ B) :
    Tendsto (R.tendstoCardNcardDef B) (R.U : Filter ℕ) (𝓝 0) := by
  have hle : ∀ i, R.tendstoCardNcardDef B i ≤ R.tendstoCardNcardDef A i := by
    intro i
    have hfin : ({P | P ∈ R.coreArithmeticDef_804 i ∧ (i, P) ∉ A} : Set ℕ).Finite :=
      (R.coreArithmeticDef_804 i).finite_toSet.subset fun P hP => hP.1
    have hsub : ({P | P ∈ R.coreArithmeticDef_804 i ∧ (i, P) ∉ B} : Set ℕ) ⊆ {P | P ∈ R.coreArithmeticDef_804 i ∧ (i, P) ∉ A} :=
      fun P hP => ⟨hP.1, fun hA => hP.2 (hAB hA)⟩
    unfold tendstoCardNcardDef
    gcongr
  exact squeeze_zero (fun i => by unfold tendstoCardNcardDef; positivity) hle h
theorem tendsto_prop_lem {A B : Set (ℕ × ℕ)} (h : Tendsto (R.tendstoCardNcardDef A) (R.U : Filter ℕ) (𝓝 0))
    (h' : Tendsto (R.tendstoCardNcardDef B) (R.U : Filter ℕ) (𝓝 0)) : Tendsto (R.tendstoCardNcardDef (A ∩ B)) (R.U : Filter ℕ) (𝓝 0) := by
  have hsum : Tendsto (fun i => R.tendstoCardNcardDef A i + R.tendstoCardNcardDef B i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using h.add h'
  apply squeeze_zero (fun i => by unfold tendstoCardNcardDef; positivity) _ hsum
  intro i
  have hunion : ({P | P ∈ R.coreArithmeticDef_804 i ∧ (i, P) ∉ A ∩ B} : Set ℕ) ⊆
      {P | P ∈ R.coreArithmeticDef_804 i ∧ (i, P) ∉ A} ∪ {P | P ∈ R.coreArithmeticDef_804 i ∧ (i, P) ∉ B} := by
    rintro P ⟨hw, hAB⟩
    by_cases hA : (i, P) ∈ A
    · exact Or.inr ⟨hw, fun hB => hAB ⟨hA, hB⟩⟩
    · exact Or.inl ⟨hw, hA⟩
  have hfin : ({P | P ∈ R.coreArithmeticDef_804 i ∧ (i, P) ∉ A} ∪ {P | P ∈ R.coreArithmeticDef_804 i ∧ (i, P) ∉ B} : Set ℕ).Finite :=
    (R.coreArithmeticDef_804 i).finite_toSet.subset fun P hP => hP.elim (fun h => h.1) (fun h => h.1)
  have hcard : (({P | P ∈ R.coreArithmeticDef_804 i ∧ (i, P) ∉ A ∩ B} : Set ℕ).ncard : ℝ) ≤
      ({P | P ∈ R.coreArithmeticDef_804 i ∧ (i, P) ∉ A} : Set ℕ).ncard + ({P | P ∈ R.coreArithmeticDef_804 i ∧ (i, P) ∉ B} : Set ℕ).ncard := by
    exact_mod_cast (Set.ncard_le_ncard hunion hfin).trans (Set.ncard_union_le _ _)
  unfold tendstoCardNcardDef
  rw [← add_div]
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)
def convexMeasureDef_102 : Filter (ℕ × ℕ) where
  sets := {A | Tendsto (R.tendstoCardNcardDef A) (R.U : Filter ℕ) (𝓝 0)}
  univ_sets := R.tendsto_subset_lem
  sets_of_superset := R.tendsto_prop_lem_50
  inter_sets := R.tendsto_prop_lem
def primeDef_32 : Filter (ℕ × Nat.Primes) := R.convexMeasureDef_102.comap fun p => (p.1, p.2.1)
def ConvexMeasureNs588 {σ : Type} [Fintype σ] (Z : σ → convexMeasureDef_416) : Prop :=
  (fun p : ℕ × ℕ => absMeasurableDef (CoreArithmeticInjNs2.map fun ω α => Z α p.1 ω % (p.2 : ℤ) ^ R.n)
    (Measure.pi fun _ => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) ((p.2 : ℤ) ^ R.n)))) =O[R.convexMeasureDef_102]
    fun p => 1 / R.J p.1

def ConvexMeasureNs492 {τ : Type} [Fintype τ] (Z : convexMeasureDef_416) (V : τ → convexMeasureDef_416) : Prop :=
  R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z i ω, fun β => V β i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map fun ω β => V β i ω))
def IsAbsEqPred2 (Q : ℕ → ℕ) (Z Z' : convexMeasureDef_416) : Prop := R.ConvexMeasureNs178 fun i => CoreArithmeticInjNs2.real {ω | ¬ Z i ω ≡ Z' i ω [ZMOD Q i]}
def CoreArithmeticNs1252 {σ : Type} [Fintype σ] (Z : σ → convexMeasureDef_416) (t : σ → ℝ) : Prop :=
  ∀ Q : σ → ℕ → ℕ, (∀ α i, 1 ≤ Q α i) → (∀ α, R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 (Q α))) →
    (∀ α, Q α = 1 ∨ R.matrix_linear_le_lem_4 (fun i => Real.log (Q α i)) < t α) → R.IsConvexMeasureEqPred190 Z Q
def ConvexMeasureNs1482 {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_416)
    (E : ∀ p : ℕ × Nat.Primes, σ → towerBound → ZMod ((p.2 : ℕ) ^ R.n)) : Prop :=
  (∀ᶠ p in R.primeDef_32, MatrixLinearNs1134 fun ω α => E p α ω) ∧
    (fun p : ℕ × Nat.Primes => card_abs_prod_le_lem fun ω => ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod ((p.2 : ℕ) ^ R.n))) =O[R.primeDef_32]
      fun p => 1 / R.J p.1

def ConvexMeasureNs1580 {ι : Type} (H : ι → Set ProjectiveVarieties) : Prop :=
  ∃ (g : ProjectiveVarieties) (I : ι → ℕ → Finset CombinatoricsGraphNs16), (∀ i, Pairwise fun a b => Disjoint (I a i) (I b i)) ∧
    ∀ a, H a = {h | ∀ i ω, ∀ m ∈ I a i, ((g i)⁻¹ * h i * g i : SchemesCurvesNs400).1 ω m = ω m}
end ConvexMeasureNs2052

end PlacedTensorLiouville.Heights
