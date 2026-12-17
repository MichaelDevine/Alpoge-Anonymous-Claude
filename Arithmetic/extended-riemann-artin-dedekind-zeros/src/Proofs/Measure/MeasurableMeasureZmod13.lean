module

public import Proofs.General.AuxModule58

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

export aux_sym_4249.aux_sym_1256 (aux_sym_1797 aux_sym_7730 Loc aux_sym_297 AuxNs2909 Indep aux_decl_574)
abbrev aux_sym_4202 := aux_sym_4249.aux_sym_4202 aux_sym_247
noncomputable def aux_sym_5955 {α : Type*} [MeasurableSpace α] (p q : Measure α) : ℝ := ⨆ A : Set α, |p.real A - q.real A|
noncomputable def aux_decl_805 (z : ℝ) : Measure ℤ := ProbabilityTheory.uniformOn (Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋)

structure AuxNs6363 where
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  J : ℕ → ℝ
  aux_sym_5952 : Tendsto J atTop atTop
  n : ℕ

noncomputable def AuxNs6363.P₀ (R : AuxNs6363) (i : ℕ) : ℕ := ⌈R.J i ^ 10⌉₊
noncomputable def AuxNs6363.logDef_34 (R : AuxNs6363) (i : ℕ) : ℝ := Real.log (R.J i) ^ 2

abbrev auxDef_6683 := ℕ → aux_sym_1797 → ℤ
abbrev aux_sym_7646 := ℕ → aux_sym_4202
abbrev auxDef_283 := ℕ → ℤ

@[simp] theorem aux_eq_lem_15198 (u : auxDef_283) (Z : auxDef_6683) (i : ℕ) (ω : aux_sym_1797) : (u • Z) i ω = u i * Z i ω := rfl
instance : MulAction aux_sym_7646 auxDef_6683 where
  smul g Z i := aux_decl_574 (g i) (Z i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
abbrev aux_sym_2745 (u : ℕ → ℕ) : auxDef_283 := fun i => (u i : ℤ)
instance (P : Nat.Primes) : Fact (P : ℕ).Prime := ⟨P.2⟩
instance (P : Nat.Primes) (n : ℕ) : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩

namespace AuxNs6363
variable (R : AuxNs6363)

noncomputable def aux_decl_25 (f : ℕ → ℝ) : ℝ := limUnder (R.U : Filter ℕ) f
def AuxNs803 (δ : ℕ → ℝ) : Prop := δ =O[(R.U : Filter ℕ)] fun i => 1 / R.J i
def AuxNs2649 (Z Z' : auxDef_6683) : Prop := R.AuxNs803 fun i => aux_sym_7730.real {ω | Z i ω ≠ Z' i ω}
def AuxNs2429 {σ : Type} [Fintype σ] (Z Z' : σ → auxDef_6683) : Prop :=
  R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω α => Z α i ω) (aux_sym_7730.map fun ω α => Z' α i ω)
noncomputable def aux_decl_53 (z : ℕ → ℝ) : ℝ := R.aux_decl_25 fun i => z i / R.J i
def AuxNs2477 (z : ℕ → ℝ) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), R.logDef_34 i ≤ z i) ∧ ∃ c < 2, ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i
def AuxNs212 {σ : Type} [Fintype σ] (Z : σ → auxDef_6683) (z : σ → ℕ → ℝ) : Prop :=
  (∀ α i, Loc (Z α i)) ∧ (∀ α, R.AuxNs2477 (z α)) ∧
    R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω α => Z α i ω) (Measure.pi fun α => aux_decl_805 (z α i))
def AuxNs131 (Z : auxDef_6683) (z : ℕ → ℝ) : Prop := R.AuxNs212 (fun _ : Unit => Z) fun _ => z
def measureDef_13 {σ : Type} [Fintype σ] (Z : σ → auxDef_6683) (Q : σ → ℕ → ℕ) : Prop :=
  R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω α => Z α i ω % Q α i)
    (Measure.pi fun α => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (Q α i)))
def AuxNs408 (u : auxDef_283) : Prop := ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i)
def AuxNs1162 (Y : auxDef_6683) (N : ℕ → ℝ) : Prop := R.AuxNs803 fun i => aux_sym_7730.real {ω | N i < |(Y i ω : ℝ)|}

noncomputable def aux_sym_3054 (i : ℕ) : Finset ℕ := (Finset.Icc (R.P₀ i) ⌊2 * R.J i ^ 10⌋₊).filter Nat.Prime
noncomputable def aux_sym_182 (A : Set (ℕ × ℕ)) (i : ℕ) : ℝ :=
  (({P | P ∈ R.aux_sym_3054 i ∧ (i, P) ∉ A} : Set ℕ).ncard : ℝ) / (R.aux_sym_3054 i).card
theorem tendsto_nhds_lem_134 : Tendsto (R.aux_sym_182 Set.univ) (R.U : Filter ℕ) (𝓝 0) := by
  have h0 : R.aux_sym_182 Set.univ = fun _ => 0 := by
    funext i
    simp [aux_sym_182]
  rw [h0]
  exact tendsto_const_nhds
theorem tendsto_nhds_lem_308 {A B : Set (ℕ × ℕ)} (h : Tendsto (R.aux_sym_182 A) (R.U : Filter ℕ) (𝓝 0)) (hAB : A ⊆ B) :
    Tendsto (R.aux_sym_182 B) (R.U : Filter ℕ) (𝓝 0) := by
  have hle : ∀ i, R.aux_sym_182 B i ≤ R.aux_sym_182 A i := by
    intro i
    have hfin : ({P | P ∈ R.aux_sym_3054 i ∧ (i, P) ∉ A} : Set ℕ).Finite :=
      (R.aux_sym_3054 i).finite_toSet.subset fun P hP => hP.1
    have hsub : ({P | P ∈ R.aux_sym_3054 i ∧ (i, P) ∉ B} : Set ℕ) ⊆ {P | P ∈ R.aux_sym_3054 i ∧ (i, P) ∉ A} :=
      fun P hP => ⟨hP.1, fun hA => hP.2 (hAB hA)⟩
    unfold aux_sym_182
    gcongr
  exact squeeze_zero (fun i => by unfold aux_sym_182; positivity) hle h
theorem tendsto_nhds_lem_19 {A B : Set (ℕ × ℕ)} (h : Tendsto (R.aux_sym_182 A) (R.U : Filter ℕ) (𝓝 0))
    (h' : Tendsto (R.aux_sym_182 B) (R.U : Filter ℕ) (𝓝 0)) : Tendsto (R.aux_sym_182 (A ∩ B)) (R.U : Filter ℕ) (𝓝 0) := by
  have hsum : Tendsto (fun i => R.aux_sym_182 A i + R.aux_sym_182 B i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using h.add h'
  apply squeeze_zero (fun i => by unfold aux_sym_182; positivity) _ hsum
  intro i
  have hunion : ({P | P ∈ R.aux_sym_3054 i ∧ (i, P) ∉ A ∩ B} : Set ℕ) ⊆
      {P | P ∈ R.aux_sym_3054 i ∧ (i, P) ∉ A} ∪ {P | P ∈ R.aux_sym_3054 i ∧ (i, P) ∉ B} := by
    rintro P ⟨hw, hAB⟩
    by_cases hA : (i, P) ∈ A
    · exact Or.inr ⟨hw, fun hB => hAB ⟨hA, hB⟩⟩
    · exact Or.inl ⟨hw, hA⟩
  have hfin : ({P | P ∈ R.aux_sym_3054 i ∧ (i, P) ∉ A} ∪ {P | P ∈ R.aux_sym_3054 i ∧ (i, P) ∉ B} : Set ℕ).Finite :=
    (R.aux_sym_3054 i).finite_toSet.subset fun P hP => hP.elim (fun h => h.1) (fun h => h.1)
  have hcard : (({P | P ∈ R.aux_sym_3054 i ∧ (i, P) ∉ A ∩ B} : Set ℕ).ncard : ℝ) ≤
      ({P | P ∈ R.aux_sym_3054 i ∧ (i, P) ∉ A} : Set ℕ).ncard + ({P | P ∈ R.aux_sym_3054 i ∧ (i, P) ∉ B} : Set ℕ).ncard := by
    exact_mod_cast (Set.ncard_le_ncard hunion hfin).trans (Set.ncard_union_le _ _)
  unfold aux_sym_182
  rw [← add_div]
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)
def aux_sym_1167 : Filter (ℕ × ℕ) where
  sets := {A | Tendsto (R.aux_sym_182 A) (R.U : Filter ℕ) (𝓝 0)}
  univ_sets := R.tendsto_nhds_lem_134
  sets_of_superset := R.tendsto_nhds_lem_308
  inter_sets := R.tendsto_nhds_lem_19
def filterComapDef : Filter (ℕ × Nat.Primes) := R.aux_sym_1167.comap fun p => (p.1, p.2.1)
def AuxNs1924 {σ : Type} [Fintype σ] (Z : σ → auxDef_6683) : Prop :=
  (fun p : ℕ × ℕ => aux_sym_5955 (aux_sym_7730.map fun ω α => Z α p.1 ω % (p.2 : ℤ) ^ R.n)
    (Measure.pi fun _ => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) ((p.2 : ℤ) ^ R.n)))) =O[R.aux_sym_1167]
    fun p => 1 / R.J p.1

def AuxNs1655 {τ : Type} [Fintype τ] (Z : auxDef_6683) (V : τ → auxDef_6683) : Prop :=
  R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => (Z i ω, fun β => V β i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map fun ω β => V β i ω))
def aux_decl_141 (Q : ℕ → ℕ) (Z Z' : auxDef_6683) : Prop := R.AuxNs803 fun i => aux_sym_7730.real {ω | ¬ Z i ω ≡ Z' i ω [ZMOD Q i]}
def aux_sym_3254 {σ : Type} [Fintype σ] (Z : σ → auxDef_6683) (t : σ → ℝ) : Prop :=
  ∀ Q : σ → ℕ → ℕ, (∀ α i, 1 ≤ Q α i) → (∀ α, R.AuxNs408 (aux_sym_2745 (Q α))) →
    (∀ α, Q α = 1 ∨ R.aux_decl_53 (fun i => Real.log (Q α i)) < t α) → R.measureDef_13 Z Q
def aux_sym_7357 {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_6683)
    (E : ∀ p : ℕ × Nat.Primes, σ → aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n)) : Prop :=
  (∀ᶠ p in R.filterComapDef, AuxNs2909 fun ω α => E p α ω) ∧
    (fun p : ℕ × Nat.Primes => aux_sym_297 fun ω => ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod ((p.2 : ℕ) ^ R.n))) =O[R.filterComapDef]
      fun p => 1 / R.J p.1

def AuxNs4920 {ι : Type} (H : ι → Set aux_sym_7646) : Prop :=
  ∃ (g : aux_sym_7646) (I : ι → ℕ → Finset aux_sym_247), (∀ i, Pairwise fun a b => Disjoint (I a i) (I b i)) ∧
    ∀ a, H a = {h | ∀ i ω, ∀ m ∈ I a i, ((g i)⁻¹ * h i * g i : aux_sym_4202).1 ω m = ω m}
end AuxNs6363

end aux_sym_4249.AuxNs1028
