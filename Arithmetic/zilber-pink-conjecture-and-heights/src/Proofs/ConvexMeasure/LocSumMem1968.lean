module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618ComputableEq18

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Loc
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Loc (coreArithmeticDef_34)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Loc
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearExpansionNs
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearExpansionNs (core_arithmetic_eq_lem_114)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearExpansionNs
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

theorem sum_mem_lem_1968 {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense] {σ : Type} [Fintype σ]
    {Γ : σ → Type} {Z : ∀ α, towerBound → Γ α} (h : CombinatoricsGraphNs454 Z) {𝒦 : σ → Set W.M.F}
    (flat : ∀ α, CoreArithmeticNs488 (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 (Z α) x) :
    ∃ ℒ : Set W.M.F, CoreArithmeticNs488 ℒ ∧ (∀ α, 𝒦 α ⊆ ℒ) ∧
      (∀ x ∈ ℒ, ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 (fun ω α => Z α ω) x) ∧
      ∀ x x' : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) → (∀ α, x' α ∈ 𝒦 α) →
        tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ x') = ∑ α, tensorLiouvilleDef_126 (x α) (x' α) := by
  classical
  obtain ⟨Z', -, ind⟩ := sum_eq_zero_of_submodule_card_lem Unit (Loc.coreArithmeticDef_34 h.1)
  have z₀ : ConvexMeasureConeNs2 Z' (0 : W.M.F) := (closed_abs_eq_lem_2 Z').1.zero
  have P := fun {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) =>
    sum_eq_lem_2354 h ind.symm (fun α => (flat α).abs_mem_lem_326) hN hx hx' z₀ z₀
  simp only [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_128, add_zero] at P
  refine ⟨{y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = core_arithmetic_prop_lem_1546 Finset.univ x},
    ⟨⟨fun _ => 0, fun α => (flat α).zero, (convex_measure_eq_zero_lem_840 fun _ _ => rfl).symm⟩, ?_, ?_, ?_⟩,
    fun α x hx => ?_, ?_, fun x x' hx hx' => (P hx hx').2.2.1⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (flat α).smul c _ (hx α), convex_measure_eq_lem_336 c _ x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (flat α).box _ (hx α) _ (hx' α), (P hx hx').2.2.2⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ _ ⟨z, hz, rfl⟩
    rw [(P hx hx').2.2.2, (P hz fun α => (flat α).box _ (hx α) _ (hx' α)).2.2.1, (P hz hx).2.2.1,
      (P hz hx').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => (flat α).add _ (hx α) _ (hx' α) _ (hz α)
  · refine ⟨fun β => if β = α then x else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs with e
      exacts [e ▸ hx, (flat β).zero]
    · exact (((flat α).convex_measure_eq_lem_1656 (Finset.mem_univ α) (by simpa using hx)
        fun β _ e => if_neg e).trans (if_pos rfl)).symm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(P hx hx).1, (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun α _ => (hN α _ (hx α)).2.mono fun _ _ e =>
      congrFun e α⟩
namespace CoreArithmeticNs2898
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
  (T : ∀ l : Λ, CoreArithmeticNs106 D n η l) {σ : Type} [Fintype σ]

def polynomial_rings_mem_lem_2 (E : σ → towerBound → ZMod (p ^ n)) (a : σ × Λ × Fin n → ℝ≥0) : W.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun α => coreArithmeticDef_2094 T (fun q => a (α, q)) (E α)

theorem convex_measure_eq_of_zmod_lem_162 (E : towerBound → ZMod (p ^ n)) (a : Unit × Λ × Fin n → ℝ≥0) :
    polynomial_rings_mem_lem_2 T (fun _ : Unit => E) a = coreArithmeticDef_2094 T (fun q => a ((), q)) E := by
  simp [polynomial_rings_mem_lem_2, core_arithmetic_prop_lem_1546, Finset.univ_unique]
variable [DecidableEq σ] [W.IsDense] (h : CoreArithmeticNs3062 p η Λ) {E : σ → towerBound → ZMod (p ^ n)}
  (hE : MatrixLinearNs1134 fun ω α => E α ω)
include h hE

theorem sum_mem_lem_610 : ∃ ℒ : Set W.M.F, CoreArithmeticNs488 ℒ ∧ (∀ α a, coreArithmeticDef_2094 T a (E α) ∈ ℒ) ∧
    (∀ x ∈ ℒ, ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 (fun ω α => E α ω) x) ∧
    ∀ a b, tensorLiouvilleDef_126 (polynomial_rings_mem_lem_2 T E a) (polynomial_rings_mem_lem_2 T E b) = ∑ α, tensorLiouvilleDef_126 (coreArithmeticDef_2094 T (fun q => a (α, q)) (E α))
      (coreArithmeticDef_2094 T (fun q => b (α, q)) (E α)) := by
  have hU := (convex_measure_iff_lem_316.1 hE).1
  obtain ⟨ℒ, fl, sub, hN, hip⟩ := sum_mem_lem_1968 (convex_measure_iff_lem_316.1 hE).2
    (fun α => core_arithmetic_eq_lem_1108 T (hU α) h) fun α _ hx => core_arithmetic_eq_lem_20042 (hU α) h hx
  exact ⟨ℒ, fl, fun α a => sub α (core_arithmetic_mem_lem_46 T (E α) a), hN, fun a b =>
    hip _ _ (fun α => core_arithmetic_mem_lem_46 T (E α) _) fun α => core_arithmetic_mem_lem_46 T (E α) _⟩
theorem convex_measure_eq_lem_3290 (a b : σ × Λ × Fin n → ℝ≥0) : polynomial_rings_mem_lem_2 T E (a + b) = polynomial_rings_mem_lem_2 T E a ⊞₂ polynomial_rings_mem_lem_2 T E b := by
  obtain ⟨ℒ, fl, mem, -⟩ := sum_mem_lem_610 T h hE
  unfold polynomial_rings_mem_lem_2
  rw [← fl.convex_measure_eq_lem_5844 (fun α _ => mem α _) fun α _ => mem α _]
  exact convex_measure_eq_lem_5068 fun α _ => combinatorics_graph_eq_lem_6112 T ((convex_measure_iff_lem_316.1 hE).1 α) h _ _
theorem sum_eq_lem_1290 (a b : σ × Λ × Fin n → ℝ≥0) : tensorLiouvilleDef_126 (polynomial_rings_mem_lem_2 T E a) (polynomial_rings_mem_lem_2 T E b) =
    ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * absDef_16 η := by
  obtain ⟨-, -, -, -, hip⟩ := sum_mem_lem_610 T h hE
  rw [hip]
  exact Finset.sum_congr rfl fun α _ => sum_eq_lem_2166 T ((convex_measure_iff_lem_316.1 hE).1 α) h _ _
theorem convex_measure_eq_lem_3974 {τ : Type} [Fintype τ] (i : τ ↪ σ) {a : σ × Λ × Fin n → ℝ≥0}
    (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) :
    polynomial_rings_mem_lem_2 T E a = polynomial_rings_mem_lem_2 T (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, fl, mem, -⟩ := sum_mem_lem_610 T h hE
  refine fl.core_arithmetic_eq_lem_23568 i (fun α => mem α _) fun α hα => ?_
  rw [show (fun q => a (α, q)) = 0 from funext fun q => ha (α, q) hα]
  exact sum_eq_zero_lem_160 T (E α)
theorem convex_measure_eq_lem_5024 (a : σ × Λ × Fin n → ℝ≥0) :
    ConvexMeasureConeNs14 (polynomial_rings_mem_lem_2 T E a) ∧ ConvexMeasureConeNs2 (fun ω α => E α ω) (polynomial_rings_mem_lem_2 T E a) := by
  obtain ⟨ℒ, fl, mem, hN, -⟩ := sum_mem_lem_610 T h hE
  exact hN _ (fl.core_arithmetic_mem_lem_430 fun α _ => mem α _)
theorem convex_measure_eq_lem_1854 {α γ : σ} (e : α ≠ γ) (a : σ × Λ × Fin n → ℝ≥0) : polynomial_rings_mem_lem_2 T E a =
    (coreArithmeticDef_2094 T (fun q => a (α, q)) (E α) ⊞₂ coreArithmeticDef_2094 T (fun q => a (γ, q)) (E γ)) ⊞₂
      core_arithmetic_prop_lem_1546 ((Finset.univ.erase α).erase γ) fun δ => coreArithmeticDef_2094 T (fun q => a (δ, q)) (E δ) := by
  obtain ⟨ℒ, fl, mem, -⟩ := sum_mem_lem_610 T h hE
  exact fl.convex_measure_eq_lem_4176 e fun δ => mem δ _
omit h [W.IsDense] in
theorem prime_integral_eq_lem {α γ : σ} (e : α ≠ γ) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E α) (E γ)) :=
  MatrixLinearNs2036.prime_integral_eq_lem hE e
omit h [W.IsDense] in
theorem matrix_linear_eq_lem_8256 {α γ : σ} (e : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    MatrixLinearNs1134 fun ω δ => Function.update E α (fun ω => β * E α ω + κ * E γ ω) δ ω := by
  let f : (σ → ZMod (p ^ n)) ≃ _ :=
    { toFun := fun c => Function.update c α (β * c α + κ * c γ)
      invFun := fun c => Function.update c α (↑β⁻¹ * (c α - κ * c γ))
      left_inv := fun c => funext fun δ => by
        by_cases hδ : δ = α <;> simp [Function.update_apply, e.symm, hδ]
      right_inv := fun c => funext fun δ => by
        by_cases hδ : δ = α <;> simp [Function.update_apply, e.symm, hδ] }
  convert hE.comp (convex_measure_eq_lem_4216 f) using 1
  funext ω δ
  by_cases hδ : δ = α <;> simp [f, Function.update_apply, hδ]
theorem zmod_eq_lem_790 (a : σ × Λ × Fin n → ℝ≥0) {α γ : σ} (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (i : Fin 2) (e : α ≠ γ)
    (ha : ∀ l m, computable_eq_lem_18 (fun q => a (α, q)) l (m + i) ≤ computable_eq_lem_18 (fun q => a (γ, q)) l m) :
    polynomial_rings_mem_lem_2 T (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω) a =
      polynomial_rings_mem_lem_2 T E a := by
  have hp2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => β * E α ω) (E γ)) := by
    simpa using core_arithmetic_eq_lem_11714 (MatrixLinearNs2036.prime_integral_eq_lem hE e) β 0
  have sh := zmod_prop_lem_68 T h i χ ha _ _ hp2
  rw [core_arithmetic_eq_of_zmod_lem_128 T _ β ((convex_measure_iff_lem_316.1 hE).1 α)] at sh
  rw [convex_measure_eq_lem_1854 T h (matrix_linear_eq_lem_8256 hE e β _) e, convex_measure_eq_lem_1854 T h hE e, Function.update_self,
    Function.update_of_ne e.symm, sh]
  congr 1
  exact convex_measure_eq_lem_5068 fun δ hδ => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]
theorem convex_measure_eq_lem_4318 {Δ : Type} {Z : towerBound → Δ} (ind : Indep (fun ω α => E α ω) Z)
    (a b : σ × Λ × Fin n → ℝ≥0) {y y' : W.M.F} (hy : ConvexMeasureConeNs2 Z y) (hy' : ConvexMeasureConeNs2 Z y') :
    dist (polynomial_rings_mem_lem_2 T E a ⊞₂ y) (polynomial_rings_mem_lem_2 T E b ⊞₂ y') ^ 2 =
      dist (polynomial_rings_mem_lem_2 T E a) (polynomial_rings_mem_lem_2 T E b) ^ 2 + dist y y' ^ 2 := by
  have hU := (convex_measure_iff_lem_316.1 hE).1
  have d := fun {y y' : W.M.F} (hy : ConvexMeasureConeNs2 Z y) (hy' : ConvexMeasureConeNs2 Z y') => (sum_eq_lem_2354 (convex_measure_iff_lem_316.1 hE).2 ind
    (fun α => (core_arithmetic_eq_lem_1108 T (hU α) h).abs_mem_lem_326) (fun α _ hx => core_arithmetic_eq_lem_20042 (hU α) h hx)
    (fun α => core_arithmetic_mem_lem_46 T (E α) fun q => a (α, q)) (fun α => core_arithmetic_mem_lem_46 T (E α) fun q => b (α, q))
    hy hy').2.1
  have d₀ := d (closed_abs_eq_lem_2 Z).1.zero (closed_abs_eq_lem_2 Z).1.zero
  simp only [convex_measure_eq_lem_2852, dist_self] at d₀
  unfold polynomial_rings_mem_lem_2
  rw [d hy hy', d₀]
  ring
private theorem convex_measure_exists_lem_506 (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) :
    ∃ (Ξ : W.M.F) (γ : σ → ℕ → ℝ → ℝ≥0), (∀ α i, ConvexMeasureNs1140 p (γ α i)) ∧
      MatrixLinearExpansionNs Ξ (polynomial_rings_mem_lem_2 T E a) (core_arithmetic_prop_lem_1546 Finset.univ fun α => convexMeasureDef_818 D n (γ α) (E α)) := by
  rcases n with _ | m
  ·
    exact ⟨0, 0, fun _ _ => integrable_eq_zero_lem, by simp [polynomial_rings_mem_lem_2, coreArithmeticDef_2094, convexMeasureDef_818, core_arithmetic_prop_lem_1546, MatrixLinearExpansionNs.core_arithmetic_eq_lem_114]⟩
  have hU := (convex_measure_iff_lem_316.1 hE).1
  have hγ : ∀ α i, ConvexMeasureNs1140 p (∑ q : Λ × Fin (m + 1),
      if i ≤ (q.2 : ℕ) then a (α, q) • convexMeasureDef_566 η q.1 else 0) := fun α i =>
    sum_mem_lem_248 fun q _ => by split_ifs; exacts [(convex_measure_eq_lem_6614 η q.1).smul _, integrable_eq_zero_lem]
  have one : ∀ α, matrix_linear_prop_of_mvpoly_poly_lem_16 ((1 : Matrix σ σ _) α) E = E α := fun α =>
    funext fun ω => by simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Matrix.one_apply]
  have digit : ∀ α i, zmodZmodDef_18 i ((1 : Matrix σ σ _) α) E = zmodZmodDef_58 p i ∘ E α :=
    fun α i => funext fun ω => by
      simp [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, Matrix.one_apply, apply_ite (zmodZmodDef_58 p 0 : ZMod (p ^ (m + 1)) → ZMod p),
        MatrixLinearNs1332.bij_zmod_eq_lem_6]
  have sum_ne_zero_of_abs_lem := artin_galois_eq_lem_7100 (D := D) hE 1 isUnit_one _ hγ (fun α => coreArithmeticDef_2094 T (fun q => a (α, q)) (E α))
    (by simpa only [one] using fun α => (core_arithmetic_eq_lem_20042 (hU α) h (core_arithmetic_mem_lem_46 T (E α) _)).2)
    (by simpa only [one] using fun α => sum_le_lem_954 T (hU α) h fun q => a (α, q)) hp
  simp only [digit] at sum_ne_zero_of_abs_lem
  exact ⟨_, _, hγ, sum_ne_zero_of_abs_lem⟩
theorem convex_measure_eq_lem_4126 (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : ConvexMeasureExactNs2 (polynomial_rings_mem_lem_2 T E a) := by
  obtain ⟨Ξ, γ, hγ, hn⟩ := convex_measure_exists_lem_506 T h hE hp a
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (CoreArithmeticNs2898.combinatorics_graph_lt_lem_636 hE)
  rw [ConvexMeasureExactNs2, hn.schemes_curves_eq_lem_2.1, hn.schemes_curves_eq_lem_2.2.1]
  simp only [convexMeasureDef_818, Function.comp_def]
  rw [convex_measure_eq_lem_5068 fun α _ =>
    flat.core_arithmetic_eq_lem_24696 (w := fun i => D.zmod_eq_of_measurable_lem_2 (γ α i) fun ω => zmodZmodDef_58 p i (E α ω)) fun i hi =>
      mem _ (α, ⟨i, hi⟩) (hγ α i), ← flat.core_arithmetic_eq_lem_576 fun q => mem _ q (hγ q.1 q.2)]
  exact D.convex_measure_prop_lem_1822 hp (CoreArithmeticNs2898.combinatorics_graph_lt_lem_636 hE) (fun q => γ q.1 q.2) fun q => hγ q.1 q.2
end CoreArithmeticNs2898
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
