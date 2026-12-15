module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs2898ComputableEq18

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

theorem sum_mem_lem_1968 {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense] {σ : Type} [Fintype σ] {Γ : σ → Type}
    {Z : ∀ α, towerBound → Γ α} (h : CombinatoricsGraphNs454 Z) {𝒦 : σ → Set W.M.F} (flat : ∀ α, CoreArithmeticNs488 (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 (Z α) x) : ∃ ℒ : Set W.M.F, CoreArithmeticNs488 ℒ ∧ (∀ α, 𝒦 α ⊆ ℒ) ∧
      (∀ x ∈ ℒ, ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 (fun ω α => Z α ω) x) ∧ ∀ x x' : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) → (∀ α, x' α ∈ 𝒦 α) →
        tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ x') = ∑ α, tensorLiouvilleDef_126 (x α) (x' α) := by
  classical
  obtain ⟨Z', -, ind⟩ := sum_eq_zero_of_submodule_card_lem Unit (Loc.coreArithmeticDef_34 h.1)
  have prod := fun {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) =>
    sum_eq_lem_2354 h ind.symm (fun α => (flat α).abs_mem_lem_326) hN hx hx' (closed_abs_eq_lem_2 Z').1.zero (closed_abs_eq_lem_2 Z').1.zero
  simp only [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_578, add_zero] at prod
  refine ⟨{y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = core_arithmetic_prop_lem_1546 Finset.univ x}, ⟨?_, ?_, ?_, ?_⟩, fun α x hx => ?_, ?_,
    fun x x' hx hx' => (prod hx hx').2.2.1⟩
  · exact ⟨fun _ => 0, fun α => (flat α).zero, (convex_measure_eq_zero_lem_840 fun _ _ => rfl).symm⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (flat α).smul c _ (hx α), convex_measure_eq_lem_336 c _ x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (flat α).box _ (hx α) _ (hx' α), (prod hx hx').2.2.2⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ _ ⟨z, hz, rfl⟩
    rw [(prod hx hx').2.2.2, (prod hz fun α => (flat α).box _ (hx α) _ (hx' α)).2.2.1, (prod hz hx).2.2.1,
      (prod hz hx').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => (flat α).add _ (hx α) _ (hx' α) _ (hz α)
  · refine ⟨fun β => if β = α then x else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs with e
      exacts [e ▸ hx, (flat β).zero]
    · rw [(flat α).convex_measure_eq_lem_1656 (Finset.mem_univ α) (by simpa using hx) fun β _ e => ite_eq_right e, ite_eq_left rfl]
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(prod hx hx).1, (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun α _ => (hN α _ (hx α)).2.mono fun _ _ e => congrFun e α⟩

namespace CoreArithmeticNs2898
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
  (T : ∀ l : Λ, CoreArithmeticNs106 D n η l) {σ : Type} [Fintype σ]

def polynomial_rings_mem_lem_2 (E : σ → towerBound → ZMod (p ^ n)) (a : σ × Λ × Fin n → ℝ≥0) : W.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun α => coreArithmeticDef_2094 T (fun q => a (α, q)) (E α)

theorem convex_measure_eq_of_zmod_lem_162 (E : towerBound → ZMod (p ^ n)) (a : Unit × Λ × Fin n → ℝ≥0) :
    polynomial_rings_mem_lem_2 T (fun _ : Unit => E) a = coreArithmeticDef_2094 T (fun q => a ((), q)) E := by
  rw [polynomial_rings_mem_lem_2, Finset.univ_unique, convex_measure_mem_lem_64]

variable [DecidableEq σ] [W.IsDense] (h : CoreArithmeticNs3062 p η Λ) {E : σ → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω)
include h hE

theorem sum_mem_lem_610 : ∃ ℒ : Set W.M.F, CoreArithmeticNs488 ℒ ∧ (∀ α a, coreArithmeticDef_2094 T a (E α) ∈ ℒ) ∧
    (∀ x ∈ ℒ, ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 (fun ω α => E α ω) x) ∧
    ∀ a b, tensorLiouvilleDef_126 (polynomial_rings_mem_lem_2 T E a) (polynomial_rings_mem_lem_2 T E b) = ∑ α, tensorLiouvilleDef_126 (coreArithmeticDef_2094 T (fun q => a (α, q)) (E α))
      (coreArithmeticDef_2094 T (fun q => b (α, q)) (E α)) := by
  obtain ⟨deriv_norm_eventually_lem, ind⟩ := convex_measure_iff_lem_316.1 hE
  obtain ⟨ℒ, flat, sub, hN, prod⟩ :=
    sum_mem_lem_1968 ind (fun α => core_arithmetic_eq_lem_1108 T (deriv_norm_eventually_lem α) h) fun α x hx => core_arithmetic_eq_lem_20042 (deriv_norm_eventually_lem α) h hx
  exact ⟨ℒ, flat, fun α a => sub α (core_arithmetic_mem_lem_46 T _ a), hN, fun a b =>
    prod _ _ (fun α => core_arithmetic_mem_lem_46 T _ _) fun α => core_arithmetic_mem_lem_46 T _ _⟩

theorem convex_measure_eq_lem_3290 (a b : σ × Λ × Fin n → ℝ≥0) : polynomial_rings_mem_lem_2 T E (a + b) = polynomial_rings_mem_lem_2 T E a ⊞₂ polynomial_rings_mem_lem_2 T E b := by
  obtain ⟨ℒ, flat, mem, -⟩ := sum_mem_lem_610 T h hE
  rw [polynomial_rings_mem_lem_2, polynomial_rings_mem_lem_2, polynomial_rings_mem_lem_2, ← flat.convex_measure_eq_lem_5844 (fun α _ => mem α _) fun α _ => mem α _]
  exact convex_measure_eq_lem_5068 fun α _ => combinatorics_graph_eq_lem_6112 T ((convex_measure_iff_lem_316.1 hE).1 α) h _ _

theorem sum_eq_lem_1290 (a b : σ × Λ × Fin n → ℝ≥0) : tensorLiouvilleDef_126 (polynomial_rings_mem_lem_2 T E a) (polynomial_rings_mem_lem_2 T E b) =
    ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * absDef_16 η := by
  obtain ⟨ℒ, -, -, -, prod⟩ := sum_mem_lem_610 T h hE
  rw [prod]
  exact Finset.sum_congr rfl fun α _ => sum_eq_lem_2166 T ((convex_measure_iff_lem_316.1 hE).1 α) h _ _

theorem convex_measure_eq_lem_3974 {τ : Type} [Fintype τ] (i : τ ↪ σ) {a : σ × Λ × Fin n → ℝ≥0}
    (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) : polynomial_rings_mem_lem_2 T E a = polynomial_rings_mem_lem_2 T (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, flat, mem, -⟩ := sum_mem_lem_610 T h hE
  exact flat.core_arithmetic_eq_lem_23568 i (fun α => mem α _) fun α hα => by
    rw [show (fun q => a (α, q)) = 0 from funext fun q => ha (α, q) hα, sum_eq_zero_lem_160]

theorem convex_measure_eq_lem_5024 (a : σ × Λ × Fin n → ℝ≥0) : ConvexMeasureConeNs14 (polynomial_rings_mem_lem_2 T E a) ∧ ConvexMeasureConeNs2 (fun ω α => E α ω) (polynomial_rings_mem_lem_2 T E a) :=
  let ⟨_, flat, mem, hN, _⟩ := sum_mem_lem_610 T h hE
  hN _ (flat.core_arithmetic_mem_lem_430 fun α _ => mem α _)

theorem convex_measure_eq_lem_1854 {α γ : σ} (e : α ≠ γ) (a : σ × Λ × Fin n → ℝ≥0) : polynomial_rings_mem_lem_2 T E a =
    (coreArithmeticDef_2094 T (fun q => a (α, q)) (E α) ⊞₂ coreArithmeticDef_2094 T (fun q => a (γ, q)) (E γ)) ⊞₂
      core_arithmetic_prop_lem_1546 ((Finset.univ.erase α).erase γ) fun δ => coreArithmeticDef_2094 T (fun q => a (δ, q)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := sum_mem_lem_610 T h hE
  flat.convex_measure_eq_lem_4176 e fun δ => mem δ _

omit h [W.IsDense] in
theorem prime_integral_eq_lem {α γ : σ} (e : α ≠ γ) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E α) (E γ)) :=
  hE.comp (convex_measure_prop_of_surj_lem_8 ((Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) α).prod (Pi.evalAddMonoidHom _ γ))
    fun y => ⟨Pi.single α y.1 + Pi.single γ y.2, by simp [e, e.symm]⟩)

omit h [W.IsDense] in
theorem matrix_linear_eq_lem_8256 {α γ : σ} (e : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    MatrixLinearNs1134 fun ω δ => Function.update E α (fun ω => β * E α ω + κ * E γ ω) δ ω := by
  let f : (σ → ZMod (p ^ n)) →+ σ → ZMod (p ^ n) :=
    { toFun := fun x => Function.update x α (β * x α + κ * x γ)
      map_zero' := by simp
      map_add' := fun x y => funext fun δ => by
        rcases eq_or_ne δ α with rfl | hδ
        · simp only [Function.update_self, Pi.add_apply]; ring
        · simp [hδ] }
  have surj : Function.Surjective f := fun y =>
    ⟨Function.update y α (β⁻¹ * (y α - κ * y γ)), by simp [f, e.symm]⟩
  convert hE.comp (convex_measure_prop_of_surj_lem_8 f surj) using 3 with ω δ
  rcases eq_or_ne δ α with rfl | hδ
  · simp [f]
  · simp [f, hδ]

theorem zmod_eq_lem_790 (a : σ × Λ × Fin n → ℝ≥0) {α γ : σ} (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) (i : Fin 2)
    (e : α ≠ γ) (ha : ∀ l m, computable_eq_lem_18 (fun q => a (α, q)) l (m + i) ≤ computable_eq_lem_18 (fun q => a (γ, q)) l m) :
    polynomial_rings_mem_lem_2 T (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω) a = polynomial_rings_mem_lem_2 T E a := by
  have two := prime_integral_eq_lem hE e
  rw [convex_measure_eq_lem_1854 T h (matrix_linear_eq_lem_8256 hE e β _) e, convex_measure_eq_lem_1854 T h hE e, Function.update_self, Function.update_of_ne e.symm,
    zmod_prop_lem_68 T h i χ ha _ _ (by simpa using core_arithmetic_eq_lem_11714 two β 0), core_arithmetic_eq_of_zmod_lem_128 T _ β (convex_measure_iff_lem_102.1 two).1]
  refine congrArg _ (convex_measure_eq_lem_5068 fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

theorem convex_measure_eq_lem_4318 {Δ : Type} {Z : towerBound → Δ} (ind : Indep (fun ω α => E α ω) Z) (a b : σ × Λ × Fin n → ℝ≥0)
    {y y' : W.M.F} (hy : ConvexMeasureConeNs2 Z y) (hy' : ConvexMeasureConeNs2 Z y') :
    dist (polynomial_rings_mem_lem_2 T E a ⊞₂ y) (polynomial_rings_mem_lem_2 T E b ⊞₂ y') ^ 2 = dist (polynomial_rings_mem_lem_2 T E a) (polynomial_rings_mem_lem_2 T E b) ^ 2 + dist y y' ^ 2 :=
  (convex_measure_eq_lem_7626 ind (convex_measure_eq_lem_5024 T h hE a).1 (convex_measure_eq_lem_5024 T h hE b).1 (convex_measure_eq_lem_3290 T h hE a b ▸ (convex_measure_eq_lem_5024 T h hE _).1)
    (convex_measure_eq_lem_5024 T h hE a).2 (convex_measure_eq_lem_5024 T h hE b).2 hy hy').1

private theorem convex_measure_exists_lem_506 (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : ∃ (Ξ : W.M.F) (γ : σ → ℕ → ℝ → ℝ≥0),
    (∀ α i, ConvexMeasureNs1140 p (γ α i)) ∧ MatrixLinearExpansionNs Ξ (polynomial_rings_mem_lem_2 T E a) (core_arithmetic_prop_lem_1546 Finset.univ fun α => convexMeasureDef_818 D n (γ α) (E α)) := by
  have deriv_norm_eventually_lem := (convex_measure_iff_lem_316.1 hE).1
  cases n with
  | zero =>
    refine ⟨0, 0, fun _ _ => integrable_eq_zero_lem, convex_measure_iff_lem_106.2 (convex_measure_eq_lem_5068 fun α _ => ?_)⟩
    rw [coreArithmeticDef_2094, convexMeasureDef_818, Finset.univ_eq_empty, convex_measure_eq_zero_lem_830, Finset.range_zero, convex_measure_eq_zero_lem_830]
  | succ m =>
    have one : ∀ α, matrix_linear_prop_of_mvpoly_poly_lem_16 ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => funext fun ω => by
      simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Matrix.one_apply]
    have zmod_eq_lem_246 : ∀ α i, zmodZmodDef_18 i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = zmodZmodDef_58 p i ∘ E α := fun α i => by
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by omega)⟩
      have d₀ : zmodZmodDef_58 p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [zmodZmodDef_58]
      have d₁ : zmodZmodDef_58 p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [zmodZmodDef_58, ZMod.val_one]
      funext ω
      simp [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, Matrix.one_apply, apply_ite (zmodZmodDef_58 p 0), d₀, d₁]
    have convex_measure_ne_zero_lem_166 : ∀ α i, ConvexMeasureNs1140 p (∑ q : Λ × Fin (m + 1), if i ≤ (q.2 : ℕ) then a (α, q) • convexMeasureDef_566 η q.1 else 0) :=
      fun α i => sum_mem_lem_248 fun q _ => by
        split_ifs
        exacts [(convex_measure_eq_lem_6614 _ _).smul _, integrable_eq_zero_lem]
    have := artin_galois_eq_lem_7100 hE 1 isUnit_one _ convex_measure_ne_zero_lem_166 (fun α => coreArithmeticDef_2094 T (fun q => a (α, q)) (E α))
      (fun α => by rw [one]; exact (core_arithmetic_prop_lem_2608 T h _).eqv.polynomial_rings_exists_lem (deriv_norm_eventually_lem α))
      (fun α => by rw [one]; exact sum_le_lem_954 T (deriv_norm_eventually_lem α) h _) hp
    simp only [zmod_eq_lem_246] at this
    exact ⟨_, _, convex_measure_ne_zero_lem_166, this⟩

theorem convex_measure_eq_lem_4126 (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : ConvexMeasureExactNs2 (polynomial_rings_mem_lem_2 T E a) := by
  obtain ⟨Ξ, γ, hγ, sum_ne_zero_of_abs_lem⟩ := convex_measure_exists_lem_506 T h hE hp a
  have digits := combinatorics_graph_lt_lem_636 hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => zmodZmodDef_58 p q.2 ∘ E q.1) digits
  have sub := D.convex_measure_prop_lem_1822 hp (E := fun q : σ × Fin n => zmodZmodDef_58 p q.2 ∘ E q.1) digits (fun q => γ q.1 q.2) fun q => hγ _ _
  rw [flat.core_arithmetic_eq_lem_576 fun q => mem _ q (hγ _ _)] at sub
  rw [convex_measure_eq_lem_5068 (u := fun α => convexMeasureDef_818 D n (γ α) (E α)) fun α _ =>
    flat.core_arithmetic_eq_lem_24696 fun i hi => mem _ (α, ⟨i, hi⟩) (hγ α i)] at sum_ne_zero_of_abs_lem
  rwa [ConvexMeasureExactNs2, sum_ne_zero_of_abs_lem.schemes_curves_eq_lem_2.1, sum_ne_zero_of_abs_lem.schemes_curves_eq_lem_2.2.1]

end CoreArithmeticNs2898
end PlacedTensorLiouville.MatrixLinearNs370
