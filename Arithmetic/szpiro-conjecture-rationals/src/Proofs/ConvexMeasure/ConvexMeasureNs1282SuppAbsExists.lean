module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart9

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1282
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {Γ Δ Θ : Type} [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]

private theorem supp_abs_exists_lem (φ : Γ →+ Δ) (hφ : Function.Surjective φ) : ∃ (s : Δ → Γ) (ψ : Γ → φ.ker),
    (∀ x, s (φ x) + ψ x = x) ∧ (∀ x (k : φ.ker), ψ (x + k) = k + ψ x) ∧ Function.Bijective fun x => (ψ x, φ x) := by
  obtain ⟨s, hs⟩ := hφ.hasRightInverse
  have ker : ∀ k : φ.ker, φ k = 0 := fun k => k.2
  refine ⟨s, fun x => ⟨x - s (φ x), by simp [hs _]⟩, fun x => by simp, fun x k => Subtype.ext ?_,
    fun x y e => ?_, fun ⟨k, a⟩ => ⟨k + s a, ?_⟩⟩
  · simp only [map_add, ker, add_zero, AddSubgroup.coe_add]
    abel
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact sub_left_injective ((congrArg Subtype.val e₁).trans (congrArg (y - s ·) e₂.symm))
  · simp [ker, hs _]

variable [Fintype Γ] [Fintype Δ] [Fintype Θ] {E E' : towerBound → Γ}
omit [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ] in
private theorem convex_measure_prop_of_bij_lem_4 (hE : MatrixLinearNs1134 E) {ψ : Γ → Θ} {φ : Γ → Δ} (bij : Function.Bijective fun x => (ψ x, φ x))
    {Λ : Type} {Z : towerBound → Λ} (h : Indep Z E) : MatrixLinearNs1134 (ψ ∘ E) ∧ Indep (ψ ∘ E) (mvpoly_poly_eq_lem_28 Z (φ ∘ E)) := by
  have parts : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (ψ ∘ E) (φ ∘ E)) := hE.comp (convex_measure_eq_lem_4216 (Equiv.ofBijective _ bij))
  exact ⟨parts.computable_eq_lem_10, ((h.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (ψ x, φ x)) e).convex_measure_eq_lem_18 parts.mvpoly_poly_val_le_lem).2⟩

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense]
theorem convex_measure_eq_of_surj_lem_4 {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {χ : Γ →+ Θ} (hχ : Function.Surjective χ) {μ : Γ →+ Γ}
    (maps : ∀ x, χ x = 0 → φ (μ x) = 0) (combinatorics_graph_eq_lem_462 : ∀ y, φ y = 0 → ∃ x, χ x = 0 ∧ μ x = y) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E'))
    (c : ℝ≥0) {y : W.M.F} (hy : ConvexMeasureConeNs2 (χ ∘ E') y) : absDef_484 E (c • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => E ω + μ (E' ω)) ⊞₂ y) =
      absDef_484 (φ ∘ E) (c • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => φ (E ω + μ (E' ω))) ⊞₂ y) := by
  classical
  obtain ⟨s, ψ, -, add, bij⟩ := supp_abs_exists_lem φ hφ
  obtain ⟨s', ψ', sum, -, h_step_hyp_31532⟩ := supp_abs_exists_lem χ hχ
  let μ' : χ.ker →+ φ.ker := (μ.comp χ.ker.subtype).codRestrict φ.ker fun x => maps x x.2
  have coeff_eq_of_mvpoly_poly_lem_54 : Function.Surjective μ' := fun y =>
    let ⟨x, hx, e⟩ := combinatorics_graph_eq_lem_462 y y.2
    ⟨⟨x, hx⟩, Subtype.ext e⟩
  obtain ⟨u', matrix_linear_ne_zero_lem_490⟩ := convex_measure_prop_of_bij_lem_4 hE.snd h_step_hyp_31532 hE.mvpoly_poly_val_le_lem
  have high : Indep (fun ω => ψ (E ω + μ (E' ω))) (mvpoly_poly_eq_lem_28 E (χ ∘ E')) := by
    convert ((matrix_linear_ne_zero_lem_490.mono (fun _ _ e => congrArg μ' e) fun _ _ e => e).wittSubspaceDef_454 (u'.comp (convex_measure_prop_of_surj_lem_8 μ' coeff_eq_of_mvpoly_poly_lem_54))
      fun a => Equiv.addRight (ψ (a.1 + μ (s' a.2)))).2 using 2 with ω
    conv_lhs => rw [← sum (E' ω), map_add, ← add_assoc]
    exact add _ (μ' (ψ' (E' ω)))
  have low : IsConvexMeasureEqPred184 (fun ω => φ (E ω + μ (E' ω))) (mvpoly_poly_eq_lem_28 (χ ∘ E') (φ ∘ E)) := fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    have := maps (E' ω - E' ω') (by rw [map_sub]; exact sub_eq_zero.2 e₁)
    rw [map_sub, map_sub, sub_eq_zero] at this
    simp only [map_add, this]
    exact congrArg (· + _) e₂
  have matrix_linear_eq_of_val_lem_14 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (χ ∘ E') (φ ∘ E)) (mvpoly_poly_eq_lem_28 E (χ ∘ E')) := fun _ _ e =>
    congrArg (fun a => (a.2, φ a.1)) e
  have split : IsMvpolyPolyIdealEqZeroPred12 W (fun ω => E ω + μ (E' ω)) =
      IsMvpolyPolyIdealEqZeroPred12 W (fun ω => ψ (E ω + μ (E' ω))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W fun ω => φ (E ω + μ (E' ω)) := by
    rw [← (convex_measure_eq_zero_lem_1022 (high.mono (fun _ _ e => e) fun _ _ e => low _ _ (matrix_linear_eq_of_val_lem_14 _ _ e))).1]
    exact convex_measure_eq_lem_5488 (fun _ _ e => bij.1 e) fun _ _ e => congrArg (fun x => (ψ x, φ x)) e
  have ind := (convex_measure_prop_of_bij_lem_4 hE.computable_eq_lem_10 bij (hE.mvpoly_poly_val_le_lem.symm.mono (fun _ _ e => congrArg χ e) fun _ _ e => e)).2
  have artin_galois_mem_lem_222 := (closed_abs_eq_lem_2 _).1.smul c _ ((convex_measure_eq_lem_6708 (W := W) (ind.2.1.convex_measure_eq_lem_7476 low)).mono low)
  have h_step_hyp_10634 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (χ ∘ E') (φ ∘ E)) y := hy.mono fun _ _ e => congrArg Prod.fst e
  have fix := (closed_abs_eq_lem_2 _).1.box _ artin_galois_mem_lem_222 _ h_step_hyp_10634
  have coreArithmeticDef_824 := (convex_measure_eq_lem_3042 (W := W) high.1).smul c
  have fix' := (closed_abs_eq_lem_2 _).1.smul c _ (convex_measure_eq_lem_6708 (W := W) high.1)
  have zero : ConvexMeasureConeNs14 (0 : W.M.F) := fun u _ => (convex_measure_eq_zero_lem_578 u).le
  have drop := convex_measure_eq_lem_5218 (Z := φ ∘ E) ind (fun _ _ e => congrArg Prod.snd e) zero (closed_abs_eq_lem_2 _).1.zero fix
  rw [convex_measure_eq_lem_2438, convex_measure_eq_lem_2438] at drop
  rw [split, convex_measure_eq_lem_5054, ← (convex_measure_eq_lem_3186 high coreArithmeticDef_824 fix' (ConvexMeasureConeNs2.mono artin_galois_mem_lem_222 matrix_linear_eq_of_val_lem_14) (h_step_hyp_10634.mono matrix_linear_eq_of_val_lem_14)).2,
    convex_measure_eq_lem_982 high (fun _ _ e => congrArg Prod.fst e) coreArithmeticDef_824 fix' (ConvexMeasureConeNs2.mono fix matrix_linear_eq_of_val_lem_14), ← drop]
  exact convex_measure_eq_lem_4194 (fun _ _ e => bij.1 e) (fun _ _ e => congrArg (fun x => (ψ x, φ x)) e) _

theorem convex_measure_eq_of_surj_lem_6 {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {y : (towerBound → Δ) → W.M.F} (hy : Eqv y) (c : ℝ≥0)
    (hE : MatrixLinearNs1134 E) : exp_le_of_measurable_lem W c (fun E => y (φ ∘ E)) E = exp_le_of_measurable_lem W c y (φ ∘ E) := by
  obtain ⟨E', h_exp_le_hyp_114, ind⟩ := sum_eq_zero_of_submodule_card_lem Γ hE.1
  have bal := convex_measure_prop_of_surj_lem_8 φ hφ
  have u : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') := convex_measure_iff_lem_102.2 ⟨hE, h_exp_le_hyp_114, ind.symm⟩
  have u' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (φ ∘ E) (φ ∘ E')) := convex_measure_iff_lem_102.2 ⟨hE.comp bal, h_exp_le_hyp_114.comp bal,
    ind.symm.mono (fun _ _ e => congrArg φ e) fun _ _ e => congrArg φ e⟩
  have := convex_measure_eq_of_surj_lem_4 (μ := AddMonoidHom.id Γ) hφ hφ (fun _ e => e) (fun y e => ⟨y, e, rfl⟩) u c (hy.polynomial_rings_exists_lem u'.snd)
  rw [convex_measure_eq_lem_2370 (hy.comp bal) c u, convex_measure_eq_lem_2370 hy c u', convex_measure_eq_lem_5090, convex_measure_eq_lem_5090 (y _)]
  simpa only [AddMonoidHom.id_apply, map_add, Function.comp_apply] using this

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1282
