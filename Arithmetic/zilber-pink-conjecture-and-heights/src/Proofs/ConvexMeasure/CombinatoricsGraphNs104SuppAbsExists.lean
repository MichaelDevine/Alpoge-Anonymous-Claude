module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureExistsPart5

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 (convex_measure_exists_lem_434 core_arithmetic_eq_lem_17244)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Indep
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Indep (convex_measure_eq_lem_18)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Indep
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_982)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1282
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {Γ Δ Θ : Type} [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]

private theorem supp_abs_exists_lem (φ : Γ →+ Δ) (hφ : Function.Surjective φ) :
    ∃ (s : Δ → Γ) (ψ : Γ → φ.ker), (∀ x, s (φ x) + ψ x = x) ∧
      (∀ x (k : φ.ker), ψ (x + k) = k + ψ x) ∧ Function.Bijective fun x => (ψ x, φ x) := by
  obtain ⟨t, hs⟩ := hφ.hasRightInverse
  refine ⟨t, fun x => ⟨x - t (φ x), by simp [hs _]⟩,
    fun x => add_sub_cancel _ _, fun x k => Subtype.ext ?_, fun x y h => ?_, fun ⟨k, d⟩ => ?_⟩
  · change x + (k : Γ) - _ = k + (x - _)
    rw [map_add, AddMonoidHom.mem_ker.1 k.2, add_zero]
    abel
  · simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    rw [h.2] at h
    exact sub_left_injective h.1
  · have hd : φ (t d + k) = d := by
      rw [map_add, AddMonoidHom.mem_ker.1 k.2, hs, add_zero]
    exact ⟨_, Prod.ext (Subtype.ext (by simp only [hd]; abel)) hd⟩
variable [Fintype Γ] [Fintype Δ] [Fintype Θ] {E E' : towerBound → Γ}
omit [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ] in
private theorem convex_measure_prop_of_bij_lem_4 (hE : MatrixLinearNs1134 E) {ψ : Γ → Θ} {φ : Γ → Δ}
    (bij : Function.Bijective fun x => (ψ x, φ x))
    {Λ : Type} {Z : towerBound → Λ} (h : Indep Z E) : MatrixLinearNs1134 (ψ ∘ E) ∧ Indep (ψ ∘ E) (mvpoly_poly_eq_lem_28 Z (φ ∘ E)) := by
  have u : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (ψ ∘ E) (φ ∘ E)) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE (Equiv.ofBijective _ bij)
  obtain ⟨u, -, i⟩ := convex_measure_iff_lem_102.1 u
  exact ⟨u, (Indep.convex_measure_eq_lem_18 (h.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z)
    (CombinatoricsGraphNs104.convex_measure_exists_lem_434 E fun x => (ψ x, φ x))) i).2⟩
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense]
theorem convex_measure_eq_of_surj_lem_4 {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {χ : Γ →+ Θ}
    (hχ : Function.Surjective χ) {μ : Γ →+ Γ}
    (maps : ∀ x, χ x = 0 → φ (μ x) = 0) (combinatorics_graph_eq_lem_462 : ∀ y, φ y = 0 → ∃ x, χ x = 0 ∧ μ x = y)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E'))
    (c : ℝ≥0) {y : W.M.F} (hy : ConvexMeasureConeNs2 (χ ∘ E') y) : absDef_484 E (c • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => E ω + μ (E' ω)) ⊞₂ y) =
      absDef_484 (φ ∘ E) (c • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => φ (E ω + μ (E' ω))) ⊞₂ y) := by
  open CombinatoricsGraphNs104 in
  classical
  obtain ⟨submoduleDef_44, h_step_hyp_9118, h_step_hyp_43428⟩ := convex_measure_iff_lem_102.1 hE
  set Z := fun ω => E ω + μ (E' ω)
  obtain ⟨-, ψ, -, hψ, h_norm_le_hyp_52⟩ := supp_abs_exists_lem φ hφ
  obtain ⟨s, ψ', hs, -, h_step_hyp_28660⟩ := supp_abs_exists_lem χ hχ
  obtain ⟨IsMatrixCardIffPred, iK⟩ := convex_measure_prop_of_bij_lem_4 h_step_hyp_9118 h_step_hyp_28660 h_step_hyp_43428
  let μ' := (μ.comp χ.ker.subtype).codRestrict φ.ker fun x =>
    AddMonoidHom.mem_ker.2 (maps x (AddMonoidHom.mem_ker.1 x.2))
  have h_surj_hyp_82 : Function.Surjective μ' := fun k => by
    obtain ⟨x, hx, e⟩ := combinatorics_graph_eq_lem_462 k (AddMonoidHom.mem_ker.1 k.2)
    exact ⟨⟨x, AddMonoidHom.mem_ker.2 hx⟩, Subtype.ext e⟩
  have h_step_hyp_62424 : Indep (ψ ∘ Z) (mvpoly_poly_eq_lem_28 E (χ ∘ E')) := by
    convert (Indep.wittSubspaceDef_454 (IsMatrixCardIffPred.comp (convex_measure_prop_of_surj_lem_8 μ' h_surj_hyp_82)) (iK.mono (convex_measure_exists_lem_434 _ μ') (core_arithmetic_eq_lem_17244 _))
      fun t => Equiv.addRight (ψ (t.1 + μ (s t.2)))).2 using 1
    funext ω
    show ψ (E ω + μ (E' ω)) = _
    simp only [Equiv.coe_addRight, ← hψ]
    conv_lhs => rw [← hs (E' ω)]
    rw [map_add, add_assoc]
    rfl
  have h_step_hyp_41328 : ∀ a b, χ a = χ b → φ (μ a) = φ (μ b) := fun a b h => by
    have := maps (a - b) (by rw [map_sub, h, sub_self])
    rwa [map_sub, map_sub, sub_eq_zero] at this
  have h_step_hyp_636 : ∀ {Λ : Type} (f : Γ → Λ) (hf : ∀ a b, f a = f b → φ a = φ b),
      IsConvexMeasureEqPred184 (φ ∘ Z) (mvpoly_poly_eq_lem_28 (f ∘ E) (χ ∘ E')) := fun f hf ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    change φ (E ω + μ (E' ω)) = φ (E ω' + μ (E' ω'))
    rw [map_add, map_add, hf _ _ e₁, h_step_hyp_41328 _ _ e₂]
  have loc : Loc Z := hE.1.comp fun p => p.1 + μ p.2
  have fix : ∀ {Λ : Type} (f : Γ → Λ), ConvexMeasureConeNs2 (f ∘ Z) (c • IsMvpolyPolyIdealEqZeroPred12 W (f ∘ Z)) :=
    fun f => (closed_abs_eq_lem_2 _).1.smul c _ (convex_measure_eq_lem_6708 (loc.comp f))
  have n := (convex_measure_eq_lem_3042 (W := W) (loc.comp ψ)).smul c
  have f₀ := h_step_hyp_636 id fun _ _ => congrArg φ
  have artinGaloisDef_540 := (fix φ).mono f₀
  have hT := hy.mono (inj_eq_lem_156 E (χ ∘ E'))
  rw [((convex_measure_eq_lem_5488 (convex_measure_exists_lem_434 Z fun x => (ψ x, φ x)) fun _ _ e => h_norm_le_hyp_52.1 e).symm.trans
    (convex_measure_eq_zero_lem_1022 (h_step_hyp_62424.mono (core_arithmetic_eq_lem_17244 _) f₀)).1), convex_measure_eq_lem_5054, ← (convex_measure_eq_lem_3186 h_step_hyp_62424 n (fix ψ) artinGaloisDef_540 hT).2,
    convex_measure_eq_lem_982 h_step_hyp_62424 (convex_measure_eq_lem_7102 _ _) n (fix ψ)
      ((closed_abs_eq_lem_2 _).1.box _ artinGaloisDef_540 _ hT)]
  have key := convex_measure_eq_lem_5218 (convex_measure_prop_of_bij_lem_4 submoduleDef_44 h_norm_le_hyp_52 (h_step_hyp_43428.symm.mono (convex_measure_exists_lem_434 _ χ) (core_arithmetic_eq_lem_17244 E))).2
    (inj_eq_lem_156 _ _) (fun q _ => (convex_measure_eq_zero_lem_578 q).le)
    (closed_abs_eq_lem_2 _).1.zero (((closed_abs_eq_lem_2 _).1.box _ ((fix φ).mono (h_step_hyp_636 φ fun _ _ => id))
      _ (hy.mono (inj_eq_lem_156 _ _))).mono (convex_measure_exists_lem_434 _ Prod.swap))
  rw [convex_measure_eq_lem_2438, convex_measure_eq_lem_2438] at key
  rw [← convex_measure_eq_lem_4194 (convex_measure_exists_lem_434 E fun x => (ψ x, φ x)) fun _ _ e => h_norm_le_hyp_52.1 e]
  exact key
theorem convex_measure_eq_of_surj_lem_6 {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {y : (towerBound → Δ) → W.M.F} (hy : Eqv y)
    (c : ℝ≥0) (hE : MatrixLinearNs1134 E) : exp_le_of_measurable_lem W c (fun E => y (φ ∘ E)) E = exp_le_of_measurable_lem W c y (φ ∘ E) := by
  obtain ⟨E', u', i⟩ := sum_eq_zero_of_submodule_card_lem Γ hE.1
  have b := convex_measure_prop_of_surj_lem_8 φ hφ
  have u := convex_measure_iff_lem_102.2 ⟨hE, u', i.symm⟩
  have key := convex_measure_eq_of_surj_lem_4 hφ hφ (μ := AddMonoidHom.id Γ) (fun _ h => h)
    (fun x hx => ⟨x, hx, rfl⟩) u c (hy.polynomial_rings_exists_lem (u'.comp b))
  simp only [AddMonoidHom.id_apply, map_add] at key
  rw [convex_measure_eq_lem_2370 (hy.comp b) c u, convex_measure_eq_lem_2370 hy c (convex_measure_iff_lem_102.2
    ⟨hE.comp b, u'.comp b, i.symm.mono (CombinatoricsGraphNs104.convex_measure_exists_lem_434 _ _)
      (CombinatoricsGraphNs104.convex_measure_exists_lem_434 _ _)⟩), convex_measure_eq_lem_5090 _ (c • _), convex_measure_eq_lem_5090 _ (c • _)]
  exact key
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1282
