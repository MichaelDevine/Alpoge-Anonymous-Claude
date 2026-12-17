import Mathlib
import Proofs.Matrix.MatrixDetLinIndep4
set_option autoImplicit false
namespace aux_sym_9078.aux_sym_5475

open Module Topology

variable {g : ℕ}

private theorem aux_lem_21210 (z : complexDef_360 g) : (sym z).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, sym, Matrix.of_apply]
  by_cases h1 : j ≤ i <;> by_cases h2 : i ≤ j
  · obtain rfl := le_antisymm h2 h1
    rfl
  · simp only [h1, h2, dite_true, dite_false]
  · simp only [h1, h2, dite_true, dite_false]
  · exact absurd (le_total i j) (by tauto)

private theorem eq_of_complex_lem_88 (v z : complexDef_360 g) (t : ℂ) : sym v + t • sym z = sym (v + t • z) := by
  ext i j
  simp only [sym, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply]
  split_ifs <;> rfl

private theorem aux_eq_lem_6896 (z : complexDef_360 g) (p : aux_sym_6959 g) : sym z p.1.1 p.1.2 = z p := by
  simp [sym, p.2]

private theorem complex_eq_zero_lem_53 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (φ : ι → Dual ℂ (κ → ℂ)) (h : ∀ z : κ → ℂ, (∀ i, φ i z = 0) → z = 0) :
    ∃ f : κ → ι, ∀ z : κ → ℂ, (∀ p, φ (f p) z = 0) → z = 0 := by
  let T : (κ → ℂ) →ₗ[ℂ] ι → ℂ := LinearMap.pi φ
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun z hz => h z fun i => congrFun hz i
  have h_step_26873 : Submodule.span ℂ (Set.range φ) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun ψ => ?_
    obtain ⟨χ, rfl⟩ := LinearMap.dualMap_surjective_of_injective hT ψ
    have hχ : T.dualMap χ = ∑ i, χ (fun j => if i = j then 1 else 0) • φ i := by
      refine LinearMap.ext fun z => ?_
      simp [LinearMap.dualMap_apply, LinearMap.pi_apply_eq_sum_univ χ (T z), T, mul_comm]
    rw [hχ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨μ, a, -, hs, hli⟩ := exists_linearIndependent' ℂ φ
  let B : Basis μ ℂ (Dual ℂ (κ → ℂ)) := Basis.mk hli (by rw [hs, h_step_26873])
  let e : μ ≃ κ := B.indexEquiv (Pi.basisFun ℂ κ).dualBasis
  refine ⟨fun p => a (e.symm p), fun z hz => ?_⟩
  have hB : ∀ k, Dual.eval ℂ (κ → ℂ) z (B k) = 0 := fun k => by
    simpa [B] using hz (e k)
  have h0 : Dual.eval ℂ (κ → ℂ) z = 0 := B.ext fun k => by simpa using hB k
  exact (forall_dual_apply_eq_zero_iff ℂ z).mp fun ψ => by
    simpa using LinearMap.congr_fun h0 ψ

theorem aux_lem_3260 : auxDef_13894 := by
  intro _ aux_sym_721 g M 𝒯 hL c₀ v aux_sym_6589 h0
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL
  let N : aux_sym_6119 g M → complexDef_360 g → ℂ := fun c y => aux_sym_9136 M (sym y) c
  have hA : ∀ c, AnalyticAt ℂ (N c) v := fun c => (aux_sym_721 g fun i => ((c i : ℕ) : ℚ) / M).1.1 v aux_sym_6589
  have hR : ∀ c, DifferentiableAt ℂ (fun y => aux_sym_177 M c₀ (sym y) c) v := fun c => by
    simp only [aux_sym_177, div_eq_mul_inv]
    exact (hA c).differentiableAt.mul ((hA c₀).differentiableAt.inv h0)
  have aux_sym_5181 : ∀ z : complexDef_360 g, (∀ c, fderiv ℂ (fun y => aux_sym_177 M c₀ (sym y) c) v z = 0) → z = 0 := by
    intro z hz
    let ℓ : ℂ → complexDef_360 g := fun t => v + t • z
    have hℓ : HasDerivAt ℓ z 0 := by
      simpa [ℓ] using ((hasDerivAt_id (0 : ℂ)).smul_const z).const_add v
    have h_step_6812 : ℓ 0 = v := by simp [ℓ]
    have aux_sym_6804 : HasDerivAt (fun t => N c₀ (ℓ t)) (fderiv ℂ (N c₀) v z) 0 :=
      (hA c₀).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ h_step_6812.symm
    have hsym : sym z = 0 := by
      refine hB.aux_sym_8220 (sym v) aux_sym_6589 (sym z) (fderiv ℂ (N c₀) v z / N c₀ v) (aux_lem_21210 z) fun c => ?_
      have h_step_6331 : HasDerivAt (fun t => aux_sym_177 M c₀ (sym (ℓ t)) c) 0 0 := by
        have := (hR c).hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ h_step_6812.symm
        rw [hz c] at this
        exact this
      have aux_sym_398 : (fun t => N c (ℓ t)) =ᶠ[𝓝 0] fun t => aux_sym_177 M c₀ (sym (ℓ t)) c * N c₀ (ℓ t) :=
        (aux_sym_6804.continuousAt.eventually_ne (by simpa [h_step_6812, N] using h0)).mono fun t ht =>
          (div_mul_cancel₀ _ ht).symm
      have h_step_16341 := (h_step_6331.mul aux_sym_6804).congr_of_eventuallyEq aux_sym_398
      have h_step_55675 : (fun t : ℂ => aux_sym_9136 M (sym v + t • sym z) c) = fun t => N c (ℓ t) := by
        funext t
        simp only [N, ℓ, eq_of_complex_lem_88]
      rw [h_step_55675, h_step_16341.deriv, h_step_6812]
      simp only [N, aux_sym_177]
      field_simp
      ring
    funext p
    rw [← aux_eq_lem_6896 z p, hsym]
    rfl
  obtain ⟨f, hf⟩ := complex_eq_zero_lem_53
    (fun c => (fderiv ℂ (fun y => aux_sym_177 M c₀ (sym y) c) v : complexDef_360 g →ₗ[ℂ] ℂ)) aux_sym_5181
  refine ⟨f, ?_⟩
  rw [fderiv_pi fun p => hR (f p)]
  refine (injective_iff_map_eq_zero _).mpr fun z hz => hf z fun p => ?_
  simpa using congrFun hz p

end aux_sym_9078.aux_sym_5475
