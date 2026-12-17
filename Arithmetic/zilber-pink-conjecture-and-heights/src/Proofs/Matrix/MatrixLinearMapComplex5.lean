import Mathlib
import Proofs.Matrix.MatrixComplexFilter
import Proofs.Calculus.ComplexDerivDist7
import Proofs.Matrix.MatrixComplexDerivNeZero
import Proofs.Measure.MeasureMatrixSubgroup
import Proofs.General.AuxLemmas30
import Proofs.LinearMap.LinearMapComplexEq
import Proofs.General.AuxLemmas193
import Proofs.Weierstrass.WeierstrassMatrixSubmoduleNeZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.I.AuxNs4471

open Metric Filter Topology
open scoped MatrixGroups

noncomputable section

theorem complex_deriv_lem_57 {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) :
    Differentiable ℂ (fun z : Fin n → ℂ => AuxNs5395 θ (z i) (z k)) := by
  simp only [AuxNs5395, aux_sym_1521, complexSumDef_48, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  fun_prop

theorem complex_deriv_lem_101 {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) :
    DifferentiableOn ℂ (fun z : Fin n → ℂ => AuxNs3026 θ (z i) (z k)) (complexDef_288 n) := by
  have hD : DifferentiableOn ℂ complexDef_647 AuxNs14 := aux_sym_1422.J.aux_lem_6848.1.2
  have hi : DifferentiableOn ℂ (fun z : Fin n → ℂ => complexDef_647 (z i)) (complexDef_288 n) :=
    hD.comp (differentiable_apply i).differentiableOn (fun z hz => Set.mem_univ_pi.1 hz i)
  have hk : DifferentiableOn ℂ (fun z : Fin n → ℂ => complexDef_647 (z k)) (complexDef_288 n) :=
    hD.comp (differentiable_apply k).differentiableOn (fun z hz => Set.mem_univ_pi.1 hz k)
  exact (((complex_deriv_lem_57 θ i k).differentiableOn.pow 6).mul hi).mul hk


theorem eq_of_linear_map_complex_lem_25 {n : ℕ} (X : AuxStruct10 n) {i k : Fin n} (hi : i ∈ X.S0) (hk : k ∈ X.S0) (hik : i ≠ k)
    (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (h_step_42392 : ∀ p r, θ (aux_sym_1028 p r) = aux_sym_1028 (θ p) (θ r))
    (hθ : ∀ ξ ∈ finsetDef_25 X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩))
    (P : AuxStruct203 n) (γ γ' : Fin n → SL(2, ℤ)) (hg : aux_sym_8606 X.α0 (complexDef_44 γ P))
    (hg' : aux_sym_8606 X.α0 (complexDef_44 γ' P)) {u : ℂ} (hu : u ∈ AuxNs14) :
    aux_sym_5055 θ i k (complexDef_44 γ' P) u = aux_sym_5055 θ i k (complexDef_44 γ P) u := by
  have hcomp : ∀ v ∈ AuxNs14, aux_sym_47 (γ' * γ⁻¹) (complexDef_44 γ P v) = complexDef_44 γ' P v := by
    intro v aux_sym_6589
    rw [AuxNs4069.eq_of_complex_lem_532 (γ' * γ⁻¹) γ P aux_sym_6589, inv_mul_cancel_right]
  have h_step_52168 : aux_sym_8606 X.α0 (fun v => aux_sym_47 (γ' * γ⁻¹) (complexDef_44 γ P v)) :=
    AuxNs4069.of_complex_lem_19 X.α0 hg' (fun v aux_sym_6589 => (hcomp v aux_sym_6589).symm)
  have hΓ : complexDef_639 X.α0 (γ' * γ⁻¹) := aux_lem_7983 n X.α0 (γ' * γ⁻¹) (complexDef_44 γ P) hg h_step_52168
  have h_step_21370 := aux_lem_29314 aux_lem_22569 n X i hi k hk hik θ h_step_42392 hθ (γ' * γ⁻¹) hΓ
  have h_step_17707 := aux_lem_22915 θ.toLinearMap ((γ' * γ⁻¹) i) ((γ' * γ⁻¹) k) (fun p => h_step_21370 p)
  have hz := aux_sym_1422.I.AuxNs3720.aux_mem_lem_668 γ P hu
  show AuxNs3026 θ (complexDef_44 γ' P u i) (complexDef_44 γ' P u k) = AuxNs3026 θ (complexDef_44 γ P u i) (complexDef_44 γ P u k)
  rw [← hcomp u hu]
  exact h_step_17707 _ (Set.mem_univ_pi.1 hz i) _ (Set.mem_univ_pi.1 hz k)

theorem eq_of_linear_map_complex_lem_23 {n : ℕ} (X : AuxStruct10 n) {i k : Fin n} (hi : i ∈ X.S0) (hk : k ∈ X.S0)
    (hik : i ≠ k) (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (h_step_42392 : ∀ p r, θ (aux_sym_1028 p r) = aux_sym_1028 (θ p) (θ r))
    (hθ : ∀ ξ ∈ finsetDef_25 X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩))
    (P : AuxStruct203 n) (γ : Fin n → SL(2, ℤ)) (hg : aux_sym_8606 X.α0 (complexDef_44 γ P)) {u : ℂ} (hu : u ∈ AuxNs14) :
    aux_sym_5055 θ i k (complexDef_44 γ P) (u + 1) = aux_sym_5055 θ i k (complexDef_44 γ P) u := by
  have hg1 := aux_lem_18047 n X.α0 γ P hg
  rw [← eq_of_linear_map_complex_lem_25 X hi hk hik θ h_step_42392 hθ P γ _ hg hg1 hu]
  simp only [aux_sym_5055, aux_sym_1422.I.AuxNs3720.eq_of_complex_lem_507]

def aux_sym_9380 {n : ℕ} (α0 : AuxStruct203 n) (𝓑 : Set (AuxStruct203 n)) (α : ℂ → Fin n → ℂ) : Set ℂ :=
  {u | u ∈ AuxNs14 ∧ ¬ ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), aux_sym_8606 α0 (complexDef_44 γ' β) ∧
    ∃ u' ∈ R, α u = complexDef_44 γ' β u'}

theorem eq_of_complex_lem_370 (c : ℂ) : {w | w ∈ AuxNs14 ∧ aux_sym_5590 w = c}.Countable := by
  by_cases h : {w | w ∈ AuxNs14 ∧ aux_sym_5590 w = c}.Nonempty
  · obtain ⟨aux_sym_6643, hw0, hj0⟩ := h
    have := aux_sym_1422.I.AuxNs1702.aux_lem_21243
    refine (Set.countable_range fun g : SL(2, ℤ) => aux_sym_1354 g aux_sym_6643).mono ?_
    rintro w ⟨hw, hj⟩
    have h_step_34372 : aux_sym_8934 (⟨aux_sym_6643, hw0⟩ : UpperHalfPlane) = aux_sym_8934 ⟨w, hw⟩ := by
      rw [← complex_eq_lem_22, ← complex_eq_lem_22]
      exact hj0.trans hj.symm
    obtain ⟨g, hg⟩ := aux_sym_1422.J.aux_lem_28575 _ _ h_step_34372
    refine ⟨g, ?_⟩
    show aux_sym_1354 g ((⟨aux_sym_6643, hw0⟩ : UpperHalfPlane) : ℂ) = w
    rw [aux_sym_1422.I.complex_eq_lem_405, ← hg]
  · rw [Set.not_nonempty_iff_eq_empty.1 h]
    exact Set.countable_empty

theorem aux_lem_93 {n : ℕ} (C : AuxStruct209 n) (𝓑 : Set (AuxStruct203 n)) (aux_sym_1489 : Set (Fin n → ℂ))
    (hcov : C.V ⊆ aux_sym_1489 ∪ ⋃ β ∈ 𝓑, aux_sym_3524 '' (β.β '' R)) (γ : Fin n → SL(2, ℤ)) (P : AuxStruct203 n)
    (hP : Over P C) {u : ℂ} (hu : u ∈ AuxNs14) (hW : complexDef_44 γ P u ∉
      {z : Fin n → ℂ | (∀ j, z j ∈ AuxNs14) ∧ aux_sym_3524 z ∈ aux_sym_1489}) :
    ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), ∃ u' ∈ R, complexDef_44 γ P u = complexDef_44 γ' β u' := by
  have hz : ∀ j, complexDef_44 γ P u j ∈ AuxNs14 := Set.mem_univ_pi.1 (aux_sym_1422.I.AuxNs3720.aux_mem_lem_668 γ P hu)
  have hV : aux_sym_3524 (complexDef_44 γ P u) ∈ C.V := by
    have e : aux_sym_3524 (complexDef_44 γ P u) = aux_sym_3524 (P.β u) :=
      aux_sym_1422.P.AuxNs1651.eq_of_complex_lem_811 aux_sym_1422.J.aux_lem_6848 γ (fun j => aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 P hu j)
    rw [e]
    exact hP.1 u hu
  have hV0 : aux_sym_3524 (complexDef_44 γ P u) ∉ aux_sym_1489 := fun h => hW ⟨hz, h⟩
  rcases hcov hV with h | h
  · exact absurd h hV0
  · simp only [Set.mem_iUnion, Set.mem_image] at h
    obtain ⟨β, hβ, x, ⟨u', h_step_23744, rfl⟩, hx⟩ := h
    have h_step_40667 : ∀ j, ∃ g : SL(2, ℤ), complexDef_44 γ P u j = aux_sym_1354 g (β.β u' j) := by
      intro j
      have hb := aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 β (aux_subset_lem_185 h_step_23744) j
      have h_step_34372 : aux_sym_8934 (⟨β.β u' j, hb⟩ : UpperHalfPlane) = aux_sym_8934 ⟨complexDef_44 γ P u j, hz j⟩ := by
        rw [← complex_eq_lem_22, ← complex_eq_lem_22]
        exact congrFun hx j
      obtain ⟨g, hg⟩ := aux_sym_1422.J.aux_lem_28575 _ _ h_step_34372
      refine ⟨g, ?_⟩
      show complexDef_44 γ P u j = aux_sym_1354 g ((⟨β.β u' j, hb⟩ : UpperHalfPlane) : ℂ)
      rw [aux_sym_1422.I.complex_eq_lem_405, ← hg]
    choose γ' hγ' using h_step_40667
    exact ⟨β, hβ, γ', u', h_step_23744, funext hγ'⟩

theorem of_complex_lem_30 {n : ℕ} (X : AuxStruct10 n) (𝓑 : Set (AuxStruct203 n)) (h_step_37615 : 𝓑.Finite)
    (h_step_18509 : ∀ β ∈ 𝓑, Over β X.C) (aux_sym_1489 : Set (Fin n → ℂ)) (hV0 : aux_sym_1489.Finite)
    (hcov : X.C.V ⊆ aux_sym_1489 ∪ ⋃ β ∈ 𝓑, aux_sym_3524 '' (β.β '' R)) (γ : Fin n → SL(2, ℤ)) (P : AuxStruct203 n)
    (hP : Over P X.C) (hg : aux_sym_8606 X.α0 (complexDef_44 γ P)) : (aux_sym_9380 X.α0 𝓑 (complexDef_44 γ P)).Countable := by
  classical
  have := aux_sym_1422.I.AuxNs1702.aux_lem_21243
  have : Countable 𝓑 := h_step_37615.countable.to_subtype
  set W : Set (Fin n → ℂ) := {z | (∀ j, z j ∈ AuxNs14) ∧ aux_sym_3524 z ∈ aux_sym_1489} with h_step_33335
  have hW : W.Countable := by
    refine (hV0.countable.biUnion fun v _ =>
      Set.countable_pi (fun j => eq_of_complex_lem_370 (v j))).mono ?_
    rintro z ⟨hz, hzV⟩
    simp only [Set.mem_iUnion]
    exact ⟨aux_sym_3524 z, hzV, fun j => ⟨hz j, rfl⟩⟩
  let ι : Type := Option ((Fin n → SL(2, ℤ)) × 𝓑)
  let A : ι → ℂ → Fin n → ℂ := fun m => Option.elim m (complexDef_44 γ P) (fun p => complexDef_44 p.1 p.2.1)
  have hA : ∀ m, auxDef_9398 X.C (A m) := by
    intro m
    rcases m with _ | p
    · exact ⟨γ, P, hP, rfl⟩
    · exact ⟨p.1, p.2.1, h_step_18509 _ p.2.2, rfl⟩
  let aux_sym_2678 : ℂ → Prop := fun u => ∃ p : (Fin n → SL(2, ℤ)) × 𝓑, ∃ v ∈ R,
    complexDef_44 γ P u = complexDef_44 p.1 p.2.1 v
  have h_step_9502 : ∀ u ∈ AuxNs14, complexDef_44 γ P u ∉ W → aux_sym_2678 u := by
    intro u hu hW'
    obtain ⟨β, hβ, γ', u', h_step_23744, he⟩ := aux_lem_93 X.C 𝓑 aux_sym_1489 hcov γ P hP hu hW'
    exact ⟨(γ', ⟨β, hβ⟩), u', h_step_23744, he⟩
  let pick : ℂ → ι := fun u => if h : aux_sym_2678 u then some (Classical.choose h) else none
  have h_step_11096 : ∀ u, (h : aux_sym_2678 u) → pick u = some (Classical.choose h) := by
    intro u h
    simp only [pick, dif_pos h]
  have h_step_46044 : ∀ u ∈ AuxNs14, complexDef_44 γ P u ∉ W → ∃ v ∈ AuxNs14, A (pick u) v = complexDef_44 γ P u := by
    intro u hu hW'
    have h := h_step_9502 u hu hW'
    obtain ⟨v, h_step_51284, aux_sym_6589⟩ := Classical.choose_spec h
    refine ⟨v, aux_subset_lem_185 h_step_51284, ?_⟩
    rw [h_step_11096 u h]
    exact aux_sym_6589.symm
  have hS : X.C.S.Nonempty := X.fld_1634.mono X.fld_2799
  have hc := aux_lem_24400 n X.C X.α0 (complexDef_44 γ P) hS ⟨γ, P, hP, rfl⟩ hg ι A hA W AuxNs14 pick hW
    subset_rfl h_step_46044
  refine hc.mono ?_
  rintro u ⟨hu, hnot⟩
  refine ⟨hu, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hW', h_step_52168⟩ := hcon
  have h := h_step_9502 u hu hW'
  obtain ⟨v, h_step_51284, aux_sym_6589⟩ := Classical.choose_spec h
  rw [h_step_11096 u h] at h_step_52168
  exact hnot ⟨(Classical.choose h).2.1, (Classical.choose h).2.2, (Classical.choose h).1, h_step_52168,
    v, h_step_51284, aux_sym_6589⟩


theorem aux_lem_4836 (hC : complexDerivDistDef_11) : aux_sym_1422.I.aux_sym_2306 := by
  intro n X i hi k hk hik θ h_step_42392 hθ
  classical
  have hS : X.C.S.Nonempty := X.fld_1634.mono X.fld_2799
  obtain ⟨𝓑, h_step_53028, h_step_18509, aux_sym_1489, hV0, hcov⟩ := aux_sym_1422.P.aux_lem_14221 n X.C hS
  set G : Set (AuxStruct203 n) := {β | β ∈ 𝓑 ∧ ∃ γ, aux_sym_8606 X.α0 (complexDef_44 γ β)} with h_step_15761
  have hGf : G.Finite := h_step_53028.subset fun β h => h.1
  let h_step_7962 : AuxStruct203 n → Fin n → SL(2, ℤ) := fun β =>
    if h : ∃ γ, aux_sym_8606 X.α0 (complexDef_44 γ β) then Classical.choose h else 1
  have hγs : ∀ β ∈ G, aux_sym_8606 X.α0 (complexDef_44 (h_step_7962 β) β) := by
    intro β hβ
    simp only [h_step_7962, dif_pos hβ.2]
    exact Classical.choose_spec hβ.2
  have h_step_35572 : ∀ β ∈ G, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
      ∀ u ∈ AuxNs14, g (aux_sym_2758 u) = aux_sym_5055 θ i k (complexDef_44 (h_step_7962 β) β) u := by
    intro β hβ
    obtain ⟨K, hK, -⟩ := norm_exp_le_lem_28 θ i k (h_step_7962 β) β
    exact hC _ K (aux_sym_1422.I.AuxNs3720.of_complex_lem_135 ⟨_, β, h_step_18509 β hβ.1, rfl⟩ (complex_deriv_lem_101 θ i k))
      (fun u hu => eq_of_linear_map_complex_lem_23 X hi hk hik θ h_step_42392 hθ β (h_step_7962 β) (hγs β hβ) hu) hK
  choose! g hgd aux_sym_1561 using h_step_35572
  set r : ℝ := Real.exp (-2 * Real.pi) with hr
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (show -2 * Real.pi < 0 by linarith only [Real.pi_pos])
    rwa [Real.exp_zero] at h
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hmax : ∀ β ∈ G, ∃ q ∈ closedBall (0 : ℂ) r, IsMaxOn (norm ∘ g β) (closedBall 0 r) q :=
    fun β hβ => (isCompact_closedBall 0 r).exists_isMaxOn (nonempty_closedBall.2 hr0)
      ((hgd β hβ).continuousOn.mono (closedBall_subset_ball hr1)).norm
  choose! q hq h_step_43181 using hmax
  have h_step_3871 : ¬ AuxNs14.Countable :=
    aux_sym_1422.I.AuxNs1702.of_complex_lem_619 aux_sym_1422.I.AuxNs1702.aux_sym_1414 ⟨Complex.I, by simp [AuxNs14]⟩
  have h_step_19553 : aux_sym_8606 X.α0 (complexDef_44 1 X.α0) := by rw [aux_eq_lem_4361]; exact aux_lem_19086 X.α0
  have h_step_42222 : G.Nonempty := by
    have hc := of_complex_lem_30 X 𝓑 h_step_53028 h_step_18509 aux_sym_1489 hV0 hcov 1 X.α0 X.aux_sym_3171 h_step_19553
    have hns : ¬ AuxNs14 ⊆ aux_sym_9380 X.α0 𝓑 (complexDef_44 1 X.α0) := fun h => h_step_3871 (hc.mono h)
    rw [Set.not_subset] at hns
    obtain ⟨u, hu, aux_sym_1520⟩ := hns
    have : ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), aux_sym_8606 X.α0 (complexDef_44 γ' β) ∧
        ∃ u' ∈ R, complexDef_44 1 X.α0 u = complexDef_44 γ' β u' := by
      by_contra hcon
      exact aux_sym_1520 ⟨hu, hcon⟩
    obtain ⟨β, hβ, γ', hg', -⟩ := this
    exact ⟨β, hβ, γ', hg'⟩
  obtain ⟨h_step_39726, h_step_10953, h_step_37063⟩ := Set.exists_max_image G (fun β => ‖g β (q β)‖) hGf h_step_42222
  set M : ℝ := ‖g h_step_39726 (q h_step_39726)‖ with hM
  have h_step_1080 : ∀ β ∈ G, ∀ u' ∈ R, ‖aux_sym_5055 θ i k (complexDef_44 (h_step_7962 β) β) u'‖ ≤ M := by
    intro β hβ u' hu'
    rw [← aux_sym_1561 β hβ u' (aux_subset_lem_185 hu')]
    have hq' : aux_sym_2758 u' ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall, dist_zero_right, norm_eq_lem_101, hr]
      apply Real.exp_le_exp.mpr
      have : 1 ≤ u'.im := hu'.2.2
      nlinarith only [this, Real.pi_pos]
    exact (h_step_43181 β hβ hq').trans (h_step_37063 β hβ)
  have h_step_41462 : ∀ (γ : Fin n → SL(2, ℤ)) (P : AuxStruct203 n), ∀ u ∈ AuxNs14,
      u ∉ aux_sym_9380 X.α0 𝓑 (complexDef_44 γ P) → ‖aux_sym_5055 θ i k (complexDef_44 γ P) u‖ ≤ M := by
    intro γ P u hu aux_sym_1520
    have : ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), aux_sym_8606 X.α0 (complexDef_44 γ' β) ∧
        ∃ u' ∈ R, complexDef_44 γ P u = complexDef_44 γ' β u' := by
      by_contra hcon
      exact aux_sym_1520 ⟨hu, hcon⟩
    obtain ⟨β, hβ, γ', hg', u', h_step_23744, he⟩ := this
    have h_step_26254 : β ∈ G := ⟨hβ, γ', hg'⟩
    have e1 : aux_sym_5055 θ i k (complexDef_44 γ P) u = aux_sym_5055 θ i k (complexDef_44 γ' β) u' := by
      simp only [aux_sym_5055, he]
    rw [e1, eq_of_linear_map_complex_lem_25 X hi hk hik θ h_step_42392 hθ β (h_step_7962 β) γ' (hγs β h_step_26254) hg' (aux_subset_lem_185 h_step_23744)]
    exact h_step_1080 β h_step_26254 u' h_step_23744
  have h_step_21078 := of_complex_lem_30 X 𝓑 h_step_53028 h_step_18509 aux_sym_1489 hV0 hcov (h_step_7962 h_step_39726) h_step_39726 (h_step_18509 h_step_39726 h_step_10953.1) (hγs h_step_39726 h_step_10953)
  have hball : ∀ q0 ∈ ball (0 : ℂ) 1, ‖g h_step_39726 q0‖ ≤ M := by
    intro q0 aux_sym_2439
    by_contra hlt
    push Not at hlt
    have h_step_22959 : ({0} ∪ aux_sym_2758 '' aux_sym_9380 X.α0 𝓑 (complexDef_44 (h_step_7962 h_step_39726) h_step_39726) : Set ℂ).Countable :=
      (Set.countable_singleton 0).union (h_step_21078.image aux_sym_2758)
    have hopen : IsOpen (ball (0 : ℂ) 1 ∩ (norm ∘ g h_step_39726) ⁻¹' Set.Ioi M) :=
      (hgd h_step_39726 h_step_10953).continuousOn.norm.isOpen_inter_preimage isOpen_ball isOpen_Ioi
    obtain ⟨aux_sym_1492, ⟨h_step_56206, h_step_27695⟩, h_step_20268⟩ :=
      (h_step_22959.dense_compl ℂ).inter_open_nonempty _ hopen ⟨q0, aux_sym_2439, hlt⟩
    have h_step_6767 : aux_sym_1492 ≠ 0 := fun h => h_step_20268 (Or.inl h)
    set aux_sym_8753 := Function.Periodic.invQParam 1 aux_sym_1492 with h_step_35816
    have he : aux_sym_2758 aux_sym_8753 = aux_sym_1492 := by
      rw [eq_of_complex_lem_73]
      exact Function.Periodic.qParam_right_inv one_ne_zero h_step_6767
    have hu2 : aux_sym_8753 ∈ AuxNs14 := by
      show 0 < aux_sym_8753.im
      rw [h_step_35816, Function.Periodic.im_invQParam]
      have h1 : ‖aux_sym_1492‖ < 1 := by simpa [mem_ball, dist_zero_right] using h_step_56206
      have h2 : 0 < ‖aux_sym_1492‖ := norm_pos_iff.2 h_step_6767
      have h3 : Real.log ‖aux_sym_1492‖ < 0 := Real.log_neg h2 h1
      have h4 : 0 < 2 * Real.pi := by positivity
      have h5 : -(1 : ℝ) / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (by norm_num) h4
      nlinarith only [h3, h5]
    have h_step_38884 : aux_sym_8753 ∉ aux_sym_9380 X.α0 𝓑 (complexDef_44 (h_step_7962 h_step_39726) h_step_39726) := fun h => h_step_20268 (Or.inr ⟨aux_sym_8753, h, he⟩)
    have hb := h_step_41462 (h_step_7962 h_step_39726) h_step_39726 aux_sym_8753 hu2 h_step_38884
    rw [← aux_sym_1561 h_step_39726 h_step_10953 aux_sym_8753 hu2, he] at hb
    exact absurd h_step_27695 (not_lt.2 hb)
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
    isOpen_ball (hgd h_step_39726 h_step_10953) (closedBall_subset_ball hr1 (hq h_step_39726 h_step_10953)) (fun q hq => hball q hq)
  set κ : ℂ := g h_step_39726 (q h_step_39726) with hκ
  have h_step_24032 : ∀ u ∈ AuxNs14, aux_sym_5055 θ i k (complexDef_44 (h_step_7962 h_step_39726) h_step_39726) u = κ := by
    intro u hu
    rw [← aux_sym_1561 h_step_39726 h_step_10953 u hu]
    exact hconst (aux_sym_1422.P.AuxNs1651.complex_dist_mem_lem_9 hu)
  let F : (Fin n → ℂ) → ℂ := fun z => AuxNs3026 θ (z i) (z k) - κ
  have hF : DifferentiableOn ℂ F (complexDef_288 n) := (complex_deriv_lem_101 θ i k).sub_const κ
  have h0 : ∀ u ∈ AuxNs14, F (X.α0.β u) = 0 := by
    refine ((hγs h_step_39726 h_step_10953) F hF).1 fun u hu => ?_
    show aux_sym_5055 θ i k (complexDef_44 (h_step_7962 h_step_39726) h_step_39726) u - κ = 0
    rw [h_step_24032 u hu, sub_self]
  obtain ⟨⟨h_step_37974, aux_sym_918, -, hg1, e1, he1, hx1⟩, -⟩ := aux_lem_22569 n X i hi
  have h1 : ∀ u ∈ AuxNs14, aux_sym_5055 θ i k (complexDef_44 h_step_37974 aux_sym_918) u = κ := by
    intro u hu
    have := ((hg1 F hF).2 h0) u hu
    exact sub_eq_zero.1 this
  have aux_sym_5070 : 1 ≤ aux_sym_918.e i := by
    have h := congrFun hx1 0
    simp only [finsetDef_92, aux_sym_273, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul] at h
    by_contra hlt
    have h_step_51736 : aux_sym_918.e i = 0 := by omega
    rw [h_step_51736] at h
    simp at h
    linarith only [h, he1]
  obtain ⟨K, -, hK⟩ := norm_exp_le_lem_28 θ i k h_step_37974 aux_sym_918
  have h_step_18868 : κ = 0 := by
    have hb : ∀ y : ℝ, 0 < y → ‖κ‖ ≤ K * Real.exp (-y) := by
      intro y hy
      have hu : (y : ℂ) * Complex.I ∈ AuxNs14 := by simp [AuxNs14, hy]
      have := hK aux_sym_5070 _ hu (by simp)
      rw [h1 _ hu] at this
      simpa using this
    have ht : Tendsto (fun y : ℝ => K * Real.exp (-y)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K
    have : ‖κ‖ ≤ 0 :=
      ge_of_tendsto ht (eventually_atTop.2 ⟨1, fun y hy => hb y (by linarith only [hy])⟩)
    exact norm_le_zero_iff.1 this
  intro u hu
  have := h0 u hu
  simp only [F, h_step_18868, sub_zero] at this
  exact this

end

end aux_sym_1422.I.AuxNs4471
