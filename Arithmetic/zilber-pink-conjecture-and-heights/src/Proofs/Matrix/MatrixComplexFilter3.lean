import Mathlib
import Proofs.Matrix.MatrixComplexDerivNeZero
import Proofs.Matrix.MatrixComplexAnalytic5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.I.AuxNs3720

open Metric Topology Filter
open scoped MatrixGroups

def auxDef_5643 {n : ℕ} (X : AuxStruct10 n) (i : Fin n) : Set ℂ :=
  ⋃ (α : ℂ → Fin n → ℂ) (_ : auxDef_9398 X.C α ∧ aux_sym_8606 X.α0 α), (fun u => α u i) '' AuxNs14

theorem of_complex_lem_103 {O : Set ℂ} (hO : IsOpen O) (aux_sym_8036 : O.Nonempty) : ¬ O.Countable := by
  intro hc
  obtain ⟨x, hx1, hx2⟩ := (hc.dense_compl ℂ).inter_open_nonempty O hO aux_sym_8036
  exact hx2 hx1

theorem continuous_lem_48 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : AuxStruct203 n) (i : Fin n) :
    ContinuousOn (fun u => complexDef_44 γ P u i) AuxNs14 :=
  fun u hu => ((differentiableAt_pi.1 (complex_deriv_lem_15 γ P hu) i).continuousAt).continuousWithinAt

theorem eq_of_complex_lem_995 (w : ℂ) : aux_sym_1354 1 w = w := by simp [aux_sym_1354]

theorem dist_subset_of_complex_lem_3 (h_step_38404 : aux_sym_1422.P.aux_decl_683) {n : ℕ} (X : AuxStruct10 n) {i : Fin n} (hi : i ∈ X.C.S)
    {z0 : ℂ} (h_step_18726 : z0 ∈ AuxNs14) (hK : z0 ∈ closure (auxDef_5643 X i)) :
    ∃ ρ > 0, ball z0 ρ ⊆ closure (auxDef_5643 X i) := by
  obtain ⟨ρ, hρ, 𝓑, hfin, aux_sym_3171, hcov, hsurj⟩ := h_step_38404 n X.C i hi z0 h_step_18726
  obtain ⟨b, h_step_5851, hb⟩ := Metric.mem_closure_iff.1 hK ρ hρ
  have h_step_47086 : b ∈ ⋃ (α : ℂ → Fin n → ℂ) (_ : auxDef_9398 X.C α ∧ aux_sym_8606 X.α0 α),
      (fun u => α u i) '' AuxNs14 := h_step_5851
  obtain ⟨α, ⟨hα, h_step_52168⟩, h_step_37245⟩ := Set.mem_iUnion₂.1 h_step_47086
  obtain ⟨u1, hu1, rfl⟩ := h_step_37245
  obtain ⟨γ, P, hP, rfl⟩ := hα
  set N : Set ℂ := AuxNs14 ∩ (fun u => complexDef_44 γ P u i) ⁻¹' ball z0 ρ with hN
  have h_step_10895 : IsOpen N :=
    (continuous_lem_48 γ P i).isOpen_inter_preimage aux_sym_1422.A.AuxNs4138.aux_lem_25555 isOpen_ball
  have h_step_37654 : u1 ∈ N := ⟨hu1, by rw [Set.mem_preimage, mem_ball, dist_comm]; exact hb⟩
  have h_step_14129 := eq_of_complex_lem_331 γ P hP hi z0
  set O : Set ℂ := N \ {u | u ∈ AuxNs14 ∧ complexDef_44 γ P u i = z0} with hO
  have h_step_20183 : ¬ O.Countable := by
    intro hc
    apply of_complex_lem_103 h_step_10895 ⟨u1, h_step_37654⟩
    refine (hc.union h_step_14129).mono ?_
    intro u hu
    by_cases h : u ∈ {u | u ∈ AuxNs14 ∧ complexDef_44 γ P u i = z0}
    · exact Or.inr h
    · exact Or.inl ⟨hu, h⟩
  have aux_sym_2202 : ∀ u ∈ O, ∃ β ∈ 𝓑, ∃ u' ∈ R, ∃ γ' : Fin n → SL(2, ℤ), γ' i = 1 ∧
      complexDef_44 γ P u = aux_sym_47 γ' (β.β u') := by
    intro u hu
    have huH : u ∈ AuxNs14 := hu.1.1
    have aux_sym_8036 : complexDef_44 γ P u i ≠ z0 := fun h => hu.2 ⟨huH, h⟩
    have hball : dist (complexDef_44 γ P u i) z0 < ρ := hu.1.2
    apply hcov
    · exact Set.mem_univ_pi.1 (aux_mem_lem_668 γ P huH)
    · show aux_sym_3524 (aux_sym_47 γ (P.β u)) ∈ X.C.V
      rw [aux_sym_1422.P.AuxNs1651.eq_of_complex_lem_811 aux_sym_1422.J.aux_lem_6848 γ
        (fun k => aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 P huH k)]
      exact hP.1 u huH
    · exact norm_pos_iff.2 (sub_ne_zero.2 aux_sym_8036)
    · rw [← dist_eq_norm]; exact hball
  have : Countable 𝓑 := hfin.countable.to_subtype
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  have : Countable SL(2, ℤ) := Subtype.countable
  let A : (𝓑 × (Fin n → SL(2, ℤ))) → ℂ → Fin n → ℂ := fun m => complexDef_44 m.2 m.1.1
  have hA : ∀ m, auxDef_9398 X.C (A m) := fun m => ⟨m.2, m.1.1, aux_sym_3171 _ m.1.2, rfl⟩
  have hloc : ∀ u ∈ O, ∃ m : 𝓑 × (Fin n → SL(2, ℤ)), m.2 i = 1 ∧
      ∃ v ∈ AuxNs14, A m v = complexDef_44 γ P u := by
    intro u hu
    obtain ⟨β, hβ, u', hu', γ', hγ', heq⟩ := aux_sym_2202 u hu
    exact ⟨(⟨β, hβ⟩, γ'), hγ', u', aux_subset_lem_185 hu', heq.symm⟩
  obtain ⟨u0, hu0⟩ : O.Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun h => h_step_20183 (h ▸ Set.countable_empty)
  obtain ⟨m0, -⟩ := hloc u0 hu0
  have hex : ∀ u, ∃ m : 𝓑 × (Fin n → SL(2, ℤ)), u ∈ O →
      (m.2 i = 1 ∧ ∃ v ∈ AuxNs14, A m v = complexDef_44 γ P u) := by
    intro u
    by_cases h : u ∈ O
    · obtain ⟨m, hm⟩ := hloc u h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨m0, fun h' => absurd h' h⟩
  choose pick h_step_46044 using hex
  have hc := aux_sym_1422.I.aux_lem_24400 n X.C X.α0 (complexDef_44 γ P) ⟨i, hi⟩ ⟨γ, P, hP, rfl⟩ h_step_52168
    (𝓑 × (Fin n → SL(2, ℤ))) A hA ∅ O pick Set.countable_empty (fun u hu => hu.1.1)
    (fun u hu _ => (h_step_46044 u hu).2)
  obtain ⟨u, h_step_11422, hgu⟩ : ∃ u ∈ O, aux_sym_8606 X.α0 (A (pick u)) := by
    by_contra h
    push Not at h
    have hsub : O ⊆ {u | u ∈ O ∧ (complexDef_44 γ P u ∈ (∅ : Set (Fin n → ℂ)) ∨
        ¬ aux_sym_8606 X.α0 (A (pick u)))} := fun u hu => ⟨hu, Or.inr (h u hu)⟩
    exact h_step_20183 (hc.mono hsub)
  refine ⟨ρ, hρ, fun w hw => ?_⟩
  by_cases hw0 : w = z0
  · rw [hw0]; exact hK
  · obtain ⟨v, aux_sym_6589, hvw⟩ := hsurj (pick u).1.1 (pick u).1.2 w (norm_pos_iff.2 (sub_ne_zero.2 hw0))
      (by rw [← dist_eq_norm]; exact hw)
    apply subset_closure
    show w ∈ ⋃ (α : ℂ → Fin n → ℂ) (_ : auxDef_9398 X.C α ∧ aux_sym_8606 X.α0 α), (fun u => α u i) '' AuxNs14
    refine Set.mem_iUnion₂.2 ⟨A (pick u), ⟨hA _, hgu⟩, v, aux_sym_6589, ?_⟩
    show aux_sym_1354 ((pick u).2 i) ((pick u).1.1.β v i) = w
    rw [(h_step_46044 u h_step_11422).1, hvw]
    exact eq_of_complex_lem_995 w

theorem mem_of_complex_lem_119 (h_step_38404 : aux_sym_1422.P.aux_decl_683) {n : ℕ} (X : AuxStruct10 n) {i : Fin n} (hi : i ∈ X.C.S)
    {z : ℂ} (hz : z ∈ AuxNs14) (hK : z ∈ closure (auxDef_5643 X i)) : z ∈ interior (closure (auxDef_5643 X i)) := by
  obtain ⟨ρ, hρ, hball⟩ := dist_subset_of_complex_lem_3 h_step_38404 X hi hz hK
  exact mem_interior.2 ⟨ball z ρ, hball, isOpen_ball, mem_ball_self hρ⟩

end aux_sym_1422.I.AuxNs3720

namespace aux_sym_1422.I

open aux_sym_1422.I.AuxNs3720

theorem aux_lem_31539 (h_step_38404 : aux_sym_1422.P.aux_decl_683) : aux_sym_10340 := by
  intro n X i hi
  show AuxNs14 ⊆ closure (auxDef_5643 X i)
  have hsub : closure (interior (closure (auxDef_5643 X i))) ∩ AuxNs14 ⊆ interior (closure (auxDef_5643 X i)) := by
    rintro z ⟨hz, h_step_44395⟩
    exact mem_of_complex_lem_119 h_step_38404 X hi h_step_44395
      (closure_minimal interior_subset isClosed_closure hz)
  have hI : Complex.I ∈ AuxNs14 := by
    show 0 < Complex.I.im
    simp
  have h_step_44395 : X.α0.β Complex.I i ∈ AuxNs14 := aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 _ hI i
  have h_step_25586 : X.α0.β Complex.I i ∈ auxDef_5643 X i := by
    show _ ∈ ⋃ (α : ℂ → Fin n → ℂ) (_ : auxDef_9398 X.C α ∧ aux_sym_8606 X.α0 α), (fun u => α u i) '' AuxNs14
    exact Set.mem_iUnion₂.2
      ⟨X.α0.β, ⟨aux_lem_19050 X.C X.α0 X.aux_sym_3171, aux_lem_19086 X.α0⟩, Complex.I, hI, rfl⟩
  have aux_sym_8036 : (AuxNs14 ∩ interior (closure (auxDef_5643 X i))).Nonempty :=
    ⟨_, h_step_44395, mem_of_complex_lem_119 h_step_38404 X hi h_step_44395 (subset_closure h_step_25586)⟩
  exact (aux_sym_1422.A.AuxNs4138.aux_lem_17023.subset_of_closure_inter_subset isOpen_interior aux_sym_8036
    hsub).trans interior_subset

end aux_sym_1422.I

