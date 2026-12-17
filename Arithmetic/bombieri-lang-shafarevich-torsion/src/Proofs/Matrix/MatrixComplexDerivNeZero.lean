import Mathlib
import Proofs.Derivation.DerivationMvpolyPoly28
import Proofs.Topology.ComplexFilterDistLt
import Proofs.Convex.ConvexComplexDerivLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.I.AuxNs3720

open Metric Topology Filter
open scoped MatrixGroups

theorem aux_sym_3930 (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ AuxNs14) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have hz' : 0 < z.im := hz
  have aux_sym_6739 := congrArg Complex.im h
  have aux_sym_8919 := congrArg Complex.re h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, Complex.zero_re, sub_zero] at aux_sym_6739 aux_sym_8919
  have hc : (g 1 0 : ℝ) = 0 := by
    rcases mul_eq_zero.1 aux_sym_6739 with h1 | h1
    · exact h1
    · linarith
  have hc' : g 1 0 = 0 := by exact_mod_cast hc
  rw [hc, zero_mul, zero_add] at aux_sym_8919
  have hd : g 1 1 = 0 := by exact_mod_cast aux_sym_8919
  have aux_sym_6395 := Matrix.SpecialLinearGroup.det_coe g
  rw [Matrix.det_fin_two, hc', hd] at aux_sym_6395
  simp at aux_sym_6395

theorem mem_of_complex_lem_6 (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ AuxNs14) : aux_sym_1354 g z ∈ AuxNs14 := by
  have h : aux_sym_1354 g z = ((g • (⟨z, hz⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    aux_sym_1422.I.complex_eq_lem_405 g ⟨z, hz⟩
  show 0 < (aux_sym_1354 g z).im
  rw [h]
  exact UpperHalfPlane.im_pos _

theorem eq_of_complex_lem_489 (g : SL(2, ℤ)) {z w : ℂ} (hz : z ∈ AuxNs14) (hw : w ∈ AuxNs14) (h : aux_sym_1354 g z = aux_sym_1354 g w) :
    z = w := by
  have h1 : aux_sym_1354 g z = ((g • (⟨z, hz⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    aux_sym_1422.I.complex_eq_lem_405 g ⟨z, hz⟩
  have h2 : aux_sym_1354 g w = ((g • (⟨w, hw⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    aux_sym_1422.I.complex_eq_lem_405 g ⟨w, hw⟩
  rw [h1, h2] at h
  have h3 := (smul_left_cancel_iff g).1 (UpperHalfPlane.ext h)
  exact congrArg UpperHalfPlane.coe h3

theorem complex_deriv_lem_209 (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ AuxNs14) : DifferentiableAt ℂ (aux_sym_1354 g) z := by
  show DifferentiableAt ℂ
    (fun w : ℂ => ((g 0 0 : ℂ) * w + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * w + (g 1 1 : ℂ))) z
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (aux_sym_3930 g hz)

theorem aux_sym_9938 {n : ℕ} (γ : Fin n → SL(2, ℤ)) {z : Fin n → ℂ} (hz : z ∈ complexDef_288 n) :
    aux_sym_47 γ z ∈ complexDef_288 n :=
  Set.mem_univ_pi.2 fun k => mem_of_complex_lem_6 (γ k) (Set.mem_univ_pi.1 hz k)

theorem complex_deriv_lem_80 {n : ℕ} (γ : Fin n → SL(2, ℤ)) : DifferentiableOn ℂ (aux_sym_47 γ) (complexDef_288 n) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  rw [differentiableAt_pi]
  intro k
  exact (complex_deriv_lem_209 (γ k) (Set.mem_univ_pi.1 hz k)).comp z (differentiableAt_apply k z)

theorem complex_deriv_lem_135 : Differentiable ℂ aux_sym_2758 := fun u => by unfold aux_sym_2758; fun_prop

theorem complex_deriv_lem_24 {n : ℕ} (P : AuxStruct203 n) {u : ℂ} (hu : u ∈ AuxNs14) (k : Fin n) :
    DifferentiableAt ℂ (fun u => P.β u k) u := by
  have h1 : DifferentiableAt ℂ (P.φ k) (aux_sym_2758 u) :=
    (P.diff k).differentiableAt (isOpen_ball.mem_nhds (aux_sym_1422.P.AuxNs1651.complex_dist_mem_lem_9 hu))
  show DifferentiableAt ℂ (fun u => (P.e k : ℂ) * u + P.φ k (aux_sym_2758 u)) u
  exact (differentiableAt_id.const_mul _).add (h1.comp u (complex_deriv_lem_135 u))

theorem complex_deriv_lem_15 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : AuxStruct203 n) {u : ℂ} (hu : u ∈ AuxNs14) :
    DifferentiableAt ℂ (complexDef_44 γ P) u := by
  rw [differentiableAt_pi]
  intro k
  exact (complex_deriv_lem_209 (γ k) (aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 P hu k)).comp u (complex_deriv_lem_24 P hu k)

theorem aux_mem_lem_668 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : AuxStruct203 n) {u : ℂ} (hu : u ∈ AuxNs14) :
    complexDef_44 γ P u ∈ complexDef_288 n :=
  Set.mem_univ_pi.2 fun k => mem_of_complex_lem_6 (γ k) (aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 P hu k)

theorem of_complex_lem_135 {n : ℕ} {C : AuxStruct209 n} {α : ℂ → Fin n → ℂ} (hα : auxDef_9398 C α)
    {F : (Fin n → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (complexDef_288 n)) :
    DifferentiableOn ℂ (fun u => F (α u)) AuxNs14 := by
  obtain ⟨γ, P, _, rfl⟩ := hα
  exact hF.comp (fun u hu => (complex_deriv_lem_15 γ P hu).differentiableWithinAt)
    (fun u hu => aux_mem_lem_668 γ P hu)

theorem eq_zero_of_complex_deriv_lem_2 {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f AuxNs14) {T : Set ℂ}
    (hT : T ⊆ AuxNs14) (h_step_13241 : ¬ T.Countable) (h0 : ∀ u ∈ T, f u = 0) : ∀ u ∈ AuxNs14, f u = 0 := by
  by_contra h
  push Not at h
  obtain ⟨p, hp, hfp⟩ := h
  have hsub : T ⊆ {u | u ∈ AuxNs14 ∧ f u = 0} := fun u hu => ⟨hT hu, h0 u hu⟩
  exact h_step_13241 ((aux_sym_1422.A.AuxNs4138.eq_zero_of_complex_deriv_lem_15 f hf p hp hfp).mono hsub)

theorem eq_zero_of_complex_deriv_lem_6 {n : ℕ} {C : AuxStruct209 n} {α α' : ℂ → Fin n → ℂ} (hα' : auxDef_9398 C α')
    (hI : ¬ (α '' AuxNs14 ∩ α' '' AuxNs14).Countable) (F : (Fin n → ℂ) → ℂ)
    (hF : DifferentiableOn ℂ F (complexDef_288 n)) (h : ∀ u ∈ AuxNs14, F (α u) = 0) :
    ∀ u ∈ AuxNs14, F (α' u) = 0 := by
  refine eq_zero_of_complex_deriv_lem_2 (of_complex_lem_135 hα' hF) (T := {u | u ∈ AuxNs14 ∧ α' u ∈ α '' AuxNs14})
    (fun u hu => hu.1) ?_ ?_
  · intro hc
    apply hI
    refine (hc.image α').mono ?_
    rintro z ⟨⟨v, aux_sym_6589, h_step_27208⟩, ⟨u, hu, rfl⟩⟩
    exact ⟨u, ⟨hu, v, aux_sym_6589, h_step_27208⟩, rfl⟩
  · rintro u ⟨_, v, aux_sym_6589, hvu⟩
    rw [← hvu]
    exact h v aux_sym_6589

theorem eq_of_complex_lem_331 {n : ℕ} {C : AuxStruct209 n} (γ : Fin n → SL(2, ℤ)) (P : AuxStruct203 n) (hP : Over P C)
    {i : Fin n} (hi : i ∈ C.S) (z : ℂ) : {u | u ∈ AuxNs14 ∧ complexDef_44 γ P u i = z}.Countable := by
  by_cases aux_sym_8036 : {u | u ∈ AuxNs14 ∧ complexDef_44 γ P u i = z}.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 aux_sym_8036]
    exact Set.countable_empty
  obtain ⟨u0, hu0, hz⟩ := aux_sym_8036
  have hex : ∃ p ∈ AuxNs14, P.β p i - P.β u0 i ≠ 0 := by
    by_contra h
    push Not at h
    exact hP.2.2 i hi ⟨P.β u0 i, fun u hu => sub_eq_zero.1 (h u hu)⟩
  obtain ⟨p, hp, hpne⟩ := hex
  refine (aux_sym_1422.A.AuxNs4138.eq_zero_of_complex_deriv_lem_15 (fun u => P.β u i - P.β u0 i) ?_ p hp hpne).mono ?_
  · intro u hu
    exact ((complex_deriv_lem_24 P hu i).sub_const _).differentiableWithinAt
  · rintro u ⟨hu, h_step_43379⟩
    refine ⟨hu, ?_⟩
    show P.β u i - P.β u0 i = 0
    rw [sub_eq_zero]
    exact eq_of_complex_lem_489 (γ i) (aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 P hu i)
      (aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 P hu0 i) (h_step_43379.trans hz.symm)

theorem of_complex_lem_120 {n : ℕ} {C : AuxStruct209 n} {α : ℂ → Fin n → ℂ} (hα : auxDef_9398 C α)
    (hS : C.S.Nonempty) (z : Fin n → ℂ) : {u | u ∈ AuxNs14 ∧ α u = z}.Countable := by
  obtain ⟨γ, P, hP, rfl⟩ := hα
  obtain ⟨i, hi⟩ := hS
  have hsub : {u | u ∈ AuxNs14 ∧ complexDef_44 γ P u = z} ⊆ {u | u ∈ AuxNs14 ∧ complexDef_44 γ P u i = z i} :=
    fun u hu => ⟨hu.1, congrFun hu.2 i⟩
  exact (eq_of_complex_lem_331 γ P hP hi (z i)).mono hsub

theorem eq_of_complex_lem_297 (g : SL(2, ℤ)) (m : ℤ) (z : ℂ) :
    aux_sym_1354 (g * ModularGroup.T ^ m) z = aux_sym_1354 g (z + m) := by
  simp only [aux_sym_1354, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  congr 1 <;> ring

theorem eq_of_complex_lem_507 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : AuxStruct203 n) (u : ℂ) :
    complexDef_44 (fun k => γ k * ModularGroup.T ^ (P.e k : ℤ)) P u = complexDef_44 γ P (u + 1) := by
  funext k
  show aux_sym_1354 (γ k * ModularGroup.T ^ (P.e k : ℤ)) (P.β u k) = aux_sym_1354 (γ k) (P.β (u + 1) k)
  rw [eq_of_complex_lem_297, AuxStruct203.eq_of_complex_lem_184]
  push_cast
  rfl

end aux_sym_1422.I.AuxNs3720

namespace aux_sym_1422.I

open aux_sym_1422.I.AuxNs3720

theorem aux_lem_29592 : aux_sym_1469 := by
  intro n C α0 α α' hα hα' hI
  have hI' : ¬ (α' '' AuxNs14 ∩ α '' AuxNs14).Countable := by rwa [Set.inter_comm]
  have key : ∀ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F (complexDef_288 n) →
      ((∀ u ∈ AuxNs14, F (α u) = 0) ↔ ∀ u ∈ AuxNs14, F (α' u) = 0) :=
    fun F hF => ⟨eq_zero_of_complex_deriv_lem_6 hα' hI F hF, eq_zero_of_complex_deriv_lem_6 hα hI' F hF⟩
  exact ⟨fun h F hF => (key F hF).symm.trans (h F hF), fun h F hF => (key F hF).trans (h F hF)⟩

theorem aux_lem_13403 : aux_sym_4450 := fun _ _ _ hα hS z => of_complex_lem_120 hα hS z

theorem aux_lem_24400 : complexDef_636 := by
  intro n C α0 α hS hα hg ι _ A hA W O pick hW hO h_step_46044
  have hT : ∀ m ∈ {m : ι | ¬ aux_sym_8606 α0 (A m)}, {u | u ∈ AuxNs14 ∧ α u ∈ A m '' AuxNs14}.Countable := by
    intro m hm
    by_contra hc
    apply hm
    refine (aux_lem_29592 n C α0 α (A m) hα (hA m) ?_).1 hg
    intro hI
    apply hc
    refine (hI.biUnion fun z _ => of_complex_lem_120 hα hS z).mono ?_
    intro u hu
    exact Set.mem_biUnion (x := α u) ⟨⟨u, hu.1, rfl⟩, hu.2⟩ ⟨hu.1, rfl⟩
  have h_step_16388 : (⋃ z ∈ W, {u | u ∈ AuxNs14 ∧ α u = z}).Countable :=
    hW.biUnion fun z _ => of_complex_lem_120 hα hS z
  have hBc : (⋃ m ∈ {m : ι | ¬ aux_sym_8606 α0 (A m)}, {u | u ∈ AuxNs14 ∧ α u ∈ A m '' AuxNs14}).Countable :=
    (Set.to_countable _).biUnion hT
  refine (h_step_16388.union hBc).mono ?_
  rintro u ⟨h_step_11422, hu⟩
  by_cases h_step_41661 : α u ∈ W
  · exact Or.inl (Set.mem_biUnion h_step_41661 ⟨hO h_step_11422, rfl⟩)
  · have h_step_21078 : ¬ aux_sym_8606 α0 (A (pick u)) := hu.resolve_left h_step_41661
    obtain ⟨v, aux_sym_6589, hvu⟩ := h_step_46044 u h_step_11422 h_step_41661
    exact Or.inr (Set.mem_biUnion (x := pick u) h_step_21078 ⟨hO h_step_11422, v, aux_sym_6589, hvu⟩)

theorem aux_lem_7983 : complexDef_548 := by
  intro n α0 γ α hα h_step_39214 α' hα' F hF
  have hF' : DifferentiableOn ℂ (fun z => F (aux_sym_47 γ z)) (complexDef_288 n) :=
    hF.comp (complex_deriv_lem_80 γ) (fun z hz => aux_sym_9938 γ hz)
  exact ((hα' _ hF').trans (hα _ hF').symm).trans (h_step_39214 F hF)

theorem aux_lem_18047 : auxDef_6378 := by
  intro n α0 γ P h F hF
  refine Iff.trans ?_ (h F hF)
  constructor
  · intro h1 u hu
    have hu' : u - 1 ∈ AuxNs14 := by
      show 0 < (u - 1).im
      simp only [Complex.sub_im, Complex.one_im, sub_zero]
      exact hu
    have := h1 (u - 1) hu'
    rwa [eq_of_complex_lem_507, sub_add_cancel] at this
  · intro h1 u hu
    rw [eq_of_complex_lem_507]
    have hu' : u + 1 ∈ AuxNs14 := by
      show 0 < (u + 1).im
      simp only [Complex.add_im, Complex.one_im, add_zero]
      exact hu
    exact h1 (u + 1) hu'

end aux_sym_1422.I
