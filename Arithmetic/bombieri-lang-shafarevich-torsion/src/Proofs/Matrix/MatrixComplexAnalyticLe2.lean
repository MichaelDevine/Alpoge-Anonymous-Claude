import Proofs.Matrix.MatrixComplexAnalyticNeZero
import Proofs.Matrix.MatrixDetLinearMapEq7
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace aux_sym_7646.aux_sym_8701.AuxNs4015
open aux_sym_2679
variable {n N : ℕ} {p p' : E n → E N} {y : E n}

theorem aux_sym_6 {x : E N} (x0 : x ≠ 0) (u : E N) : 0 ≤ complexDef_530 x u u := by
  by_cases h : ∀ a : ℂ, a • x + u ≠ 0
  · exact (aux_sym_2679.aux_sym_233 x0 h).le
  · obtain ⟨a, z⟩ := not_forall.1 h
    have e := aux_sym_2679.aux_decl_130 one_ne_zero x0 u u a a
    rw [one_smul, one_smul, add_comm, not_not.1 z] at e
    rw [← e]
    simp [complexDef_530, aux_sym_6129]

theorem aux_sym_1035 (h : p y ≠ 0) : (aux_sym_98 p y).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨Matrix.ext fun i j => aux_eq_lem_9275 _ _ _, fun w => ?_⟩
  have := aux_sym_6 h (fderiv ℂ p y (star w))
  rwa [aux_sym_110, star_star] at this

theorem aux_sym_7180 {τ : E n → E n} {s : E n → ℂ} {y' : E n} (h : AnalyticAt ℂ p y ∧ p y ≠ 0) (h' : AnalyticAt ℂ p' y') (t : τ y = y')
    (hτ : AnalyticAt ℂ τ y) (hs : AnalyticAt ℂ s y) (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) :
    pull (fderiv ℝ τ y) (aux_sym_98 p' y') = aux_sym_98 p y := by
  subst t
  obtain ⟨s0, e0⟩ := e.self_of_nhds
  have d1 := h'.differentiableAt.hasFDerivAt.comp y hτ.differentiableAt.hasFDerivAt
  have d2 := hs.differentiableAt.hasFDerivAt.fun_smul h.1.differentiableAt.hasFDerivAt
  have d : ∀ w, fderiv ℂ p' (τ y) (fderiv ℂ τ y w) = s y • fderiv ℂ p y w + fderiv ℂ s y w • p y := fun w =>
    congrArg (· w) (d1.unique (d2.congr_of_eventuallyEq (e.mono fun _ a => a.2)))
  rw [(hτ.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  refine Matrix.ext fun j l => ?_
  have := aux_sym_110 p' (τ y) (fderiv ℂ τ y (Pi.single j 1)) (fderiv ℂ τ y (Pi.single l 1))
  rw [d, d, e0, aux_sym_2679.aux_decl_130 s0 h.2] at this
  rw [pull, Matrix.mul_assoc]
  exact this.symm

theorem aux_sym_283 (a : AnalyticAt ℂ p y) (b : p y ≠ 0) : ContDiffAt ℝ ∞ (aux_sym_3103 p) y ∧
    ∀ j k, aux_decl_11 k (fun z => aux_sym_3103 p z j) y = aux_sym_98 p y j k ∧ aux_sym_874 k (fun z => aux_sym_3103 p z j) y = aux_sym_874 j (fun z => aux_sym_3103 p z k) y := by
  refine ⟨contDiffAt_pi.2 fun j => ?_, fun j k => ⟨(eq_of_complex_analytic_lem_7 a b (complex_analytic_lem_119 a j) k).1, ?_⟩⟩
  · simp only [aux_sym_3103, div_eq_mul_inv]
    exact (aux_lem_24233 (of_complex_analytic_lem_6 a) (of_complex_analytic_lem_6 (complex_analytic_lem_119 a j))).mul ((aux_lem_24233 (of_complex_analytic_lem_6 a) (of_complex_analytic_lem_6 a)).inv (aux_lt_lem_302 b).ne')
  · refine (eq_of_complex_analytic_lem_7 a b (complex_analytic_lem_119 a j) k).2.trans (Eq.trans ?_ (eq_of_complex_analytic_lem_7 a b (complex_analytic_lem_119 a k) j).2.symm)
    rw [aux_sym_4684 a j k, mul_comm]
end aux_sym_7646.aux_sym_8701.AuxNs4015

namespace aux_sym_7646.aux_sym_8701
open AuxNs4015 in
theorem aux_lem_26698 : AuxStruct107 → complexDef_582 → auxDef_13139 := fun o cl n N Z e h => by
  have k : ∀ x (c : AuxStruct121 n Z.M), complexDerivDef_28 c → x ∈ c.source → ∃ q, complexAnalyticEventuallyDef e c q x := fun x c a b =>
    let ⟨_, _, l⟩ := h x
    ⟨_, aux_sym_192 o l a b⟩
  choose P Q using fun x => k x _ (Z.aux_sym_5811 x) (mem_chart_source _ x)
  refine ⟨fun x => aux_sym_98 (P x) (chartAt (E n) x x), fun x => ⟨aux_sym_1035 (val (Q x)).1.2, k x⟩, fun c q x l => ?_⟩
  have r : auxDef_9352 (fun x => aux_sym_98 (P x) (chartAt (E n) x x)) c =ᶠ[𝓝 (c x)] aux_sym_98 q := AuxNs459.nhds_of_eventually_lem l.2.1 ((AuxNs4015.ev l).mono fun z a => by
    obtain ⟨s, s1, s2⟩ := aux_sym_105 o cl a (Q z)
    unfold auxDef_9352
    rw [AuxNs459.aux_eq_lem_3698 a.2.1, c.left_inv a.2.1]
    exact aux_sym_7180 (val a).1 (val (Q z)).1.1 (congrArg (chartAt (E n) z) (c.left_inv a.2.1)) (aux_sym_5420 o a.1 (Z.aux_sym_5811 z) a.2.1 (Q z).2.1) s1 s2)
  refine ⟨r, (Eventually.and r l.2.2).mono fun y a => ?_⟩
  rw [a.1]
  exact AuxNs4015.aux_sym_283 a.2.1 a.2.2.1
end aux_sym_7646.aux_sym_8701
