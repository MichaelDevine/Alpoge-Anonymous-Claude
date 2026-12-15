import Proofs.WittSubspace.TAbelianHeightsNs22
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182
import Proofs.ComplexAnalytic.KAbsNeZero

namespace SchemesCurvesNs286.T

open CategoryTheory AlgebraicGeometry Matrix ArtinGaloisNs790 CoreArithmeticNs1168.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgClosureLoc10} {e : AlgebraicNumbers →+* ℂ} {B : SchemesCurvesNs602 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ SchemesCurvesNs36.ArtinGaloisNs1088 B (e.comp (algebraMap M AlgebraicNumbers))} {σ : RingAut ℂ}

theorem abs_exists_lem_110 {a : V (Fin g)} (h : a ∈ CoreArithmeticNs1946 g) : ∃ l, polynomial_rings_ne_zero_of_matrix_abs_lem l = a := by
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_854⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨l', rfl⟩ := b
    exact ⟨_, PolynomialRingsNs1402.matrix_linear_lt_lem_124 l l'⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]⟩

theorem schemes_curves_prop_lem_1096 (A : V (Fin g) ≃L[ℝ] (Fin g → ℂ)) :
    AbelianHeightsNs22 ((CoreArithmeticNs1946 g).map A.toLinearEquiv.toLinearMap.toAddMonoidHom) := by
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, by_contra fun c => ?_⟩
  · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
      (A.symm.continuous.comp continuous_subtype_val) using 1
    ext ⟨_, a, ha, rfl⟩
    obtain ⟨l, rfl⟩ := abs_exists_lem_110 ha
    have k : ∀ z : ℤ, ‖(z : ℝ)‖ < 1 → (z : ℝ) = 0 := fun z hz => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hz
      exact_mod_cast Int.abs_lt_one_iff.1 hz
    simp only [Set.mem_singleton_iff, Subtype.ext_iff, Set.mem_preimage, Function.comp,
      mem_ball_zero_iff]
    change A _ = 0 ↔ ‖A.symm (A _)‖ < 1
    rw [A.symm_apply_apply, A.map_eq_zero_iff]
    exact ⟨fun e => by simp [e], fun e => Prod.ext
      (funext fun i => k _ (((norm_le_pi_norm (polynomial_rings_ne_zero_of_matrix_abs_lem l).1 i).trans (norm_fst_le _)).trans_lt e))
      (funext fun i => k _ (((norm_le_pi_norm (polynomial_rings_ne_zero_of_matrix_abs_lem l).2 i).trans (norm_snd_le _)).trans_lt e))⟩
  · obtain ⟨f, linear_recurrence_eq_lem_96, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 c)
    have := norm_eq_zero_lem_8 (N := f ∘ₗ A.toLinearEquiv.toLinearMap) fun l =>
      hf (Submodule.subset_span ⟨_, AddSubgroup.subset_closure ⟨l, rfl⟩, rfl⟩)
    exact linear_recurrence_eq_lem_96 (LinearMap.ext fun z => by simpa using LinearMap.congr_fun this (A.symm z))

theorem cont_eq_lem_92 (h : MatrixLinearNs1282 Ω) {l : V (Fin g)} (hl : l ∈ CoreArithmeticNs1946 g) : ∃ c : (Fin g → ℂ) → ℂ, Continuous c ∧
    ∀ z, abelianHeightsDef_556 4 Ω (z + convex_measure_exists_lem_240 Ω l) = c z • abelianHeightsDef_556 4 Ω z := by
  obtain ⟨l, rfl⟩ := abs_exists_lem_110 hl
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  refine ⟨fun z => (ex (((4 : ℕ) : ℂ) ^ 2 * (artinGaloisDef_132 (P.symm z + polynomial_rings_ne_zero_of_matrix_abs_lem l).1 ⬝ᵥ P (P.symm z + polynomial_rings_ne_zero_of_matrix_abs_lem l))))⁻¹ *
    (ex (((4 : ℕ) : ℂ) ^ 2 * sym (P.symm z) (polynomial_rings_ne_zero_of_matrix_abs_lem l)) *
      ex (((4 : ℕ) : ℂ) ^ 2 * (artinGaloisDef_132 (P.symm z).1 ⬝ᵥ P (P.symm z)))), ?_, fun z => ?_⟩
  · have := diff_eq_lem_84.continuous
    refine Continuous.mul (Continuous.inv₀ ?_ fun _ => matrix_linear_ne_zero_lem_362 _) ?_ <;>
      simp only [sym, artinGaloisDef_132, dotProduct] <;> fun_prop
  · obtain ⟨a, rfl⟩ := P.surjective z
    have := h.complex_analytic_eq_lem_546 (m := 4) (by decide) a l
    rw [h.complex_analytic_eq_lem_190, h.complex_analytic_eq_lem_190, ← hP, map_add] at this
    simp only [P.symm_apply_apply]
    rw [mul_smul, mul_smul, ← this, ← hP, map_add, inv_smul_smul₀ (matrix_linear_ne_zero_lem_362 _)]

theorem schemes_curves_eq_lem_2880 {T J : Type} [AddCommGroup T] {x : T → J → ℂ} (h : MvpolyPolyWeightedHomogStruct8 2 x) (σ : RingAut ℂ) :
    MvpolyPolyWeightedHomogStruct8 2 fun a i => σ (x a i) := by
  refine ⟨fun a e => h.ne a (funext fun i => by simpa using congrFun e i), fun i i' l => ?_⟩
  obtain ⟨P, h1, h2⟩ := h.law i i' l
  refine ⟨P.map σ, fun d hd => h1 fun c => hd (by rw [MvPolynomial.coeff_map, c, map_zero]),
    fun a b => ?_⟩
  rw [← map_prod, ← map_mul, ← map_mul, ← h2, ← MvPolynomial.eval₂_eq_eval_map]
  refine Eq.trans ?_ (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ P).symm
  congr 1
  funext s
  cases s <;> rfl

end SchemesCurvesNs286.T
