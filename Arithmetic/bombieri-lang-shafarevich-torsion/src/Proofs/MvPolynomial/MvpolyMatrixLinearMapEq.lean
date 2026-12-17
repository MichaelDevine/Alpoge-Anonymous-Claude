import Proofs.MvPolynomial.MvpolyPolyFinrankIff
import Proofs.MvPolynomial.MvpolyLinearMapAlgHom3
import Proofs.Matrix.MatrixLinearMapComplexIff2
import Proofs.Measure.MeasureMatrixComplexEq2
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq4

namespace AuxNs4304

open AuxNs2092.K Matrix aux_sym_5167.aux_sym_6953 MvPolynomial AuxNs2315 Filter Topology

variable {g M r : ℕ} {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem AuxNs1173.aux_lem_243 (h : AuxNs1173 f Λ) (dep : ∀ L : (ι → ℂ) →ₗ[ℂ] (Option (Option (Fin g)) → ℂ),
      ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous r ∧ ∀ z, eval (L (f z)) Q = 0) {p : ι → ℂ}
    (hp : ∀ G : MvPolynomial ι ℂ, G.IsHomogeneous r → (∀ z, eval (f z) G = 0) → eval p G = 0) :
    ∃ z, ∃ a : ℂ, p = a • f z := by
  rcases eq_or_ne p 0 with rfl | p₀
  · exact ⟨0, 0, (zero_smul _ _).symm⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne_zero 0)
  let φ (x : ℂ × (Fin g → ℂ)) : ι → ℂ := x.1 • f x.2
  have aux_sym_5420 (x) : AnalyticAt ℂ φ x := analyticAt_fst.smul
    ((complex_of_deriv_lem_4 isOpen_univ h.differentiable.differentiableOn x.2 trivial).comp analyticAt_snd)
  have aux_sym_3679 {x : ℂ × (Fin g → ℂ)} (hx : x.1 ≠ 0) : ∀ᶠ y in 𝓝 x, φ y ∈ φ '' {x | x.1 ≠ 0} :=
    (continuous_fst.continuousAt.eventually_ne hx).mono fun y hy => ⟨y, hy, rfl⟩
  have closed : closure (φ '' {x | x.1 ≠ 0}) ⊆ {x | ∃ z, ∃ a : ℂ, x = a • f z} :=
    closure_minimal (by rintro _ ⟨x, -, rfl⟩; exact ⟨x.2, x.1, rfl⟩) h.aux_sym_10441
  obtain ⟨w, hw⟩ := mvpoly_linear_map_iff_of_finrank_lem (τ := Option (Fin g)) (E := ℂ × (Fin g → ℂ)) (by simp [add_comm]) (r := r)
    (T := φ '' {x | x.1 ≠ 0}) (χ := fun _ : Unit => i)
    (by rintro _ ⟨x, hx, rfl⟩ c hc; exact ⟨(c * x.1, x.2), mul_ne_zero hc hx, mul_smul _ _ _⟩)
    (by
      rintro _ ⟨⟨c, z⟩, hc, rfl⟩
      refine ⟨φ, (c, z), aux_sym_5420 _, rfl, aux_sym_3679 hc, ?_⟩
      rintro ⟨a, t⟩ aux_sym_6589
      rw [show fderiv ℂ φ (c, z) = _ from ((hasFDerivAt_fst (𝕜 := ℂ) (p := (c, z))).smul
        ((h.differentiable z).hasFDerivAt.comp (c, z) hasFDerivAt_snd)).fderiv] at aux_sym_6589
      have e : c • fderiv ℂ f z t + a • f z = 0 := by simpa using aux_sym_6589
      have ht : t = 0 := h.complex_fld_17 z t (c⁻¹ * -a) (by
        rw [mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left e, inv_smul_smul₀ hc])
      have ha : a = 0 := by simpa [ht, h.ne_zero z] using e
      rw [ha, ht, Prod.mk_zero_zero])
    (fun _ => ⟨_, ⟨(1, 0), one_ne_zero, rfl⟩, by simpa [φ] using hi⟩)
    (fun q hq k => by
      obtain ⟨z, a, rfl⟩ := closed hq
      exact ⟨(a, z), left_ne_zero_of_mul (k ()), rfl⟩)
    (by
      rintro G _ ⟨x, hx, rfl⟩ hG _ ⟨y, -, rfl⟩
      exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (f := fun x => eval (φ x) G)
        (fun x _ => (AnalyticOnNhd.eval_mvPolynomial G _ trivial).comp (aux_sym_5420 x)) isPreconnected_univ (z₀ := x) trivial
        ((tendsto_nhdsWithin_iff.2 ⟨(aux_sym_5420 x).continuousAt, aux_sym_3679 hx⟩).eventually hG) trivial)
    fun L => (dep L).imp fun Q k => ⟨k.1, k.2.1, by
      rintro _ ⟨x, -, rfl⟩
      rw [map_smul, AuxNs4304.eval_eq_lem_43 k.2.1, k.2.2, mul_zero]⟩
  exact closed (mem_of_mvpoly_linear_map_lem hw p₀ fun G hG k =>
    hp G hG fun z => k _ ⟨(1, z), one_ne_zero, one_smul _ _⟩)

private theorem AuxNs1173.comp (h : AuxNs1173 f Λ) (L : (ι → ℂ) ≃L[ℂ] (ι → ℂ)) : AuxNs1173 (L ∘ f) Λ := by
  refine ⟨L.differentiable.comp h.differentiable, fun z => L.map_ne_zero_iff.2 (h.ne_zero z),
    fun z t c k => h.complex_fld_17 z t c (L.injective ?_), fun z w => ?_, h.compact⟩
  · rw [L.comp_fderiv] at k
    exact k.trans (map_smul L c _).symm
  · rw [← h.fibre]
    exact exists_congr fun c => by rw [Function.comp, Function.comp, ← map_smul, L.injective.eq_iff]

private theorem mvpoly_complex_ne_zero_of_linear_map_lem_3 (h : aux_sym_4990 Ω) (hM : M ≠ 0) (h₂ : Even M)
    (L : (aux_sym_6119 (Fin g) M → ℂ) →ₗ[ℂ] (Option (Option (Fin g)) → ℂ)) : ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (auxDef_1742 g M) ∧ ∀ a, eval (L (aux_sym_296 M Ω a)) Q = 0 := by
  obtain ⟨R, hR, hi⟩ := AuxNs401.mvpoly_lin_indep_exists_lem (κ := Option (Fin g)) (((g + 1) * M ^ 2) ^ g)
  rw [Fintype.card_option, Fintype.card_fin] at hR
  refine AuxNs401.mvpoly_complex_ne_zero_of_lin_indep_lem_2 (fun a => L (aux_sym_296 M Ω a)) hR hi fun hi => ?_
  have e := AuxNs6166.aux_lem_451 h h₂ hM (by positivity) (fun u => AuxNs6166.eval (x := fun a => L (aux_sym_296 M Ω a)) (w := 1)
    (fun v => by
      have e : (fun a => L (aux_sym_296 M Ω a) v) =
          ∑ b, (fun _ => L (fun j => if b = j then 1 else 0) v) * fun a => aux_sym_296 M Ω a b := by
        funext x
        rw [LinearMap.pi_apply_eq_sum_univ]
        simp [mul_comm]
      rw [e]
      exact Finset.sum_induction _ _ (fun _ _ => AuxNs6166.add) AuxNs6166.aux_sym_256 fun b _ =>
        (AuxNs6166.const _).mul (aux_lem_24613 h h₂ b)) (hR u)) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm,
    mul_pow _ (_ ^ g), ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero)

theorem complex_eq_of_mvpoly_eval_lem_2 (h : AuxNs1421 Ω) (hM : M ≠ 0) (h₂ : Even M) {p : aux_sym_10374 g M → ℂ}
    (hp : ∀ G : MvPolynomial _ ℂ, G.IsHomogeneous (auxDef_1742 g M) → (∀ z, eval (aux_sym_3667 M Ω z) G = 0) →
      eval p G = 0) : ∃ z, ∃ a : ℂ, p = a • aux_sym_3667 M Ω z := by
  obtain ⟨P, hP⟩ := aux_sym_4990.aux_lem_29120 h
  let L : (aux_sym_6119 (Fin g) M → ℂ) ≃L[ℂ] (aux_sym_6119 (Fin g) M → ℂ) := .piCongrRight fun b =>
    .unitsEquivAut ℂ (Units.mk0 (complexDef_561 b) (ne_zero_of_complex_lem_37 _))
  have link (w) : ∃ (a : V (Fin g)) (c d : ℂ), c ≠ 0 ∧ d ≠ 0 ∧ aux_sym_5201 Ω a = (M : ℂ) • w ∧ aux_sym_296 M Ω a = c • aux_sym_7047 M Ω w ∧
      aux_sym_3667 M Ω ((M : ℂ) • w) = d • L (aux_sym_7047 M Ω w) := by
    obtain ⟨a, rfl⟩ := hP ▸ P.surjective w
    have e₁ : aux_sym_5201 Ω ((M : ℝ) • a) = (M : ℂ) • aux_sym_5201 Ω a := by rw [complex_eq_lem_304, Complex.ofReal_natCast]
    have e₂ : aux_sym_296 M Ω ((M : ℝ) • a) = _ := Eq.trans (funext fun b => aux_eq_lem_13289 h _ b) (aux_sym_4990.aux_eq_lem_3278 h M a)
    obtain ⟨d, d₀, hd⟩ := complex_ne_zero_lem_57 (M := M) h ((M : ℝ) • a)
    refine ⟨_, _, _, ne_zero_of_complex_lem_37 _, mul_ne_zero d₀ (ne_zero_of_complex_lem_37 (M ^ 2 * (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a))), e₁, e₂,
      funext fun b => ?_⟩
    rw [← e₁, hd, e₂]
    change _ = _ * (aux_sym_7047 M Ω (aux_sym_5201 Ω a) b * complexDef_561 b)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨w, a, rfl⟩ := ((aux_lem_1779 h h₂ hM).comp L).aux_lem_243 (r := auxDef_1742 g M) (p := p)
    (fun A => (mvpoly_complex_ne_zero_of_linear_map_lem_3 h hM h₂ (A ∘ₗ L.toLinearEquiv.toLinearMap)).imp fun Q k => ⟨k.1, k.2.1, fun w => by
      obtain ⟨a, c, -, c₀, -, -, e, -⟩ := link w
      have := k.2.2 a
      rw [e, map_smul, AuxNs4304.eval_eq_lem_43 k.2.1] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ c₀)⟩)
    fun G hG k => hp G hG fun z => by
      obtain ⟨-, -, d, -, -, -, -, e⟩ := link ((M : ℂ)⁻¹ • z)
      rw [smul_inv_smul₀ (Nat.cast_ne_zero.2 hM)] at e
      rw [e, AuxNs4304.eval_eq_lem_43 hG]
      exact mul_eq_zero_of_right _ (k _)
  obtain ⟨-, -, d, -, d₀, -, -, e⟩ := link w
  exact ⟨_, a * d⁻¹, by rw [e, mul_smul, inv_smul_smul₀ d₀]; rfl⟩

end AuxNs4304
