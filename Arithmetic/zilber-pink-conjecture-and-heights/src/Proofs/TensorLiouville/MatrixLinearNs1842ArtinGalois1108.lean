import Proofs.ComplexAnalytic.MatrixLinearNs1428PolynomialRingsNs994
import Proofs.ArtinGalois.MatrixLinearNs1842ArtinGaloisNs1188
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Filter Topology Polynomial MatrixLinearNs2372
variable {𝒰 : Ultrafilter ℕ} {A B : Type} [CommRing A] [CommRing B]

def artinGaloisDef_1108 (𝒰 : Ultrafilter ℕ) (ev : ℕ → A →+* ℂ) : A →+* Germ (𝒰 : Filter ℕ) ℂ := (Germ.coeRingHom _).comp (Pi.ringHom ev)
theorem matrix_linear_iff_lem_1024 (ev : ℕ → A →+* ℂ) (a : A) : artinGaloisDef_1108 𝒰 ev a = (fun m => ev m a : ℕ → ℂ) := rfl
theorem complex_analytic_iff_lem_58 {ev : ℕ → A →+* ℂ} {a : A} : artinGaloisDef_1108 𝒰 ev a = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), ev m a = 0 := Germ.coe_eq
theorem mvpoly_poly_eventually_lem_42 {ev : ℕ → A →+* ℂ} {a : A} (h : artinGaloisDef_1108 𝒰 ev a ≠ 0) : ∀ᶠ m in (𝒰 : Filter ℕ), ev m a ≠ 0 :=
  Ultrafilter.eventually_not.2 fun e => h (complex_analytic_iff_lem_58.2 e)
theorem tensor_liouville_eventually_lem_86 [IsNoetherianRing A] (ev : ℕ → A →+* ℂ) : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ a, artinGaloisDef_1108 𝒰 ev a = 0 → ev m a = 0 := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker (artinGaloisDef_1108 𝒰 ev))
  filter_upwards [s.eventually_all.2 fun a ha => complex_analytic_iff_lem_58.1 (hs.le (Submodule.subset_span ha))] with m hm a ha
  exact (Submodule.span_le (p := RingHom.ker (ev m))).2 hm (hs.ge ha)

theorem tensor_liouville_eq_lem_418 : IsMvpolyPolyHasDerivEventuallyPred := by
  intro 𝒰 K ν _ ξ 𝒟 δ 𝒢 h0 h1 h2
  let D := MvPolynomial.mkDerivation K 𝒟
  let ev : ℕ → MvPolynomial ν K →+* ℂ := fun m => (MvPolynomial.aeval (ξ m)).toRingHom
  have hD : ∀ f, δ (artinGaloisDef_1108 𝒰 ev f) = artinGaloisDef_1108 𝒰 ev (D f) := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.derivation_C, map_zero, ← h0 a a.2, matrix_linear_iff_lem_1024]
      congr 2
      exact funext fun m => MvPolynomial.aeval_C _ _
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      have e : δ (artinGaloisDef_1108 𝒰 ev (.X j)) = artinGaloisDef_1108 𝒰 ev (𝒟 j) := by
        rw [matrix_linear_iff_lem_1024, show (fun m => ev m (.X j)) = fun m => ξ m j from funext fun m => MvPolynomial.aeval_X _ _]
        exact h1 j
      simp only [map_mul, map_add, Derivation.leibniz, smul_eq_mul, hp, e, D, MvPolynomial.mkDerivation_X]
  filter_upwards [tensor_liouville_eventually_lem_86 ev] with m hm x hx x0 hx' f hf
  have matrix_linear_eq_lem_6810 : ∀ f : MvPolynomial ν K, AnalyticAt ℂ (fun s => MvPolynomial.aeval (x s) f) 0 ∧ ∀ s,
      HasDerivAt x (fun j => MvPolynomial.aeval (x s) (𝒟 j)) s →
      HasDerivAt (fun s => MvPolynomial.aeval (x s) f) (MvPolynomial.aeval (x s) (D f)) s := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.derivation_C, map_zero, MvPolynomial.aeval_C]
      exact ⟨analyticAt_const, fun s _ => hasDerivAt_const _ _⟩
    | add p q hp hq =>
      simp only [map_add]
      exact ⟨hp.1.add hq.1, fun s hs => (hp.2 s hs).add (hq.2 s hs)⟩
    | mul_X p j hp =>
      simp only [map_mul, map_add, Derivation.leibniz, smul_eq_mul, D, MvPolynomial.mkDerivation_X, MvPolynomial.aeval_X]
      refine ⟨hp.1.mul (analyticAt_pi_iff.1 hx j), fun s hs => ?_⟩
      exact ((hp.2 s hs).fun_mul (hasDerivAt_pi.1 hs j)).congr_deriv (by ring)
  have key : ∀ n : ℕ, ∀ f, artinGaloisDef_1108 𝒰 ev f = 0 → (n : ℕ∞) ≤ analyticOrderAt (fun s => MvPolynomial.aeval (x s) f) 0 := by
    intro n
    induction n with
    | zero => exact fun _ _ => bot_le
    | succ n ih =>
      intro f hf
      have a1 := (matrix_linear_eq_lem_6810 f).1.analyticOrderAt_deriv_add_one
      have a2 : MvPolynomial.aeval (x 0) f = 0 := x0 ▸ hm f hf
      simp only [a2, sub_zero] at a1
      rw [← a1, analyticOrderAt_congr (hx'.mono fun s hs => ((matrix_linear_eq_lem_6810 f).2 s hs).deriv), Nat.cast_succ]
      gcongr
      exact ih _ (by rw [← hD, hf, map_zero])
  exact analyticOrderAt_eq_top.1 (ENat.eq_top_iff_forall_ge.2 fun n => key n f (complex_analytic_iff_lem_58.2 (.of_forall (h2 f hf))))

def CoreArithmeticNs1042 (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) (ev : ℕ → A →+* ℂ) (φ : ℕ → A →+* ℂ → ℂ) : Prop :=
  (∀ᶠ m in (𝒰 : Filter ℕ), ∀ a, AnalyticAt ℂ (φ m a) 0 ∧ φ m a 0 = ev m a ∧ (artinGaloisDef_1108 𝒰 ev a = 0 → ∀ᶠ s in 𝓝 0, φ m a s = 0)) ∧
    ∀ a, δ (artinGaloisDef_1108 𝒰 ev a) = (fun m => deriv (φ m a) 0 : ℕ → ℂ)
variable {δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)} {ev : ℕ → A →+* ℂ} {φ : ℕ → A →+* ℂ → ℂ}
theorem CoreArithmeticNs1042.comp (h : CoreArithmeticNs1042 δ ev φ) (ψ : B →+* A) : CoreArithmeticNs1042 δ (fun m => (ev m).comp ψ) fun m => (φ m).comp ψ :=
  ⟨h.1.mono fun _ hm b => hm (ψ b), fun b => h.2 (ψ b)⟩

theorem tensor_liouville_eventually_of_deriv_lem (c0 : MatrixLinearNs1428.CoreArithmeticNs100) (φ : A →+* ℂ → ℂ) (hφ : ∀ a, AnalyticAt ℂ (φ a) 0) (ρ : A[X]) (η : ℂ)
    (h0 : ρ.eval₂ ((Pi.evalRingHom _ 0).comp φ) η = 0) (h1 : (derivative ρ).eval₂ ((Pi.evalRingHom _ 0).comp φ) η ≠ 0) :
    ∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = η ∧ ∀ᶠ s in 𝓝 0, ρ.eval₂ φ y s = 0 := by
  let P : (MvPolynomial (Fin (ρ.natDegree + 1)) ℂ)[X] := ∑ i : Fin (ρ.natDegree + 1), monomial i (.X i)
  let w : ℂ → Fin (ρ.natDegree + 1) → ℂ := fun s i => φ (ρ.coeff i) s
  have e : ∀ s, P.map (MvPolynomial.eval (w s)) = ρ.map ((Pi.evalRingHom _ s).comp φ) := fun s => by
    conv_rhs => rw [ρ.as_sum_range, Finset.sum_range]
    simp [P, w, Polynomial.map_sum]
  have hw : AnalyticAt ℂ w 0 := analyticAt_pi_iff.2 fun i => hφ _
  obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, -⟩ := c0 _ P (w 0) η (by rwa [MatrixLinearNs1428.zmodDef_250, e, eval_map])
    (by rwa [MatrixLinearNs1428.zmodDef_250, ← derivative_map, e, derivative_map, eval_map])
  refine ⟨fun s => y (w s), core_arithmetic_le_lem_1694.comp hw, y2, (hw.continuousAt.eventually h_val_hyp_172).mono fun s hs => ?_⟩
  rw [MatrixLinearNs1428.zmodDef_250, e, eval_map] at hs
  exact (hom_eval₂ ρ φ (Pi.evalRingHom _ s) _).trans hs

theorem CoreArithmeticNs1042.matrix_linear_eq_lem_192 (c0 : MatrixLinearNs1428.CoreArithmeticNs100) (h : CoreArithmeticNs1042 δ ev φ) (η : ℕ → ℂ) :
    ∃ y : ℕ → ℂ → ℂ, CoreArithmeticNs1042 δ (fun m => eval₂RingHom (ev m) (η m)) fun m => eval₂RingHom (φ m) (y m) := by
  classical
  set G := artinGaloisDef_1108 𝒰 fun m => eval₂RingHom (ev m) (η m) with hG
  have IsComplexAnalyticExistsPred40 : ∀ a, G (C a) = artinGaloisDef_1108 𝒰 ev a := fun a => by rw [hG, matrix_linear_iff_lem_1024, matrix_linear_iff_lem_1024]; simp
  have triv : ∀ m (y : ℂ → ℂ), (∀ a, artinGaloisDef_1108 𝒰 ev a = 0 → ∀ᶠ s in 𝓝 0, φ m a s = 0) → ∀ f : A[X],
      f.map (artinGaloisDef_1108 𝒰 ev) = 0 → ∀ᶠ s in 𝓝 0, f.eval₂ (φ m) y s = 0 := fun m y hm f hf => by
    filter_upwards [f.support.eventually_all.2 fun i _ => hm (f.coeff i) (by rw [← coeff_map, hf, coeff_zero])] with s hs
    rw [eval₂_eq_sum, Polynomial.sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i hi => by rw [Pi.mul_apply, hs i hi, zero_mul]
  have fin : ∀ y : ℕ → ℂ → ℂ, (∀ᶠ m in (𝒰 : Filter ℕ), AnalyticAt ℂ (y m) 0 ∧ y m 0 = η m ∧
      ∀ f, G f = 0 → ∀ᶠ s in 𝓝 0, f.eval₂ (φ m) (y m) s = 0) →
      (δ (G X) = (fun m => deriv (y m) 0 : ℕ → ℂ) ∨ ∃ ρ, G ρ = 0 ∧ G (derivative ρ) ≠ 0) →
      CoreArithmeticNs1042 δ (fun m => eval₂RingHom (ev m) (η m)) fun m => eval₂RingHom (φ m) (y m) := by
    intro y hy hX
    have a1 : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ f : A[X], AnalyticAt ℂ (f.eval₂ (φ m) (y m)) 0 ∧
        f.eval₂ (φ m) (y m) 0 = f.eval₂ (ev m) (η m) := by
      filter_upwards [h.1, hy] with m hm hy f
      induction f using Polynomial.induction_on' with
      | add p q hp hq => rw [eval₂_add, eval₂_add]; exact ⟨hp.1.add hq.1, congrArg₂ (· + ·) hp.2 hq.2⟩
      | monomial n a =>
        rw [eval₂_monomial, eval₂_monomial]
        exact ⟨(hm a).1.mul (hy.1.pow n), by rw [Pi.mul_apply, Pi.pow_apply, (hm a).2.1, hy.2.1]⟩
    let E : A[X] → Germ (𝒰 : Filter ℕ) ℂ := fun f => (fun m => deriv (f.eval₂ (φ m) (y m)) 0 : ℕ → ℂ)
    have IsAbsIffPred42 : ∀ p q, E (p + q) = E p + E q := fun p q => Germ.coe_eq.2 (a1.mono fun m hm => by
      simp only [eval₂_add]; exact deriv_add (hm p).1.differentiableAt (hm q).1.differentiableAt)
    have MatrixLinearNs2500 : ∀ p q, E (p * q) = E p * G q + G p * E q := fun p q => Germ.coe_eq.2 (a1.mono fun m hm => by
      simp only [eval₂_mul]
      rw [deriv_mul (hm p).1.differentiableAt (hm q).1.differentiableAt, (hm p).2, (hm q).2]; rfl)
    have AbelianHeightsStruct160 : ∀ a, E (C a) = δ (G (C a)) := fun a => by rw [IsComplexAnalyticExistsPred40, h.2]; simp only [E, eval₂_C]
    have a2 : ∀ f, δ (G f) - E f = G (derivative f) * (δ (G X) - E X) := fun f => by
      induction f using Polynomial.induction_on with
      | C a => rw [AbelianHeightsStruct160, derivative_C, map_zero, zero_mul, sub_self]
      | add p q hp hq => simp only [map_add, IsAbsIffPred42]; linear_combination hp + hq
      | monomial n a ih =>
        rw [pow_succ, ← mul_assoc]
        generalize C a * X ^ n = p at ih
        simp only [MatrixLinearNs2500, derivative_mul, derivative_X, map_add, map_mul, map_one, Derivation.leibniz, smul_eq_mul]
        linear_combination G X * ih
    have a3 : δ (G X) - E X = 0 := by
      rcases hX with hX | ⟨ρ, r1, r2⟩
      · rw [hX]; simp only [E, eval₂_X, sub_self]
      · have : E ρ = 0 := Germ.coe_eq.2 (hy.mono fun m hm =>
          (EventuallyEq.deriv_eq (f := fun _ => 0) (hm.2.2 ρ r1)).trans (deriv_const _ _))
        have polynomial_rings_le_lem_1128 := a2 ρ
        rw [r1, map_zero, this, sub_self] at polynomial_rings_le_lem_1128
        exact (mul_eq_zero.1 polynomial_rings_le_lem_1128.symm).resolve_left r2
    refine ⟨?_, fun f => sub_eq_zero.1 ((a2 f).trans (by rw [a3, mul_zero]))⟩
    filter_upwards [a1, hy] with m h1 h2 f
    exact ⟨(h1 f).1, (h1 f).2, h2.2.2 f⟩
  by_cases hc : ∃ n, ∃ ρ : A[X], ρ.natDegree = n ∧ G ρ = 0 ∧ ρ.map (artinGaloisDef_1108 𝒰 ev) ≠ 0
  swap
  · obtain ⟨val_fld_6522, hd⟩ : ∃ val_fld_6522 : ℕ → ℂ, δ (G X) = val_fld_6522 := Germ.inductionOn (δ (G X)) fun f => ⟨f, rfl⟩
    refine ⟨fun m s => η m + s * val_fld_6522 m, fin _ (h.1.mono fun m hm => ⟨by fun_prop, by simp, fun f hf =>
      triv m _ (fun a => (hm a).2.2) f (by by_contra e; exact hc ⟨_, f, rfl, hf, e⟩)⟩) (.inl (by simpa using hd))⟩
  obtain ⟨ρ, abelianHeightsDef_526, r1, r2⟩ := Nat.find_spec hc
  have least : ∀ f : A[X], f.natDegree < ρ.natDegree → G f = 0 → f.map (artinGaloisDef_1108 𝒰 ev) = 0 := fun f h1 h2 => by
    by_contra e
    exact Nat.find_min hc (abelianHeightsDef_526 ▸ h1) ⟨f, rfl, h2, e⟩
  have pos : 0 < ρ.natDegree := Nat.pos_of_ne_zero fun e => r2 (by
    rw [eq_C_of_natDegree_eq_zero e] at r1 ⊢
    rw [map_C, ← IsComplexAnalyticExistsPred40, r1, C_0])
  have lead : artinGaloisDef_1108 𝒰 ev ρ.leadingCoeff ≠ 0 := fun e => r2 (by
    have a1 := ρ.eraseLead_add_C_mul_X_pow
    have a2 := least ρ.eraseLead (ρ.eraseLead_natDegree_le.trans_lt (by omega)) (by
      rw [← a1, map_add, map_mul, IsComplexAnalyticExistsPred40, e, zero_mul, add_zero] at r1; exact r1)
    rw [← a1, Polynomial.map_add, Polynomial.map_mul, a2, map_C, e, C_0, zero_mul, add_zero])
  have deriv_sum_eq_of_coeff_lem : G (derivative ρ) ≠ 0 := fun e => by
    have a1 := congrArg (coeff · (ρ.natDegree - 1)) (least _ (natDegree_derivative_lt pos.ne') e)
    simp only [coeff_map, coeff_zero, coeff_derivative, Nat.sub_add_cancel pos] at a1
    refine lead (complex_analytic_iff_lem_58.2 ((complex_analytic_iff_lem_58.1 a1).mono fun m hm => ?_))
    rw [map_mul, map_add, map_natCast, map_one] at hm
    exact (mul_eq_zero.1 hm).resolve_right (Nat.cast_add_one_ne_zero _)
  obtain ⟨y, hy⟩ := Eventually.choice (show ∀ᶠ m in (𝒰 : Filter ℕ), ∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = η m ∧
      ∀ f, G f = 0 → ∀ᶠ s in 𝓝 0, f.eval₂ (φ m) y s = 0 by
    filter_upwards [h.1, complex_analytic_iff_lem_58.1 r1, mvpoly_poly_eventually_lem_42 deriv_sum_eq_of_coeff_lem, mvpoly_poly_eventually_lem_42 lead] with m hm mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516
    have e : (Pi.evalRingHom _ 0).comp (φ m) = ev m := RingHom.ext fun a => (hm a).2.1
    obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := tensor_liouville_eventually_of_deriv_lem c0 (φ m) (fun a => (hm a).1) ρ (η m) (by rw [e]; exact mvpoly_poly_eq_lem_1986) (by rw [e]; exact polynomial_rings_eq_lem_4406)
    refine ⟨y, core_arithmetic_le_lem_1694, y2, fun f => ?_⟩
    induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
    | _ n ih =>
      intro hf
      rcases lt_or_ge f.natDegree ρ.natDegree with lt | le
      · exact triv m y (fun a => (hm a).2.2) f (least f lt hf)
      have a1 := ih _ (hn ▸ natDegree_cancelLeads_lt_of_natDegree_le_natDegree le (pos.trans_le le)) _ rfl
        (by rw [cancelLeads, map_sub, map_mul, map_mul G _ ρ, hf, r1, mul_zero, mul_zero, sub_zero])
      filter_upwards [a1, h_val_hyp_172, (hm _).1.continuousAt.eventually_ne ((hm _).2.1.trans_ne polynomial_rings_eq_lem_3516)] with s s1 s2 witt_subspace_eq_lem_2272
      rw [cancelLeads, Nat.sub_eq_zero_of_le le, pow_zero, mul_one, eval₂_sub, eval₂_mul, eval₂_mul, eval₂_C,
        Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, s2, mul_zero, sub_zero] at s1
      exact (mul_eq_zero.1 s1).resolve_left witt_subspace_eq_lem_2272)
  exact ⟨y, fin y hy (.inr ⟨ρ, r1, deriv_sum_eq_of_coeff_lem⟩)⟩

theorem CoreArithmeticNs1042.ideal_mem_of_mvpoly_poly_lem (c0 : MatrixLinearNs1428.CoreArithmeticNs100) (h : CoreArithmeticNs1042 δ ev φ) (n : ℕ) (η : ℕ → Fin n → ℂ) : ∃ y : ℕ → Fin n → ℂ → ℂ,
    CoreArithmeticNs1042 δ (fun m => MvPolynomial.eval₂Hom (ev m) (η m)) fun m => MvPolynomial.eval₂Hom (φ m) (y m) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    convert h.comp (MvPolynomial.eval₂Hom (RingHom.id A) (0 : Fin 0 → A)) using 2 <;>
      exact MvPolynomial.ringHom_ext (by simp) fun i => i.elim0
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih fun m i => η m i.succ
    obtain ⟨y', hy'⟩ := hy.matrix_linear_eq_lem_192 c0 fun m => η m 0
    refine ⟨fun m => Fin.cases (y' m) (y m), ?_⟩
    convert hy'.comp (MvPolynomial.eval₂Hom (C.comp MvPolynomial.C) (Fin.cases X fun i => C (.X i))) using 2 <;>
      exact MvPolynomial.ringHom_ext (by simp) (Fin.cases (by simp) (by simp))

theorem mvpoly_poly_eventually_of_has_deriv_lem (c0 : MatrixLinearNs1428.CoreArithmeticNs100) {ν : Type} [Fintype ν] (ξ h_step_hyp_11046 : ℕ → ν → ℂ) (c : Set ν)
    (h1 : ∀ j, δ (fun m => ξ m j : ℕ → ℂ) = (fun m => h_step_hyp_11046 m j : ℕ → ℂ)) (h2 : ∀ j ∈ c, ∀ m, h_step_hyp_11046 m j = 0) :
    ∀ᶠ m in (𝒰 : Filter ℕ), ∃ x : ℂ → ν → ℂ, AnalyticAt ℂ x 0 ∧ x 0 = ξ m ∧ HasDerivAt x (h_step_hyp_11046 m) 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℂ), ∀ j ∈ c, x s j = ξ m j) ∧ ∀ f : MvPolynomial ν ℤ,
        (∀ᶠ m' in (𝒰 : Filter ℕ), MvPolynomial.aeval (ξ m') f = 0) → ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.aeval (x s) f = 0 := by
  let ev : ℕ → MvPolynomial c ℤ →+* ℂ := fun m => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) fun j => ξ m j
  have base : CoreArithmeticNs1042 δ ev fun m => (Pi.constRingHom ℂ ℂ).comp (ev m) := by
    refine ⟨(tensor_liouville_eventually_lem_86 ev).mono fun m hm a => ⟨analyticAt_const, rfl, fun h => .of_forall fun _ => hm a h⟩, fun a => ?_⟩
    refine Eq.trans ?_ (Germ.coe_eq.2 (.of_forall fun m => (deriv_const _ _).symm))
    show _ = 0
    induction a using MvPolynomial.induction_on with
    | C a => rw [eq_intCast, map_intCast, Derivation.map_intCast]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p j hp =>
      have : δ (artinGaloisDef_1108 𝒰 ev (.X j)) = 0 := by
        rw [matrix_linear_iff_lem_1024]; simp only [ev, MvPolynomial.eval₂Hom_X', h1, h2 j j.2]; rfl
      rw [map_mul, Derivation.leibniz, hp, this, smul_zero, smul_zero, add_zero]
  let e := Fintype.equivFin ν
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := base.ideal_mem_of_mvpoly_poly_lem c0 _ fun m i => ξ m (e.symm i)
  have d : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ j, h_step_hyp_11046 m j = deriv (y m (e j)) 0 := eventually_all.2 fun j => by
    have := y2 (.X (e j))
    rw [matrix_linear_iff_lem_1024] at this
    simp only [MvPolynomial.eval₂Hom_X', Equiv.symm_apply_apply, h1] at this
    exact Germ.coe_eq.1 this
  filter_upwards [core_arithmetic_le_lem_1694, d] with m hm hd
  have a1 := fun j => hm (.X (e j))
  simp only [MvPolynomial.eval₂Hom_X', Equiv.symm_apply_apply] at a1
  refine ⟨fun s j => y m (e j) s, analyticAt_pi_iff.2 fun j => (a1 j).1, funext fun j => (a1 j).2.1,
    hasDerivAt_pi.2 fun j => hd j ▸ (a1 j).1.differentiableAt.hasDerivAt,
    (eventually_all_finite c.toFinite).2 fun j hj => ?_, fun f hf => ?_⟩
  · refine ((hm (.X (e j) - .C (.X ⟨j, hj⟩))).2.2 (complex_analytic_iff_lem_58.2 (.of_forall fun m' => by simp [ev]))).mono fun s hs => ?_
    simpa [ev, sub_eq_zero] using hs
  · have k : ∀ (ψ : MvPolynomial (Fin (Fintype.card ν)) (MvPolynomial c ℤ) →+* ℂ),
        ψ (MvPolynomial.aeval (fun j => .X (e j)) f) = MvPolynomial.aeval (fun j => ψ (.X (e j))) f := fun ψ =>
      RingHom.congr_fun (MvPolynomial.ringHom_ext' (f := ψ.comp (MvPolynomial.aeval fun j => .X (e j) : _ →ₐ[ℤ] _).toRingHom)
        (g := (MvPolynomial.aeval fun j => ψ (.X (e j)) : _ →ₐ[ℤ] ℂ).toRingHom) (RingHom.ext_int _ _) fun j => by simp) f
    refine ((hm (MvPolynomial.aeval (fun j => .X (e j)) f)).2.2 (complex_analytic_iff_lem_58.2 (hf.mono fun m' h' => ?_))).mono fun s hs => ?_
    · rw [k]; simpa using h'
    · have := (k ((Pi.evalRingHom (fun _ : ℂ => ℂ) s).comp
        (MvPolynomial.eval₂Hom ((Pi.constRingHom ℂ ℂ).comp (ev m)) (y m)))).symm.trans hs
      simpa using this

theorem combinatorics_graph_eq_lem_192 (c0 : MatrixLinearNs1428.CoreArithmeticNs100) : IsMvpolyPolyHasDerivEventuallyPred2 := fun _ _ _ ξ h_step_hyp_11046 _ c 𝓔 h1 h2 h3 =>
  (mvpoly_poly_eventually_of_has_deriv_lem c0 ξ h_step_hyp_11046 c h1 h2).mono fun _ ⟨x, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ =>
    ⟨x, a1, a2, a3, polynomial_rings_le_lem_1128.and (𝓔.eventually_all.2 fun f hf => polynomial_rings_le_lem_1056 f (.of_forall (h3 f hf)))⟩

end OptimalSubvarieties.MatrixLinearNs1842
