import Proofs.PolynomialRings.ArtinGaloisNs2080MatrixLinearNs1698

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.ArtinGaloisNs2080.Q
open Matrix Filter Topology
variable {N : ℕ}

def ComplexAnalyticNs90 (N : ℕ) : Subalgebra ℂ ((Fin N → ℂ) → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' := AnalyticAt.mul
  add_mem' := AnalyticAt.add
  algebraMap_mem' _ := analyticAt_const
theorem ComplexAnalyticNs90.matrix_linear_eq_lem_6810 (f : ComplexAnalyticNs90 N) : AnalyticAt ℂ f.1 0 := f.2
theorem ComplexAnalyticNs90.polynomial_rings_prop_lem_664 (f : ComplexAnalyticNs90 N) : ∀ᶠ v in 𝓝 0, DifferentiableAt ℂ f.1 v :=
  (ComplexAnalyticNs90.matrix_linear_eq_lem_6810 f).eventually_analyticAt.mono fun _ => AnalyticAt.differentiableAt
def mvpoly_poly_det_exists_lem_2 (a : Fin N) (f : ComplexAnalyticNs90 N) : ComplexAnalyticNs90 N := ⟨fun v => fderiv ℂ f.1 v (Pi.single a 1),
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single a 1 : Fin N → ℂ)).analyticAt _).comp (ComplexAnalyticNs90.matrix_linear_eq_lem_6810 f).fderiv⟩
def ev (v : Fin N → ℂ) : ComplexAnalyticNs90 N →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) v).comp (ComplexAnalyticNs90 N).val
def artinGaloisDef_58 (T : CoreArithmeticNs1920 N ℂ) : (Fin N → ℂ) →L[ℂ] Fin N → ℂ := LinearMap.toContinuousLinearMap T.mulVecLin
def artin_galois_le_lem_2234 (T : CoreArithmeticNs1920 N ℂ) : ComplexAnalyticNs90 N →ₐ[ℂ] ComplexAnalyticNs90 N where
  toFun f := ⟨fun v => f.1 (artinGaloisDef_58 T v), (ComplexAnalyticNs90.matrix_linear_eq_lem_6810 f).comp_of_eq ((artinGaloisDef_58 T).analyticAt 0) (map_zero _)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
def CombinatoricsGraphNs80 (N : ℕ) : Ideal (ComplexAnalyticNs90 N) := RingHom.ker ((Germ.coeRingHom (𝓝 (0 : Fin N → ℂ))).comp (ComplexAnalyticNs90 N).val.toRingHom)
theorem core_arithmetic_iff_lem_608 {f : ComplexAnalyticNs90 N} : f ∈ CombinatoricsGraphNs80 N ↔ ∀ᶠ v in 𝓝 0, f.1 v = 0 := Germ.coe_eq
theorem tendsto_prime_eq_lem_6 (T : CoreArithmeticNs1920 N ℂ) : Tendsto (artinGaloisDef_58 T) (𝓝 0) (𝓝 0) := (artinGaloisDef_58 T).continuous.tendsto' _ _ (map_zero _)
theorem ideal_prime_eq_lem_10 : (CombinatoricsGraphNs80 N).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun h => one_ne_zero (core_arithmetic_iff_lem_608.1 h).self_of_nhds, fun {f g} h => ?_⟩
  rw [core_arithmetic_iff_lem_608, core_arithmetic_iff_lem_608, or_iff_not_imp_left]
  intro n
  obtain ⟨r, abelianHeightsDef_526, hr⟩ := Metric.eventually_nhds_iff_ball.1 ((core_arithmetic_iff_lem_608.1 h).and
    ((ComplexAnalyticNs90.matrix_linear_eq_lem_6810 f).eventually_analyticAt.and (ComplexAnalyticNs90.matrix_linear_eq_lem_6810 g).eventually_analyticAt))
  obtain ⟨p, p1, p2⟩ := ((not_eventually.1 n).and_eventually (Metric.ball_mem_nhds _ abelianHeightsDef_526)).exists
  exact mem_of_superset (Metric.ball_mem_nhds _ abelianHeightsDef_526) (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun v a => (hr v a).2.2) (convex_ball _ _).isPreconnected p2 ((((hr p p2).2.1.continuousAt.eventually_ne p1).and
      (Metric.isOpen_ball.mem_nhds p2)).mono fun v a => (mul_eq_zero.1 (hr v a.2).1).resolve_left a.1))

theorem mvpoly_poly_eventually_lem_40 (N : ℕ) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (R : MatrixLinearNs1698 A N) (π : ComplexAnalyticNs90 N →ₐ[ℂ] A), IsDomain A ∧ R.Loc ∧
    (∀ f g, π f = π g ↔ ∀ᶠ v in 𝓝 0, f.1 v = g.1 v) ∧ (∀ f, R.ev (π f) = f.1 0 ∧ ∀ a, R.d a (π f) = π (mvpoly_poly_det_exists_lem_2 a f)) ∧
    ∀ T, ∃ ψ, R.Sub ψ T ∧ ∀ f, ψ (π f) = π (artin_galois_le_lem_2234 T f) := by
  obtain ⟨A, _, _, π, matrixLinearDef_510, mvpoly_poly_ideal_mem_lem_34, eq, li⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (π : ComplexAnalyticNs90 N →ₐ[ℂ] A), IsDomain A ∧
      Function.Surjective π ∧ (∀ f g, π f = π g ↔ ∀ᶠ v in 𝓝 0, f.1 v = g.1 v) ∧ ∀ (B : Type) [CommRing B] [Algebra ℂ B]
        (φ : ComplexAnalyticNs90 N →ₐ[ℂ] B), (∀ f, (∀ᶠ v in 𝓝 0, f.1 v = 0) → φ f = 0) → ∃ ψ : A →ₐ[ℂ] B, ∀ f, ψ (π f) = φ f :=
    ⟨ComplexAnalyticNs90 N ⧸ CombinatoricsGraphNs80 N, _, _, Ideal.Quotient.mkₐ ℂ _, (Ideal.Quotient.isDomain_iff_prime _).2 ideal_prime_eq_lem_10, Ideal.Quotient.mk_surjective,
      fun f g => Ideal.Quotient.eq.trans (core_arithmetic_iff_lem_608.trans (eventually_congr (.of_forall fun _ => sub_eq_zero))),
      fun B _ _ φ h => ⟨Ideal.Quotient.liftₐ _ φ fun f m => h f (core_arithmetic_iff_lem_608.1 m), fun _ => rfl⟩⟩
  obtain ⟨ε, hε⟩ := li ℂ (ev 0) fun f h => h.self_of_nhds
  have k : ∀ a, ∃ d : Derivation ℂ A A, ∀ f, d (π f) = π (mvpoly_poly_det_exists_lem_2 a f) := fun a => by
    obtain ⟨d, hd⟩ : ∃ d : A → A, ∀ f, d (π f) = π (mvpoly_poly_det_exists_lem_2 a f) := ⟨fun x => π (mvpoly_poly_det_exists_lem_2 a (mvpoly_poly_ideal_mem_lem_34 x).choose), fun f => (eq _ _).2
      ((EventuallyEq.fderiv (𝕜 := ℂ) ((eq _ _).1 (mvpoly_poly_ideal_mem_lem_34 (π f)).choose_spec)).mono fun v e => congrArg (· (Pi.single a 1)) e)⟩
    refine ⟨.mk' ⟨⟨d, mvpoly_poly_ideal_mem_lem_34.forall₂.2 fun f g => ?_⟩, fun s => mvpoly_poly_ideal_mem_lem_34.forall.2 fun f => ?_⟩ (mvpoly_poly_ideal_mem_lem_34.forall₂.2 fun f g => ?_), hd⟩
    · rw [← map_add, hd, hd, hd, ← map_add]
      exact (eq _ _).2 (((ComplexAnalyticNs90.polynomial_rings_prop_lem_664 f).and (ComplexAnalyticNs90.polynomial_rings_prop_lem_664 g)).mono fun v e => congrArg (· (Pi.single a 1)) (fderiv_add e.1 e.2))
    · change d (s • π f) = s • d (π f)
      rw [← map_smul, hd, hd, ← map_smul]
      exact (eq _ _).2 ((ComplexAnalyticNs90.polynomial_rings_prop_lem_664 f).mono fun v e => congrArg (· (Pi.single a 1)) (fderiv_const_smul e s))
    · change d (π f * π g) = π f * d (π g) + π g * d (π f)
      rw [← map_mul, hd, hd, hd, ← map_mul, ← map_mul, ← map_add]
      exact (eq _ _).2 (((ComplexAnalyticNs90.polynomial_rings_prop_lem_664 f).and (ComplexAnalyticNs90.polynomial_rings_prop_lem_664 g)).mono fun v e => congrArg (· (Pi.single a 1)) (fderiv_mul e.1 e.2))
  choose d hd using k
  refine ⟨A, _, _, ⟨d, ε⟩, π, matrixLinearDef_510, mvpoly_poly_ideal_mem_lem_34.forall.2 fun f h => ?_, eq, fun f => ⟨hε f, fun a => hd a f⟩, fun T => ?_⟩
  · have n : f.1 0 ≠ 0 := (hε f).symm.trans_ne h
    refine isUnit_iff_exists_inv.2 ⟨π ⟨_, (ComplexAnalyticNs90.matrix_linear_eq_lem_6810 f).inv n⟩, ?_⟩
    rw [← map_mul, ← map_one π]
    exact (eq _ _).2 (((ComplexAnalyticNs90.matrix_linear_eq_lem_6810 f).continuousAt.eventually_ne n).mono fun v e => mul_inv_cancel₀ e)
  obtain ⟨ψ, hψ⟩ := li A (π.comp (artin_galois_le_lem_2234 T)) fun f h => ((eq _ 0).2 ((tendsto_prime_eq_lem_6 T).eventually h)).trans (map_zero π)
  replace hψ : ∀ f, ψ (π f) = π (artin_galois_le_lem_2234 T f) := hψ
  refine ⟨ψ, mvpoly_poly_ideal_mem_lem_34.forall.2 fun f => ⟨?_, fun a => ?_⟩, hψ⟩
  · change ε _ = ε _
    rw [hψ, hε, hε]
    exact congrArg f.1 (map_zero (artinGaloisDef_58 T))
  · change d a _ = ∑ b, T b a • ψ (d b _)
    simp only [hψ, hd, ← map_smul π, ← map_sum π]
    refine (eq _ _).2 (((tendsto_prime_eq_lem_6 T).eventually (ComplexAnalyticNs90.polynomial_rings_prop_lem_664 f)).mono fun v e => ?_)
    refine (congrArg (· (Pi.single a 1)) (e.hasFDerivAt.comp v (artinGaloisDef_58 T).hasFDerivAt).fderiv).trans ?_
    refine Eq.trans ?_ (map_sum (ev v) _ _).symm
    change fderiv ℂ f.1 (artinGaloisDef_58 T v) (T *ᵥ Pi.single a 1) = ∑ b, T b a • fderiv ℂ f.1 (artinGaloisDef_58 T v) (Pi.single b 1)
    simp only [← map_smul, ← map_sum]
    refine congrArg _ (funext fun i => ?_)
    simp [Finset.sum_apply, Pi.single_apply]

end PureShimura.ArtinGaloisNs2080.Q
