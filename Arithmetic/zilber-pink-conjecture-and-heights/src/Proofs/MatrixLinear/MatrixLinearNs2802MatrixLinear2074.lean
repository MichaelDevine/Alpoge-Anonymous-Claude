import Proofs.ArtinGalois.MatrixLinearNs2802SubmoduleEqZero
import Proofs.MatrixLinear.MatrixLinearNs2802MatrixLinearEq
import Proofs.MatrixLinear.SchemesCurvesNsSumEq2380

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs2802
open PureShimura Matrix PureShimura.LT PureShimura.LT.A PureShimura.L Complex Submodule PureShimura.CoreArithmeticNs3762.ArtinGaloisNs3056 PureShimura.MatrixLinearNs832.LinearRecurrenceNs146
variable {F G : Sc} {R : ℕ} {D : PolynomialRingsNs280} {c : IsPolynomialRingsEqPred490 D.n ℝ} {𝔱 U : MatrixLinearNs1520 D.n}

theorem matrix_linear_prop_lem_2074 (g : PolynomialRingsNs712 F) (r : IsCoreArithmeticExistsPred420 F) (sc : IsMatrixLinearLePred44 F) (sl : PolynomialRingsNs1906 R D.L) (st : WittSubspaceNs628 R 𝔱) (o : SchemesCurvesNs.One D 𝔱) :
    ∃ ρ : SchemesCurvesNs.ArtinGaloisNs2632 D 𝔱, ∀ i, LinearRecurrenceNs128 (F (F R)) (ρ.e i) := by
  obtain ⟨ρ⟩ := SchemesCurvesNs.finrank_lt_lem_112 D 𝔱 o
  have a := o.1.2.1
  have t1 : ∀ h ∈ core_arithmetic_le_lem 𝔱, ∀ j, ρ.e.repr h j ≠ 0 → j.2 = 1 := fun h m j d => by
    have := complex_analytic_eq_lem_226 ρ.e (f := B D.L (ρ.e (j.1, 1))) (ρ.wt j.1) (l := 0) ((artin_galois_eq_zero_lem_244 a (ρ.tor _) m).trans (zero_smul _ _).symm) d
    rw [if_pos rfl, sub_eq_zero] at this
    exact Fin.ext (by exact_mod_cast this.symm)
  have t2 : ∀ i, ∃ s : ℂ, s ≠ 0 ∧ LinearRecurrenceNs128 (F (F R)) (s • ρ.e i) ∧ (i.2 = 1 → s = 1) := by
    rintro ⟨σ, k⟩
    obtain rfl | n := eq_or_ne k 1
    · have := sc D R 𝔱 sl st (submodule_eq_zero_lem_10 a).ge _ (smul_mem _ I (ρ.tor σ)) (by
        rw [matrix_linear_eq_zero_lem_1314, smul_pow, I_pow_three, neg_smul]
        refine congrArg (-(I • ·)) (matrix_linear_eq_lem_7558 ρ.e fun i => ?_)
        rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
        simp only [ρ.wt, mulVec_smul, smul_smul]
        refine congrArg (· • _) ?_
        obtain ⟨τ, k⟩ := i
        split_ifs
        · fin_cases k <;> norm_num
        · simp)
      refine ⟨1, one_ne_zero, fun j => ?_, fun _ => rfl⟩
      have u := artin_galois_eq_lem_796 g (abs_lt_lem_418 g sl.1) (K.P.poly_coeff_eq_zero_lem_24 (z := -I) (abs_lt_lem_418 g sl.1) 1 (by omega)
        (by rw [Nat.cast_one, one_mul, Even.neg_pow (by decide), I_pow_four])) (this j)
      rwa [Pi.smul_apply, smul_eq_mul, ← mul_assoc, neg_mul, I_mul_I, neg_neg] at u
    · obtain ⟨s, s0, s1⟩ := poly_eq_lem_2 r sl o.1 st (x := ρ.e (σ, k)) (fun m => n (t1 _ m (σ, k) (by simp))) fun h m =>
        (mem_span_singleton.1 (coeff_mem_of_mvpoly_poly_lem ρ.e (W := (span ℂ {ρ.e (σ, k)}).comap ((B D.L).flip (ρ.e (σ, k)))) fun j d => by
          rw [show j = (j.1, 1) from Prod.ext rfl (t1 h m j d)]
          exact mem_span_singleton.2 ⟨_, (ρ.wt _ _).symm⟩)).imp fun _ => Eq.symm
      exact ⟨s, s0, s1.mono (witt_subspace_le_of_fin_place_ideal_lem_2 g _), fun z => (n z).elim⟩
  choose s s0 s1 s2 using t2
  obtain ⟨e, he⟩ : ∃ e : Module.Basis (Fin ρ.r × Fin 3) ℂ (IsPolynomialRingsEqPred490 D.n ℂ), ∀ i, e i = s i • ρ.e i :=
    ⟨ρ.e.unitsSMul fun i => Units.mk0 (s i) (s0 i), fun i => Module.Basis.unitsSMul_apply i⟩
  have e1 : ∀ σ, e (σ, 1) = ρ.e (σ, 1) := fun σ => by rw [he, s2 _ rfl, one_smul]
  simp only [← he] at s1
  exact ⟨⟨ρ.r, e, fun i j => (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ((s1 i j).imp fun P p => ⟨p.1, p.2.2.2⟩),
    fun σ => e1 σ ▸ ρ.tor σ, fun σ i => by rw [e1, he, mulVec_smul, ρ.wt, smul_comm], ρ.ω, ρ.a,
    ⟨ρ.cen.1, ρ.cen.2.1, fun i => by rw [he, mulVec_smul, ρ.cen.2.2, smul_comm]⟩, ρ.J, by simp only [e1]; exact ρ.matrix_linear_eq_lem_1488⟩, s1⟩

theorem InjMvpolyPolyStruct (g : ArtinGaloisNs3068 F G) (r : IsCoreArithmeticExistsPred420 F) (sc : IsMatrixLinearLePred44 F) : IsPolySeparableInjExistsPred G := fun D 𝔱 R sd st o => by
  obtain ⟨ρ, s⟩ := matrix_linear_prop_lem_2074 g.1 r sc ⟨sd.1, sd.2.1⟩ st o
  obtain ⟨ω, a, w, c⟩ := artinGaloisDef_26 g.1 (artin_galois_le_lem_900 g.1 sd.1 2) (sd.2.1.1.trans (up g.1 R 0 2)) ρ s
  exact ⟨{ ρ with ω := ω, a := a, cen := c }, fun i => (s i).mono (g.mvpoly_poly_tot_deg_ne_zero_lem R 2), w.mono (g.mvpoly_poly_tot_deg_ne_zero_lem R 5)⟩
end PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs2802
