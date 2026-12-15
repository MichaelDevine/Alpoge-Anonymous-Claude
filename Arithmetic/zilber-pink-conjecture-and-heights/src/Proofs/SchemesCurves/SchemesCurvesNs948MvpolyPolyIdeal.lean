import Proofs.SchemesCurves.CoreArithmeticNs2466TensorLiouvilleIff
import Proofs.MatrixLinear.MatrixLinearNs1452MatrixLinearNs2206

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.SchemesCurvesNs948
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402 CoreArithmeticNs2466
open Ideal (mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)
variable {p : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V T : SchemesCurvesNs794 p W m}
  {β : A →+* B}

theorem mvpoly_poly_ideal_mem_lem_2 (s : IsSaturated p β) (q : (polynomial_rings_eq_lem_4420 p B).IsPrime) : (polynomial_rings_eq_lem_4420 p A).IsPrime :=
  (le_antisymm (fun a h => mem_span_singleton.2 (s a (mem_span_singleton.1 h))) (PureShimura.SchemesCurvesNs588.matrix_linear_le_lem β) : (polynomial_rings_eq_lem_4420 p B).comap β = polynomial_rings_eq_lem_4420 p A) ▸ q.comap β
theorem schemes_curves_eq_of_prime_lem_6 (el : IsIdealExistsPred70) (hp : p.Prime) {η : R →+* S} (k : MatrixLinearNs1720 p S) (measurableDef_2 : SchemesCurvesNs418 p η) (s : IsSaturated p β) (a : IsAdicComplete (polynomial_rings_eq_lem_4420 p A) A)
    (b : IsAdicComplete (polynomial_rings_eq_lem_4420 p B) B) {x : R →+* A} {F : S →+* B} (e : F.comp η = β.comp x)
    (h : ∀ v, ∃ u, mk (polynomial_rings_eq_lem_4420 p B) (F v) = mk _ (β u)) : ∃ f : S →+* A, f.comp η = x ∧ β.comp f = F := by
  obtain ⟨g, hg⟩ := computable_abs_exists_lem s ((mk _).comp F) h
  have i : Function.Injective (injDef_100 (p := p) β) :=
    Ideal.quotientMap_injective' fun a h => mem_span_singleton.2 (s a (mem_span_singleton.1 h))
  obtain ⟨f, ⟨rfl, f2⟩, -⟩ := el p R S A η hp k measurableDef_2 _ a (mem_span_singleton_self _) x g
    (RingHom.ext fun r => i ((DFunLike.congr_fun hg _).trans (congrArg (mk _) (DFunLike.congr_fun e r))))
  exact ⟨f, f2, (el p R S B η hp k measurableDef_2 _ b (mem_span_singleton_self _) (β.comp x) ((mk _).comp F) (congrArg (mk _).comp e)).unique
    ⟨RingHom.ext (DFunLike.congr_fun hg), congrArg β.comp f2⟩ ⟨rfl, e⟩⟩
theorem polynomial_rings_prop_lem_102 {τ π l} (a : MatrixLinearNs2814 U T τ) (b : MatrixLinearNs2814 U V π) (e : RingHom.comp l τ = π) : MatrixLinearNs2814 T V l :=
  ⟨(a.combinatoricsGraphDef_306 l).symm.trans (e ▸ b.1), fun i => by rw [← a.2, ← b.2, ← e]; rfl⟩
theorem artin_galois_prop_lem_222 {π : U.S →+* V.S} {z s u} (k : u ∈ s) : PolynomialRingsNs922 π z s → PolynomialRingsNs922 π z {u} := fun ⟨B, Q, _, _, θ, r, β, F, a, b, c, d, h⟩ =>
  ⟨B, Q, _, _, θ, r, β, F, a, b, c, d, fun _ e => e ▸ h u k⟩
theorem expDef_4 {n : ℕ} {x x' : R →+* A} {u u' : Fin n → R} (h : (p : R) ∣ ∑ l, u l * u' l - 1) (d : ∀ r, (p : A) ∣ x r - x' r) :
    (p : A) ∣ ∑ l, x (u l) * x' (u' l) - 1 := by
  convert dvd_sub (schemes_curves_dvd_lem_12 x h) (Finset.dvd_sum (s := Finset.univ) fun l _ => (d (u' l)).mul_left (x (u l))) using 1
  simp only [map_sub, map_sum, map_mul, map_one, mul_sub, Finset.sum_sub_distrib]
  ring
theorem polynomial_rings_iff_lem_290 (w : SchemesCurvesNs410 p W) (el : IsIdealExistsPred70) (ex : IsArtinGaloisExistsPred496) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (e1 : IsAbsSumLePred38) (matrix_linear_eq_lem_9940 : IsMvpolyPolyDetExistsPred6) (sumZmodDef_10 : IsIdealPrimeAbsExistsPred2) {π} (a : MatrixLinearNs2814 U V π) (d : U.AbelianHeightsNs490) (y : R →+* V.S)
    {ι : Type} [Fintype ι] (c : ι → R) {C : Subring (R ⧸ polynomial_rings_eq_lem_4420 p R)} (measurableDef_2 : C.subtype.Etale)
    (le : C ≤ .closure (Set.range fun i => mk _ (c i))) (s : IsSaturated p β) (matrix_deriv_coeff_eq_lem : IsAdicComplete (polynomial_rings_eq_lem_4420 p A) A)
    (IsCoreArithmeticLtPred24 : IsAdicComplete (polynomial_rings_eq_lem_4420 p B) B) [Nontrivial B] (q : (polynomial_rings_eq_lem_4420 p A).IsPrime) {f : U.S →+* A} {F : V.S →+* B} (e : F.comp π = β.comp f)
    (h : ∀ r, ∃ u, (p : B) ∣ F (y r) - β u) (k : ∀ i, ∃ t r, IsUnit (f t) ∧ (p : V.S) ∣ π t * y (c i) - π r) :
    ∃ (U' V' : SchemesCurvesNs794 p W m) (τ : U.S →+* U'.S) (ρ : V.S →+* V'.S) (ω : U'.S →+* V'.S) (f' : U'.S →+* A), MatrixLinearNs2814 U U' τ ∧ MatrixLinearNs2814 V V' ρ ∧
      MatrixLinearNs2814 U' V' ω ∧ U'.AbelianHeightsNs490 ∧ Nontrivial V'.S ∧ ρ.comp π = ω.comp τ ∧ f'.comp τ = f ∧ ∀ r, ∃ v, (p : V'.S) ∣ ρ (y r) - ω v := by
  choose t r t1 t2 using k
  have core_arithmetic_eq_lem_19620 : IsUnit (f (∏ i, t i)) := by rw [map_prod]; exact IsUnit.prod_univ_iff.2 t1
  obtain ⟨U₁, π₁, a1, d1, u1, x1⟩ := core_arithmetic_eq_lem_236 w e1 (∏ i, t i) d (fun n => q.ne_top (Ideal.eq_top_of_isUnit_mem _ (PureShimura.SchemesCurvesNs588.matrix_linear_le_lem f n) core_arithmetic_eq_lem_19620))
    (mem_span_singleton_self _) fun _ n => (mem_span_singleton.1 n).mul_left _
  obtain ⟨f₁, rfl⟩ := x1 A f matrix_deriv_coeff_eq_lem core_arithmetic_eq_lem_19620
  obtain ⟨V₁, ρ₁, ω₁, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, core_arithmetic_le_lem_5742⟩ := card_prod_le_lem_40 w complexAnalyticDef_134 matrix_linear_eq_lem_9940 a a1
  obtain ⟨F₁, rfl, c1⟩ := core_arithmetic_le_lem_5742 B F (β.comp f₁) IsCoreArithmeticLtPred24 e.symm
  have j : ∀ x, ω₁ (π₁ x) = ρ₁ (π x) := DFunLike.congr_fun polynomial_rings_eq_lem_3516
  obtain ⟨T, τ, l, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := artin_galois_eq_lem_6632 w ex el polynomial_rings_eq_lem_4406 (((sumZmodDef_10 p W m U₁ w).2 V₁ ω₁ polynomial_rings_eq_lem_4406).2.2.1 d1 F₁.domain_nontrivial).1 C measurableDef_2
    (injDef_100 (ρ₁.comp y)) fun v n => ((Subring.closure_le (t := ((mk _).comp ω₁).range.comap (injDef_100 (ρ₁.comp y)))).2 (by
      rintro _ ⟨i, rfl⟩
      obtain ⟨o, ho⟩ := (isUnit_of_dvd_unit (map_dvd π₁ (Finset.dvd_prod_of_mem t (Finset.mem_univ i))) u1).exists_left_inv
      have := (schemes_curves_dvd_lem_12 ρ₁ (t2 i)).mul_left (ω₁ o)
      rw [map_sub, map_mul, ← j, ← j, mul_sub, ← mul_assoc, ← map_mul, ho, map_one, one_mul, ← map_mul] at this
      exact ⟨_, (tensor_liouville_iff_lem_72.2 this).symm⟩) (le n)).imp fun _ => Eq.symm
  obtain ⟨f₂, rfl, linear_recurrence_eq_lem_836⟩ := schemes_curves_eq_of_prime_lem_6 el w.1 T.pad ((matrix_linear_eq_lem_9940 p W m U₁ w).1 T τ g1) s matrix_deriv_coeff_eq_lem IsCoreArithmeticLtPred24 (x := f₁) (F := F₁.comp l)
    (by rw [RingHom.comp_assoc, g2, c1]) fun v => (artin_galois_eq_lem_10278 (((mk _).comp β).range.comap (injDef_100 F₁))
      (fun u => ⟨f₁ u, congrArg (mk _) (DFunLike.congr_fun c1 u).symm⟩) (fun u => by
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
        exact (h u).imp fun _ n => (tensor_liouville_iff_lem_72.2 n).symm) v).imp fun _ => Eq.symm
  obtain ⟨U₂, π₂, f₃, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, rfl⟩ := val_mem_lem w e1 matrix_deriv_coeff_eq_lem q f₂
  obtain ⟨V₂, ρ₂, ω, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, core_arithmetic_le_lem_5916⟩ := card_prod_le_lem_40 w complexAnalyticDef_134 matrix_linear_eq_lem_9940 (polynomial_rings_prop_lem_102 g1 polynomial_rings_eq_lem_4406 g2) core_arithmetic_le_lem_4728
  obtain ⟨F₂, -⟩ := core_arithmetic_le_lem_5916 B F₁ (β.comp f₃) IsCoreArithmeticLtPred24 linear_recurrence_eq_lem_836
  have j' : ∀ x, ω (π₂ x) = ρ₂ (l x) := DFunLike.congr_fun prop_fld_68
  exact ⟨U₂, V₂, π₂.comp (τ.comp π₁), ρ₂.comp ρ₁, ω, f₃, (a1.comp g1).comp core_arithmetic_le_lem_4728, mvpoly_poly_eq_lem_1986.comp mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, core_arithmetic_le_lem_2850, F₂.domain_nontrivial,
    RingHom.ext fun u => ((j' _).trans (congrArg ρ₂ ((DFunLike.congr_fun g2 _).trans (j u)))).symm, rfl,
    fun u => (coreArithmeticDef_2204 (mk _ u)).elim fun v n => ⟨π₂ v, by rw [j']; exact map_sub ρ₂ _ _ ▸ schemes_curves_dvd_lem_12 ρ₂ (tensor_liouville_iff_lem_72.1 n)⟩⟩
theorem schemes_curves_prop_of_inj_lem_14 [Algebra A B] (i : Function.Injective (algebraMap A B)) {Z : Subring A} {x : R →+* A} (h : ∀ r, x r ∈ Z) {u : A}
    (k : IsAlgebraic ((algebraMap A B).comp x).range (algebraMap A B u)) : IsAlgebraic Z u := by
  obtain ⟨θ, e⟩ := core_arithmetic_eq_lem_1748 (algebraMap Z B) (i.comp Subtype.val_injective) ((algebraMap A B).comp x).range.subtype
    (by rintro ⟨_, r, rfl⟩; exact ⟨⟨_, h r⟩, rfl⟩)
  exact (isAlgebraic_algebraMap_iff i).1 (k.ringHom_of_comp_eq θ (RingHom.id B) (.of_comp (f := algebraMap Z B) (by
    rw [← RingHom.coe_comp, e]; exact Subtype.val_injective)) e)
theorem schemes_curves_prop_of_det_lem_2 [IsDomain B] {n : ℕ} {Z : Subring B} (h : ∀ a, β a ∈ Z) {g : CoreArithmeticNs1920 n B} {k : CoreArithmeticNs1920 n A} (d : β k.det ≠ 0)
    (a : ∀ i j, IsAlgebraic Z ((g * k.map β) i j)) (i j) : IsAlgebraic Z (g i j) := by
  have u : ∀ a, IsAlgebraic Z (β a) := fun a => isAlgebraic_algebraMap (⟨_, h a⟩ : Z)
  refine .of_mul (mem_nonZeroDivisors_of_ne_zero d) (u _) ?_
  rw [show β k.det * g i j = (g * k.map β * k.adjugate.map β) i j by
    rw [mul_assoc, show k.adjugate.map β = (k.map β).adjugate from β.map_adjugate k, mul_adjugate, mul_smul_comm, mul_one, β.map_det]
    rfl, Matrix.mul_apply]
  exact sum_mem (S := Subalgebra.algebraicClosure Z B) fun l _ => (a i l).mul (u _)
theorem schemesCurvesDef_654 {n l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {μ} {g : CoreArithmeticNs1920 n A} (h : ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) : CoreArithmeticNs3732 H μ g :=
  fun i j c => by_contra fun z => c.ne (sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (h i j z).2))
def IsDetMemPred2 : Prop := MatrixLinearStruct116 fun p _ _ H μ _ _ => ∀ (A : Type) [CommRing A], MatrixLinearNs1720 p A → CoreArithmeticNs1734.CoreArithmeticNs2402.ArtinGaloisNs636 H μ A ∧ ∀ (σ : A →+* A) N, ∀ x ∈ AbelianHeightsNs22 p H μ σ N,
  CoreArithmeticNs3732 H μ x ∧ ∀ (B : Type) [CommRing B] (j : A →+* B), IsRegular (p : B) → IsRegular (x.map j).det
theorem mvpolyPolyDef_42 : IsDetMemPred2 := fun _ _ H s => (IsMatrixLinearPropPred s).imp fun c g => ⟨g.1, fun _ p μ hp l w A _ pa => by
  have G := (g.2 p μ hp l w).2 A _ pa.2 (mem_span_singleton_self _)
  have γ : MatrixLinearNs1452.ArtinGaloisNs636 H A := ⟨isUnit_of_mul_isUnit_left (y := 3) (by norm_num; exact G.complex_analytic_ne_zero_lem_6),
    isUnit_of_mul_isUnit_left (y := 2) (by norm_num; exact G.complex_analytic_ne_zero_lem_6), G.k, fun i hi => by
      have := congrArg (Int.castRingHom A).mapMatrix (s.convexMeasureDef_696 i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from MatrixLinearNs1452.deriv_coeff_nat_deg_eq_lem_10 i] at this
      rw [MatrixLinearNs1452.deriv_coeff_nat_deg_eq_lem_10]; exact this⟩
  refine ⟨G, ?_⟩
  rintro σ N _ ⟨ν, k, ⟨h, -⟩, -, rfl⟩
  refine ⟨matrix_linear_le_lem_816 (schemes_curves_eq_lem_3642 _) (schemesCurvesDef_654 fun i j => not_imp_comm.1 ((γ.matrix_linear_le_lem_1216 h).2 i j)), fun B _ j r => ?_⟩
  rw [Matrix.map_mul, det_mul, schemes_curves_eq_lem_3718, cont_eq_lem_108, det_diagonal, Finset.prod_pow_eq_pow_sum]
  exact (r.pow _).mul (core_arithmetic_le_lem_1128 ((γ.matrix_linear_prop_lem_1686 h).1.map j.mapMatrix)).isRegular⟩

end PureShimura.ArtinGaloisNs1838.SchemesCurvesNs948
