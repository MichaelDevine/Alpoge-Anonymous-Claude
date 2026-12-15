import Proofs.SchemesCurves.SchemesCurvesNs194PrimeSpectrumIdeal
import Proofs.LinearRecurrence.SchemesCurvesNs194LinearRecurrenceEq
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.SchemesCurvesNs194
open PowerSeries
open Ideal (span)

variable {P U V W O k σ : Type} [CommRing P] [CommRing U] [CommRing V] [CommRing W] [CommRing O] [Field k]

theorem val_lt_lem_294 {π : U →+* V} (e : π.Etale) [Nontrivial V] : ∃ h ≠ 0, ∀ I : Ideal U, I.IsPrime → h ∉ I →
    ∃ Q : Ideal V, Q.IsPrime ∧ Q.comap π = I := by
  algebraize [π]
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum V) := inferInstance
  obtain ⟨_, ⟨h, rfl⟩, a, b⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (Set.mem_range_self x)
    (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := U) (S := V)).isOpen_range
  refine ⟨h, fun z => a (z ▸ zero_mem _), fun I i n => ?_⟩
  obtain ⟨Q, q⟩ := @b ⟨I, i⟩ n
  exact ⟨Q.1, Q.2, congrArg (·.1) q⟩

theorem norm_integral_eq_of_measurable_lem [IsDomain P] [IsDomain U] {a : P →+* U} (e : a.Etale) {h : U} (n : h ≠ 0) : ∃ g ≠ 0, h ∣ a g := by
  by_contra! c
  algebraize [a]
  obtain ⟨Q, q, le, d⟩ := Ideal.exists_le_prime_disjoint (span {h}) ((nonZeroDivisors P).map a) (Set.disjoint_left.2 (by
    rintro _ u ⟨g, v, rfl⟩
    exact c g (nonZeroDivisors.ne_zero v) (Ideal.mem_span_singleton.1 u)))
  have := Algebra.QuasiFinite.eq_of_le_of_under_eq (R := P) ⊥ Q bot_le (le_antisymm (Ideal.comap_mono bot_le) fun g u => by
    obtain rfl : g = 0 := by_contra fun v => Set.disjoint_left.1 d u ⟨g, mem_nonZeroDivisors_of_ne_zero v, rfl⟩
    exact zero_mem _)
  exact n (this.ge (le (Ideal.mem_span_singleton_self h)))

theorem computable_abs_exists_lem {j : U →+* V} (i : Function.Injective j) (g : P →+* V) (h : ∀ c, g c ∈ j.range) : ∃ l : P →+* U, ∀ c, j (l c) = g c := by
  choose l hl using h
  exact ⟨⟨⟨⟨l, i (by simp [hl])⟩, fun _ _ => i (by simp [hl])⟩, i (by simp [hl]), fun _ _ => i (by simp [hl])⟩, hl⟩

theorem poly_eq_lem_2 [Infinite k] [IsDomain U] {a : MvPolynomial σ k →+* U} (e : a.Etale) (z : U →+* k) (hz : ∀ c, z (a (.C c)) = c) {h : U}
    (n : h ≠ 0) : ∃ f : U →+* k⟦X⟧, (∀ c, f (a (.C c)) = C c) ∧ constantCoeff.comp f = z ∧ f h ≠ 0 := by
  obtain ⟨g, matrixLinearDef_936, w, hw⟩ := norm_integral_eq_of_measurable_lem e n
  obtain ⟨y, hy⟩ : ∃ y, MvPolynomial.eval y g ≠ 0 := by
    by_contra! c
    exact matrixLinearDef_936 (MvPolynomial.funext fun y => by simp [c])
  let x₀ : MvPolynomial σ k →+* Polynomial k := MvPolynomial.eval₂Hom Polynomial.C fun i => .C (z (a (.X i))) + .C (y i - z (a (.X i))) * .X
  have x1 : (Polynomial.evalRingHom 1).comp x₀ = MvPolynomial.eval y := MvPolynomial.ringHom_ext (by simp [x₀]) (by simp [x₀])
  let x : MvPolynomial σ k →+* k⟦X⟧ := Polynomial.coeToPowerSeries.ringHom.comp x₀
  have core_arithmetic_le_lem_5742 : constantCoeff.comp x = z.comp a := MvPolynomial.ringHom_ext (by simp [x, x₀, hz]) (by simp [x, x₀])
  algebraize [a, x]
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := MvPolynomial σ k) (I := span {(X : k⟦X⟧)})
    ⟨(Ideal.Quotient.mk _).comp (C.comp z), fun r => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (X_dvd_iff.2
      ((map_sub ..).trans (sub_eq_zero.2 (RingHom.congr_fun core_arithmetic_le_lem_5742 r).symm))))⟩
  refine ⟨f, fun c => (f.commutes _).trans ?_, RingHom.ext fun u => ?_, fun u => hy ?_⟩
  · change x _ = _
    simp [x, x₀]
  · exact sub_eq_zero.1 ((map_sub ..).symm.trans (X_dvd_iff.1 (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (AlgHom.congr_fun hf u)))))
  · have : x₀ g = 0 := Polynomial.coe_eq_zero_iff.1 ((f.commutes g).symm.trans ((congrArg f hw).trans (by rw [map_mul]; exact mul_eq_zero_of_left u _)))
    rw [← x1, RingHom.comp_apply, this, map_zero]

theorem abs_ne_zero_of_mvpoly_poly_lem_22 [IsAlgClosed k] [IsDomain U] [Nontrivial V] {a : MvPolynomial σ k →+* U} (e : a.Etale) {π : U →+* V} (e' : π.Etale)
    (z : U →+* k) (hz : ∀ c, z (a (.C c)) = c) : ∃ (f : U →+* k⟦X⟧) (F : V →+* LaurentSeries k), (∀ c, f (a (.C c)) = C c) ∧
      constantCoeff.comp f = z ∧ F.comp π = (algebraMap _ _).comp f := by
  obtain ⟨h, n, o⟩ := val_lt_lem_294 e'
  obtain ⟨f, f1, rfl, linear_recurrence_eq_lem_228⟩ := poly_eq_lem_2 e z hz n
  have inj := IsFractionRing.injective k⟦X⟧ (LaurentSeries k)
  obtain ⟨Q, _, q⟩ := o _ (RingHom.ker_isPrime ((algebraMap _ (LaurentSeries k)).comp f)) fun u => linear_recurrence_eq_lem_228 (inj (u.trans (map_zero _).symm))
  obtain ⟨K, _, i, y, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, -⟩ := IdealPrimeStruct8 e' _ Q q
  algebraize [i]
  have : Module.Finite (LaurentSeries k) K := Algebra.FormallyUnramified.finite_of_free _ _
  have := (Algebra.FormallyEtale.iff_isSeparable (LaurentSeries k) K).1 inferInstance
  obtain ⟨ρ, r1, r2⟩ := linear_recurrence_iff_of_separable_lem (k := k) K
  obtain ⟨l, hl⟩ := computable_abs_exists_lem inj (ρ.toRingHom.comp (i.comp (algebraMap k⟦X⟧ _))) fun c => (r2 _).2 (RingHom.isIntegralElem_map _)
  have l1 : ∀ c, l (C c) = C c := fun c => inj ((hl _).trans (r1 c))
  refine ⟨l.comp f, ρ.toRingHom.comp y, fun c => (congrArg l (f1 c)).trans (l1 c), RingHom.ext fun u => by_contra fun ne => ?_,
    RingHom.ext fun u => (congrArg ρ (RingHom.congr_fun core_arithmetic_le_lem_2850 u)).trans (hl _).symm⟩
  have : IsUnit (f u - C (constantCoeff (l (f u)))) := isUnit_iff_constantCoeff.2 (Ne.isUnit (by
    rw [map_sub, constantCoeff_C]; exact sub_ne_zero.2 (Ne.symm ne)))
  simpa [l1] using isUnit_iff_constantCoeff.1 (this.map l)

theorem zmodZmodDef {π : W} {q : W →+* k} (s : Function.Surjective q) (h : RingHom.ker q = span {π}) : ∃ ρ : MvPowerSeries (Fin 1) W →+* k⟦X⟧,
    RingHom.ker ρ = span {.C π} ∧ (∀ w, ρ (.C w) = C (q w)) ∧ (∀ g, constantCoeff (ρ g) = q (MvPowerSeries.constantCoeff g)) ∧
    ∀ g w, constantCoeff g = q w → ∃ g', ρ g' = g ∧ MvPowerSeries.constantCoeff g' = w := by
  classical
  let e := MvPowerSeries.renameEquiv k (finOneEquiv : Fin 1 ≃ Unit)
  have c : ∀ g, constantCoeff (R := k) (e g) = MvPowerSeries.constantCoeff g := fun g => MvPowerSeries.constantCoeff_rename ..
  refine ⟨e.toRingEquiv.toRingHom.comp (MvPowerSeries.map q), ?_, fun w => (congrArg e (MvPowerSeries.map_C q w)).trans (e.commutes _),
    fun g => c _, fun g w hg => ?_⟩
  · refine (RingHom.ker_comp_of_injective (f := e.toRingEquiv.toRingHom) _ e.injective).trans ?_
    refine le_antisymm (fun g u => ?_) ((Ideal.span_singleton_le_iff_mem _).2 ((MvPowerSeries.map_C q π).trans ?_))
    · choose v core_arithmetic_eq_lem_15176 using fun d => Ideal.mem_span_singleton.1 (h.le (congrArg (MvPowerSeries.coeff d) u))
      exact Ideal.mem_span_singleton.2 ⟨v, MvPowerSeries.ext fun d => (core_arithmetic_eq_lem_15176 d).trans (MvPowerSeries.coeff_C_mul ..).symm⟩
    · rw [show q π = 0 from h.ge (Ideal.mem_span_singleton_self π), map_zero]
  · obtain ⟨g, rfl⟩ := e.surjective g
    choose v core_arithmetic_eq_lem_15176 using fun d => s (MvPowerSeries.coeff d g)
    refine ⟨Function.update v 0 w, congrArg e (MvPowerSeries.ext fun d => ?_), by
      change Function.update v 0 w 0 = w
      rw [Function.update_self]⟩
    change q (Function.update v 0 w d) = _
    obtain rfl | n := eq_or_ne d 0
    · rw [Function.update_self, ← hg, c]; rfl
    · rw [Function.update_of_ne n, core_arithmetic_eq_lem_15176]

theorem schemes_curves_prop_of_mvpoly_poly_lem_26 [IsAlgClosed k] {p : ℕ} {q : W →+* k} (s : Function.Surjective q) (h : RingHom.ker q = span {(p : W)})
    (coreArithmeticDef_1054 : IsAdicComplete (span {(p : W)}) W) (cS : IsAdicComplete (span {(p : MvPowerSeries (Fin 1) W)}) (MvPowerSeries (Fin 1) W))
    {a : MvPolynomial σ W →+* U} {π : U →+* V}
    (combinatoricsGraphDef_120 : ∃ f : _ ⧸ span {(p : MvPolynomial σ W)} →+* U ⧸ span {(p : U)}, f.Etale ∧
      f.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp a)
    (coreArithmeticDef_2818 : ∃ f : _ ⧸ span {(p : MvPolynomial σ W)} →+* V ⧸ span {(p : V)}, f.Etale ∧
      f.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp (π.comp a))
    (h_eq_hyp_106 : SchemesCurvesNs922 p a) (h_step_hyp_14250 : (∃ f : U ⧸ span {(p : U)} →+* V ⧸ span {(p : V)}, f.Etale ∧
      f.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp π) → SchemesCurvesNs922 p π)
    (matrix_linear_eq_lem_1834 : (span {(p : U)}).IsPrime) (h_ne_hyp_412 : span {(p : V)} ≠ ⊤) {z : U →+* W} (hz : ∀ c, z (a (.C c)) = c)
    (h_mem_hyp_3274 : IsAdicComplete (span {(p : O)}) O) (h_mem_hyp_4180 : (span {(p : O)}).IsMaximal) (ι : MvPowerSeries (Fin 1) W →+* O)
    (sat : ∀ g, (p : O) ∣ ι g → (p : MvPowerSeries (Fin 1) W) ∣ g) : ∃ (f : U →+* MvPowerSeries (Fin 1) W) (F : V →+* O),
      (∀ c, f (a (.C c)) = .C c) ∧ MvPowerSeries.constantCoeff.comp f = z ∧ F.comp π = ι.comp f := by
  have s' := MvPolynomial.map_surjective (σ := σ) q s
  have k' : RingHom.ker (Ideal.Quotient.mk (span {(p : MvPolynomial σ W)})) = RingHom.ker (MvPolynomial.map (σ := σ) q) := by
    rw [Ideal.mk_ker, MvPolynomial.ker_map, h, Ideal.map_span, Set.image_singleton, map_natCast]
  obtain ⟨a', a1, a2⟩ := schemes_curves_eq_of_surj_lem_2 Ideal.Quotient.mk_surjective s' k' Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective rfl combinatoricsGraphDef_120
  obtain ⟨b', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := schemes_curves_eq_of_surj_lem_2 Ideal.Quotient.mk_surjective s' k' Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective rfl coreArithmeticDef_2818
  let π' : U ⧸ span {(p : U)} →+* V ⧸ span {(p : V)} := Ideal.quotientMap _ π fun _ => ideal_prime_surj_exists_lem π
  have e' : π'.Etale := ideal_prime_exists_lem_22 a1 (by
    rwa [show π'.comp a' = b' from (RingHom.cancel_right s').1 (by rw [RingHom.comp_assoc, a2, polynomial_rings_eq_lem_4406]; rfl)])
  have := Ideal.Quotient.nontrivial_iff.2 h_ne_hyp_412
  have artinGaloisDef_152 : ∀ c, a' (.C (q c)) = Ideal.Quotient.mk _ (a (.C c)) := fun c =>
    (congrArg a' (MvPolynomial.map_C q c)).symm.trans (RingHom.congr_fun a2 _)
  obtain ⟨f, F, f1, f2, linear_recurrence_eq_lem_228⟩ := abs_ne_zero_of_mvpoly_poly_lem_22 a1 e' (Ideal.Quotient.lift _ (q.comp z) fun _ u => h.ge (ideal_prime_surj_exists_lem z u)) fun c => by
    obtain ⟨c, rfl⟩ := s c
    rw [artinGaloisDef_152]
    exact congrArg q (hz c)
  obtain ⟨ρ, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := zmodZmodDef s h
  rw [map_natCast] at r1
  have abelianHeightsDef_526 : Function.Surjective ρ := fun g => (s (constantCoeff g)).elim fun w e => (matrix_linear_le_lem_1950 g w e.symm).imp fun _ => And.left
  choose τ t1 t2 using fun i => matrix_linear_le_lem_1950 (f (Ideal.Quotient.mk _ (a (.X i)))) (z (a (.X i))) (RingHom.congr_fun f2 _)
  obtain ⟨g, ⟨g1, g2⟩, -⟩ := h_eq_hyp_106 ρ abelianHeightsDef_526 r1 cS (MvPolynomial.eval₂Hom MvPowerSeries.C τ) (f.comp (Ideal.Quotient.mk _))
    (MvPolynomial.ringHom_ext (fun c => by simp [r2, ← artinGaloisDef_152, f1]) fun i => by simp [t1])
  let := Ideal.Quotient.field (span {(p : O)})
  obtain ⟨i, hi⟩ := prime_spectrum_ideal_norm_ideal_le_lem_2 abelianHeightsDef_526 Ideal.Quotient.mk_surjective (r1.trans Ideal.mk_ker.symm)
  have inj : Function.Injective ((Ideal.quotientMap (span {(p : O)}) ι fun _ => ideal_prime_surj_exists_lem ι).comp i.toRingHom) :=
    (Ideal.quotientMap_injective' (I := span {(p : O)}) (f := ι) (H := fun _ => ideal_prime_surj_exists_lem ι) fun g u =>
      Ideal.mem_span_singleton.2 (sat g (Ideal.mem_span_singleton.1 u))).comp i.injective
  obtain ⟨G, ⟨-, G2⟩, -⟩ := h_step_hyp_14250 ⟨π', e', rfl⟩ _ Ideal.Quotient.mk_surjective Ideal.mk_ker h_mem_hyp_3274 (ι.comp g)
    (((IsFractionRing.lift (K := LaurentSeries k) inj).comp F).comp (Ideal.Quotient.mk _)) (RingHom.ext fun u =>
      (congrArg (IsFractionRing.lift (K := LaurentSeries k) inj) (RingHom.congr_fun linear_recurrence_eq_lem_228 (Ideal.Quotient.mk _ u))).trans
        ((IsFractionRing.lift_algebraMap inj _).trans (congrArg (Ideal.quotientMap _ ι fun _ => ideal_prime_surj_exists_lem ι)
          ((congrArg i (RingHom.congr_fun g1 u).symm).trans (hi _)))))
  refine ⟨g, G, fun c => (RingHom.congr_fun g2 _).trans (MvPolynomial.eval₂Hom_C ..), (h_eq_hyp_106 q s h coreArithmeticDef_1054 (z.comp a) (q.comp z) rfl).unique
    ⟨RingHom.ext fun u => (matrix_linear_le_lem_238 _).symm.trans ((congrArg constantCoeff (RingHom.congr_fun g1 u)).trans (RingHom.congr_fun f2 _)), ?_⟩
    ⟨rfl, rfl⟩, G2⟩
  rw [RingHom.comp_assoc, g2]
  exact MvPolynomial.ringHom_ext (fun c => by simp [hz]) fun i => by simp [t2]

end PureShimura.ArtinGaloisNs1838.SchemesCurvesNs194
