import Proofs.SchemesCurves.SchemesCurvesNs52GaloisMem4
import Proofs.SchemesCurves.SchemesCurvesNs456CoreArithmetic62
import Proofs.CoreArithmetic.SchemesCurvesNs456CoreArithmeticNs3750

namespace ArtinGaloisNs790.SchemesCurvesNs456

open CategoryTheory AlgebraicGeometry MonObj Filter ArtinGaloisNs2322 Algebra.TensorProduct
open scoped TensorProduct
variable {M : AlgClosureLoc10} {A : SchemesCurvesNs602 M} (C : ComplexAnalyticNs64 A.X.hom)

def CoreArithmeticNs42 (P : A.PolynomialRingsNs1702 (algebraMap M AlgebraicNumbers)) (w : C.R →ₐ[M] AlgebraicNumbers) : Prop :=
  P.left = coreArithmeticDef_62 (w : C.R →+* AlgebraicNumbers) ≫ C.ι

variable {C} {P P' : A.PolynomialRingsNs1702 (algebraMap M AlgebraicNumbers)} {w w' : C.R →ₐ[M] AlgebraicNumbers}

theorem schemes_curves_eq_lem_3796 {z : C.R →+* AlgebraicNumbers} (h : P.left = coreArithmeticDef_62 z ≫ C.ι) :
    ∃ w, CoreArithmeticNs42 C P w ∧ ∀ a, w a = z a := by
  have h1 : coreArithmeticDef_62 (z.comp (algebraMap M C.R)) = coreArithmeticDef_62 (algebraMap M AlgebraicNumbers) := by
    rw [schemes_curves_eq_lem_3266, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (schemes_curves_exists_lem_100 h1)⟩, h, fun _ => rfl⟩

theorem CoreArithmeticNs42.convex_measure_mem_lem_14 (h : CoreArithmeticNs42 C P w) (h' : CoreArithmeticNs42 C P w') : w = w' :=
  AlgHom.coe_ringHom_injective (schemes_curves_exists_lem_272 C.ι (h.symm.trans h'))

theorem CoreArithmeticNs42.eq (h : CoreArithmeticNs42 C P w) (h' : CoreArithmeticNs42 C P' w') (e : ∀ l, w (C.x l) = w' (C.x l)) : P = P' := by
  obtain rfl : w = w' := AlgHom.ext_of_adjoin_eq_top C.gen (by rintro _ ⟨l, rfl⟩; exact e l)
  exact Over.OverMorphism.ext (h.trans h'.symm)

theorem CoreArithmeticNs42.arithmeticAction (h : CoreArithmeticNs42 C P w) (ψ : ConvexMeasureConeNs2 (Set.range (algebraMap M AlgebraicNumbers))) :
    ∃ w', CoreArithmeticNs42 C (SchemesCurvesNs52.arithmeticAction A ψ P) w' ∧ ∀ a, w' a = ψ.1 (w a) :=
  schemes_curves_eq_lem_3796 (P := SchemesCurvesNs52.arithmeticAction A ψ P) (z := (ψ.1 : AlgebraicNumbers →+* AlgebraicNumbers).comp (w : C.R →+* AlgebraicNumbers)) (by
    rw [schemes_curves_eq_lem_3266, Category.assoc, ← show P.left = _ from h]
    rfl)

theorem tensor_liouville_exists_lem_96 {J : Type} (C : J → ComplexAnalyticNs64 A.X.hom) (h : ∀ y, ∃ j, y ∈ Set.range (C j).ι) :
    ∃ (j : J) (ε : (C j).R →+* M), η[A.X].left = coreArithmeticDef_62 ε ≫ (C j).ι := by
  obtain ⟨j, hj⟩ := h (η[A.X].left (IsLocalRing.closedPoint M))
  exact ⟨j, schemes_curves_eq_lem_3196 (C j).ι _ hj⟩

theorem deriv_sum_eq_of_mvpoly_poly_lem_86 (C C₀ : ComplexAnalyticNs64 A.X.hom) {ε : C₀.R →+* M} (hε : η[A.X].left = coreArithmeticDef_62 ε ≫ C₀.ι) :
    ∃ (f : C.R ⊗[M] C.R) (g : C₀.R → C.R ⊗[M] C.R) (k : C₀.R → ℕ),
      (∀ w : C.R →ₐ[M] AlgebraicNumbers, productMap w w f = 1) ∧ ∀ P P' w w', CoreArithmeticNs42 C P w → CoreArithmeticNs42 C P' w' →
        productMap w w' f ≠ 0 → ∃ u, CoreArithmeticNs42 C₀ (P / P') u ∧
          ∀ a, u a * productMap w w' (f ^ k a) = productMap w w' (g a) := by
  let pt : ∀ {S : Type} [CommRing S] [Algebra M S], (C.R →ₐ[M] S) →
      (Over.mk (coreArithmeticDef_62 (algebraMap M S)) ⟶ A.X) := fun φ =>
    Over.homMk (coreArithmeticDef_62 φ.toRingHom ≫ C.ι) (by
      rw [Category.assoc, C.comp, ← schemes_curves_eq_lem_3266]
      exact congrArg coreArithmeticDef_62 φ.comp_algebraMap)
  let tr : ∀ {S T : Type} [CommRing S] [Algebra M S] [CommRing T] [Algebra M T], (S →ₐ[M] T) →
      (Over.mk (coreArithmeticDef_62 (algebraMap M T)) ⟶ Over.mk (coreArithmeticDef_62 (algebraMap M S))) := fun φ =>
    Over.homMk (coreArithmeticDef_62 φ.toRingHom) ((schemes_curves_eq_lem_3266 _ _).symm.trans (congrArg coreArithmeticDef_62 φ.comp_algebraMap))
  have e1 : ∀ {T : Type} [CommRing T] [Algebra M T] (φ : C.R ⊗[M] C.R →ₐ[M] T),
      coreArithmeticDef_62 φ.toRingHom ≫ (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left =
        (pt (φ.comp includeLeft) / pt (φ.comp includeRight)).left := fun φ => by
    have k : ∀ ρ : C.R →ₐ[M] C.R ⊗[M] C.R, tr φ ≫ pt ρ = pt (φ.comp ρ) := fun ρ =>
      Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ C.ι) (schemes_curves_eq_lem_3266 ρ.toRingHom φ.toRingHom).symm))
    rw [← k, ← k, ← GrpObj.comp_div]
    rfl
  generalize (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left = d at e1
  obtain ⟨f, h1, h2⟩ := polynomial_rings_ne_zero_lem_522 (T := C.R) («μ» := (lmul' M (S := C.R)).toRingHom)
    (fun a => ⟨a ⊗ₜ 1, by simp⟩) (C₀.ι.isOpenEmbedding.isOpen_range.preimage d.continuous)
    fun q => by
      have := e1 (lmul' M)
      rw [lmul'_comp_includeLeft, lmul'_comp_includeRight, div_self', Hom.one_def, Over.comp_left,
        hε, ← Category.assoc] at this
      exact ⟨_, (congrArg (· q) this).symm⟩
  obtain ⟨g, k, h3⟩ := matrixLinearDef_4 C₀.ι d f h2
  refine ⟨f, g, k, fun w => ?_, fun P P' w w' hw hw' h0 => ?_⟩
  · have : productMap w w = w.comp (lmul' M) := by ext <;> simp
    rw [this]
    exact (congrArg w h1).trans (map_one w)
  · obtain ⟨z, h4, h5⟩ := h3 AlgebraicNumbers (productMap w w').toRingHom h0
    rw [e1, productMap_left, productMap_right, show pt w = P from Over.OverMorphism.ext hw.symm,
      show pt w' = P' from Over.OverMorphism.ext hw'.symm] at h4
    obtain ⟨u, core_arithmetic_eq_lem_23628, h7⟩ := schemes_curves_eq_lem_3796 h4
    exact ⟨u, core_arithmetic_eq_lem_23628, fun a => by rw [h7, map_pow]; exact h5 a⟩

theorem artin_galois_eventually_lem_120 {C₀ : ComplexAnalyticNs64 A.X.hom} {ε : C₀.R →+* M} (hε : η[A.X].left = coreArithmeticDef_62 ε ≫ C₀.ι) :
    ∃ o, CoreArithmeticNs42 C₀ 1 o ∧ ∀ a, o a = algebraMap M AlgebraicNumbers (ε a) :=
  schemes_curves_eq_lem_3796 (P := 1) (C := C₀) (z := (algebraMap M AlgebraicNumbers).comp ε) (by
    rw [schemes_curves_eq_lem_3266, Category.assoc, ← hε]
    rfl)

variable [NumberField M]

theorem norm_exists_lem_190 {J : Type} [Finite J] (C : J → ComplexAnalyticNs64 A.X.hom)
    (h : ∀ y, ∃ j, y ∈ Set.range (C j).ι) : CoreArithmeticNs3750 fun _ _ e => ∀ P : A.PolynomialRingsNs1702 (algebraMap M AlgebraicNumbers),
      ∃ j w, CoreArithmeticNs42 (C j) P w ∧ ∀ l, ‖e (w ((C j).x l))‖ ≤ 1 := by
  by_contra H
  simp only [CoreArithmeticNs3750, eventually_atTop, not_exists, not_forall] at H
  choose m hm p hp hmp e P hP using H
  choose i hi using fun n => h ((P n).left (IsLocalRing.closedPoint AlgebraicNumbers))
  obtain ⟨i₀, h0⟩ : ∃ i₀, ∀ᶠ n in hyperfilter ℕ, i n = i₀ := by
    simpa [Filter.Eventually] using (Ultrafilter.finite_biUnion_mem_iff (f := hyperfilter ℕ) (is := Set.univ)
      (s := fun j => {n | i n = j}) Set.finite_univ).1 (univ_mem' fun n => by simp)
  obtain ⟨n₀, hn₀⟩ := h0.exists
  have h1 : ∀ n, ∃ w : (C i₀).R →ₐ[M] AlgebraicNumbers, i n = i₀ → CoreArithmeticNs42 (C i₀) (P n) w := fun n => by
    by_cases k : i n = i₀
    · obtain ⟨z, hz⟩ := schemes_curves_eq_lem_3196 (C i₀).ι (P n).left (k ▸ hi n)
      exact (schemes_curves_eq_lem_3796 hz).imp fun w hw _ => hw.1
    · obtain ⟨z, hz⟩ := schemes_curves_eq_lem_3196 (C i₀).ι (P n₀).left (hn₀ ▸ hi n₀)
      exact (schemes_curves_eq_lem_3796 hz).imp fun w _ k' => (k k').elim
  choose w hw using h1
  let z : (C i₀).R →+* Germ (hyperfilter ℕ : Filter ℕ) AlgebraicNumbers :=
    (Germ.coeRingHom _).comp (RingHom.pi fun n => (w n : (C i₀).R →+* AlgebraicNumbers))
  have hz : ∀ a, z a = ((fun n => w n a : ℕ → AlgebraicNumbers) : Germ _ AlgebraicNumbers) := fun _ => rfl
  let O : ValuationSubring (Germ (hyperfilter ℕ : Filter ℕ) AlgebraicNumbers) :=
    { carrier := {y | ∃ v : ℕ → AlgebraicNumbers, (v : Germ _ AlgebraicNumbers) = y ∧ ∀ᶠ n in hyperfilter ℕ, ‖e n (v n)‖ ≤ 1}
      one_mem' := ⟨1, rfl, .of_forall fun n => by simp⟩
      zero_mem' := ⟨0, rfl, .of_forall fun n => by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a * b, rfl, (ha.and hb).mono fun n k => by simpa using mul_le' k.1 k.2⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a + b, rfl, (ha.and hb).mono fun n k => by simpa using log_le_lem_14 k.1 k.2⟩
      neg_mem' := by
        rintro _ ⟨a, rfl, ha⟩
        exact ⟨-a, rfl, ha.mono fun n k => by simpa using k⟩
      mem_or_inv_mem' := fun y => by
        induction y using Germ.inductionOn with | h a => ?_
        refine (Ultrafilter.em (hyperfilter ℕ) fun n => ‖e n (a n)‖ ≤ 1).imp
          (fun k => ⟨a, rfl, k⟩) fun k => ⟨a⁻¹, rfl, k.mono fun n k => ?_⟩
        simpa using inv_le_one_of_one_le₀ (not_le.1 k).le }
  have h2 : ∀ c : M, (z.comp (algebraMap M _)) c ∈ O := fun c => by
    refine ⟨_, (hz _).symm, ?_⟩
    obtain ⟨b, hb⟩ := eventually_atTop.1 (prime_norm_le_lem_18 c)
    refine ((eventually_ge_atTop b).filter_mono Nat.hyperfilter_le_atTop).mono fun n hn => ?_
    rw [AlgHom.commutes]
    exact hb _ (hn.trans (hm n)) _ (hmp n) _
  obtain ⟨Q, hQ⟩ := convex_measure_prop_lem_20 A.X.hom O ((z.comp (algebraMap M _)).codRestrict O h2)
    (coreArithmeticDef_62 z ≫ (C i₀).ι) (by rw [Category.assoc, (C i₀).comp, ← schemes_curves_eq_lem_3266]; rfl)
  obtain ⟨j, hj⟩ := h (Q (IsLocalRing.closedPoint O))
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := schemes_curves_eq_lem_3196 (C j).ι Q hj
  rw [core_arithmetic_eq_lem_15176, ← Category.assoc, ← schemes_curves_eq_lem_3266] at hQ
  obtain ⟨f, h3, h4⟩ := ideal_prime_mem_lem_22
    ((C j).ι.isOpenEmbedding.isOpen_range.preimage (C i₀).ι.continuous)
    (q := PrimeSpectrum.comap z (IsLocalRing.closedPoint _))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint _)) hQ).symm⟩
  obtain ⟨g, k, h5⟩ := matrixLinearDef_4 (C j).ι (C i₀).ι f h4
  have core_arithmetic_eq_lem_23628 : z f ≠ 0 := fun k => h3 (by
    change z f ∈ IsLocalRing.maximalIdeal _
    rw [k]
    exact zero_mem _)
  obtain ⟨v', h7, h_dvd_hyp_98⟩ := h5 _ z core_arithmetic_eq_lem_23628
  obtain rfl := schemes_curves_exists_lem_272 _ (hQ.symm.trans h7)
  choose y core_arithmetic_le_lem_1694 y2 using fun l => (v ((C j).x l)).2
  have h_eq_hyp_32 : ∀ l, ∀ᶠ n in hyperfilter ℕ, y l n * w n f ^ k ((C j).x l) = w n (g ((C j).x l)) :=
    fun l => Germ.coe_eq.1 ((congrArg (· * z f ^ k ((C j).x l)) (core_arithmetic_le_lem_1694 l)).trans (h_dvd_hyp_98 ((C j).x l)))
  have h_step_hyp_48100 : ∀ᶠ n in hyperfilter ℕ, w n f ≠ 0 :=
    Ultrafilter.eventually_not.2 fun k => core_arithmetic_eq_lem_23628 (Germ.coe_eq.2 k)
  obtain ⟨n, ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ :=
    ((h0.and h_step_hyp_48100).and ((eventually_all.2 h_eq_hyp_32).and (eventually_all.2 y2))).exists
  obtain ⟨u, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem⟩ := h5 AlgebraicNumbers (w n : (C i₀).R →+* AlgebraicNumbers) linear_recurrence_eq_lem_500
  obtain ⟨u', core_arithmetic_eq_lem_21820, core_arithmetic_eq_lem_17608⟩ := schemes_curves_eq_lem_3796 ((hw n linear_recurrence_eq_lem_486).trans linear_recurrence_eq_lem_372)
  refine hP n j u' ⟨core_arithmetic_eq_lem_21820, fun l => ?_⟩
  rw [core_arithmetic_eq_lem_17608, mul_right_cancel₀ (pow_ne_zero _ linear_recurrence_eq_lem_500) ((core_arithmetic_le_of_matrix_zmod_lem _).trans (linear_recurrence_eq_lem_320 l).symm)]
  exact linear_recurrence_eq_lem_844 l

end ArtinGaloisNs790.SchemesCurvesNs456
