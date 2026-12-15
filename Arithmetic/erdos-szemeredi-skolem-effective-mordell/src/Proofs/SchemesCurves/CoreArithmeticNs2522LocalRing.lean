import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesNs414
import Proofs.AbelianHeights.ArtinGaloisNs2322UltraNormLe964

namespace CoreArithmeticNs2522

open CategoryTheory AlgebraicGeometry SchemesCurvesGaloisNs4 ArtinGaloisNs790.SchemesCurvesNs456 MonObj Obj

variable {K : AlgClosureLoc10} [NumberField K]

noncomputable abbrev localRing (w : ArtinGaloisNs2550 K) : ValuationSubring K := (w.valuation K).valuationSubring

def IsAbelianHeightsExistsPred154 (A : SchemesCurvesNs602 K) (w : ArtinGaloisNs2550 K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (localRing w)))), IsProper G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (specMap (localRing w).subtype)).mapGrp.obj G)

def IsPrimeEqPred128 : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K) (w : ArtinGaloisNs2550 K), IsAbelianHeightsExistsPred154 A w → ArtinGaloisNs3078 A w

noncomputable def valPrimeDef {p : ℕ} [Fact p.Prime] (e : AlgebraicNumbers →+* PadicAlgCl p) : ValuationSubring AlgebraicNumbers :=
  ((NormedField.valuation (K := PadicAlgCl p)).comap e).valuationSubring

theorem ideal_prime_norm_iff_lem {p : ℕ} [Fact p.Prime] {e : AlgebraicNumbers →+* PadicAlgCl p} {z : AlgebraicNumbers} : z ∈ valPrimeDef e ↔ ‖e z‖ ≤ 1 := Iff.rfl

theorem ideal_norm_iff_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {e : AlgebraicNumbers →+* PadicAlgCl p} {z : valPrimeDef e} :
    z ∈ IsLocalRing.maximalIdeal (valPrimeDef e) ↔ ‖e z‖ < 1 :=
  Valuation.mem_maximalIdeal_iff _ _

omit [NumberField K] in
theorem bij_eq_lem_16 {O : ValuationSubring K} {A : SchemesCurvesNs602 K} {G : Grp (Over (Spec (.of O)))} [IsProper G.X.hom]
    (φ : Grp.mk A.X ≅ (Over.pullback (specMap O.subtype)).mapGrp.obj G) {R : ValuationSubring AlgebraicNumbers} {a : O →+* R}
    (ha : R.subtype.comp a = (algebraMap K AlgebraicNumbers).comp O.subtype) :
    ∃ j : (spec a ⟶ G.X) →* (spec (algebraMap K AlgebraicNumbers) ⟶ A.X), Function.Bijective j ∧
      ∀ (ρ : R →+* R) (g : AlgebraicNumbers →+* AlgebraicNumbers) h h', R.subtype.comp ρ = g.comp R.subtype →
        ∀ x, j (schemesCurvesDef_860 ρ h ≫ x) = schemesCurvesDef_860 g h' ≫ j x := by
  let adj := Over.mapPullbackAdj (specMap O.subtype)
  let κ : (Over.map (specMap O.subtype)).obj (spec (algebraMap K AlgebraicNumbers)) ⟶ spec a :=
    Over.homMk (specMap R.subtype) ((schemes_curves_eq_lem_3266 _ _).symm.trans ((congrArg coreArithmeticDef_62 ha).trans (schemes_curves_eq_lem_3266 _ _)))
  have : IsDominant (specMap R.subtype) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
    (((RingHom.injective_iff_ker_eq_bot _).1 R.subtype_injective).le.trans bot_le)⟩
  have bij : Function.Bijective fun x : spec a ⟶ G.X => κ ≫ x := by
    refine ⟨fun x y e => ?_, fun P => ?_⟩
    · exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated (X := Spec (.of R)) G.X.hom
        ((Over.w x).trans (Over.w y).symm) (specMap R.subtype) (congrArg (·.left) e))
    · have w : P.left ≫ G.X.hom = coreArithmeticDef_62 (R.subtype.comp a) := (Over.w P).trans ((Over.w κ).symm.trans (schemes_curves_eq_lem_3266 _ _).symm)
      obtain ⟨Q, hQ⟩ := convex_measure_prop_lem_20 G.X.hom R a P.left w
      obtain ⟨a', ha'⟩ := core_arithmetic_eq_lem_21352 (Q ≫ G.X.hom)
      have w' : coreArithmeticDef_62 (R.subtype.comp a') = coreArithmeticDef_62 (R.subtype.comp a) := by
        rw [← w, hQ, schemes_curves_eq_lem_3266, ← ha']
        exact (Category.assoc _ _ _).symm
      obtain rfl : a' = a := RingHom.ext fun z => R.subtype_injective (RingHom.congr_fun (schemes_curves_exists_lem_100 w') z)
      exact ⟨Over.homMk Q ha', Over.OverMorphism.ext hQ.symm⟩
  refine ⟨MonoidHom.mk' (fun x => adj.homEquiv _ _ (κ ≫ x) ≫ φ.inv.hom.hom) fun x y => ?_,
    ((Grp.forget _).mapIso φ).symm.homToEquiv.bijective.comp ((adj.homEquiv _ _).bijective.comp bij),
    fun ρ g h h' e x => ?_⟩
  · simp only [Adjunction.homEquiv_unit, comp_mul, Functor.map_mul]
    exact mul_comp _ _ φ.inv.hom.hom
  · have : κ ≫ schemesCurvesDef_860 ρ h = (Over.map _).map (schemesCurvesDef_860 g h') ≫ κ :=
      Over.OverMorphism.ext ((schemes_curves_eq_lem_3266 _ _).symm.trans ((congrArg coreArithmeticDef_62 e).trans (schemes_curves_eq_lem_3266 _ _)))
    simp only [MonoidHom.mk'_apply]
    rw [← Category.assoc κ, this, Category.assoc, adj.homEquiv_naturality_left]
    exact Category.assoc _ _ _

theorem schemes_curves_eq_lem_654 : IsPrimeEqPred128 := by
  rintro K _ A w ⟨G, _, ⟨φ⟩⟩ g ⟨E, hg⟩ n P hn hP
  simp only [IsNormAbsPrimeLePred, pow_one] at hg
  have hw : w = ArtinGaloisNs790.ArtinGaloisNs2322.prime_eventually_lem (E.e.comp (algebraMap K AlgebraicNumbers)) := by
    ext z
    exact E.above z
  let a : localRing w →+* valPrimeDef E.e := ((algebraMap K AlgebraicNumbers).comp (localRing w).subtype).codRestrict _ fun z =>
    (ArtinGaloisNs790.ArtinGaloisNs2322.val_norm_iff_lem_12 (E.e.comp (algebraMap K AlgebraicNumbers))).1 (hw ▸ z.2)
  let ρ : valPrimeDef E.e →+* valPrimeDef E.e := ((g.1 : AlgebraicNumbers →+* AlgebraicNumbers).comp (valPrimeDef E.e).subtype).codRestrict _ fun z => by
    simpa using add_mem (ideal_prime_norm_iff_lem.2 (hg z z.2).le) z.2
  have hρ : ρ.comp a = a := RingHom.ext fun z => Subtype.ext (g.2 _ z.1.2)
  obtain ⟨j, ⟨inj, artin_galois_eq_of_matrix_lem⟩, nat⟩ := bij_eq_lem_16 φ (a := a) rfl
  obtain ⟨x, hx⟩ := artin_galois_eq_of_matrix_lem P.hom
  have e : j (schemesCurvesDef_860 ρ hρ ≫ x / x) = (g • P - P).hom := by
    rw [map_div, nat ρ g.1 hρ (schemes_curves_eq_lem_3324 g) rfl, hx]
    rfl
  have one := schemes_curves_eq_lem_904 (P := schemesCurvesDef_860 ρ hρ ≫ x / x) (n := n)
    (by_contra fun u => hn ((E.above _).2 (by simpa using ideal_norm_iff_of_prime_lem_2.1 u)))
    (inj (by
      rw [map_pow, e, map_one]
      change n • (g • P - P) = 0
      rw [smul_sub, smul_comm, hP, smul_zero, sub_zero]))
    (by
      rw [GrpObj.comp_div, div_eq_one, ← Category.assoc]
      exact congrArg (· ≫ x) (Over.OverMorphism.ext ((schemes_curves_eq_lem_3266 _ _).symm.trans (congrArg coreArithmeticDef_62 (RingHom.ext fun z =>
        Ideal.Quotient.eq.2 (ideal_norm_iff_of_prime_lem_2.2 (hg z z.2)))))))
  rw [one, map_one] at e
  exact sub_eq_zero.1 e.symm

end CoreArithmeticNs2522
