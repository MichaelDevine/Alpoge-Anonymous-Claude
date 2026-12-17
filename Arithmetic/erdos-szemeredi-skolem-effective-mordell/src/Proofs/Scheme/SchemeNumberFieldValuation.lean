import Proofs.Scheme.SchemeSubmoduleIdeal
import Proofs.NumberField.NumberFieldValuationPadicLt

namespace AuxNs4304

open CategoryTheory AlgebraicGeometry SchemeGaloisNs AuxNs1944.AuxNs3187 MonObj Obj

variable {K : AuxStruct297} [NumberField K]

noncomputable abbrev aux_sym_5398 (w : AuxNs5604 K) : ValuationSubring K := (w.valuation K).valuationSubring

def auxDef_7796 (A : AuxNs4256 K) (w : AuxNs5604 K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (aux_sym_5398 w)))), IsProper G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (schemeRingHomDef_27 (aux_sym_5398 w).subtype)).mapGrp.obj G)

def numberFieldDef_222 : Prop := ∀ (K : AuxStruct297) [NumberField K] (A : AuxNs4256 K) (w : AuxNs5604 K), auxDef_7796 A w → AuxNs6688 A w

noncomputable def aux_decl_438 {p : ℕ} [Fact p.Prime] (e : aux_sym_4014 →+* PadicAlgCl p) : ValuationSubring aux_sym_4014 :=
  ((NormedField.valuation (K := PadicAlgCl p)).comap e).valuationSubring

theorem aux_lem_19938 {p : ℕ} [Fact p.Prime] {e : aux_sym_4014 →+* PadicAlgCl p} {z : aux_sym_4014} : z ∈ aux_decl_438 e ↔ ‖e z‖ ≤ 1 := Iff.rfl

theorem local_ring_norm_iff_of_ring_hom_lem {p : ℕ} [Fact p.Prime] {e : aux_sym_4014 →+* PadicAlgCl p} {z : aux_decl_438 e} :
    z ∈ IsLocalRing.maximalIdeal (aux_decl_438 e) ↔ ‖e z‖ < 1 :=
  Valuation.mem_maximalIdeal_iff _ _

omit [NumberField K] in
theorem ring_hom_alg_hom_eq_of_scheme_lem {O : ValuationSubring K} {A : AuxNs4256 K} {G : Grp (Over (Spec (.of O)))} [IsProper G.X.hom]
    (φ : Grp.mk A.X ≅ (Over.pullback (schemeRingHomDef_27 O.subtype)).mapGrp.obj G) {R : ValuationSubring aux_sym_4014} {a : O →+* R}
    (ha : R.subtype.comp a = (algebraMap K aux_sym_4014).comp O.subtype) :
    ∃ j : (spec a ⟶ G.X) →* (spec (algebraMap K aux_sym_4014) ⟶ A.X), Function.Bijective j ∧
      ∀ (ρ : R →+* R) (g : aux_sym_4014 →+* aux_sym_4014) h h', R.subtype.comp ρ = g.comp R.subtype →
        ∀ x, j (schemeRingHomDef_32 ρ h ≫ x) = schemeRingHomDef_32 g h' ≫ j x := by
  let adj := Over.mapPullbackAdj (schemeRingHomDef_27 O.subtype)
  let κ : (Over.map (schemeRingHomDef_27 O.subtype)).obj (spec (algebraMap K aux_sym_4014)) ⟶ spec a :=
    Over.homMk (schemeRingHomDef_27 R.subtype) ((eq_of_ring_hom_lem_362 _ _).symm.trans ((congrArg aux_sym_251 ha).trans (eq_of_ring_hom_lem_362 _ _)))
  have : IsDominant (schemeRingHomDef_27 R.subtype) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
    (((RingHom.injective_iff_ker_eq_bot _).1 R.subtype_injective).le.trans bot_le)⟩
  have bij : Function.Bijective fun x : spec a ⟶ G.X => κ ≫ x := by
    refine ⟨fun x y e => ?_, fun P => ?_⟩
    · exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated (X := Spec (.of R)) G.X.hom
        ((Over.w x).trans (Over.w y).symm) (schemeRingHomDef_27 R.subtype) (congrArg (·.left) e))
    · have w : P.left ≫ G.X.hom = aux_sym_251 (R.subtype.comp a) := (Over.w P).trans ((Over.w κ).symm.trans (eq_of_ring_hom_lem_362 _ _).symm)
      obtain ⟨Q, hQ⟩ := aux_lem_477 G.X.hom R a P.left w
      obtain ⟨a', ha'⟩ := aux_lem_27574 (Q ≫ G.X.hom)
      have w' : aux_sym_251 (R.subtype.comp a') = aux_sym_251 (R.subtype.comp a) := by
        rw [← w, hQ, eq_of_ring_hom_lem_362, ← ha']
        exact (Category.assoc _ _ _).symm
      obtain rfl : a' = a := RingHom.ext fun z => R.subtype_injective (RingHom.congr_fun (eq_of_ring_hom_lem_151 w') z)
      exact ⟨Over.homMk Q ha', Over.OverMorphism.ext hQ.symm⟩
  refine ⟨MonoidHom.mk' (fun x => adj.homEquiv _ _ (κ ≫ x) ≫ φ.inv.hom.hom) fun x y => ?_,
    ((Grp.forget _).mapIso φ).symm.homToEquiv.bijective.comp ((adj.homEquiv _ _).bijective.comp bij),
    fun ρ g h h' e x => ?_⟩
  · simp only [Adjunction.homEquiv_unit, comp_mul, Functor.map_mul]
    exact mul_comp _ _ φ.inv.hom.hom
  · have : κ ≫ schemeRingHomDef_32 ρ h = (Over.map _).map (schemeRingHomDef_32 g h') ≫ κ :=
      Over.OverMorphism.ext ((eq_of_ring_hom_lem_362 _ _).symm.trans ((congrArg aux_sym_251 e).trans (eq_of_ring_hom_lem_362 _ _)))
    simp only [MonoidHom.mk'_apply]
    rw [← Category.assoc κ, this, Category.assoc, adj.homEquiv_naturality_left]
    exact Category.assoc _ _ _

theorem aux_sym_2005 : numberFieldDef_222 := by
  rintro K _ A w ⟨G, _, ⟨φ⟩⟩ g ⟨E, hg⟩ n P hn hP
  simp only [ringHomPrimeNormDef_7, pow_one] at hg
  have hw : w = AuxNs1944.AuxNs5077.aux_decl_50 (E.e.comp (algebraMap K aux_sym_4014)) := by
    ext z
    exact E.above z
  let a : aux_sym_5398 w →+* aux_decl_438 E.e := ((algebraMap K aux_sym_4014).comp (aux_sym_5398 w).subtype).codRestrict _ fun z =>
    (AuxNs1944.AuxNs5077.norm_iff_lem_20 (E.e.comp (algebraMap K aux_sym_4014))).1 (hw ▸ z.2)
  let ρ : aux_decl_438 E.e →+* aux_decl_438 E.e := ((g.1 : aux_sym_4014 →+* aux_sym_4014).comp (aux_decl_438 E.e).subtype).codRestrict _ fun z => by
    simpa using add_mem (aux_lem_19938.2 (hg z z.2).le) z.2
  have hρ : ρ.comp a = a := RingHom.ext fun z => Subtype.ext (g.2 _ z.1.2)
  obtain ⟨j, ⟨inj, aux_sym_625⟩, nat⟩ := ring_hom_alg_hom_eq_of_scheme_lem φ (a := a) rfl
  obtain ⟨x, hx⟩ := aux_sym_625 P.hom
  have e : j (schemeRingHomDef_32 ρ hρ ≫ x / x) = (g • P - P).hom := by
    rw [map_div, nat ρ g.1 hρ (ring_hom_alg_hom_eq_lem_40 g) rfl, hx]
    rfl
  have one := eq_of_local_ring_lem_3 (P := schemeRingHomDef_32 ρ hρ ≫ x / x) (n := n)
    (by_contra fun u => hn ((E.above _).2 (by simpa using local_ring_norm_iff_of_ring_hom_lem.1 u)))
    (inj (by
      rw [map_pow, e, map_one]
      change n • (g • P - P) = 0
      rw [smul_sub, smul_comm, hP, smul_zero, sub_zero]))
    (by
      rw [GrpObj.comp_div, div_eq_one, ← Category.assoc]
      exact congrArg (· ≫ x) (Over.OverMorphism.ext ((eq_of_ring_hom_lem_362 _ _).symm.trans (congrArg aux_sym_251 (RingHom.ext fun z =>
        Ideal.Quotient.eq.2 (local_ring_norm_iff_of_ring_hom_lem.2 (hg z z.2)))))))
  rw [one, map_one] at e
  exact sub_eq_zero.1 e.symm

end AuxNs4304
