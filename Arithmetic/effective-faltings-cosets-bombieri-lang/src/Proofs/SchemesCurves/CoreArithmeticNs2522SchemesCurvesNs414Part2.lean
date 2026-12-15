import Mathlib.Data.Nat.Prime.Factorial
import Proofs.TensorLiouville.AffineTensorLiouvilleNs166

section

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs
namespace CoreArithmeticNs2522

open CategoryTheory AlgebraicGeometry MonObj

variable {O R T : Type} [CommRing O] [CommRing R] [CommRing T] {G : Over (Spec (.of O))}
    {C : Affine.SchemesCurvesStruct256 G.hom}
  {a : O →+* R} {b : O →+* T} {P Q : schemesCurvesDef_806 a ⟶ G} {u v o : C.R →+* R}

variable (C) in
def SchemesCurvesNs414 (P : schemesCurvesDef_806 a ⟶ G) (u : C.R →+* R) : Prop :=
  P.left = Affine.schemesCurvesDef_170 u ≫ C.ι

theorem SchemesCurvesNs414.schemes_curves_eq_lem_36 (h : SchemesCurvesNs414 C P u) : u.comp (algebraMap O C.R) = a :=
  Affine.schemes_curves_exists_lem_180 (by
    rw [Affine.schemes_curves_eq_lem_3210, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P)

theorem SchemesCurvesNs414.convex_measure_mem_lem_14 (h : SchemesCurvesNs414 C P u) (h' : SchemesCurvesNs414 C P v) : u = v :=
  Affine.schemes_curves_eq_lem_3716 C.ι (h.symm.trans h')

theorem SchemesCurvesNs414.eq (h : SchemesCurvesNs414 C P u) (h' : SchemesCurvesNs414 C Q u) : P = Q :=
  Over.OverMorphism.ext (h.trans h'.symm)

theorem SchemesCurvesNs414.map (h : SchemesCurvesNs414 C P u) (ψ : R →+* T) (e : ψ.comp a = b) :
    SchemesCurvesNs414 C (schemesCurvesDef_374 ψ e ≫ P) (ψ.comp u) := by
  change Affine.schemesCurvesDef_170 ψ ≫ P.left = _
  rw [Affine.schemes_curves_eq_lem_3210, Category.assoc]
  exact congrArg _ h

theorem SchemesCurvesNs414.congr (h : SchemesCurvesNs414 C P u) (e : P = Q) : SchemesCurvesNs414 C Q u := e ▸ h

theorem SchemesCurvesNs414.lift {ψ : R →+* T} {e : ψ.comp a = b} {w : C.R →+* T} (h : SchemesCurvesNs414 C
    (schemesCurvesDef_374 ψ e ≫ P) w)
    (artin_galois_eq_of_matrix_lem : Function.Surjective ψ) (nil : ∀ x, ψ x = 0 → x * x = 0) : ∃ u, SchemesCurvesNs414 C P u :=
  Affine.schemes_curves_eq_lem_3568 C.ι _ (by
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap ψ) := by
      rw [range_comap_of_surjective _ _ artin_galois_eq_of_matrix_lem]
      exact fun x hx => (p.2.mem_or_mem (nil x hx ▸ zero_mem _)).elim id id
    exact ⟨Affine.schemesCurvesDef_170 w q, (congrArg (fun f => f q) h.symm :)⟩)

private theorem ideal_eq_lem_82 (e : u.comp (algebraMap O C.R) = a) :
    ∃ P : schemesCurvesDef_806 a ⟶ G, SchemesCurvesNs414 C P u :=
  ⟨Over.homMk (Affine.schemesCurvesDef_170 u ≫ C.ι) (by
    rw [Category.assoc, C.comp, ← Affine.schemes_curves_eq_lem_3210, e]
    rfl), rfl⟩

def idealDef_244 (J : Ideal R) : Subring (Fin 3 → R) where
  carrier := {x | ∀ i, x i - x 1 ∈ J}
  mul_mem' hx hy i := Ideal.mul_sub_mul_mem J (hx i) (hy i)
  one_mem' i := by simp
  add_mem' hx hy i := by simpa only [Pi.add_apply, add_sub_add_comm] using add_mem (hx i) (hy i)
  zero_mem' i := by simp
  neg_mem' hx i := by simpa only [Pi.neg_apply, neg_sub_neg, neg_sub] using neg_mem (hx i)

def idealDef_52 {J : Ideal R} (matrix_eq_zero_lem_168 : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) : idealDef_244 J →+* R where
  toFun x := x.1 0 - x.1 1 + x.1 2
  map_one' := by simp
  map_mul' x y := by
    simp only [Subring.coe_mul, Pi.mul_apply]
    linear_combination -matrix_eq_zero_lem_168 _ (x.2 0) _ (y.2 2) - matrix_eq_zero_lem_168 _ (x.2 2) _ (y.2 0)
  map_zero' := by simp
  map_add' x y := by
    simp only [Subring.coe_add, Pi.add_apply]
    ring

theorem SurjIdealStruct {J : Ideal R} (matrix_eq_zero_lem_168 : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) {u v o : T →+* R}
    (hu : u.comp b = o.comp b)
    (core_arithmetic_eq_lem_15176 : v.comp b = o.comp b) (hu' : ∀ x, u x - o x ∈ J) (hv' : ∀ x, v x - o x ∈ J) :
    ∃ (S : Type) (_ : CommRing S) (π₀ π₁ π₂ σ : S →+* R) (U V : T →+* S), V.comp b = U.comp b ∧
      Function.Surjective π₁ ∧ (∀ x, π₁ x = 0 → x * x = 0) ∧ (∀ x, σ x = π₀ x - π₁ x + π₂ x) ∧
      π₀.comp U = u ∧ π₁.comp U = o ∧ π₂.comp U = o ∧ π₀.comp V = o ∧ π₁.comp V = o ∧
        π₂.comp V = v := by
  let π : Fin 3 → idealDef_244 J →+* R :=
    fun i => (Pi.evalRingHom (fun _ => R) i).comp (idealDef_244 J).subtype
  refine ⟨idealDef_244 J, inferInstance, π 0, π 1, π 2, idealDef_52 matrix_eq_zero_lem_168,
    (RingHom.pi ![u, o, o]).codRestrict _ fun x i => by fin_cases i <;> simp [hu' x],
    (RingHom.pi ![o, o, v]).codRestrict _ fun x i => by fin_cases i <;> simp [hv' x],
    RingHom.ext fun x => Subtype.ext (funext fun i => ?_), fun x => ⟨⟨fun _ => x, fun i => by
      simp⟩, rfl⟩,
    fun x hx => ?_, fun _ => rfl, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl,
      RingHom.ext fun _ => rfl,
    RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl⟩
  · fin_cases i
    exacts [(RingHom.congr_fun hu x).symm, rfl, RingHom.congr_fun core_arithmetic_eq_lem_15176 x]
  · have m := fun i => x.2 i
    simp only [show x.1 1 = 0 from hx, sub_zero] at m
    exact Subtype.ext (funext fun i => matrix_eq_zero_lem_168 _ (m i) _ (m i))

variable [GrpObj G]

theorem SchemesCurvesNs414.mul {J : Ideal R} (matrix_eq_zero_lem_168 : ∀ x ∈ J, ∀ y ∈ J,
    x * y = 0) (ho : SchemesCurvesNs414 C (1 : schemesCurvesDef_806 a ⟶ G) o)
    (hu : SchemesCurvesNs414 C P u) (core_arithmetic_eq_lem_15176 : SchemesCurvesNs414 C Q v) (hu' : ∀ x, u x - o x ∈ J) (hv' : ∀ x,
      v x - o x ∈ J) :
    ∃ w, SchemesCurvesNs414 C (P * Q) w ∧ ∀ x, w x = u x - o x + v x := by
  obtain ⟨S, _, π₀, π₁, π₂, σ, U, V, k, artin_galois_eq_of_matrix_lem, nil, hσ, u₀, u₁, tensorLiouvilleDef_56, v₀, v₁, v₂⟩ := SurjIdealStruct matrix_eq_zero_lem_168
    (hu.schemes_curves_eq_lem_36.trans ho.schemes_curves_eq_lem_36.symm)
      (core_arithmetic_eq_lem_15176.schemes_curves_eq_lem_36.trans ho.schemes_curves_eq_lem_36.symm) hu' hv'
  obtain ⟨P', hP⟩ := ideal_eq_lem_82 (u := U) rfl
  obtain ⟨Q', hQ⟩ := ideal_eq_lem_82 k
  have e : ∀ (ψ : S →+* R) {P Q : schemesCurvesDef_806 a ⟶ G} {u v}, SchemesCurvesNs414 C P u →
    SchemesCurvesNs414 C Q v →
      ψ.comp U = u → ψ.comp V = v → ∃ s, schemesCurvesDef_374 ψ s ≫ (P' * Q') = P * Q := by
    rintro ψ P Q _ _ hu core_arithmetic_eq_lem_15176 rfl rfl
    exact ⟨hu.schemes_curves_eq_lem_36, by rw [comp_mul, (hP.map ψ _).eq hu, (hQ.map ψ _).eq core_arithmetic_eq_lem_15176]⟩
  obtain ⟨s₀, e₀⟩ := e π₀ hu ho u₀ v₀
  obtain ⟨s₁, e₁⟩ := e π₁ ho ho u₁ v₁
  obtain ⟨s₂, e₂⟩ := e π₂ ho core_arithmetic_eq_lem_15176 tensorLiouvilleDef_56 v₂
  simp only [RingHom.ext_iff, RingHom.comp_apply] at u₀ u₁ tensorLiouvilleDef_56 v₀ v₁ v₂
  obtain ⟨s₃, e₃⟩ := e σ hu core_arithmetic_eq_lem_15176 (RingHom.ext fun x => by simp [*]) (RingHom.ext fun x => by simp [*])
  rw [_root_.mul_one] at e₀ e₁
  rw [_root_.one_mul] at e₂
  obtain ⟨W, hW⟩ := (ho.congr e₁.symm).lift artin_galois_eq_of_matrix_lem nil
  refine ⟨_, (hW.map _ s₃).congr e₃, fun x => ?_⟩
  rw [hu.convex_measure_mem_lem_14 ((hW.map _ s₀).congr e₀), ho.convex_measure_mem_lem_14 ((hW.map _ s₁).congr e₁),
    core_arithmetic_eq_lem_15176.convex_measure_mem_lem_14 ((hW.map _ s₂).congr e₂)]
  exact hσ _

theorem SchemesCurvesNs414.pow {J : Ideal R} (matrix_eq_zero_lem_168 : ∀ x ∈ J, ∀ y ∈ J,
    x * y = 0) (ho : SchemesCurvesNs414 C (1 : schemesCurvesDef_806 a ⟶ G) o)
    (hu : SchemesCurvesNs414 C P u) (hu' : ∀ x, u x - o x ∈ J) (n : ℕ) :
    ∃ w, SchemesCurvesNs414 C (P ^ n) w ∧ ∀ x, w x - o x = n * (u x - o x) := by
  induction n with
  | zero => exact ⟨o, pow_zero P ▸ ho, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, hw'⟩ := ih
    obtain ⟨w', k, k'⟩ := ho.mul matrix_eq_zero_lem_168 hw hu (fun x => hw' x ▸ J.mul_mem_left _ (hu' x)) hu'
    exact ⟨w', pow_succ P n ▸ k, fun x => by rw [k', hw']; push_cast; ring⟩

theorem schemes_curves_eq_lem_904 [IsProper G.hom] [IsLocalRing R] {n : ℕ} (hn : IsUnit (n : R))
    (hP : P ^ n = 1)
    (red : schemesCurvesDef_374 (IsLocalRing.residue R) rfl ≫ P = 1) : P = 1 := by
  obtain ⟨_, -, C, hC⟩ := Affine.SchemesCurvesStruct286 G.hom
  obtain ⟨j, hj⟩ := hC ((1 : schemesCurvesDef_806 a ⟶ G).left (IsLocalRing.closedPoint R))
  obtain ⟨o, ho⟩ : ∃ o, SchemesCurvesNs414 (C j) (1 : schemesCurvesDef_806 a ⟶ G) o :=
    Affine.schemes_curves_eq_lem_2188 _ _ hj
  have ho' := ho.map (IsLocalRing.residue R) rfl
  rw [comp_one, ← red] at ho'
  obtain ⟨u, hu⟩ : ∃ u, SchemesCurvesNs414 (C j) P u :=
    Affine.schemes_curves_eq_lem_2188 _ _ (by
    rw [← IsLocalRing.comap_closedPoint (IsLocalRing.residue R)]
    exact ⟨_, (congrArg (fun f => f (IsLocalRing.closedPoint _)) ho'.symm :)⟩)
  let I := Ideal.span (Set.range fun l => u ((C j).x l) - o ((C j).x l))
  have mem : ∀ x, u x - o x ∈ I := fun x => by
    induction (C j).gen.ge (Algebra.mem_top (x := x)) using Algebra.adjoin_induction with
    | mem x hx => exact hx.elim fun l e => e ▸ Ideal.subset_span ⟨l, rfl⟩
    | algebraMap r =>
      exact Ideal.Quotient.eq.1
        (congrArg _ (RingHom.congr_fun (hu.schemes_curves_eq_lem_36.trans ho.schemes_curves_eq_lem_36.symm) r))
    | add x y _ _ hx hy => simpa only [map_add, add_sub_add_comm] using add_mem hx hy
    | mul x y _ _ hx hy => simpa only [map_mul] using Ideal.mul_sub_mul_mem I hx hy
  let π := Ideal.Quotient.mk (I * I)
  have h₁ := ho.map π rfl
  rw [comp_one] at h₁
  obtain ⟨w, hw, hw'⟩ := h₁.pow (J := I.map π) (fun x hx y hy => by
    simpa [← Ideal.map_mul, π] using Ideal.mul_mem_mul hx hy) (hu.map π rfl)
    (fun x => (map_sub π _ _).symm ▸ Ideal.mem_map_of_mem π (mem x)) n
  rw [← comp_pow, hP, comp_one] at hw
  have bot : I = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I I
    (Submodule.fg_span (Set.finite_range _)) (Ideal.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      have := hw' ((C j).x l)
      rw [hw.convex_measure_mem_lem_14 h₁, sub_self, ← map_natCast π, eq_comm, (hn.map π).mul_right_eq_zero,
        sub_eq_zero] at this
      exact Ideal.Quotient.eq.1 this)) (Ideal.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
      exact Ideal.Quotient.eq.1 (RingHom.congr_fun ((hu.map _ rfl).convex_measure_mem_lem_14 ho') _)))
  exact hu.eq ((RingHom.ext fun x => sub_eq_zero.1 ((bot ▸ mem x :) : _ ∈ (⊥ : Ideal R)) : u = o) ▸
    ho)

end CoreArithmeticNs2522

end

section

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.PolynomialRingsNs24
namespace CoreArithmeticNs2522

open CategoryTheory AlgebraicGeometry MonObj Obj

variable {K : schemesCurvesDef_174} [NumberField K]

noncomputable abbrev localRing (w : primeSpectrumDef_50 K) : ValuationSubring K :=
  (w.valuation K).valuationSubring

def IsAbelianHeightsExistsPred154 (A : SchemesCurvesStruct128 K) (w : primeSpectrumDef_50 K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (localRing w)))), IsProper G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (schemesCurvesDef_142 (localRing w).subtype)).mapGrp.obj G)

def IsPrimeEqPred128 : Prop :=
  ∀ (K : schemesCurvesDef_174) [NumberField K] (A : SchemesCurvesStruct128 K) (w : primeSpectrumDef_50 K),
  IsAbelianHeightsExistsPred154 A w → IsSchemesCurvesPropPred20 A w

noncomputable def valPrimeDef {p : ℕ} [Fact p.Prime] (e : ArtinGaloisStruct462 →+* PadicAlgCl p) :
    ValuationSubring ArtinGaloisStruct462 :=
  ((NormedField.valuation (K := PadicAlgCl p)).comap e).valuationSubring

theorem ideal_prime_norm_iff_lem {p : ℕ} [Fact p.Prime] {e : ArtinGaloisStruct462 →+* PadicAlgCl p} {z : ArtinGaloisStruct462} :
    z ∈ valPrimeDef e ↔ ‖e z‖ ≤ 1 := Iff.rfl

private theorem ideal_norm_iff_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {e : ArtinGaloisStruct462 →+* PadicAlgCl p}
    {z : valPrimeDef e} :
    z ∈ IsLocalRing.maximalIdeal (valPrimeDef e) ↔ ‖e z‖ < 1 :=
  Valuation.mem_maximalIdeal_iff _ _

omit [NumberField K] in
theorem bij_eq_lem_16 {O : ValuationSubring K} {A : SchemesCurvesStruct128 K}
    {G : Grp (Over (Spec (.of O)))} [IsProper G.X.hom]
    (φ : Grp.mk A.X ≅ (Over.pullback (schemesCurvesDef_142 O.subtype)).mapGrp.obj G)
      {R : ValuationSubring ArtinGaloisStruct462} {a : O →+* R}
    (ha : R.subtype.comp a = (algebraMap K ArtinGaloisStruct462).comp O.subtype) :
    ∃ j : (schemesCurvesDef_806 a ⟶ G.X) →* (schemesCurvesDef_806 (algebraMap K ArtinGaloisStruct462) ⟶ A.X), Function.Bijective j ∧
      ∀ (ρ : R →+* R) (g : ArtinGaloisStruct462 →+* ArtinGaloisStruct462) h h', R.subtype.comp ρ = g.comp R.subtype →
        ∀ x, j (schemesCurvesDef_374 ρ h ≫ x) = schemesCurvesDef_374 g h' ≫ j x := by
  let adj := Over.mapPullbackAdj (schemesCurvesDef_142 O.subtype)
  let κ : (Over.map (schemesCurvesDef_142 O.subtype)).obj (schemesCurvesDef_806 (algebraMap K ArtinGaloisStruct462)) ⟶ schemesCurvesDef_806
    a :=
    Over.homMk (schemesCurvesDef_142 R.subtype) ((Affine.schemes_curves_eq_lem_3210 _ _).symm.trans
      ((congrArg Affine.schemesCurvesDef_170 ha).trans (Affine.schemes_curves_eq_lem_3210 _ _)))
  have : IsDominant (schemesCurvesDef_142 R.subtype) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
    (((RingHom.injective_iff_ker_eq_bot _).1 R.subtype_injective).le.trans bot_le)⟩
  have bij : Function.Bijective fun x : schemesCurvesDef_806 a ⟶ G.X => κ ≫ x := by
    refine ⟨fun x y e => ?_, fun P => ?_⟩
    · exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated (X := Spec (.of R)) G.X.hom
        ((Over.w x).trans (Over.w y).symm) (schemesCurvesDef_142 R.subtype) (congrArg (·.left) e))
    · have w : P.left ≫ G.X.hom = Affine.schemesCurvesDef_170 (R.subtype.comp a) :=
        (Over.w P).trans ((Over.w κ).symm.trans (Affine.schemes_curves_eq_lem_3210 _ _).symm)
      obtain ⟨Q, hQ⟩ := Affine.schemes_curves_eq_lem_3236 G.X.hom R a P.left w
      obtain ⟨a', ha'⟩ := Affine.schemes_curves_eq_lem_3038 (Q ≫ G.X.hom)
      have w' : Affine.schemesCurvesDef_170 (R.subtype.comp a') = Affine.schemesCurvesDef_170 (R.subtype.comp a) := by
        rw [← w, hQ, Affine.schemes_curves_eq_lem_3210, ← ha']
        exact (Category.assoc _ _ _).symm
      obtain rfl : a' = a :=
        RingHom.ext fun z =>
        R.subtype_injective (RingHom.congr_fun (Affine.schemes_curves_exists_lem_180 w') z)
      exact ⟨Over.homMk Q ha', Over.OverMorphism.ext hQ.symm⟩
  refine ⟨MonoidHom.mk' (fun x => adj.homEquiv _ _ (κ ≫ x) ≫ φ.inv.hom.hom) fun x y => ?_,
    ((Grp.forget _).mapIso φ).symm.homToEquiv.bijective.comp
      ((adj.homEquiv _ _).bijective.comp bij),
    fun ρ g h h' e x => ?_⟩
  · simp only [Adjunction.homEquiv_unit, comp_mul, Functor.map_mul]
    exact mul_comp _ _ φ.inv.hom.hom
  · have : κ ≫ schemesCurvesDef_374 ρ h = (Over.map _).map (schemesCurvesDef_374 g h') ≫ κ :=
      Over.OverMorphism.ext ((Affine.schemes_curves_eq_lem_3210 _ _).symm.trans
        ((congrArg Affine.schemesCurvesDef_170 e).trans (Affine.schemes_curves_eq_lem_3210 _ _)))
    simp only [MonoidHom.mk'_apply]
    rw [← Category.assoc κ, this, Category.assoc, adj.homEquiv_naturality_left]
    exact Category.assoc _ _ _

theorem schemes_curves_eq_lem_654 : IsPrimeEqPred128 := by
  rintro K _ A w ⟨G, _, ⟨φ⟩⟩ g ⟨E, hg⟩ n P hn hP
  simp only [IsPrimePropPred28, pow_one] at hg
  have hw : w = Place.primeSpectrumIdealDef_10 (E.e.comp (algebraMap K ArtinGaloisStruct462)) := by
    ext z
    exact E.above z
  let a : localRing w →+* valPrimeDef E.e :=
    ((algebraMap K ArtinGaloisStruct462).comp (localRing w).subtype).codRestrict _ fun z =>
    (Place.val_norm_iff_lem_10 (E.e.comp (algebraMap K ArtinGaloisStruct462))).1 (hw ▸ z.2)
  let ρ : valPrimeDef E.e →+* valPrimeDef E.e :=
    ((g.1 : ArtinGaloisStruct462 →+* ArtinGaloisStruct462).comp (valPrimeDef E.e).subtype).codRestrict _ fun z => by
    simpa using add_mem (ideal_prime_norm_iff_lem.2 (hg z z.2).le) z.2
  have hρ : ρ.comp a = a := RingHom.ext fun z => Subtype.ext (g.2 _ z.1.2)
  obtain ⟨j, ⟨inj, artin_galois_eq_of_matrix_lem⟩, nat⟩ := bij_eq_lem_16 φ (a := a) rfl
  obtain ⟨x, hx⟩ := artin_galois_eq_of_matrix_lem P.schemesCurvesDef_356
  have e : j (schemesCurvesDef_374 ρ hρ ≫ x / x) = (g • P - P).schemesCurvesDef_356 := by
    rw [map_div, nat ρ g.1 hρ (schemes_curves_eq_lem_46 g) rfl, hx]
    rfl
  have one := schemes_curves_eq_lem_904 (P := schemesCurvesDef_374 ρ hρ ≫ x / x) (n := n)
    (by_contra fun u => hn ((E.above _).2 (by simpa using ideal_norm_iff_of_prime_lem_2.1 u)))
    (inj (by
      rw [map_pow, e, map_one]
      change n • (g • P - P) = 0
      rw [smul_sub, smul_comm, hP, smul_zero, sub_zero]))
    (by
      rw [GrpObj.comp_div, div_eq_one, ← Category.assoc]
      exact congrArg (· ≫ x) (Over.OverMorphism.ext ((Affine.schemes_curves_eq_lem_3210 _ _).symm.trans
        (congrArg Affine.schemesCurvesDef_170 (RingHom.ext fun z =>
        Ideal.Quotient.eq.2 (ideal_norm_iff_of_prime_lem_2.2 (hg z z.2)))))))
  rw [one, map_one] at e
  exact sub_eq_zero.1 e.symm

end CoreArithmeticNs2522

end

section

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.PolynomialRingsNs24
namespace CoreArithmeticNs2522

open NumberField

def IsCoreArithmeticIffPred34 : Prop := ∀ (K : schemesCurvesDef_174) [NumberField K] (X : SchemesCurvesStruct128 K),
  (∃ n, ∀ (w : primeSpectrumDef_50 K) (E : IsWittSubspaceExistsPred246 w), n < E.p → IsSchemesCurvesPropPred20 X w) ∧
    ∃ S : Finset (primeSpectrumDef_50 K), ∀ w ∉ S, IsSchemesCurvesPropPred20 X w

theorem val_iff_lem_74 {K : schemesCurvesDef_174} {w : primeSpectrumDef_50 K} (E : IsWittSubspaceExistsPred246 w) (n : ℕ) :
    IsIdealMemPred10 w n ↔ E.p ∣ n := by
  rw [IsIdealMemPred10, E.above, show ((((n : ℤ) : 𝓞 K) : K) : ArtinGaloisStruct462) = (n : ℤ) from map_intCast
    (algebraMap (𝓞 K) ArtinGaloisStruct462) n,
    map_intCast, Place.norm_le_lem_1110, Padic.norm_intCast_lt_one_iff,
      Int.natCast_dvd_natCast]

theorem core_arithmetic_eq_lem_4054 : IsCoreArithmeticIffPred34 := by
  intro K _ X
  obtain ⟨m, hm⟩ := Affine.tensor_liouville_eq_lem_880 K ⟨X.X, X.grp, X.proper, X.integral⟩
  have key : ∀ w : primeSpectrumDef_50 K, ¬ IsIdealMemPred10 w m.factorial → IsSchemesCurvesPropPred20 X w :=
    fun w hw g ⟨E, hg⟩ n P hn hP =>
    SchemesCurvesGaloisNs2.ext (hm E.p E.e (not_le.1 fun le =>
      hw ((val_iff_lem_74 E _).2 (Nat.dvd_factorial E.prime.1.pos le))) n
      (E.prime.1.coprime_iff_not_dvd.2 (mt (val_iff_lem_74 E n).2 hn)).symm g.1
      (by rintro _ ⟨z, rfl⟩; exact g.2 z z.2) hg P.schemesCurvesDef_356 hP)
  have fin := Ideal.finite_factors (I := Ideal.span {((m.factorial : ℤ) : 𝓞 K)}) (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast m.factorial_ne_zero)
  exact ⟨⟨m, fun w E lt => key w fun d => (E.prime.1.dvd_factorial.1 ((val_iff_lem_74 E _).1 d)).not_gt lt⟩,
    fin.toFinset, fun w hw => key w fun d => hw (fin.mem_toFinset.2 (Ideal.dvd_span_singleton.2 d))⟩

end CoreArithmeticNs2522

end
