import Mathlib.Data.Nat.Prime.Factorial
import Proofs.NumberField.NumberFieldLocalRingRingHom2

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326
namespace AuxNs4304

open CategoryTheory AlgebraicGeometry MonObj

variable {O R T : Type} [CommRing O] [CommRing R] [CommRing T] {G : Over (Spec (.of O))}
    {C : Affine.SchemeAlgHomStruct G.hom}
  {a : O →+* R} {b : O →+* T} {P Q : schemeRingHomDef_29 a ⟶ G} {u v o : C.R →+* R}

variable (C) in
def AuxNs2941 (P : schemeRingHomDef_29 a ⟶ G) (u : C.R →+* R) : Prop :=
  P.left = Affine.schemeRingHomDef_7 u ≫ C.ι

theorem AuxNs2941.alg_hom_eq_lem_9 (h : AuxNs2941 C P u) : u.comp (algebraMap O C.R) = a :=
  Affine.eq_of_ring_hom_lem_250 (by
    rw [Affine.eq_of_ring_hom_lem_353, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P)

theorem AuxNs2941.aux_lem_392 (h : AuxNs2941 C P u) (h' : AuxNs2941 C P v) : u = v :=
  Affine.eq_of_ring_hom_lem_413 C.ι (h.symm.trans h')

theorem AuxNs2941.eq (h : AuxNs2941 C P u) (h' : AuxNs2941 C Q u) : P = Q :=
  Over.OverMorphism.ext (h.trans h'.symm)

theorem AuxNs2941.map (h : AuxNs2941 C P u) (ψ : R →+* T) (e : ψ.comp a = b) :
    AuxNs2941 C (schemeRingHomDef_12 ψ e ≫ P) (ψ.comp u) := by
  change Affine.schemeRingHomDef_7 ψ ≫ P.left = _
  rw [Affine.eq_of_ring_hom_lem_353, Category.assoc]
  exact congrArg _ h

theorem AuxNs2941.congr (h : AuxNs2941 C P u) (e : P = Q) : AuxNs2941 C Q u := e ▸ h

theorem AuxNs2941.lift {ψ : R →+* T} {e : ψ.comp a = b} {w : C.R →+* T} (h : AuxNs2941 C
    (schemeRingHomDef_12 ψ e ≫ P) w)
    (aux_sym_625 : Function.Surjective ψ) (nil : ∀ x, ψ x = 0 → x * x = 0) : ∃ u, AuxNs2941 C P u :=
  Affine.ring_hom_eq_of_scheme_lem_10 C.ι _ (by
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap ψ) := by
      rw [range_comap_of_surjective _ _ aux_sym_625]
      exact fun x hx => (p.2.mem_or_mem (nil x hx ▸ zero_mem _)).elim id id
    exact ⟨Affine.schemeRingHomDef_7 w q, (congrArg (fun f => f q) h.symm :)⟩)

private theorem exists_of_alg_hom_lem_2 (e : u.comp (algebraMap O C.R) = a) :
    ∃ P : schemeRingHomDef_29 a ⟶ G, AuxNs2941 C P u :=
  ⟨Over.homMk (Affine.schemeRingHomDef_7 u ≫ C.ι) (by
    rw [Category.assoc, C.comp, ← Affine.eq_of_ring_hom_lem_353, e]
    rfl), rfl⟩

def idealSubringDef_4 (J : Ideal R) : Subring (Fin 3 → R) where
  carrier := {x | ∀ i, x i - x 1 ∈ J}
  mul_mem' hx hy i := Ideal.mul_sub_mul_mem J (hx i) (hy i)
  one_mem' i := by simp
  add_mem' hx hy i := by simpa only [Pi.add_apply, add_sub_add_comm] using add_mem (hx i) (hy i)
  zero_mem' i := by simp
  neg_mem' hx i := by simpa only [Pi.neg_apply, neg_sub_neg, neg_sub] using neg_mem (hx i)

def idealRingHomSubringDef_2 {J : Ideal R} (aux_sym_5952 : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) : idealSubringDef_4 J →+* R where
  toFun x := x.1 0 - x.1 1 + x.1 2
  map_one' := by simp
  map_mul' x y := by
    simp only [Subring.coe_mul, Pi.mul_apply]
    linear_combination -aux_sym_5952 _ (x.2 0) _ (y.2 2) - aux_sym_5952 _ (x.2 2) _ (y.2 0)
  map_zero' := by simp
  map_add' x y := by
    simp only [Subring.coe_add, Pi.add_apply]
    ring

theorem ring_hom_eq_zero_of_ideal_lem {J : Ideal R} (aux_sym_5952 : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) {u v o : T →+* R}
    (hu : u.comp b = o.comp b)
    (aux_sym_6589 : v.comp b = o.comp b) (hu' : ∀ x, u x - o x ∈ J) (hv' : ∀ x, v x - o x ∈ J) :
    ∃ (S : Type) (_ : CommRing S) (π₀ π₁ π₂ σ : S →+* R) (U V : T →+* S), V.comp b = U.comp b ∧
      Function.Surjective π₁ ∧ (∀ x, π₁ x = 0 → x * x = 0) ∧ (∀ x, σ x = π₀ x - π₁ x + π₂ x) ∧
      π₀.comp U = u ∧ π₁.comp U = o ∧ π₂.comp U = o ∧ π₀.comp V = o ∧ π₁.comp V = o ∧
        π₂.comp V = v := by
  let π : Fin 3 → idealSubringDef_4 J →+* R :=
    fun i => (Pi.evalRingHom (fun _ => R) i).comp (idealSubringDef_4 J).subtype
  refine ⟨idealSubringDef_4 J, inferInstance, π 0, π 1, π 2, idealRingHomSubringDef_2 aux_sym_5952,
    (RingHom.pi ![u, o, o]).codRestrict _ fun x i => by fin_cases i <;> simp [hu' x],
    (RingHom.pi ![o, o, v]).codRestrict _ fun x i => by fin_cases i <;> simp [hv' x],
    RingHom.ext fun x => Subtype.ext (funext fun i => ?_), fun x => ⟨⟨fun _ => x, fun i => by
      simp⟩, rfl⟩,
    fun x hx => ?_, fun _ => rfl, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl,
      RingHom.ext fun _ => rfl,
    RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl⟩
  · fin_cases i
    exacts [(RingHom.congr_fun hu x).symm, rfl, RingHom.congr_fun aux_sym_6589 x]
  · have m := fun i => x.2 i
    simp only [show x.1 1 = 0 from hx, sub_zero] at m
    exact Subtype.ext (funext fun i => aux_sym_5952 _ (m i) _ (m i))

variable [GrpObj G]

theorem AuxNs2941.mul {J : Ideal R} (aux_sym_5952 : ∀ x ∈ J, ∀ y ∈ J,
    x * y = 0) (ho : AuxNs2941 C (1 : schemeRingHomDef_29 a ⟶ G) o)
    (hu : AuxNs2941 C P u) (aux_sym_6589 : AuxNs2941 C Q v) (hu' : ∀ x, u x - o x ∈ J) (hv' : ∀ x,
      v x - o x ∈ J) :
    ∃ w, AuxNs2941 C (P * Q) w ∧ ∀ x, w x = u x - o x + v x := by
  obtain ⟨S, _, π₀, π₁, π₂, σ, U, V, k, aux_sym_625, nil, hσ, u₀, u₁, aux_sym_2424, v₀, v₁, v₂⟩ := ring_hom_eq_zero_of_ideal_lem aux_sym_5952
    (hu.alg_hom_eq_lem_9.trans ho.alg_hom_eq_lem_9.symm)
      (aux_sym_6589.alg_hom_eq_lem_9.trans ho.alg_hom_eq_lem_9.symm) hu' hv'
  obtain ⟨P', hP⟩ := exists_of_alg_hom_lem_2 (u := U) rfl
  obtain ⟨Q', hQ⟩ := exists_of_alg_hom_lem_2 k
  have e : ∀ (ψ : S →+* R) {P Q : schemeRingHomDef_29 a ⟶ G} {u v}, AuxNs2941 C P u →
    AuxNs2941 C Q v →
      ψ.comp U = u → ψ.comp V = v → ∃ s, schemeRingHomDef_12 ψ s ≫ (P' * Q') = P * Q := by
    rintro ψ P Q _ _ hu aux_sym_6589 rfl rfl
    exact ⟨hu.alg_hom_eq_lem_9, by rw [comp_mul, (hP.map ψ _).eq hu, (hQ.map ψ _).eq aux_sym_6589]⟩
  obtain ⟨s₀, e₀⟩ := e π₀ hu ho u₀ v₀
  obtain ⟨s₁, e₁⟩ := e π₁ ho ho u₁ v₁
  obtain ⟨s₂, e₂⟩ := e π₂ ho aux_sym_6589 aux_sym_2424 v₂
  simp only [RingHom.ext_iff, RingHom.comp_apply] at u₀ u₁ aux_sym_2424 v₀ v₁ v₂
  obtain ⟨s₃, e₃⟩ := e σ hu aux_sym_6589 (RingHom.ext fun x => by simp [*]) (RingHom.ext fun x => by simp [*])
  rw [_root_.mul_one] at e₀ e₁
  rw [_root_.one_mul] at e₂
  obtain ⟨W, hW⟩ := (ho.congr e₁.symm).lift aux_sym_625 nil
  refine ⟨_, (hW.map _ s₃).congr e₃, fun x => ?_⟩
  rw [hu.aux_lem_392 ((hW.map _ s₀).congr e₀), ho.aux_lem_392 ((hW.map _ s₁).congr e₁),
    aux_sym_6589.aux_lem_392 ((hW.map _ s₂).congr e₂)]
  exact hσ _

theorem AuxNs2941.pow {J : Ideal R} (aux_sym_5952 : ∀ x ∈ J, ∀ y ∈ J,
    x * y = 0) (ho : AuxNs2941 C (1 : schemeRingHomDef_29 a ⟶ G) o)
    (hu : AuxNs2941 C P u) (hu' : ∀ x, u x - o x ∈ J) (n : ℕ) :
    ∃ w, AuxNs2941 C (P ^ n) w ∧ ∀ x, w x - o x = n * (u x - o x) := by
  induction n with
  | zero => exact ⟨o, pow_zero P ▸ ho, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, hw'⟩ := ih
    obtain ⟨w', k, k'⟩ := ho.mul aux_sym_5952 hw hu (fun x => hw' x ▸ J.mul_mem_left _ (hu' x)) hu'
    exact ⟨w', pow_succ P n ▸ k, fun x => by rw [k', hw']; push_cast; ring⟩

theorem eq_of_local_ring_lem_3 [IsProper G.hom] [IsLocalRing R] {n : ℕ} (hn : IsUnit (n : R))
    (hP : P ^ n = 1)
    (red : schemeRingHomDef_12 (IsLocalRing.residue R) rfl ≫ P = 1) : P = 1 := by
  obtain ⟨_, -, C, hC⟩ := Affine.mem_of_scheme_lem_35 G.hom
  obtain ⟨j, hj⟩ := hC ((1 : schemeRingHomDef_29 a ⟶ G).left (IsLocalRing.closedPoint R))
  obtain ⟨o, ho⟩ : ∃ o, AuxNs2941 (C j) (1 : schemeRingHomDef_29 a ⟶ G) o :=
    Affine.ring_hom_eq_of_scheme_local_ring_lem _ _ hj
  have ho' := ho.map (IsLocalRing.residue R) rfl
  rw [comp_one, ← red] at ho'
  obtain ⟨u, hu⟩ : ∃ u, AuxNs2941 (C j) P u :=
    Affine.ring_hom_eq_of_scheme_local_ring_lem _ _ (by
    rw [← IsLocalRing.comap_closedPoint (IsLocalRing.residue R)]
    exact ⟨_, (congrArg (fun f => f (IsLocalRing.closedPoint _)) ho'.symm :)⟩)
  let I := Ideal.span (Set.range fun l => u ((C j).x l) - o ((C j).x l))
  have mem : ∀ x, u x - o x ∈ I := fun x => by
    induction (C j).gen.ge (Algebra.mem_top (x := x)) using Algebra.adjoin_induction with
    | mem x hx => exact hx.elim fun l e => e ▸ Ideal.subset_span ⟨l, rfl⟩
    | algebraMap r =>
      exact Ideal.Quotient.eq.1
        (congrArg _ (RingHom.congr_fun (hu.alg_hom_eq_lem_9.trans ho.alg_hom_eq_lem_9.symm) r))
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
      rw [hw.aux_lem_392 h₁, sub_self, ← map_natCast π, eq_comm, (hn.map π).mul_right_eq_zero,
        sub_eq_zero] at this
      exact Ideal.Quotient.eq.1 this)) (Ideal.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
      exact Ideal.Quotient.eq.1 (RingHom.congr_fun ((hu.map _ rfl).aux_lem_392 ho') _)))
  exact hu.eq ((RingHom.ext fun x => sub_eq_zero.1 ((bot ▸ mem x :) : _ ∈ (⊥ : Ideal R)) : u = o) ▸
    ho)

end AuxNs4304

end

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs92
namespace AuxNs4304

open CategoryTheory AlgebraicGeometry MonObj Obj

variable {K : intermediateFieldDef_13} [NumberField K]

noncomputable abbrev aux_sym_5398 (w : auxDef_10727 K) : ValuationSubring K :=
  (w.valuation K).valuationSubring

def auxDef_7796 (A : SchemeStruct7 K) (w : auxDef_10727 K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (aux_sym_5398 w)))), IsProper G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (schemeRingHomDef_6 (aux_sym_5398 w).subtype)).mapGrp.obj G)

def numberFieldDef_222 : Prop :=
  ∀ (K : intermediateFieldDef_13) [NumberField K] (A : SchemeStruct7 K) (w : auxDef_10727 K),
  auxDef_7796 A w → auxDef_2373 A w

noncomputable def aux_decl_438 {p : ℕ} [Fact p.Prime] (e : aux_sym_7787 →+* PadicAlgCl p) :
    ValuationSubring aux_sym_7787 :=
  ((NormedField.valuation (K := PadicAlgCl p)).comap e).valuationSubring

theorem aux_lem_19938 {p : ℕ} [Fact p.Prime] {e : aux_sym_7787 →+* PadicAlgCl p} {z : aux_sym_7787} :
    z ∈ aux_decl_438 e ↔ ‖e z‖ ≤ 1 := Iff.rfl

private theorem local_ring_norm_iff_of_ring_hom_lem {p : ℕ} [Fact p.Prime] {e : aux_sym_7787 →+* PadicAlgCl p}
    {z : aux_decl_438 e} :
    z ∈ IsLocalRing.maximalIdeal (aux_decl_438 e) ↔ ‖e z‖ < 1 :=
  Valuation.mem_maximalIdeal_iff _ _

omit [NumberField K] in
theorem ring_hom_alg_hom_eq_of_scheme_lem {O : ValuationSubring K} {A : SchemeStruct7 K}
    {G : Grp (Over (Spec (.of O)))} [IsProper G.X.hom]
    (φ : Grp.mk A.X ≅ (Over.pullback (schemeRingHomDef_6 O.subtype)).mapGrp.obj G)
      {R : ValuationSubring aux_sym_7787} {a : O →+* R}
    (ha : R.subtype.comp a = (algebraMap K aux_sym_7787).comp O.subtype) :
    ∃ j : (schemeRingHomDef_29 a ⟶ G.X) →* (schemeRingHomDef_29 (algebraMap K aux_sym_7787) ⟶ A.X), Function.Bijective j ∧
      ∀ (ρ : R →+* R) (g : aux_sym_7787 →+* aux_sym_7787) h h', R.subtype.comp ρ = g.comp R.subtype →
        ∀ x, j (schemeRingHomDef_12 ρ h ≫ x) = schemeRingHomDef_12 g h' ≫ j x := by
  let adj := Over.mapPullbackAdj (schemeRingHomDef_6 O.subtype)
  let κ : (Over.map (schemeRingHomDef_6 O.subtype)).obj (schemeRingHomDef_29 (algebraMap K aux_sym_7787)) ⟶ schemeRingHomDef_29
    a :=
    Over.homMk (schemeRingHomDef_6 R.subtype) ((Affine.eq_of_ring_hom_lem_353 _ _).symm.trans
      ((congrArg Affine.schemeRingHomDef_7 ha).trans (Affine.eq_of_ring_hom_lem_353 _ _)))
  have : IsDominant (schemeRingHomDef_6 R.subtype) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
    (((RingHom.injective_iff_ker_eq_bot _).1 R.subtype_injective).le.trans bot_le)⟩
  have bij : Function.Bijective fun x : schemeRingHomDef_29 a ⟶ G.X => κ ≫ x := by
    refine ⟨fun x y e => ?_, fun P => ?_⟩
    · exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated (X := Spec (.of R)) G.X.hom
        ((Over.w x).trans (Over.w y).symm) (schemeRingHomDef_6 R.subtype) (congrArg (·.left) e))
    · have w : P.left ≫ G.X.hom = Affine.schemeRingHomDef_7 (R.subtype.comp a) :=
        (Over.w P).trans ((Over.w κ).symm.trans (Affine.eq_of_ring_hom_lem_353 _ _).symm)
      obtain ⟨Q, hQ⟩ := Affine.scheme_eq_of_ring_hom_lem_11 G.X.hom R a P.left w
      obtain ⟨a', ha'⟩ := Affine.ring_hom_eq_of_scheme_lem_8 (Q ≫ G.X.hom)
      have w' : Affine.schemeRingHomDef_7 (R.subtype.comp a') = Affine.schemeRingHomDef_7 (R.subtype.comp a) := by
        rw [← w, hQ, Affine.eq_of_ring_hom_lem_353, ← ha']
        exact (Category.assoc _ _ _).symm
      obtain rfl : a' = a :=
        RingHom.ext fun z =>
        R.subtype_injective (RingHom.congr_fun (Affine.eq_of_ring_hom_lem_250 w') z)
      exact ⟨Over.homMk Q ha', Over.OverMorphism.ext hQ.symm⟩
  refine ⟨MonoidHom.mk' (fun x => adj.homEquiv _ _ (κ ≫ x) ≫ φ.inv.hom.hom) fun x y => ?_,
    ((Grp.forget _).mapIso φ).symm.homToEquiv.bijective.comp
      ((adj.homEquiv _ _).bijective.comp bij),
    fun ρ g h h' e x => ?_⟩
  · simp only [Adjunction.homEquiv_unit, comp_mul, Functor.map_mul]
    exact mul_comp _ _ φ.inv.hom.hom
  · have : κ ≫ schemeRingHomDef_12 ρ h = (Over.map _).map (schemeRingHomDef_12 g h') ≫ κ :=
      Over.OverMorphism.ext ((Affine.eq_of_ring_hom_lem_353 _ _).symm.trans
        ((congrArg Affine.schemeRingHomDef_7 e).trans (Affine.eq_of_ring_hom_lem_353 _ _)))
    simp only [MonoidHom.mk'_apply]
    rw [← Category.assoc κ, this, Category.assoc, adj.homEquiv_naturality_left]
    exact Category.assoc _ _ _

theorem aux_sym_2005 : numberFieldDef_222 := by
  rintro K _ A w ⟨G, _, ⟨φ⟩⟩ g ⟨E, hg⟩ n P hn hP
  simp only [ringHomPrimeNormDef_6, pow_one] at hg
  have hw : w = aux_sym_9762.idealAlgHomNormDef_2 (E.e.comp (algebraMap K aux_sym_7787)) := by
    ext z
    exact E.above z
  let a : aux_sym_5398 w →+* aux_decl_438 E.e :=
    ((algebraMap K aux_sym_7787).comp (aux_sym_5398 w).subtype).codRestrict _ fun z =>
    (aux_sym_9762.norm_iff_lem_17 (E.e.comp (algebraMap K aux_sym_7787))).1 (hw ▸ z.2)
  let ρ : aux_decl_438 E.e →+* aux_decl_438 E.e :=
    ((g.1 : aux_sym_7787 →+* aux_sym_7787).comp (aux_decl_438 E.e).subtype).codRestrict _ fun z => by
    simpa using add_mem (aux_lem_19938.2 (hg z z.2).le) z.2
  have hρ : ρ.comp a = a := RingHom.ext fun z => Subtype.ext (g.2 _ z.1.2)
  obtain ⟨j, ⟨inj, aux_sym_625⟩, nat⟩ := ring_hom_alg_hom_eq_of_scheme_lem φ (a := a) rfl
  obtain ⟨x, hx⟩ := aux_sym_625 P.aux_sym_4280
  have e : j (schemeRingHomDef_12 ρ hρ ≫ x / x) = (g • P - P).aux_sym_4280 := by
    rw [map_div, nat ρ g.1 hρ (ring_hom_alg_hom_eq_lem g) rfl, hx]
    rfl
  have one := eq_of_local_ring_lem_3 (P := schemeRingHomDef_12 ρ hρ ≫ x / x) (n := n)
    (by_contra fun u => hn ((E.above _).2 (by simpa using local_ring_norm_iff_of_ring_hom_lem.1 u)))
    (inj (by
      rw [map_pow, e, map_one]
      change n • (g • P - P) = 0
      rw [smul_sub, smul_comm, hP, smul_zero, sub_zero]))
    (by
      rw [GrpObj.comp_div, div_eq_one, ← Category.assoc]
      exact congrArg (· ≫ x) (Over.OverMorphism.ext ((Affine.eq_of_ring_hom_lem_353 _ _).symm.trans
        (congrArg Affine.schemeRingHomDef_7 (RingHom.ext fun z =>
        Ideal.Quotient.eq.2 (local_ring_norm_iff_of_ring_hom_lem.2 (hg z z.2)))))))
  rw [one, map_one] at e
  exact sub_eq_zero.1 e.symm

end AuxNs4304

end

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs92
namespace AuxNs4304

open NumberField

def numberFieldDef_54 : Prop := ∀ (K : intermediateFieldDef_13) [NumberField K] (X : SchemeStruct7 K),
  (∃ n, ∀ (w : auxDef_10727 K) (E : aux_decl_879 w), n < E.p → auxDef_2373 X w) ∧
    ∃ S : Finset (auxDef_10727 K), ∀ w ∉ S, auxDef_2373 X w

theorem aux_iff_lem_249 {K : intermediateFieldDef_13} {w : auxDef_10727 K} (E : aux_decl_879 w) (n : ℕ) :
    auxDef_4115 w n ↔ E.p ∣ n := by
  rw [auxDef_4115, E.above, show ((((n : ℤ) : 𝓞 K) : K) : aux_sym_7787) = (n : ℤ) from map_intCast
    (algebraMap (𝓞 K) aux_sym_7787) n,
    map_intCast, aux_sym_9762.norm_eq_lem_130, Padic.norm_intCast_lt_one_iff,
      Int.natCast_dvd_natCast]

theorem aux_sym_1929 : numberFieldDef_54 := by
  intro K _ X
  obtain ⟨m, hm⟩ := Affine.aux_lem_30526 K ⟨X.X, X.grp, X.proper, X.integral⟩
  have key : ∀ w : auxDef_10727 K, ¬ auxDef_4115 w m.factorial → auxDef_2373 X w :=
    fun w hw g ⟨E, hg⟩ n P hn hP =>
    AuxNs3789.ext (hm E.p E.e (not_le.1 fun le =>
      hw ((aux_iff_lem_249 E _).2 (Nat.dvd_factorial E.prime.1.pos le))) n
      (E.prime.1.coprime_iff_not_dvd.2 (mt (aux_iff_lem_249 E n).2 hn)).symm g.1
      (by rintro _ ⟨z, rfl⟩; exact g.2 z z.2) hg P.aux_sym_4280 hP)
  have fin := Ideal.finite_factors (I := Ideal.span {((m.factorial : ℤ) : 𝓞 K)}) (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast m.factorial_ne_zero)
  exact ⟨⟨m, fun w E lt => key w fun d => (E.prime.1.dvd_factorial.1 ((aux_iff_lem_249 E _).1 d)).not_gt lt⟩,
    fin.toFinset, fun w hw => key w fun d => hw (fin.mem_toFinset.2 (Ideal.dvd_span_singleton.2 d))⟩

end AuxNs4304

end
