import Proofs.CoreArithmetic.SchemesCurvesNs12CoreArithmeticStruct526

namespace Arithmetic2.SmoothCurve.SchemesCurvesNs12
open CategoryTheory AlgebraicGeometry AbelianHeightsStateNs SchemesCurvesNs914 IntermediateField Polynomial

theorem SchemesCurvesNs898.top {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
    (W : ValuationSubring F) (o : Over K W) (ψ : W →+* L) (c : ∀ a, ψ ⟨_, o a⟩ = algebraMap K L a)
    (u : ∀ f, ψ f ≠ 0 → f.1⁻¹ ∈ W) (s : ∀ f : F, Transcendental K f → FiniteDimensional K⟮f⟯ F) (f : W)
    (h : Transcendental K (ψ f)) : W = ⊤ := by
  have P : ∀ p : K[X], ∃ g : W, g.1 = aeval f.1 p ∧ ψ g = aeval (ψ f) p := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨g, h1, h2⟩ := hp
      obtain ⟨g', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := hq
      exact ⟨g + g', by rw [map_add, ← h1, ← linear_recurrence_eq_lem_486]; rfl, by rw [map_add, map_add, h2, linear_recurrence_eq_lem_500]⟩
    | monomial n a => exact ⟨⟨_, o a⟩ * f ^ n, by rw [aeval_monomial]; rfl, by rw [aeval_monomial, map_mul, map_pow, c]⟩
  have := s f.1 fun ⟨p, n, e⟩ => by
    obtain ⟨g, h1, h2⟩ := P p
    exact h ⟨p, n, by rw [← h2, show g = 0 from Subtype.ext (h1.trans e), map_zero]⟩
  have le : ∀ g : K⟮f.1⟯, algebraMap _ F g ∈ W := fun g => by
    obtain ⟨p, q, e⟩ := (mem_adjoin_simple_iff K g.1).1 g.2
    obtain ⟨p', h1, -⟩ := P p
    obtain ⟨q', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := P q
    change g.1 ∈ W
    by_cases n : q = 0
    · simp [e, n]
    · rw [e, ← h1, ← linear_recurrence_eq_lem_486, div_eq_mul_inv]
      exact mul_mem p'.2 (u q' fun z => h ⟨q, n, linear_recurrence_eq_lem_500 ▸ z⟩)
  let _ : Algebra K⟮f.1⟯ W := ((algebraMap _ F).codRestrict W le).toAlgebra
  have : IsScalarTower K⟮f.1⟯ W F := .of_algebraMap_eq' rfl
  refine top_le_iff.1 fun g _ => ?_
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := W)).1 (IsIntegral.of_finite K⟮f.1⟯ g).tower_top
  exact y.2

theorem SchemesCurvesNs898 : IsCoreArithmeticEqPred174 := by
  intro b Φ K L _ _ _ _ t q ⟨h1, h2, h3, h4⟩
  obtain ⟨φ, rfl⟩ := b.val_fld_6680 Φ K t h4
  obtain ⟨l, rfl, sqrtNormIntegralDef⟩ : ∃ l, l ≫ φ.i = q ∧ l ≫ φ.C.hom = spec (algebraMap K L) :=
    ⟨φ.isPullback.lift q _ h1, φ.isPullback.lift_fst _ _ _, φ.isPullback.lift_snd _ _ _⟩
  obtain ⟨r1, r2⟩ := b.val_fld_3546 _ _ φ.i
  obtain ⟨one, e, he⟩ := b.val_fld_5968 K φ.C
  obtain ⟨⟨ψ, v1, v2⟩, v3, -⟩ := b.val_fld_1774 φ.C.X L l
  have c : ∀ a, Value2 l (algebraMap K φ.C.field a) (algebraMap K L a) := fun a => by
    have := (((b.val_fld_4532 φ.C.X ⊤ L).1 l).2.2 _ φ.C.hom ⊤ le_rfl ((Scheme.ΓSpecIso (.of K)).inv a)
      (algebraMap K L a) trivial).2 (by
        rw [sqrtNormIntegralDef]
        exact ⟨trivial, (ConcreteCategory.congr_hom (Scheme.germ_stalkClosedPointTo_Spec
          (CommRingCat.ofHom (algebraMap K L))) _).trans
            (congrArg (algebraMap K L) ((Scheme.ΓSpecIso (.of K)).inv_hom_id_apply a))⟩)
    rw [show φ.C.hom.appLE ⊤ ⊤ le_rfl = φ.C.hom.appTop from φ.C.hom.appLE_eq_app] at this
    exact (v3 ⊤ trivial _ _ trivial).2 this
  have R : ∀ f z, Value2 (l ≫ φ.i) f z → ∃ f', Value2 φ.q f f' ∧ Value2 l f' z := fun f z h => by
    obtain ⟨f', linear_recurrence_eq_lem_486, -, -, linear_recurrence_eq_lem_500⟩ := r2 (sum_eq_lem_44 l) f (h.imp fun _ e => e.1)
    exact ⟨f', linear_recurrence_eq_lem_486, (linear_recurrence_eq_lem_500 L l z rfl).1 h⟩
  have top : (e (sum_eq_lem_44 l)).1 = ⊤ := by
    obtain ⟨z, ⟨f, hf⟩, hz⟩ : ∃ z ∈ mvpolyPolyCoeffDef (l ≫ φ.i), Transcendental K z := by
      by_contra! n
      have := isAlgebraic_adjoin fun z hz => (not_not.1 (n z hz)).isIntegral
      obtain ⟨x, hx⟩ := h3.transcendental
      exact hx (isAlgebraic_iff.1 (this.isAlgebraic ⟨x, h2 ▸ mem_top⟩))
    obtain ⟨f', -, k⟩ := R f z hf
    obtain ⟨m, rfl⟩ := (v1 _ _).1 k
    exact SchemesCurvesNs898.top _ (e _).2 (ψ.comp (Subring.inclusion (he _).1.le)) (fun a => ((v1 _ _).1 (c a)).2)
      (fun f n => (he _).1.ge ((v2 _).1 n).2.2) (b.val_fld_3932 K _ one).1 ⟨f', (he _).1.ge m⟩ hz
  have gen : sum_eq_lem_44 l = genericPoint φ.C.X :=
    e.injective (Subtype.ext (top.trans (by_contra fun h => ((he _).2 (Ne.symm h)).2 rfl)))
  have all : ∀ f, f ∈ localRing (sum_eq_lem_44 l) := fun f => (he _).1.le (by rw [top]; trivial)
  let ε : φ.C.field →ₐ[K] L :=
    { ψ.comp ((RingHom.id _).codRestrict _ all) with commutes' := fun a => ((v1 _ _).1 (c a)).2 }
  have R' : ∀ f z, Value2 (l ≫ φ.i) f z → ∃ f', Value2 φ.q f f' ∧ ε f' = z := fun f z h =>
    (R f z h).imp fun f' k => ⟨k.1, ((v1 _ _).1 k.2).2⟩
  have combinatorics_graph_eq_lem_462 : Function.Surjective ε := fun z => (h2.ge.trans ((adjoin_le_iff (T := ε.fieldRange)).2
    fun z ⟨f, hf⟩ => (R' f z hf).imp fun _ k => k.2)) mem_top
  refine ⟨φ, .ofBijective ε ⟨ε.injective, combinatorics_graph_eq_lem_462⟩, rfl, ?_⟩
  obtain ⟨u, u'⟩ := (b.val_fld_1774 Φ.X _ φ.q).2.2 L ε
  have e : sum_eq_lem_44 (l ≫ φ.i) = sum_eq_lem_44 (spec (ε : φ.C.field →+* L) ≫ φ.q) := (congrArg φ.i gen).trans (u.trans r1).symm
  obtain ⟨V, hV, m, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (sum_eq_lem_44 (l ≫ φ.i)))
  have g : genericPoint Φ.X ∈ V := (genericPoint_specializes _).mem_open V.2 m
  obtain ⟨χ, hχ⟩ := ((b.val_fld_4532 Φ.X V L).1 _).1 m
  have k : ∀ a, IsSchemeExistsPred16 (l ≫ φ.i) a (χ a) := fun a => ((hχ a).1 _).2 rfl
  exact ((b.val_fld_4532 Φ.X V L).2 hV χ).unique k fun a => ((b.val_fld_1774 Φ.X L _).2.1 V g a _ (e ▸ m)).1
    ((u' _ _).2 (R' _ _ (((b.val_fld_1774 Φ.X L _).2.1 V g a _ m).2 (k a))))

end Arithmetic2.SmoothCurve.SchemesCurvesNs12
