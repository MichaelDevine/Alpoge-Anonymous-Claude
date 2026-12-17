import Proofs.NumberField.NumberFieldMatrixFinrank24
import Proofs.Scheme.SchemeEq

set_option autoImplicit false
namespace aux_sym_9716.P.AuxNs1770
open AuxNs4536 CategoryTheory AlgebraicGeometry MonObj Matrix Multiplicative Limits MonoidalCategory
open AuxNs4304 (AuxNs4899 AuxNs257 auxDef_9168)
variable {K : aux_decl_563} {A B : AuxNs6036 K} {e : aux_sym_335 →+* ℂ} {g g' : ℕ} {F : AuxNs4899 (aux_sym_7835 A) e g} {F' : AuxNs4899 (aux_sym_7835 B) e g'}
  {φ : SchemeGaloisNs.AuxStruct92 (aux_sym_7835 A) →+ SchemeGaloisNs.AuxStruct92 (aux_sym_7835 B)} {a : Matrix (AuxNs257 g') (AuxNs257 g) ℤ}

theorem inj (A : AuxNs6036 K) (e : aux_sym_335 →+* ℂ) : Function.Injective (SchemeGaloisNs.aux_sym_3628.map (aux_sym_7835 A) e rfl : SchemeGaloisNs.AuxStruct92 (aux_sym_7835 A) →+ _) :=
  AuxNs372.injective_of_ring_hom_lem_3 ⟨A.X, A.grp, A.proper, A.integral⟩ e rfl
theorem tor (h : aux_sym_2331 F F' φ a) (n : ℕ+) (m : AuxNs257 g → ℤ) : φ (F.torsion fun i => m i / n) = F'.torsion fun i => (a *ᵥ m) i / n :=
  inj B e (by
    rw [h _ (fun i => m i / n) ((F.map_torsion _).trans (by simp)), F'.map_torsion]
    congr 2
    funext i
    simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc])
theorem aux_decl_255 (h : aux_sym_2331 F F' φ a) {n : ℕ} (i : AuxNs2553 a n) {P : SchemeGaloisNs.AuxStruct92 (aux_sym_7835 A)} (z : φ P = 0) : n • P = 0 := by
  obtain ⟨-, b, hb⟩ := i
  obtain ⟨w, hw⟩ := F.exp_fld_19.surj (SchemeGaloisNs.aux_sym_3628.map (aux_sym_7835 A) e rfl P)
  obtain ⟨x, rfl⟩ := F.fld_501.2.2 w
  obtain ⟨m, hm⟩ := (F'.kernel _).1 ((h P x hw.symm).symm.trans (by rw [z, _root_.map_zero]))
  have e1 : aux_sym_364 ℝ a *ᵥ x = fun i => (m i : ℝ) := F'.fld_501.2.1 (hm.trans (by simp))
  have e2 : aux_sym_364 ℝ b * aux_sym_364 ℝ a = n • 1 := by
    have := congrArg (Int.castRingHom ℝ).mapMatrix hb
    rw [map_nsmul, _root_.map_one] at this
    exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans this
  have aux_sym_7858 := congrArg (aux_sym_364 ℝ b *ᵥ ·) e1
  simp only [mulVec_mulVec, e2, smul_mulVec, one_mulVec] at aux_sym_7858
  refine inj A e ?_
  rw [map_nsmul, ← hw, ← map_nsmul, _root_.map_zero, F.kernel]
  refine ⟨b *ᵥ m, (mulVec_smul _ n _).symm.trans (congrArg _ (funext fun i => ?_))⟩
  simpa [mulVec, dotProduct] using congrArg Complex.ofReal (congrFun aux_sym_7858 i)
theorem ring_hom_eq_lem_79 : schemeRingHomDef_27 (RingHom.id aux_sym_335) = 𝟙 _ := by simp [schemeRingHomDef_27]
theorem aux_eq_lem_1258 {X : CategoryTheory.Over (Spec (.of aux_sym_335))} (h1 : LocallyOfFiniteType X.hom) (h2 : AlgebraicGeometry.IsReduced X.left) (f f' : X ⟶ (aux_sym_2528 B).X)
    (h : ∀ P : CategoryTheory.Over.mk (schemeRingHomDef_27 (RingHom.id aux_sym_335)) ⟶ X, P ≫ f = P ≫ f') : f = f' := by
  have := B.proper
  have : IsSeparated (aux_sym_2528 B).X.hom := (inferInstance : IsSeparated (pullback.snd B.X.hom (schemeRingHomDef_27 (algebraMap K aux_sym_335))))
  exact CategoryTheory.Over.OverMorphism.ext (AuxNs372.aux_sym_6736.eq_of_scheme_lem_177 X.hom (aux_sym_2528 B).X.hom ((CategoryTheory.Over.w f).trans (CategoryTheory.Over.w f').symm) fun s hs =>
    congrArg (fun z : CategoryTheory.Over.mk (schemeRingHomDef_27 (RingHom.id aux_sym_335)) ⟶ (aux_sym_2528 B).X => z.left) (h (CategoryTheory.Over.homMk s (hs.trans ring_hom_eq_lem_79.symm))))
theorem aux_lem_7964 {X S : Scheme.{0}} {k : Type} [Field k] (f : X ⟶ S) (s : Spec (.of k) ⟶ S) (h1 : IsProper f) (h2 : GeometricallyIntegral f) :
    (LocallyOfFiniteType (pullback.snd f s) ∧ AlgebraicGeometry.IsReduced (pullback f s)) ∧
      LocallyOfFiniteType (pullback.fst (pullback.snd f s) (pullback.snd f s) ≫ pullback.snd f s) ∧
        AlgebraicGeometry.IsReduced (pullback (pullback.snd f s) (pullback.snd f s)) := by
  have : AlgebraicGeometry.IsIntegral (pullback f s) := GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
  have : IsLocallyNoetherian (pullback f s) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f s)
  have : AlgebraicGeometry.IsIntegral (pullback (pullback.snd f s) (pullback.snd f s)) := inferInstance
  exact ⟨⟨inferInstance, inferInstance⟩, inferInstance, inferInstance⟩
theorem aux_sym_27 (A : AuxNs6036 K) : (LocallyOfFiniteType (aux_sym_2528 A).X.hom ∧ AlgebraicGeometry.IsReduced (aux_sym_2528 A).X.left) ∧
    LocallyOfFiniteType ((aux_sym_2528 A).X ⊗ (aux_sym_2528 A).X).hom ∧ AlgebraicGeometry.IsReduced ((aux_sym_2528 A).X ⊗ (aux_sym_2528 A).X).left :=
  aux_lem_7964 A.X.hom (schemeRingHomDef_27 (algebraMap K aux_sym_335)) A.proper A.integral
section
variable (u : AuxStruct92 A ≃* aux_sym_7939 (RingHom.id _) (aux_sym_2528 A))
noncomputable def aux_decl_220 (P : SchemeGaloisNs.AuxStruct92 (aux_sym_7835 A)) : aux_sym_7939 (RingHom.id _) (aux_sym_2528 A) := u P.hom
theorem aux_eq_lem_14170 (P Q : SchemeGaloisNs.AuxStruct92 (aux_sym_7835 A)) : aux_decl_220 u (P + Q) = aux_decl_220 u P * aux_decl_220 u Q := _root_.map_mul u P.hom Q.hom
theorem aux_eq_lem_12550 (n : ℕ) (P : SchemeGaloisNs.AuxStruct92 (aux_sym_7835 A)) : aux_decl_220 u (n • P) = aux_decl_220 u P ^ n := _root_.map_pow u P.hom n
theorem aux_lem_891 : aux_decl_220 u 0 = 1 := _root_.map_one u
theorem aux_bijective_lem_39 : Function.Bijective (aux_decl_220 u) := u.bijective
theorem alg_hom_eq_lem_413 (P : SchemeGaloisNs.AuxStruct92 (aux_sym_7835 A)) : (aux_decl_220 u P).left ≫ pullback.snd A.X.hom (schemeRingHomDef_27 (algebraMap K aux_sym_335)) = 𝟙 _ :=
  (CategoryTheory.Over.w (aux_decl_220 u P)).trans ring_hom_eq_lem_79
end
variable {u : AuxStruct92 A ≃* aux_sym_7939 (RingHom.id _) (aux_sym_2528 A)} {u' : AuxStruct92 B ≃* aux_sym_7939 (RingHom.id _) (aux_sym_2528 B)} (hu : auxDef_12998 u) (hu' : auxDef_12998 u')
include hu hu'
theorem aux_decl_92 (h : auxDef_9168 φ) : ∃ f : aux_sym_2528 A ⟶ aux_sym_2528 B, ∀ P, aux_decl_220 u P ≫ f.hom.hom = aux_decl_220 u' (φ P) := by
  obtain ⟨m, h1, h2⟩ := h
  obtain ⟨f, hf⟩ : ∃ f : (aux_sym_2528 A).X ⟶ (aux_sym_2528 B).X, f.left ≫ pullback.fst B.X.hom (schemeRingHomDef_27 (algebraMap K aux_sym_335)) = m :=
    ⟨CategoryTheory.Over.homMk (pullback.lift m (pullback.snd _ _) h1) (pullback.lift_snd _ _ _), pullback.lift_fst _ _ _⟩
  subst hf
  have k : ∀ P, aux_decl_220 u P ≫ f = aux_decl_220 u' (φ P) := fun P => CategoryTheory.Over.OverMorphism.ext (pullback.hom_ext
    ((Category.assoc _ _ _).trans ((h2 P (aux_decl_220 u P).left (hu P.hom) (alg_hom_eq_lem_413 u P)).symm.trans (hu' (φ P).hom).symm))
    ((CategoryTheory.Over.w (aux_decl_220 u P ≫ f)).trans (CategoryTheory.Over.w (aux_decl_220 u' (φ P))).symm))
  obtain ⟨f', rfl⟩ := aux_sym_176 (CategoryTheory.Over.mk (schemeRingHomDef_27 (RingHom.id aux_sym_335))) f
    (aux_eq_lem_1258 (inferInstance : LocallyOfFiniteType (𝟙 (Spec (.of aux_sym_335)))) (inferInstance : AlgebraicGeometry.IsReduced (Spec (.of aux_sym_335))))
    (aux_eq_lem_1258 (aux_sym_27 A).2.1 (aux_sym_27 A).2.2) fun P Q => by
      obtain ⟨P, rfl⟩ := (aux_bijective_lem_39 u).2 P
      obtain ⟨Q, rfl⟩ := (aux_bijective_lem_39 u).2 Q
      rw [← aux_eq_lem_14170, k, k, k, _root_.map_add, aux_eq_lem_14170]
  exact ⟨f', k⟩
theorem aux_sym_299 (f : aux_sym_2528 A ⟶ aux_sym_2528 B) : ∃ φ : SchemeGaloisNs.AuxStruct92 (aux_sym_7835 A) →+ SchemeGaloisNs.AuxStruct92 (aux_sym_7835 B), auxDef_9168 φ ∧ ∀ P, aux_decl_220 u P ≫ f.hom.hom = aux_decl_220 u' (φ P) := by
  choose ψ k using fun P => (aux_bijective_lem_39 u').2 (aux_decl_220 u P ≫ f.hom.hom)
  refine ⟨AddMonoidHom.mk' ψ fun P Q => (aux_bijective_lem_39 u').1 (by rw [aux_eq_lem_14170, k, k, k, aux_eq_lem_14170, aux_lem_237]),
    ⟨f.hom.hom.left ≫ pullback.fst B.X.hom (schemeRingHomDef_27 (algebraMap K aux_sym_335)), ?_, fun P s s1 s2 => ?_⟩, fun P => (k P).symm⟩
  · have w : f.hom.hom.left ≫ pullback.snd B.X.hom (schemeRingHomDef_27 (algebraMap K aux_sym_335)) =
        pullback.snd A.X.hom (schemeRingHomDef_27 (algebraMap K aux_sym_335)) := CategoryTheory.Over.w f.hom.hom
    exact (Category.assoc _ _ _).trans ((whisker_eq _ pullback.condition).trans ((Category.assoc _ _ _).symm.trans (eq_whisker w _)))
  · obtain rfl : s = (aux_decl_220 u P).left := pullback.hom_ext (s1.trans (hu (SchemeGaloisNs.aux_sym_3628.hom (A := aux_sym_7835 A) P)).symm) (s2.trans (alg_hom_eq_lem_413 u P).symm)
    exact (hu' (ψ P).hom).symm.trans ((eq_whisker (congrArg (fun z : aux_sym_7939 (RingHom.id _) (aux_sym_2528 B) => z.left) (k P)) _).trans
      (Category.assoc _ _ _))
end aux_sym_9716.P.AuxNs1770

open CategoryTheory MonObj Matrix Multiplicative aux_sym_9716.P.AuxNs1770 in
theorem aux_sym_9716.P.aux_sym_8400 (lin : aux_sym_9716.aux_sym_556) : aux_sym_9716.auxDef_8893 := by
  rintro K _ A B e g g' Φ Φ' u u' ⟨F, j, -, t⟩ ⟨F', j', -, t'⟩ hu hu'
  obtain ⟨l1, aux_sym_1247⟩ := lin K A B e g g' F F'
  have aux_sym_4537 : ∀ {f : aux_sym_2528 A ⟶ aux_sym_2528 B} {φ : SchemeGaloisNs.AuxStruct92 (aux_sym_7835 A) →+ SchemeGaloisNs.AuxStruct92 (aux_sym_7835 B)} {a}, (∀ P, aux_decl_220 u P ≫ f.hom.hom = aux_decl_220 u' (φ P)) →
      aux_sym_2331 F F' φ a → aux_sym_9930 (Φ.up u) (Φ'.up u') f a := fun {f φ a} h r n p => by
    obtain ⟨m, rfl⟩ := (ZMod.intCast_surjective (n := n)).comp_left p
    have : aux_sym_364 (ZMod n) a *ᵥ (fun i => (m i : ZMod n)) = fun i => ((a *ᵥ m) i : ZMod n) := funext fun i => by simp [mulVec, dotProduct]
    show u (Φ.t n (ofAdd fun i => (m i : ZMod n))) ≫ f.hom.hom = u' (Φ'.t n (ofAdd (aux_sym_364 (ZMod n) a *ᵥ fun i => (m i : ZMod n))))
    rw [this, t, t', ← tor r]
    exact h _
  refine ⟨fun f => ?_, fun a m => ?_, fun f f' a h h' => ?_, fun f f' => ?_⟩
  · obtain ⟨φ, p, h⟩ := aux_sym_299 hu hu' f
    obtain ⟨a, c, r⟩ := aux_sym_1247 φ p
    refine ⟨a, ⟨by rw [j, j']; exact c, fun s m => by
      rw [Subgroup.mem_bot.1 m, _root_.map_one, _root_.map_one, Matrix.mul_one, Matrix.one_mul]⟩, aux_sym_4537 h r, fun n i P z => ?_⟩
    obtain ⟨P, rfl⟩ := (aux_bijective_lem_39 u).2 P
    rw [← aux_eq_lem_12550, aux_decl_255 r i ((aux_bijective_lem_39 u').1 (((h P).symm.trans z).trans (aux_lem_891 u').symm)), aux_lem_891]
  · obtain ⟨φ, p, r⟩ := l1 a (by rw [← j, ← j']; exact m.1)
    obtain ⟨f, h⟩ := aux_decl_92 hu hu' p
    exact ⟨f, aux_sym_4537 h r⟩
  · obtain ⟨φ, p, k⟩ := aux_sym_299 hu hu' f
    obtain ⟨φ', p', k'⟩ := aux_sym_299 hu hu' f'
    have q : ∀ P : SchemeGaloisNs.AuxStruct92 (aux_sym_7835 A), IsOfFinAddOrder P → φ P = φ' P := fun P o => by
      obtain ⟨n, n0, z⟩ := o.exists_nsmul_eq_zero
      obtain ⟨x, hx⟩ := ((Φ.aux_sym_6437 ⟨n, n0⟩).2 P.hom).2 z
      have : u (Φ.t ⟨n, n0⟩ x) ≫ f.hom.hom = u (Φ.t ⟨n, n0⟩ x) ≫ f'.hom.hom := (h ⟨n, n0⟩ x.toAdd).trans (h' ⟨n, n0⟩ x.toAdd).symm
      rw [hx] at this
      exact (aux_bijective_lem_39 u').1 ((k P).symm.trans (this.trans (k' P)))
    obtain rfl : φ = φ' := AuxNs4304.aux_eq_lem_2649 p p' q
    refine aux_sym_9549 (aux_eq_lem_1258 (aux_sym_27 A).1.1 (aux_sym_27 A).1.2 _ _ fun P => ?_)
    obtain ⟨P, rfl⟩ := (aux_bijective_lem_39 u).2 P
    exact (k P).trans (k' P).symm
  · obtain ⟨φ, p, k⟩ := aux_sym_299 hu hu' f
    obtain ⟨φ', p', k'⟩ := aux_sym_299 hu hu' f'
    obtain ⟨f'', h⟩ := aux_decl_92 hu hu' (φ := φ + φ') (AuxNs372.AuxNs6412.add p p')
    refine ⟨f'', aux_eq_lem_1258 (aux_sym_27 A).1.1 (aux_sym_27 A).1.2 _ _ fun P => ?_⟩
    obtain ⟨P, rfl⟩ := (aux_bijective_lem_39 u).2 P
    rw [MonObj.comp_mul, h, k, k', AddMonoidHom.add_apply, aux_eq_lem_14170]
