import Proofs.NumberField.NumberFieldFinrankRingHom7
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly35
import Proofs.NumberField.NumberFieldMod18
import Proofs.NumberField.NumberFieldFinsetIUnion

namespace AuxNs4304

open SchemeGaloisNs IntermediateField CategoryTheory AlgebraicGeometry Limits

def ringHomAlgHomDef_4 : Prop := ∀ (K : AuxStruct297) (A : AuxNs4256 K) (P : AuxStruct92 A), (∀ s : AuxNs181 K, s • P = P) →
  ∃ Q : aux_sym_3628 A (RingHom.id K), aux_sym_3628.map A (algebraMap K aux_sym_4014) rfl Q = P

def numberFieldRingHomDef_17 : Prop := ∀ g n : ℕ, n ≠ 0 → ∃ (K : AuxStruct297) (_ : NumberField K) (A : AuxNs4256 K), dim A = g ∧
  {P : aux_sym_3628 A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * g) : ℕ)

def auxDef_3390 : Prop := ∀ g ≠ 0, ∀ t, ∃ d, ¬ AuxNs2451 g d t

theorem aux_lem_29693 : ringHomAlgHomDef_4 := by
  intro K A P fix
  obtain ⟨x⟩ : Nonempty (Spec (.of aux_sym_4014)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (TopologicalSpace.Opens.mem_top (P.aux_decl_92 x))
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.aux_decl_92 (by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]))
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.aux_decl_92 := ha ▸ IsOpenImmersion.lift_fac ..
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K aux_sym_4014) := Spec.map_injective (by
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact Over.w P.hom)
  have mem (z : R) : a z ∈ K := AuxNs1944.AuxNs5389.aux_mem_lem_2754 K fun s => by
    have k : schemeRingHomDef_27 (s.1 : aux_sym_4014 →+* aux_sym_4014) ≫ P.aux_decl_92 = P.aux_decl_92 := congrArg aux_sym_3628.aux_decl_92 (fix s)
    rw [← e, ← Category.assoc, cancel_mono, ← Spec.map_comp] at k
    exact congrArg (fun f : R ⟶ .of aux_sym_4014 => f z) (Spec.map_injective k)
  let c : R ⟶ .of K := CommRingCat.ofHom (a.hom.codRestrict K mem)
  refine ⟨Additive.ofMul (Over.homMk (Spec.map c ≫ j) ?_), aux_sym_3628.ext ?_⟩
  · refine (Category.assoc ..).trans ?_
    rw [← hb, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun y =>
      Subtype.ext (congrArg (fun f : CommRingCat.of K ⟶ .of aux_sym_4014 => f y) hab)))
  · change schemeRingHomDef_27 (algebraMap K aux_sym_4014) ≫ Spec.map c ≫ j = P.aux_decl_92
    rw [← e, ← Category.assoc, ← Spec.map_comp]
    rfl

section
variable {K L R : Type} [Field K] [Field L] [CommRing R] (j : K →+* L) (A : AuxNs4256 K) (i : L →+* R)

noncomputable def auxDef_276 : AuxNs4256 L where
  X := (Over.pullback (schemeRingHomDef_27 j)).obj A.X
  grp := ((Over.pullback (schemeRingHomDef_27 j)).mapGrp.obj ⟨A.X⟩).grp
  proper := inferInstanceAs (IsProper (pullback.snd A.X.hom (schemeRingHomDef_27 j)))
  integral := inferInstanceAs (GeometricallyIntegral (pullback.snd A.X.hom (schemeRingHomDef_27 j)))

theorem aux_eq_lem_10854 : ∃ u : aux_sym_3628 A (i.comp j) ≃+ aux_sym_3628 (auxDef_276 j A) i,
    ∀ P, (u P).aux_decl_92 ≫ pullback.fst A.X.hom (schemeRingHomDef_27 j) = P.aux_decl_92 := by
  have comp : schemeRingHomDef_27 (i.comp j) = schemeRingHomDef_27 i ≫ schemeRingHomDef_27 j := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let v : spec i ⟶ (Over.pullback (schemeRingHomDef_27 j)).obj (spec (i.comp j)) :=
    Over.homMk (pullback.lift (𝟙 _) (schemeRingHomDef_27 i) ((Category.id_comp _).trans comp)) (pullback.lift_snd ..)
  let u : aux_sym_3628 A (i.comp j) →+ aux_sym_3628 (auxDef_276 j A) i :=
    .mk' (fun P => Additive.ofMul (v ≫ (Over.pullback (schemeRingHomDef_27 j)).map P.hom)) fun P Q =>
      (congrArg (v ≫ ·) (Functor.map_mul (Over.pullback (schemeRingHomDef_27 j)) P.hom Q.hom)).trans
        (MonObj.comp_mul (M := (auxDef_276 j A).X) ..)
  have fst (P) : (u P).aux_decl_92 ≫ pullback.fst A.X.hom (schemeRingHomDef_27 j) = P.aux_decl_92 := by
    change (pullback.lift (𝟙 _) (schemeRingHomDef_27 i) _ ≫ pullback.lift _ _ _) ≫ _ = _
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
    rfl
  refine ⟨.ofBijective u ⟨fun P Q e => aux_sym_3628.ext (by rw [← fst P, e, fst]), fun Q =>
    ⟨Additive.ofMul (Over.homMk (Q.aux_decl_92 ≫ pullback.fst A.X.hom (schemeRingHomDef_27 j)) ?_),
      aux_sym_3628.ext (pullback.hom_ext (fst _) ((Over.w (aux_sym_3628.hom _)).trans (Over.w Q.hom).symm))⟩⟩, fst⟩
  refine (Category.assoc ..).trans ((congrArg (Q.aux_decl_92 ≫ ·) pullback.condition).trans ((Category.assoc ..).symm.trans ?_))
  exact (congrArg (· ≫ schemeRingHomDef_27 j) (Over.w Q.hom)).trans comp.symm

end

theorem aux_eq_zero_lem_520 {K : AuxStruct297} (A : AuxNs4256 K) {n : ℕ} (n₀ : n ≠ 0) :
    {P : AuxStruct92 A | n • P = 0}.encard = (n ^ (2 * dim A) : ℕ) := by
  have e : {P : AuxStruct92 A | n • P = 0}.ncard = n ^ (2 * dim A) :=
    (aux_sym_1701.aux_sym_199 K ⟨A.X, A.grp, A.proper, A.integral⟩ n n₀).2
  rw [← e, (Set.finite_of_ncard_ne_zero (e.trans_ne (pow_ne_zero _ n₀))).cast_ncard_eq]

theorem ring_hom_eq_zero_lem {K : AuxStruct297} (A : AuxNs4256 K) {n : ℕ} (n₀ : n ≠ 0)
    (fix : ∀ P : AuxStruct92 A, n • P = 0 → ∀ s : AuxNs181 K, s • P = P) :
    {P : aux_sym_3628 A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * dim A) : ℕ) := by
  let f : aux_sym_3628 A (RingHom.id K) →+ AuxStruct92 A := aux_sym_3628.map A (algebraMap K aux_sym_4014) rfl
  have inj : Function.Injective f := AuxNs372.injective_of_ring_hom_lem_3 ⟨A.X, A.grp, A.proper, A.integral⟩ (i := RingHom.id K)
    (i' := algebraMap K aux_sym_4014) (algebraMap K aux_sym_4014) rfl
  rw [← aux_eq_zero_lem_520 A n₀, ← inj.encard_image]
  refine congrArg _ (Set.Subset.antisymm ?_ fun P hP => ?_)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [Set.mem_ofPred, ← map_nsmul, hQ, map_zero]
  · obtain ⟨Q, rfl⟩ : ∃ Q, f Q = P := aux_lem_29693 K A P (fix P hP)
    exact ⟨Q, inj (by rw [map_nsmul, hP, map_zero]), rfl⟩

theorem aux_lem_8557 : numberFieldRingHomDef_17 := by
  intro g n n₀
  obtain ⟨K, _, A, -, -, -, -, -, -, rfl, -⟩ := aux_lem_25979 g
  obtain ⟨Z, aux_sym_5944⟩ := AuxNs372.aux_sym_2639.finset_eq_lem_165 (X := ⟨A.X, A.grp, A.proper, A.integral⟩)
    (Set.finite_of_encard_eq_coe (aux_eq_zero_lem_520 A n₀))
  have : FiniteDimensional ℚ (adjoin ℚ (Z : Set aux_sym_4014)) :=
    finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  let L : AuxStruct297 := K ⊔ adjoin ℚ (Z : Set aux_sym_4014)
  have : FiniteDimensional ℚ L := finiteDimensional_sup _ _
  let j : K →+* L := (inclusion (le_sup_left : K ≤ L)).toRingHom
  obtain ⟨u, hu⟩ : ∃ u : AuxStruct92 A ≃+ AuxStruct92 (auxDef_276 j A), _ := aux_eq_lem_10854 j A (algebraMap L aux_sym_4014)
  have zero {m : ℕ} {P} : m • u P = 0 ↔ m • P = 0 := by rw [← map_nsmul, u.map_eq_zero_iff]
  have aux_sym_1626 : dim (auxDef_276 j A) = dim A := by
    have e := aux_eq_zero_lem_520 (auxDef_276 j A) two_ne_zero
    rw [← u.surjective.image_preimage {P | 2 • P = 0}, u.injective.encard_image,
      show u ⁻¹' {P | 2 • P = 0} = {P | 2 • P = 0} from Set.ext fun _ => zero, aux_eq_zero_lem_520 A two_ne_zero,
      Nat.cast_inj, Nat.pow_right_inj one_lt_two] at e
    omega
  refine ⟨L, {}, auxDef_276 j A, aux_sym_1626, aux_sym_1626 ▸ ring_hom_eq_zero_lem _ n₀ (u.surjective.forall.2 fun P hP s => ?_)⟩
  have fix : schemeRingHomDef_27 (s.1 : aux_sym_4014 →+* aux_sym_4014) ≫ P.aux_decl_92 = P.aux_decl_92 := congrArg AuxNs372.aux_sym_3628.aux_decl_92
    (aux_sym_5944 ⟨s.1, fun z hz => s.2 z ((le_sup_left : K ≤ L) hz)⟩
      (fun z hz => s.2 z ((le_sup_right : _ ≤ L) (subset_adjoin _ _ hz))) P (zero.1 hP))
  refine aux_sym_3628.ext (pullback.hom_ext ?_ ((Over.w (aux_sym_3628.hom _)).trans (Over.w (aux_sym_3628.hom _)).symm))
  exact ((Category.assoc (schemeRingHomDef_27 (s.1 : aux_sym_4014 →+* aux_sym_4014)) _ _).trans
    (congrArg (schemeRingHomDef_27 (s.1 : aux_sym_4014 →+* aux_sym_4014) ≫ ·) (hu P))).trans (fix.trans (hu P).symm)

theorem aux_lem_32150 : auxDef_3390 := by
  intro g g₀ t
  obtain ⟨K, _, A, hA, e⟩ := aux_lem_8557 g (t + 1) t.succ_ne_zero
  refine ⟨Module.finrank ℚ K, fun h =>
    (Nat.le_self_pow (mul_ne_zero two_ne_zero g₀) (t + 1)).not_gt (Nat.lt_succ_of_le ?_)⟩
  exact Nat.cast_le.1 (e.symm.trans_le ((Set.encard_le_encard fun P hP =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, t.succ_pos, hP⟩).trans (h K A le_rfl hA.le).1))

end AuxNs4304
