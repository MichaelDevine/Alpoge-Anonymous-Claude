import Mathlib
import Proofs.Scheme.SchemeMvpolyMatrix
import Proofs.NumberField.NumberFieldPadicPolyNonempty
import Proofs.MvPolynomial.MvpolyPolySubmoduleEq17
import Proofs.IntermediateField.IntermediateFieldNumberFieldSubmodule2
import Proofs.Matrix.MatrixSubmoduleSubgroup4
import Proofs.Scheme.SchemeMvpolyIdealDefs
import Proofs.NumberField.NumberFieldDerivationMvpoly44

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs92
namespace AuxNs4304

open NumberField IntermediateField Matrix

variable {K : intermediateFieldDef_13} [NumberField K] {n : ℕ}

theorem submodule_mem_of_ring_hom_prime_lem {p : ℕ} [Fact p.Prime] {ι : aux_sym_7787 →+* PadicAlgCl p} {v : Fin n → aux_sym_7787}
    (h : ∀ γ : auxDef_1946 K, ringHomPrimeNormDef_6 ι 1 γ.1 → ∀ i,
      γ.1 (v i) = v i) {M : Submodule (aux_decl_438 ι) (Fin n → aux_sym_7787)}
    (hM : ∀ γ : auxDef_1946 K, γ.1 ∘ v ∈ M) :
      v ∈ Submodule.span (aux_decl_438 ι) {u ∈ M | ∀ i, u i ∈ K} := by
  classical
  have := galois_lem_4 K
  let L := adjoin K (Set.range v)
  have : FiniteDimensional K L :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField L := .of_module_finite K L
  let x (i) : L := ⟨v i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have int (τ : L →ₐ[K] aux_sym_7787) (y : 𝓞 L) : τ y ∈ aux_decl_438 ι :=
    aux_sym_9762.norm_le_lem_302 (ι.comp τ.toRingHom) y
  have sep (τ : L →ₐ[K] aux_sym_7787) : ∃ y : 𝓞 L, τ ≠ L.val → 1 ≤ ‖ι (L.val y - τ y)‖ := by
    by_contra! c
    refine (c 0).1 (AlgHom.ext fun z =>
      ι.injective (RingHom.congr_fun (eq_of_number_field_ring_hom_lem_17 (ι := ι.comp L.val.toRingHom)
      (τ := ι.comp τ.toRingHom) (fun z => ?_) fun y =>
        (congrArg norm (map_sub ι _ _)).ge.trans_lt (c y).2) z).symm)
    obtain ⟨w, e⟩ := aux_sym_9762.aux_lem_33393 K p ι z fun γ f =>
      (adjoin_le_iff (F := K) (T := ((γ.1 : aux_sym_7787 →+* aux_sym_7787).eqLocusField
      (RingHom.id aux_sym_7787)).toIntermediateField fun a : K =>
        γ.2 a a.2)).2 (Set.range_subset_iff.2 (h γ f)) z.2
    exact ⟨algebraMap K L w, e, congrArg ι (τ.commutes w)⟩
  choose y hy using sep
  have key (S : Finset (L →ₐ[K] aux_sym_7787)) :
    ∀ a : 𝓞 L, ∑ τ : L →ₐ[K] aux_sym_7787, ((∏ s ∈ S, (τ (y s) - s (y s))) * τ a) • τ ∘ x ∈
      Submodule.span (aux_decl_438 ι) {u ∈ M | ∀ i, u i ∈ K} := by
    induction S using Finset.induction_on with
    | empty =>
      refine fun a => Submodule.subset_span ⟨sum_mem fun τ _ => ?_, fun i => ?_⟩
      · let γ := AlgEquiv.ofBijective (τ.liftNormal aux_sym_7787) (AlgHom.normal_bijective K aux_sym_7787 aux_sym_7787 _)
        rw [Finset.prod_empty, one_mul, show τ ∘ x = γ ∘ v from funext fun i =>
          (τ.liftNormal_commutes aux_sym_7787 (x i)).symm]
        exact M.smul_mem ⟨_, int τ a⟩ (hM ⟨γ.toRingEquiv, fun z m => γ.commutes ⟨z, m⟩⟩)
      · simp only [Finset.prod_empty, one_mul, Finset.sum_apply, Pi.smul_apply, Function.comp,
          smul_eq_mul, ← map_mul,
          ← trace_eq_sum_embeddings]
        exact Subtype.mem _
    | insert s S o ih =>
      intro a
      convert sub_mem (ih (y s * a)) (Submodule.smul_mem _ ⟨_, int s (y s)⟩ (ih a)) using 1
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      change _ = _ - (s (y s) : aux_sym_7787) • (_ : Fin n → aux_sym_7787)
      push_cast
      rw [Finset.prod_insert o, map_mul, smul_smul, ← sub_smul]
      congr 1
      ring
  have := key (Finset.univ.erase L.val) 1
  rw [Finset.sum_eq_single L.val (fun τ _ o => by
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨o, Finset.mem_univ _⟩) (sub_self _), zero_mul,
      zero_smul])
    fun o => (o (Finset.mem_univ _)).elim] at this
  generalize hu : (∏ s ∈ _, _ : aux_sym_7787) * _ = u at this
  have one : 1 ≤ ‖ι u‖ := by
    rw [← hu, show L.val (1 : 𝓞 L) = 1 from rfl, mul_one, map_prod, norm_prod]
    exact Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
      fun s m => hy s (Finset.ne_of_mem_erase m)
  convert Submodule.smul_mem _ ⟨u⁻¹, by
    rw [aux_lem_19938, map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ one⟩ this
  exact (inv_smul_smul₀ (fun o : u = 0 => by
    rw [o, map_zero, norm_zero] at one; exact one.not_gt one_pos) v).symm

theorem matrix_complex_eq_of_ring_hom_lem_2 {w : auxDef_10727 K} (E : aux_decl_879 w) (e : aux_sym_7787 →+* ℂ) {T : Type}
    {v : T → Fin n → aux_sym_7787}
    (int : ∀ t i, v t i ∈ aux_decl_438 E.e) (aux_sym_940 : ∀ (γ : auxDef_1946 K) t, ∃ t',
      γ.1 ∘ v t = v t')
    (fixed : ∀ γ : auxDef_1946 K, ringHomPrimeNormDef_6 E.e 1 γ.1 → ∀ t i, γ.1 (v t i) = v t i) :
    ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) aux_sym_7787) (B : Matrix (Fin n) (Fin m) aux_sym_7787),
      (∀ l i, A l i ∈ K) ∧
      (∀ t, B *ᵥ A *ᵥ v t = v t ∧ ∀ l, (A *ᵥ v t) l ∈ aux_decl_438 E.e) ∧ ∀ c : Fin m → ℂ,
        (∀ t, c ⬝ᵥ e ∘ (A *ᵥ v t) ∈ (aux_decl_438 E.e).toSubring.map e) → ∀ l,
          c l ∈ (aux_decl_438 E.e).toSubring.map e := by
  have val {a : K} : a ∈ aux_sym_5398 w ↔ (a : aux_sym_7787) ∈ aux_decl_438 E.e :=
    norm_iff_lem_36 ⟨E.p, E.e, E.above⟩
  let N := Submodule.span (aux_decl_438 E.e) (Set.range v)
  let M : Submodule (aux_sym_5398 w) (Fin n → aux_sym_5398 w) :=
    { carrier := {u | (fun i => ((u i : K) : aux_sym_7787)) ∈ N}
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun a _ => N.smul_mem ⟨_, val.1 a.2⟩ }
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun _ _) M
  obtain ⟨f, hf⟩ := (Matrix.of fun i l => ((b l).1 i : K)).mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (mulVec_injective_iff.2
      ((LinearIndependent.iff_fractionRing (aux_sym_5398 w) K).1
      (b.linearIndependent.map' ((Algebra.linearMap _ K).compLeft _ ∘ₗ M.subtype)
        (LinearMap.ker_eq_bot.2
        fun x y q => Subtype.ext (funext fun i => Subtype.ext (congrFun q i)))))))
  replace hf := congrArg (fun g => (LinearMap.toMatrix' g).map (algebraMap K aux_sym_7787)) hf
  simp only [LinearMap.toMatrix'_comp, ← toLin'_apply', LinearMap.toMatrix'_toLin',
    LinearMap.toMatrix'_id,
    Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at hf
  set A := (LinearMap.toMatrix' f).map (algebraMap K aux_sym_7787)
  set B := (Matrix.of fun i l => ((b l).1 i : K)).map (algebraMap K aux_sym_7787)
  refine ⟨m, A, B, fun _ _ => Subtype.mem _, fun t => ?_, fun c h l => ?_⟩
  · have := submodule_mem_of_ring_hom_prime_lem (M := N) (fun γ q => fixed γ q t) fun γ =>
      (aux_sym_940 γ t).elim fun t' q => Submodule.subset_span ⟨t', q.symm⟩
    generalize v t = u at this
    induction this using Submodule.span_induction with
    | mem u q =>
      have all : N ≤ Submodule.pi Set.univ fun _ =>
        LinearMap.range (Algebra.linearMap (aux_decl_438 E.e) aux_sym_7787) :=
        Submodule.span_le.2 (Set.range_subset_iff.2 fun t i _ => ⟨⟨_, int t i⟩, rfl⟩)
      let u' : M :=
        ⟨fun i => ⟨⟨u i, q.2 i⟩, val.2 ((all q.1 i trivial).elim fun z (r : z.1 = u i) =>
        r ▸ z.2 :)⟩, q.1⟩
      rw [show u = B *ᵥ fun l => ((b.repr u' l : K) : aux_sym_7787) from funext fun i => by
        refine (congrArg (fun z => ((z.1 i : K) : aux_sym_7787)) (b.sum_repr u')).symm.trans ?_
        generalize b.repr u' = c
        simp [B, mulVec, dotProduct, mul_comm],
        mulVec_mulVec _ A, hf, one_mulVec]
      exact ⟨rfl, fun l => val.1 (Subtype.mem _)⟩
    | zero => simp
    | add _ _ _ _ p q => exact ⟨by rw [mulVec_add, mulVec_add, p.1, q.1], fun l => by
        rw [mulVec_add]
        exact add_mem (p.2 l) (q.2 l)⟩
    | smul a _ _ p => exact ⟨by rw [mulVec_smul, mulVec_smul, p.1], fun l => by
        rw [mulVec_smul]
        exact mul_mem a.2 (p.2 l)⟩
  have all (u) (q : u ∈ N) : c ⬝ᵥ e ∘ (A *ᵥ u) ∈ (aux_decl_438 E.e).toSubring.map e := by
    induction q using Submodule.span_induction with
    | mem _ q => exact q.elim fun t r => r ▸ h t
    | zero => simp [dotProduct]
    | add _ _ _ _ p q =>
      simpa [mulVec_add, dotProduct, mul_add, Finset.sum_add_distrib,
        -Subring.mem_map] using add_mem p q
    | smul a u _ p =>
      rw [mulVec_smul, show e ∘ (a • A *ᵥ u) = e a • e ∘ (A *ᵥ u) from funext fun _ =>
        map_mul e _ _, dotProduct_smul]
      exact mul_mem ⟨a, a.2, rfl⟩ p
  have := all (B *ᵥ Pi.single l 1) (mulVec_single_one B l ▸ (b l).2)
  rw [mulVec_mulVec, hf, one_mulVec] at this
  simpa [dotProduct, Pi.single_apply, apply_ite e, -Subring.mem_map] using this

end AuxNs4304

end

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5197
namespace AuxNs4304

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace

private theorem aux_lem_15134 (X : Type) [TopologicalSpace X] [NoetherianSpace X] :
    Finite (Clopens X) := by
  have := (NoetherianSpace.finite_irreducibleComponents (α := X)).to_subtype
  let f (U : Clopens X) : Set (irreducibleComponents X) := {Z | Z.1 ⊆ (U : Set X)}
  have le {U V : Clopens X} (h : f U = f V) : U ≤ V := fun x hx =>
    (Set.ext_iff.1 h ⟨_, irreducibleComponent_mem_irreducibleComponents x⟩).1
      (isIrreducible_irreducibleComponent.2.isPreconnected.subset_isClopen U.isClopen ⟨x,
        mem_irreducibleComponent, hx⟩)
      mem_irreducibleComponent
  exact .of_injective _ fun U V h => le_antisymm (le h) (le h.symm)

private theorem of_scheme_lem_112 {κ : Type} [Field κ] [IsAlgClosed κ]
    (H : Over (Spec (.of κ))) [GrpObj H]
    [IsProper H.hom] (h : ∀ n : ℕ, n ≠ 0 → Surjective (𝟙 H ^ n).left) : ConnectedSpace H.left := by
  have := LocallyOfFiniteType.isLocallyNoetherian H.hom
  have := QuasiCompact.compactSpace_of_compactSpace H.hom
  have : IsNoetherian H.left := {}
  have := aux_lem_15134 H.left
  have := LocallyOfFiniteType.jacobsonSpace H.hom
  let o : Spec (.of κ) := IsLocalRing.closedPoint κ
  have point {C : Set H.left} (hC : IsClosed C) (ne : C.Nonempty) :
    ∃ x : 𝟙_ _ ⟶ H, x.left o ∈ C := by
    obtain ⟨z, hz, closed⟩ := nonempty_inter_closedPoints ne hC.isLocallyClosed
    exact ⟨Over.homMk _ (pointOfClosedPoint_comp H.hom z closed),
      (pointOfClosedPoint_apply H.hom z closed o).symm ▸ hz⟩
  let t (x : 𝟙_ _ ⟶ H) : H ⟶ H := 𝟙 H * toUnit H ≫ x
  let _ : MulAction (𝟙_ _ ⟶ H) (Clopens H.left) :=
    { smul x U := ⟨(t x).left ⁻¹' U, U.isClopen.preimage (t x).left.continuous⟩
      one_smul U :=
        Clopens.ext (congrArg (fun f : H ⟶ H => f.left ⁻¹' U) (show t 1 = 𝟙 H by simp [t]))
      mul_smul x y U :=
        Clopens.ext (congrArg (fun f : H ⟶ H => f.left ⁻¹' U) (show t (x * y) = t x ≫ t y by
        simp [t, comp_mul, _root_.mul_assoc, ← Category.assoc])) }
  have fixed (x : 𝟙_ _ ⟶ H) (U : Clopens H.left) : x • U = U := by
    have := h _ (Nat.card_pos (α := Equiv.Perm (Clopens H.left))).ne'
    have : IsClosedImmersion x.left :=
      isClosedImmersion_of_comp_eq_id (Y := Spec (.of κ)) H.hom _ (Over.w x)
    obtain ⟨y, hy⟩ :=
      point (C := (𝟙 H ^ Nat.card (Equiv.Perm (Clopens H.left))).left ⁻¹' Set.range x.left)
      (x.left.isClosedEmbedding.isClosed_range.preimage (Scheme.Hom.continuous _))
      ((Set.nonempty_of_mem (Set.mem_range_self o)).preimage (Scheme.Hom.surjective _))
    obtain rfl : y ≫ 𝟙 H ^ _ = x :=
      Over.OverMorphism.ext (ext_of_apply_closedPoint_eq H.hom (Over.w _) (Over.w _)
      (hy.choose_spec.symm.trans (congrArg x.left (Subsingleton.elim (α := Spec (.of κ)) _ _))))
    rw [comp_pow, ← MulAction.toPerm_apply, ← MulAction.toPermHom_apply, map_pow, pow_card_eq_one',
      Equiv.Perm.one_apply]
  refine { isPreconnected_univ := fun u v hu aux_sym_6589 cover ⟨a, _, ha⟩ ⟨b, _, hb⟩ => by_contra fun c => ?_
           toNonempty := ⟨η[H].left o⟩ }
  obtain rfl : v = uᶜ :=
    Set.ext fun z => ⟨fun p q => c ⟨z, trivial, q, p⟩, (cover trivial).resolve_left⟩
  obtain ⟨x, hx⟩ := point (isOpen_compl_iff.1 aux_sym_6589) ⟨a, ha⟩
  obtain ⟨y, hy⟩ := point hu.isClosed_compl ⟨b, hb⟩
  have : (x ≫ t (x⁻¹ * y)).left o ∈ u := (fixed (x⁻¹ * y) ⟨u, isOpen_compl_iff.1 aux_sym_6589, hu⟩).ge hx
  rw [show x ≫ t (x⁻¹ * y) = y by simp [t, comp_mul, ← Category.assoc]] at this
  exact hy this

variable {K : intermediateFieldDef_13} {A : SchemeStruct7 K} {O : ValuationSubring K}
    {G : Grp (Over (Spec (.of O)))}

private theorem aux_lem_16153 (A : SchemeStruct7 K) {n : ℕ} (n₀ : n ≠ 0) :
    IsDominant (𝟙 A.X ^ n).left := by
  refine ⟨dense_iff_inter_open.2 fun U hU ne => ?_⟩
  obtain ⟨_, ⟨P, rfl⟩, hP⟩ :=
    of_scheme_ring_hom_lem_5 (algebraMap K aux_sym_7787) A.X _ U isClosed_univ hU (by
      rwa [Set.univ_inter])
  obtain ⟨Q, rfl⟩ : ∃ Q, Q ≫ 𝟙 A.X ^ n = P :=
    ((aux_lem_20477 K (AuxNs4048.auxDef_3296 A) n n₀).1 P).imp fun Q h => by
    rw [comp_pow, Category.comp_id]
    exact h
  exact ⟨_, (hP ⟨IsLocalRing.closedPoint aux_sym_7787, rfl⟩).2, Q.left _, rfl⟩

theorem aux_lem_4587 [IsProper G.X.hom] [Flat G.X.hom]
    (φ : Grp.mk A.X ≅ (Over.pullback (schemeRingHomDef_6 O.subtype)).mapGrp.obj G) :
      GeometricallyConnected G.X.hom := by
  have power {S : Scheme} (f : S ⟶ _) (n : ℕ) :
      (Over.pullback f).map (𝟙 G.X ^ n) = 𝟙 ((Over.pullback f).mapGrp.obj G).X ^ n := by
    let _ : GrpObj ((Over.pullback f).obj G.X) := Functor.grpObjObj
    exact (map_pow (Over.pullback f).homMonoidHom _ n).trans
      (congrArg (· ^ n) ((Over.pullback f).map_id _))
  have aux_sym_1139 (n : ℕ) (n₀ : n ≠ 0) : Surjective (𝟙 G.X ^ n).left := by
    have := aux_lem_16593 O
    have := aux_lem_16153 A n₀
    have : IsIso φ.hom.hom.hom.left := (((Grp.forget _) ⋙ Over.forget _).mapIso φ).isIso_hom
    let f : A.X.left ⟶ pullback G.X.hom (schemeRingHomDef_6 O.subtype) := φ.hom.hom.hom.left
    have : IsIso f := this
    have e : φ.hom.hom.hom ≫ 𝟙 _ ^ n = (𝟙 _ ^ n) ≫ φ.hom.hom.hom := by
      rw [comp_pow, pow_comp, Category.comp_id, Category.id_comp]
    replace e : f ≫ ((Over.pullback _).map (𝟙 G.X ^ n)).left = (𝟙 A.X ^ n).left ≫ f :=
      congrArg Over.Hom.left ((congrArg _ (power _ n)).trans e)
    have : IsDominant ((f ≫ pullback.fst _ _) ≫ (𝟙 G.X ^ n).left) := by
      rw [show (f ≫ pullback.fst _ _) ≫ (𝟙 G.X ^ n).left = ((𝟙 A.X ^ n).left ≫ f) ≫ pullback.fst _
        _ by
        simp [← e, pullback.lift_fst]]
      infer_instance
    have := IsDominant.of_comp (f ≫ pullback.fst _ _) (𝟙 G.X ^ n).left
    have : IsProper ((𝟙 G.X ^ n).left ≫ G.X.hom) := by rwa [Over.w]
    have := IsProper.of_comp (𝟙 G.X ^ n).left G.X.hom
    exact surjective_of_isDominant_of_isClosed_range _ (Scheme.Hom.isClosedMap _).isClosed_range
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.2 fun k _ y => ?_⟩
  let i := schemeRingHomDef_6 (algebraMap k (AlgebraicClosure k))
  have : Surjective i := ⟨Function.surjective_to_subsingleton _⟩
  have : IsProper ((Over.pullback (i ≫ y)).mapGrp.obj G).X.hom :=
    inferInstanceAs (IsProper (pullback.snd _ _))
  have : ConnectedSpace (pullback G.X.hom (i ≫ y) :) := of_scheme_lem_112
    ((Over.pullback (i ≫ y)).mapGrp.obj G).X fun n n₀ =>
      power _ n ▸ MorphismProperty.overPullbackMap _ _ (aux_sym_1139 n n₀)
  exact ((pullbackLeftPullbackSndIso G.X.hom y i).inv ≫ pullback.fst _ _).surjective.connectedSpace
    (Scheme.Hom.continuous _)

end AuxNs4304

end

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5197 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open NumberField MvPolynomial

variable {K : intermediateFieldDef_13} {B : SchemeStruct7 K} {ι F : Type} [Field F] {c : AuxNs6103 B.X ι}
    {R : Subring F}

theorem AuxNs6103.AuxNs2941.aux_sym_372 {P : AlgebraicGeometry.Spec (.of F) ⟶ B.X.left} {x y : ι → F}
    (h : c.AuxNs2941 P x) : c.AuxNs2941 P y ↔ ∃ a : Fˣ, y = a • x :=
  AuxNs1505.AuxNs3792.iff_of_scheme_lem_14 ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩ h

theorem AuxNs6103.AuxNs2941.aux_sym_188 {e : aux_sym_7787 →+* ℂ} {P : AuxNs3789 B
    (e.comp (algebraMap K aux_sym_7787))} {x : ι → ℂ} {y : ι → aux_sym_7787}
    (h : c.AuxNs2941 P.schemeRingHomDef x) (hy : ∀ i, e (y i) = x i) :
      ∃ Q : algHomDef_172 B, c.AuxNs2941 Q.schemeRingHomDef y := by
  obtain rfl := funext hy
  exact (AuxNs1505.AuxNs3792.aux_sym_188 ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7,
    c.8⟩ (algebraMap K aux_sym_7787) e (P := P.aux_sym_4280) h).imp
    fun _ => And.left

theorem aux_iff_lem_2026 [NumberField K] {w : auxDef_10727 K} (E : aux_decl_879 w) (z : K) :
    z ∈ aux_sym_5398 w ↔ ‖E.e z‖ ≤ 1 := by
  have : w = aux_sym_9762.idealAlgHomNormDef_2 (E.e.comp (algebraMap K aux_sym_7787)) :=
    IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext E.above)
  exact (congrArg (z ∈ aux_sym_5398 ·) this).to_iff.trans (aux_sym_9762.norm_iff_lem_17 _)

theorem alg_hom_norm_lt_of_mvpoly_lem {p : ℕ} [Fact p.Prime] {ε : aux_sym_7787 →+* PadicAlgCl p} {O : Subring K}
    (mem : ∀ z : K, z ∈ O ↔ ‖ε (algebraMap K aux_sym_7787 z)‖ ≤ 1) {π : O} (hπ : Irreducible π) {y : ι →
      aux_sym_7787}
    (int : ∀ i, y i ∈ aux_decl_438 ε) {Φ Ψ : MvPolynomial ι O} {l : ℕ}
    (zero : aeval y (map O.subtype (Φ ^ l - C π * Ψ)) = 0) :
    ‖ε (eval₂ ((algebraMap K aux_sym_7787).comp O.subtype) y Φ)‖ < 1 := by
  have small : ‖ε (algebraMap K aux_sym_7787 π)‖ < 1 :=
    not_le.1 fun h => hπ.not_isUnit (.of_mul_eq_one ⟨(π : K)⁻¹, by
    rw [mem, map_inv₀, map_inv₀, norm_inv]
    exact inv_le_one_of_one_le₀ h⟩ (Subtype.ext (mul_inv_cancel₀ fun z =>
      hπ.ne_zero (Subtype.ext z))))
  rw [aeval_def, eval₂_map, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, sub_eq_zero] at zero
  refine lt_of_pow_lt_pow_left₀ l zero_le_one ?_
  rw [one_pow, ← norm_pow, ← map_pow, zero, map_mul, norm_mul]
  refine mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) small (aux_lem_19938.1 ?_)
  rw [eval₂_eq]
  exact sum_mem fun m _ => mul_mem (aux_lem_19938.2 ((mem _).1 (Ψ.coeff m).2)) (prod_mem fun i _ =>
    pow_mem (int i) _)

theorem aux_iff_lem_1512 {x : ι → F} {a : Fˣ} : AuxNs48 R (a • x) 1 ↔ AuxNs48 R x (a⁻¹ : Fˣ) := by
  simp [AuxNs48, Units.smul_def, div_eq_mul_inv, mul_comm]

section
variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ} {ψ : ι → auxDef_5114 (Fin g) →
    ℂ} {S : Type} [CommRing S]

private theorem aux_lem_157 {q : ℕ} {F : auxDef_5114 (Fin g) → ℂ} (h : AuxNs3529 X.Ω X.lattice q F) :
    AuxNs6166 (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : auxDef_12653 (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ auxDef_6338 (Fin g) :=
    ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • aux_sym_1429 l = aux_sym_10426 (2 • k • m) := by
    ext <;> simp [aux_sym_10426, aux_sym_1429, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

private theorem eval_of_mvpoly_complex_lem_12 {q : ℕ} (h : ∀ l, AuxNs3529 X.Ω X.lattice q (ψ l))
    {Q : MvPolynomial ι ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : AuxNs3529 X.Ω X.lattice (n * q) fun a => eval (ψ · a) Q := by
  refine ⟨(AuxNs6166.eval (w := fun _ => q) (x := fun a l => ψ l a) (fun l =>
    aux_lem_157 (h l)) fun d hd => ?_).aux_sym_5811,
    fun l hl => funext fun a => ?_⟩
  · rw [← hQ hd]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul]
  · have e : (ψ · a) = complexExpDef_7 ((q : ℝ) * auxDef_850 (aux_sym_10426 l) a) • (ψ ·
      (a + aux_sym_10426 l)) :=
      funext fun b => (congrFun ((h b).2 l hl) a).symm
    rw [e, eval_eq_lem_43 hQ, aux_decl_655, ← zpow_natCast, ← eq_of_complex_lem_295]
    push_cast
    rw [mul_assoc]

theorem complex_eval_of_mvpoly_lem_6 {q n : ℕ} (h : ∀ i, AuxNs3529 X.Ω X.lattice q (ψ i)) (f : S →+* ℂ)
    {Φ : MvPolynomial ι S} (hΦ : Φ.IsHomogeneous n) :
      AuxNs3529 X.Ω X.lattice (n * q) (fun a => eval₂ f (ψ · a) Φ) ∧
      ∀ z : ℂ, AuxNs3529 X.Ω X.lattice (n * q) (z • fun a => eval₂ f (ψ · a) Φ) := by
  have form := eval_of_mvpoly_complex_lem_12 h (hΦ.map f)
  simp only [eval_map] at form
  exact ⟨form, fun z => (matrixSubmoduleComplexDef_3 X.Ω X.lattice (n * q)).smul_mem z form⟩

theorem eval_of_mvpoly_ring_hom_lem_3 {σ : Γ} (h : ∀ i, AuxNs2310 σ.1 (X.action σ) (ψ i) (ψ i))
    {f : S →+* ℂ}
    (hf : ∀ s, σ.1 (f s) = f s) (Φ : MvPolynomial ι S) :
    AuxNs2310 σ.1 (X.action σ) (fun a => eval₂ f (ψ · a) Φ) fun a => eval₂ f (ψ · a) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C s => exact fun a => ⟨1, one_ne_zero, fun _ _ => by simp [hf]⟩
  | add p q hp hq =>
    intro a
    obtain ⟨⟨n, n₀, hn⟩, m, m₀, hm⟩ := And.intro (hp a) (hq a)
    exact ⟨n * m, mul_ne_zero n₀ m₀, fun a' k => by
      simp only [eval₂_add, map_add, hn a' (k.mono (mul_ne_zero n₀ m₀) (dvd_mul_right _ _)),
        hm a' (k.mono (mul_ne_zero n₀ m₀) (dvd_mul_left _ _))]⟩
  | mul_X p i hp => simpa only [eval₂_mul, eval₂_X, Pi.mul_def] using X.aux_lem_18120 hp (h i)

end

theorem ne_of_prime_lem_3 {r : ℕ} (hr : r.Prime) (scheme : numberFieldDef_120) (regular : numberFieldLocalRingRingHomDef)
    (iso : numberFieldDef_27) (h_step_14375 : matrixLocalRingSubringDef r) (retract : numberFieldMatrixRingHomDef r)
      (basis : numberFieldRingHomComplexDef_17)
    (bounded : numberFieldRingHomPrimeDef_6 r) (model : numberFieldSubmoduleRingHomDef) : numberFieldDef_214 (· ≠ r) := by
  intro K _ A w E ne good
  have : Algebra.IsAlgebraic ℚ aux_sym_7787 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e⟩ : Nonempty (aux_sym_7787 →+* ℂ) := ⟨(IsAlgClosed.lift : aux_sym_7787 →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨k, X, cont, aux_sym_4978, model⟩ := model K A e
  replace aux_sym_4978 := aux_sym_4978 w E r hr ne.symm good
  have nd : ¬ E.p ∣ r := fun d => ne ((Nat.prime_dvd_prime_iff_eq Fact.out hr).1 d)
  obtain ⟨W, N, Q', Q, q, n, κ, aux_sym_2932, bal⟩ := retract K e _ k X E.p E.e nd aux_sym_4978 cont
  obtain ⟨aux_sym_6518, -, -, low⟩ := bounded K e _ k X E.p E.e nd aux_sym_4978 cont
  obtain ⟨π, hπ⟩ : ∃ π : (aux_sym_5398 w).toSubring, Irreducible π :=
    IsDiscreteValuationRing.exists_irreducible (aux_sym_5398 w)
  have s₀ : 16 * r ^ 2 * q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ hr.ne_zero)) aux_sym_2932.ne_zero
  have even : Even (16 * r ^ 2 * q) := ⟨8 * r ^ 2 * q, by ring⟩
  obtain ⟨⟨m, ψ, b, rat⟩, step⟩ := basis K e _ k X w E r _ π hr.two_le s₀ even hπ aux_sym_4978 cont
    ⟨aux_sym_6518, fun z => (low 0).2.2.elim fun _ h => h.1 (by simp [z]), fun a => by
      have b₀ : auxDef_246 (Fin (auxDef_10826 A)) r := (low 0).2.2.choose
      simpa using (low (a - auxDef_8180 b₀)).2.1 b₀⟩
  obtain ⟨B, c, u, i, aux_sym_1139, co⟩ := model _ m ψ s₀ ⟨r ^ 2 * q, mul_assoc ..⟩ b.form (fun F h => by
    obtain ⟨x, rfl, -⟩ := b.aux_sym_2770 F h
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,
      rfl⟩)) rat
  refine iso K A B w i (scheme K B w _ c π hπ (regular K B w E e _ c π fun R _ hR => ?_))
  have key := h_step_14375 _ _ k _ X W N Q' Q q n κ _ R m ψ aux_sym_2932 bal
    (Subring.map_le_iff_le_comap.2 hR.ge) b
  refine ⟨fun P P' x y hx hy aux_sym_5889 gy => ?_, fun Φ Ψ d l hΦ hΨ rel P x hx aux_sym_5889 => ?_⟩
  · obtain ⟨⟨a, rfl⟩, a', rfl⟩ := And.intro (aux_sym_1139 P) (aux_sym_1139 P')
    obtain ⟨⟨μ, rfl⟩, ν, rfl⟩ := And.intro ((co a).aux_sym_372.1 hx) ((co a').aux_sym_372.1 hy)
    obtain ⟨ξ, h⟩ := (key a _ (aux_iff_lem_1512.1 aux_sym_5889)).1 a' _ (aux_iff_lem_1512.1 gy)
    exact ⟨(Units.mk0 ξ h.1)⁻¹ • (ψ · (a - a')), map_sub u a a' ▸ (co _).aux_sym_372.2 ⟨_, rfl⟩,
      aux_iff_lem_1512.2 h⟩
  obtain ⟨a, rfl⟩ := aux_sym_1139 P
  obtain ⟨μ, rfl⟩ := (co a).aux_sym_372.1 hx
  let f := (e.comp (algebraMap K aux_sym_7787)).comp (aux_sym_5398 w).toSubring.subtype
  have form := complex_eval_of_mvpoly_lem_6 b.form f hΦ
  have low : X.AuxNs5239 r ((aux_decl_438 E.e).toSubring.map e) ((f π)⁻¹ • fun a =>
    eval₂ f (ψ · a) Φ) := by
    intro j t ht
    choose y int hy using fun i => b.integral i j t ht
    obtain ⟨P, p⟩ := (co (aux_sym_10426 t)).aux_sym_188 hy
    rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
    have fix : ∀ (σ : ringHomSubgroupDef (e '' K)) s, σ.1 (f s) = f s :=
      fun σ s => σ.2 _ (Set.mem_image_of_mem e s.1.2)
    have val : eval₂ f (ψ · (aux_sym_10426 t)) Φ = e
      (eval₂ ((algebraMap K aux_sym_7787).comp (aux_sym_5398 w).toSubring.subtype) y Φ) := by
      rw [eval₂_comp_left, show e ∘ y = (ψ · (aux_sym_10426 t)) from funext hy, ← RingHom.comp_assoc]
    have lt := alg_hom_norm_lt_of_mvpoly_lem (O := (aux_sym_5398 w).toSubring) (aux_iff_lem_2026 E) hπ int (rel P y p)
    exact step _ (fun a => eval₂ f (ψ · a) Φ) ((even.pow_of_ne_zero two_ne_zero).mul_left d) form.1
      (fun σ => eval_of_mvpoly_ring_hom_lem_3 (rat σ) (fix σ) Φ) j t ht _ val lt
  have := (key a _ (aux_iff_lem_1512.1 aux_sym_5889)).2 d _ (form.2 _) low
  rw [Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val, inv_pow, div_inv_eq_mul, mul_assoc,
    ← div_eq_inv_mul, mul_comm] at this
  rwa [Units.smul_def, eval_eq_of_mvpoly_ring_hom_lem_26 _ hΦ]

end AuxNs4304

end
