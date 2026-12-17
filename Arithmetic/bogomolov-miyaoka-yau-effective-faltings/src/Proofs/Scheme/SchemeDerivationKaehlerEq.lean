import Proofs.Scheme.MeasureIntegralSchemeDefs
import Proofs.Derivation.DerivationKaehlerSubmoduleEqZero

noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
open CategoryTheory AlgebraicGeometry AuxNs2369 Limits AuxNs4431
namespace AuxNs3211

theorem change (hW : derivationAevalDef_2) {R R' B B' : Type} [CommRing R] [CommRing R'] [CommRing B] [CommRing B']
    [Algebra R R'] [Algebra R B] [Algebra R B'] [Algebra R' B'] [Algebra B B'] [IsScalarTower R R' B']
    [IsScalarTower R B B'] [Algebra.IsPushout R R' B B'] (δ : Derivation R B B) (hD : IsDualising2 δ) (hN : auxDef_4549 δ) :
    ∃ δ' : Derivation R' B' B', IsDualising2 δ' ∧ auxDef_4549 δ' ∧ ∀ x, δ' (algebraMap B B' x) = algebraMap B B' (δ x) := by
  obtain ⟨n, P, hP⟩ := hD
  let P' := (P.baseChange R').ofAlgEquiv (Algebra.IsPushout.equiv R R' B B')
  have aux_sym_6589 : ∀ i, P'.val i = algebraMap B B' (P.val i) := fun i => by
    change Algebra.IsPushout.equiv R R' B B' (1 ⊗ₜ P.val i) = _
    rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]
  have ha : ∀ p, MvPolynomial.aeval P'.val (MvPolynomial.map (algebraMap R R') p) =
      algebraMap B B' (MvPolynomial.aeval P.val p) := fun p => by
    rw [MvPolynomial.aeval_map_algebraMap, ← MvPolynomial.aeval_algebraMap_apply, funext aux_sym_6589]; rfl
  obtain ⟨δ', aux_sym_5513⟩ := (hW R' B').1 n P'
  have key : ∀ x, δ' (algebraMap B B' x) = algebraMap B B' (δ x) := fun x => by
    obtain ⟨p, rfl⟩ := P.aeval_val_surjective x
    rw [hP, ← ha, ← ha, aux_sym_5513]
    congr 1
    unfold jacobianWith_2
    rw [RingHom.map_det]
    congr 1
    ext1 i j
    refine Fin.cases ?_ (fun k => ?_) i <;> exact MvPolynomial.pderiv_map
  refine ⟨δ', ⟨n, P', aux_sym_5513⟩, ?_, key⟩
  have : Algebra.FormallyUnramified R (B ⧸ Ideal.span (.range δ)) := hN
  let Q := B' ⧸ Ideal.span (.range δ')
  have h0 : ∀ x, algebraMap B' Q (algebraMap B B' (δ x)) = 0 := fun x =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨_, key x⟩)
  let D := (KaehlerDifferential.D R' Q).compAlgebraMap B'
  have e : ∀ (s : B) (m : Ω[Q⁄R']), s • m = algebraMap B B' s • m := fun _ _ => (algebraMap_smul B' _ _).symm
  have h1 := eq_zero_of_derivation_ideal_lem (.range δ) ((D.restrictScalars R).compAlgebraMap B) (by
    rintro _ ⟨x, rfl⟩
    refine ⟨(congrArg (KaehlerDifferential.D R' Q) (h0 x)).trans (map_zero _), fun m => ?_⟩
    rw [e, ← algebraMap_smul Q, h0, zero_smul])
  have h2 : ∀ x, D x = 0 := fun x => by
    obtain ⟨p, rfl⟩ := P'.aeval_val_surjective x
    induction p using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.aeval_C, D.map_algebraMap]
    | add p q hp hq => rw [map_add, D.map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, D.leibniz, hp, MvPolynomial.aeval_X, aux_sym_6589, show D (algebraMap B B' _) = 0 from congr($h1 _)]; simp
  constructor
  rw [← Submodule.subsingleton_iff Q, ← subsingleton_iff_bot_eq_top, ← KaehlerDifferential.span_range_derivation,
    eq_comm, Submodule.span_eq_bot]
  rintro _ ⟨s, rfl⟩
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  exact h2 s

theorem aux_sym_7565 (hW : derivationAevalDef_2) {𝒳 𝒴 T T' : Scheme.{0}} {f : 𝒳 ⟶ T} {g : 𝒴 ⟶ T'} {p : 𝒴 ⟶ 𝒳} {q : T' ⟶ T}
    [IsAffineHom q] (H : IsPullback p g f q) {U δ} (h : AuxStruct170 f U δ) :
    ∃ δ', AuxStruct170 g (p ⁻¹ᵁ U) δ' ∧ ∀ a, δ' (p.app U a) = p.app U (δ a) := by
  obtain ⟨V, e, hU, hV, d, hd, hD, hN⟩ := h
  have : IsAffineHom p := MorphismProperty.of_isPullback (P := @IsAffineHom) H.flip ‹_›
  have e' : p ⁻¹ᵁ U ≤ g ⁻¹ᵁ q ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, ← H.w]
    exact fun x hx => e hx
  have hP := (isIso_pushoutSection_iff H le_rfl e (inf_eq_left.mpr e').symm).mp
    (isIso_pushoutSection_of_isAffineOpen H le_rfl e _ hV (hV.preimage q) hU)
  let := (f.appLE V U e).hom.toAlgebra
  let := (q.appLE V _ le_rfl).hom.toAlgebra
  let := (g.appLE _ _ e').hom.toAlgebra
  let := (p.appLE U _ le_rfl).hom.toAlgebra
  let := (f.appLE V U e ≫ p.appLE U _ le_rfl).hom.toAlgebra
  have : IsScalarTower Γ(T, V) Γ(𝒳, U) Γ(𝒴, p ⁻¹ᵁ U) := .of_algebraMap_eq' rfl
  have : IsScalarTower Γ(T, V) Γ(T', q ⁻¹ᵁ V) Γ(𝒴, p ⁻¹ᵁ U) := .of_algebraMap_eq' congr(CommRingCat.Hom.hom $(hP.w))
  have : Algebra.IsPushout Γ(T, V) Γ(T', q ⁻¹ᵁ V) Γ(𝒳, U) Γ(𝒴, p ⁻¹ᵁ U) :=
    CommRingCat.isPushout_iff_isPushout.mp hP.flip
  obtain ⟨d', h1, h2, h3⟩ := change hW (R' := Γ(T', q ⁻¹ᵁ V)) (B' := Γ(𝒴, p ⁻¹ᵁ U)) d hD hN
  refine ⟨d', ⟨_, e', hU.preimage p, hV.preimage q, d', fun _ => rfl, h1, h2⟩, fun a => ?_⟩
  rw [← hd, p.app_eq_appLE]
  exact h3 a

variable {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (b : A)

def mvpolyIdealRingHomDef_32 : auxDef_13011 b →+* auxDef_13011 (φ b) := Ideal.quotientMap _ (MvPolynomial.map φ) (by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
  simp [Ideal.mem_span_singleton_self])

theorem ideal_eq_lem_72 (j : Fin 2) : mvpolyIdealRingHomDef_32 φ b (Ideal.Quotient.mk _ (.X j)) = Ideal.Quotient.mk _ (.X j) :=
  congrArg (Ideal.Quotient.mk _) (MvPolynomial.map_X φ j)

theorem alg_hom_eq_lem_196 (a : A) : mvpolyIdealRingHomDef_32 φ b (algebraMap A _ a) = algebraMap A' _ (φ a) :=
  congrArg (Ideal.Quotient.mk _) (MvPolynomial.map_C φ a)

theorem eq_of_ideal_ring_hom_lem_2 {T : Type} [CommRing T] {s t : auxDef_13011 b →+* T}
    (h : ∀ a, s (algebraMap A _ a) = t (algebraMap A _ a))
    (h' : ∀ j, s (Ideal.Quotient.mk _ (.X j)) = t (Ideal.Quotient.mk _ (.X j))) : s = t :=
  Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext h h')

theorem alg_hom_lem : IsPushout (CommRingCat.ofHom (algebraMap A (auxDef_13011 b))) (CommRingCat.ofHom φ)
    (CommRingCat.ofHom (mvpolyIdealRingHomDef_32 φ b)) (CommRingCat.ofHom (algebraMap A' (auxDef_13011 (φ b)))) := by
  refine ⟨⟨CommRingCat.hom_ext (RingHom.ext (alg_hom_eq_lem_196 φ b))⟩, ⟨PushoutCocone.isColimitAux' _ fun s => ?_⟩⟩
  have c : ∀ a, s.inl.hom (algebraMap A (auxDef_13011 b) a) = s.inr.hom (φ a) := fun a => congr($(s.condition).hom a)
  let l : auxDef_13011 (φ b) →+* s.pt := Ideal.Quotient.lift _
    (MvPolynomial.eval₂Hom s.inr.hom fun j => s.inl.hom (Ideal.Quotient.mk _ (.X j)))
    ((Ideal.span_singleton_le_iff_mem (RingHom.ker _)).mpr (by
      rw [RingHom.mem_ker, map_sub, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
        ← c, ← map_mul, ← map_mul, sub_eq_zero]
      exact congrArg _ (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _))))
  have l1 : ∀ a, l (algebraMap A' _ a) = s.inr.hom a := fun a => MvPolynomial.eval₂Hom_C _ _ a
  have aux_sym_1247 : ∀ j, l (Ideal.Quotient.mk _ (.X j)) = s.inl.hom (Ideal.Quotient.mk _ (.X j)) :=
    fun j => MvPolynomial.eval₂Hom_X' _ _ j
  refine ⟨CommRingCat.ofHom l, CommRingCat.hom_ext (eq_of_ideal_ring_hom_lem_2 b (fun a => ?_) fun j => ?_),
    CommRingCat.hom_ext (RingHom.ext l1), fun {m} h1 h2 => CommRingCat.hom_ext (eq_of_ideal_ring_hom_lem_2 (φ b) (fun a => ?_) fun j => ?_)⟩
  · exact (congrArg l (alg_hom_eq_lem_196 φ b a)).trans ((l1 _).trans (c a).symm)
  · exact (congrArg l (ideal_eq_lem_72 φ b j)).trans (aux_sym_1247 j)
  · exact (congr($(h2).hom a)).trans (l1 a).symm
  · exact ((congrArg m.hom (ideal_eq_lem_72 φ b j)).symm.trans congr($(h1).hom (Ideal.Quotient.mk _ (.X j)))).trans (aux_sym_1247 j).symm

theorem aux_sym_118 {𝒳 𝒴 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of A)} {g : 𝒴 ⟶ Spec (.of A')} {p : 𝒴 ⟶ 𝒳}
    (H : IsPullback p g f (spec φ)) (y : 𝒴) (h : schemeMvpolyIdealDef f (p y) b) : schemeMvpolyIdealDef g y (φ b) := by
  obtain ⟨Y, u, v, z, _, aux_sym_6589, e, hz, hX⟩ := h
  have N := isPullback_SpecMap_of_isPushout _ _ _ _ (alg_hom_lem φ b)
  have B := (IsPullback.of_hasPullback u p).paste_vert H
  rw [e] at B
  obtain ⟨w, rfl, hw⟩ := Scheme.Pullback.exists_preimage_pullback z y hz
  have S := IsPullback.of_bot' B N
  refine ⟨Limits.pullback u p, pullback.snd u p, _, w, inferInstance,
    MorphismProperty.of_isPullback (P := @Etale) S aux_sym_6589, (N.lift_snd _ _ _).symm, hw, fun j => ?_⟩
  have := hX j
  rw [← Scheme.Hom.comp_apply, S.w] at this
  rw [← ideal_eq_lem_72 φ b j]
  exact this

end AuxNs3211
end aux_sym_5167.AuxNs6225.aux_sym_956
