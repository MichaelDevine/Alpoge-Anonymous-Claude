import Proofs.Scheme.SchemeIntermediateFieldNumberField4

namespace AuxNs4304

open CategoryTheory AlgebraicGeometry SchemeGaloisNs Limits

private theorem aux_le_lem_110 {F : Type} [Field F] (A : AuxNs4256 F) {g : ℕ} (hg : topologicalKrullDim A.X.left ≤ g) : dim A ≤ g := by
  unfold dim
  generalize topologicalKrullDim A.X.left = k at hg
  induction k using WithBot.recBotCoe with
  | bot => simp
  | coe k =>
    have : k ≤ (g : ℕ∞) := by exact_mod_cast hg
    simpa using ENat.toNat_le_of_le_natCast this

private theorem eq_of_ring_hom_lem_157 {F K : Type} [Field F] [Field K] (φ : F ≃+* K) (A : AuxNs4256 F) :
    dim (auxDef_276 φ.toRingHom A) = dim A := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  have e : topologicalKrullDim (pullback A.X.hom (schemeRingHomDef_27 φ.toRingHom) : Scheme) = topologicalKrullDim A.X.left :=
    IsHomeomorph.topologicalKrullDim_eq _
      (Scheme.homeoOfIso (asIso (pullback.fst A.X.hom (schemeRingHomDef_27 φ.toRingHom)))).isHomeomorph
  exact congrArg (fun k : WithBot ℕ∞ => (k.unbotD 0).toNat) e

private theorem aux_le_lem_3233 {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (inj : Function.Injective f) :
    {P : G | IsOfFinAddOrder P}.encard ≤ {P : H | IsOfFinAddOrder P}.encard := by
  rw [← inj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨P, hP, rfl⟩
  exact AddMonoidHom.isOfFinAddOrder _ hP

private theorem ring_hom_le_lem_9 {F K : Type} [Field F] [Field K] (j : F →+* K) [Epi (schemeRingHomDef_27 j)] (A : AuxNs4256 F) :
    {P : aux_sym_3628 A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : aux_sym_3628 (auxDef_276 j A) (RingHom.id K) | IsOfFinAddOrder P}.encard := by
  obtain ⟨u, -⟩ := aux_eq_lem_10854 j A (RingHom.id K)
  refine le_trans (aux_le_lem_3233
    (aux_sym_3628.map A (i := RingHom.id F) (i' := (RingHom.id K).comp j) j (RingHom.ext fun _ => rfl))
    fun P Q e => aux_sym_3628.ext ?_) (aux_le_lem_3233 u.toAddMonoidHom u.injective)
  have k : schemeRingHomDef_27 j ≫ P.aux_decl_92 = schemeRingHomDef_27 j ≫ Q.aux_decl_92 := congrArg aux_sym_3628.aux_decl_92 e
  exact (cancel_epi _).1 k

private theorem ring_hom_le_lem_6 {F K : Type} [Field F] [Field K] (φ : F ≃+* K) (A : AuxNs4256 F) :
    {P : aux_sym_3628 A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : aux_sym_3628 (auxDef_276 φ.toRingHom A) (RingHom.id K) | IsOfFinAddOrder P}.encard := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  exact ring_hom_le_lem_9 φ.toRingHom A

theorem AuxNs2451.aux_le_lem_121 {g d t : ℕ} (h : AuxNs2451 g d t) (F : Type) [Field F] [NumberField F] (A : AuxNs4256 F)
    (hd : Module.finrank ℚ F ≤ d) (hg : topologicalKrullDim A.X.left ≤ g) :
    {P : aux_sym_3628 A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤ t := by
  have := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨K, ⟨φ⟩⟩ : ∃ K : AuxStruct297, Nonempty (F ≃ₐ[ℚ] K) :=
    ⟨(IsAlgClosed.lift : F →ₐ[ℚ] aux_sym_4014).fieldRange, ⟨AlgEquiv.ofInjectiveField (IsAlgClosed.lift : F →ₐ[ℚ] aux_sym_4014)⟩⟩
  have fin : FiniteDimensional ℚ K := φ.toLinearEquiv.finiteDimensional
  have : NumberField K := {}
  have hK : Module.finrank ℚ K ≤ d := φ.toLinearEquiv.finrank_eq.symm.trans_le hd
  exact (ring_hom_le_lem_6 φ.toRingEquiv A).trans
    (h K _ hK ((eq_of_ring_hom_lem_157 φ.toRingEquiv A).trans_le (aux_le_lem_110 A hg))).1

end AuxNs4304
