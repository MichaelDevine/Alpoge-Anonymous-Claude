import Proofs.General.AuxDefs6

set_option autoImplicit false
open MvPolynomial
namespace aux_sym_7646

theorem aux_lem_29205 : AuxStruct206 → ringHomDef_35 → algHomDef_56 → AuxNs332 → derivationAlgHomComplexDef_5 → auxDef_14060 → mvpolyComplexEvalDef_35 → auxDef_10248 := by
  intro aux_sym_6199 aux_sym_8265 gg tg fl aux_sym_6762 ga s N n d a b θ tor
  obtain ⟨⟨e, -, he⟩, tb⟩ := aux_sym_6199.aux_sym_6351 s N d
  have aux_sym_7769 : ∀ (k A : Type) [Field k] [CommRing A] [Algebra k A] (D : Derivation k A A) (F : aux_sym_6570 s N A) β α,
      (aux_sym_6351 d (derivationCoeffSumDef D F) β).coeff α = D (F.coeff (e β α)) := fun k A _ _ _ D F β α =>
    (he A _ β α).trans (((aux_sym_6199.aux_sym_6299 s N A F).2.2.2.2.2.2.2.2.2 k D).1 _)
  refine ⟨⟨fun _ _ F => AuxNs2921 n d a b F, fun _ _ F h => ⟨h.aux_sym_3079, h.nice.1, h.trans⟩,
    fun L _ _ F g h => (((aux_sym_8265 s N n d a b L F).1 h).1 g).1, fun K L _ _ _ φ F => (aux_sym_8265 s N n d a b K F).2 L φ,
    fun A E _ _ _ _ _ _ F h => (gg s N n d a b A E F h).imp fun u x => ⟨x.1, fun L _ φ y _ => x.2 L φ y⟩,
    fun p k E _ _ _ _ F₀ δ₀ aux_sym_3431 hyp => ?_⟩, fun _ _ _ => Iff.rfl⟩
  haveI : CharZero k := (algebraMap k ℂ).charZero
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨T₁, f₁, h₁⟩ := aux_sym_6199.aux_sym_9210 N d p E _ (aux_sym_6351 d F₀) (fun i => aux_sym_6351 d (derivationCoeffSumDef (δ₀ i) F₀))
    (fun β => ⟨(tb E F₀ aux_sym_3431.aux_sym_3079).1 β, fun i =>
      (tb E _ (((aux_sym_6199.aux_sym_6299 s N E F₀).2.2.2.2.2.2.2.2.2 k (δ₀ i)).2.1 d aux_sym_3431.aux_sym_3079)).1 β⟩) (fun v aux_sym_6589 => by
    have e1 : ∑ i, v i • aux_sym_6351 d (derivationCoeffSumDef (δ₀ i) F₀) = aux_sym_6351 d (derivationCoeffSumDef (∑ i, v i • δ₀ i) F₀) := funext fun β =>
      MvPolynomial.ext _ _ fun α => by
        rw [Finset.sum_apply, coeff_sum, aux_sym_7769]
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
          (map_sum ((Pi.evalAddMonoidHom (fun _ : E => E) (F₀.coeff (e β α))).comp Derivation.coeFnAddMonoidHom) _ _).symm
        rw [Pi.smul_apply, coeff_smul, aux_sym_7769]
        rfl
    obtain ⟨Y, hY⟩ := tg s N n d a b k E F₀ _ aux_sym_3431 (e1 ▸ aux_sym_6589)
    exact hyp v Y hY)
  obtain ⟨T₂, f₂, h₂⟩ := aux_sym_6199.fld_2355 N n d a b E _ (aux_sym_6351 d F₀) aux_sym_3431.nice.1
  refine ⟨T₁ ∪ T₂, f₁.union f₂, fun A F δ fg hT hF hδ φ => ?_⟩
  subst hF
  have sub : ∀ x ∈ T₁ ∪ T₂, x ∈ Set.range (A.val : A →+* E) := fun x m => ⟨⟨x, hT m⟩, rfl⟩
  have c1 : aux_sym_10091 (A.val : A →+* E) (aux_sym_6351 d F) = aux_sym_6351 d (map (A.val : A →+* E) F) := funext fun β =>
    MvPolynomial.ext _ _ fun α => by rw [aux_sym_10091, coeff_map, he, he, coeff_map]
  have c2 : ∀ i, aux_sym_10091 (A.val : A →+* E) (aux_sym_6351 d (derivationCoeffSumDef (δ i) F)) = aux_sym_6351 d (derivationCoeffSumDef (δ₀ i) (map (A.val : A →+* E) F)) := fun i =>
    funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [aux_sym_10091, coeff_map, aux_sym_7769, aux_sym_7769, coeff_map]
      exact hδ i _
  have aux_sym_425 := h₂ A _ (aux_sym_6351 d F) Subtype.val_injective (fun x m => sub x (.inr m)) c1
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 fg
  refine Fintype.linearIndependent_iff.2 fun v aux_sym_6589 => congrFun (h₁ A _ (aux_sym_6351 d F) (fun i => aux_sym_6351 d (derivationCoeffSumDef (δ i) F))
    Subtype.val_injective (fun x m => sub x (.inl m)) c1 c2 ℂ (φ : A →+* ℂ) v ?_)
  obtain ⟨r, Φ, aux_sym_6612, rfl, hΦ⟩ := fl p k A δ φ v
  obtain ⟨aux_sym_1323, aux_sym_1492⟩ := aux_sym_6762 s N n d a b 1 k A F _ Φ aux_sym_425 Metric.isOpen_ball fun x => (hΦ x).1
  replace aux_sym_1492 := aux_sym_1492 p δ v 0 (fun _ => 1) fun x => (hΦ x).2
  obtain ⟨Y, aux_sym_2778, y2⟩ := tor 1 _ _ aux_sym_1323 0 (Metric.mem_ball_self aux_sym_6612) (fun _ => 1) (by
    rw [aux_sym_5344, aux_sym_1492, map_sum]
    simpa only [map_smul, derivationRingHomAlgHomDef_9] using aux_sym_6589)
  rw [aux_sym_1492] at y2
  have aux_sym_4243 := ((aux_sym_6199.gen N A _ (aux_sym_6351 d F)).2.2.2 ℂ (Φ 0 : A →+* ℂ)).2.2.2 n d a b aux_sym_425
  exact ga N _ d _ _ _ Y aux_sym_4243.1 aux_sym_4243.2.1 aux_sym_2778 y2

end aux_sym_7646
