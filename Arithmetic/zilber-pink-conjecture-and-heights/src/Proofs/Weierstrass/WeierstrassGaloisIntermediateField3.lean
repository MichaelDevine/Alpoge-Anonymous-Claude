import Mathlib
import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq
import Proofs.Weierstrass.WeierstrassPolyAlgHomNeZero
import Proofs.Weierstrass.WeierstrassMod2
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.F.WeierstrassGaloisNs2

open aux_sym_8266 aux_sym_8266.F Polynomial WeierstrassCurve.Affine

noncomputable section

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K}

local notation "w702044" => AlgebraicClosure K
local notation "φ" => algebraMap K (AlgebraicClosure K)

theorem aux_lem_28193 : @Algebra.IsAlgebraic ℚ aux_sym_7932 _ _ DivisionRing.toRatAlgebra := by
  have h := Algebra.IsAlgebraic.trans ℚ K aux_sym_7932
  convert h

theorem aux_lem_8005 : @IsAlgClosure ℚ aux_sym_7932 _ _ DivisionRing.toRatAlgebra _ := ⟨inferInstance, aux_lem_28193⟩

theorem intermediate_field_lem_67 (X : IntermediateField ℚ aux_sym_7932) :
    Normal ℚ (IntermediateField.normalClosure ℚ X aux_sym_7932) := by
  have := aux_lem_8005 (K := K)
  have hN : @Normal ℚ aux_sym_7932 _ _ DivisionRing.toRatAlgebra := IsAlgClosure.normal _ _
  exact normalClosure.normal ℚ X aux_sym_7932

theorem galois_intermediate_field_lem_2 (X : IntermediateField ℚ aux_sym_7932) :
    IsGalois ℚ (IntermediateField.normalClosure ℚ X aux_sym_7932) := by
  have := aux_lem_8005 (K := K)
  have hS : @Algebra.IsSeparable ℚ aux_sym_7932 _ _ DivisionRing.toRatAlgebra := IsAlgClosure.separable _ _
  have := Algebra.isSeparable_tower_bot_of_isSeparable ℚ (IntermediateField.normalClosure ℚ X aux_sym_7932) aux_sym_7932
  have := intermediate_field_lem_67 X
  exact IsGalois.mk

theorem intermediate_field_alg_hom_lem_6 (S S' : Set aux_sym_7932) (hS : S.Finite) (hS' : S'.Finite) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range (algebraMap K aux_sym_7932) ∪ S ∪ S')) := by
  have := aux_lem_28193 (K := K)
  have : Finite S := hS
  have : Finite S' := hS'
  rw [IntermediateField.adjoin_union, IntermediateField.adjoin_union]
  have h1 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have h_step_48525 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S') :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have h2 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range (algebraMap K aux_sym_7932))) := by
    have e : IntermediateField.adjoin ℚ (Set.range (algebraMap K aux_sym_7932)) =
        (algebraMap K aux_sym_7932).toRatAlgHom.fieldRange := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨a, rfl⟩
        exact ⟨a, rfl⟩
      · rintro _ ⟨a, rfl⟩
        exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
    rw [e]
    exact LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField _).toLinearEquiv
  infer_instance

theorem aux_lem_27281 (fr : Frame W) (T : aux_sym_3628 W) {x : aux_sym_7932}
    (hx : x ∈ Set.range (algebraMap K aux_sym_7932) ∪ Set.range fr.e ∪ {fr.s, fr.auxDef_1484.s, fr.auxDef_4195.s,
      aux_sym_10735 (fr.aux_sym_283 T), aux_sym_3429 (fr.aux_sym_283 T), aux_sym_10735 (fr.auxDef_1484.aux_sym_283 T), aux_sym_3429 (fr.auxDef_1484.aux_sym_283 T), aux_sym_10735 (fr.auxDef_4195.aux_sym_283 T),
      aux_sym_3429 (fr.auxDef_4195.aux_sym_283 T)}) : x ∈ aux_sym_10258 fr T :=
  IntermediateField.le_normalClosure _ (IntermediateField.subset_adjoin _ _ hx)

theorem aux_lem_6283 (fr : Frame W) (T : aux_sym_3628 W) : FiniteDimensional ℚ (aux_sym_10258 fr T) := by
  have := intermediate_field_alg_hom_lem_6 (Set.range fr.e) ({fr.s, fr.auxDef_1484.s, fr.auxDef_4195.s, aux_sym_10735 (fr.aux_sym_283 T), aux_sym_3429 (fr.aux_sym_283 T),
    aux_sym_10735 (fr.auxDef_1484.aux_sym_283 T), aux_sym_3429 (fr.auxDef_1484.aux_sym_283 T), aux_sym_10735 (fr.auxDef_4195.aux_sym_283 T), aux_sym_3429 (fr.auxDef_4195.aux_sym_283 T)} : Set aux_sym_7932)
    (Set.finite_range _) (Set.toFinite _)
  unfold aux_sym_10258
  infer_instance

theorem number_field_lem_3 (fr : Frame W) (T : aux_sym_3628 W) : NumberField (aux_sym_10258 fr T) :=
  { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (aux_sym_10258 fr T)).injective
    to_finiteDimensional := aux_lem_6283 fr T }

theorem galois_lem_3 (fr : Frame W) (T : aux_sym_3628 W) : IsGalois ℚ (aux_sym_10258 fr T) := by
  unfold aux_sym_10258
  exact galois_intermediate_field_lem_2 _

theorem aux_lem_14276 (fr : Frame W) (y : aux_sym_7932)
    (hy : y ∈ W.twoTorsionPolynomial.toPoly.rootSet aux_sym_7932) : ∃ i, y = fr.e i := by
  have h := ((mem_rootSet).1 hy).2
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C,
    aeval_X, map_ofNat] at h
  have hb2 : φ W.b₂ = φ W.a₁ ^ 2 + 4 * φ W.a₂ := by
    simp only [WeierstrassCurve.b₂, map_add, map_mul, map_pow, map_ofNat]
  have h_step_34045 : φ W.b₄ = 2 * φ W.a₄ + φ W.a₁ * φ W.a₃ := by
    simp only [WeierstrassCurve.b₄, map_add, map_mul, map_ofNat]
  have h_step_30172 : φ W.b₆ = φ W.a₃ ^ 2 + 4 * φ W.a₆ := by
    simp only [WeierstrassCurve.b₆, map_add, map_mul, map_pow, map_ofNat]
  obtain ⟨v2, aux_sym_5719, v6⟩ := aux_sym_8266.C.AuxNs3161.aux_eq_lem_11359 fr
  rw [hb2, h_step_34045, h_step_30172, v2, aux_sym_5719, v6] at h
  have h3 : 4 * ((y - fr.e 0) * ((y - fr.e 1) * (y - fr.e 2))) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h3 with h4 | h4
  · norm_num at h4
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact ⟨0, sub_eq_zero.1 h5⟩
  rcases mul_eq_zero.1 h5 with aux_sym_10106 | aux_sym_10106
  · exact ⟨1, sub_eq_zero.1 aux_sym_10106⟩
  · exact ⟨2, sub_eq_zero.1 aux_sym_10106⟩

theorem aux_mem_lem_104 (fr : Frame W) (T : aux_sym_3628 W) (x : aux_sym_7932) (hx : x ∈ aux_sym_7328 W) : x ∈ aux_sym_10258 fr T := by
  let X := IntermediateField.adjoin ℚ (Set.range (algebraMap K aux_sym_7932) ∪ Set.range fr.e ∪
    {fr.s, fr.auxDef_1484.s, fr.auxDef_4195.s, aux_sym_10735 (fr.aux_sym_283 T), aux_sym_3429 (fr.aux_sym_283 T), aux_sym_10735 (fr.auxDef_1484.aux_sym_283 T), aux_sym_3429 (fr.auxDef_1484.aux_sym_283 T),
      aux_sym_10735 (fr.auxDef_4195.aux_sym_283 T), aux_sym_3429 (fr.auxDef_4195.aux_sym_283 T)})
  let X' : IntermediateField K aux_sym_7932 := X.toSubfield.toIntermediateField
    (fun r => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨r, rfl⟩)))
  have h1 : ∀ y, y ∈ X → y ∈ X' := fun y h => h
  have h2 : ∀ y, y ∈ X' → y ∈ X := fun y h => h
  have hle : aux_sym_7328 W ≤ X' := by
    unfold aux_sym_7328
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    obtain ⟨i, rfl⟩ := aux_lem_14276 fr y hy
    exact h1 _ (IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inr ⟨i, rfl⟩)))
  exact IntermediateField.le_normalClosure X (h2 _ (hle hx))

theorem eq_of_intermediate_field_lem_40 [W.IsElliptic] (E : IntermediateField ℚ aux_sym_7932) (fr' : Frame W) (T : aux_sym_3628 W)
    (hl : fr'.lam ∈ E) (hx : aux_sym_10735 (fr'.aux_sym_283 T) ∈ E) (hy : aux_sym_3429 (fr'.aux_sym_283 T) ∈ E) :
    ∃ aux_sym_2321 : (aux_sym_7379 (⟨fr'.lam, hl⟩ : E)).toAffine.Point, addOrderOf aux_sym_2321 = addOrderOf T ∧
      ((aux_sym_10735 aux_sym_2321 : E) : aux_sym_7932) = aux_sym_10735 (fr'.aux_sym_283 T) ∧ ((aux_sym_3429 aux_sym_2321 : E) : aux_sym_7932) = aux_sym_3429 (fr'.aux_sym_283 T) := by
  classical
  obtain ⟨_, aux_sym_1264, hbij⟩ := aux_sym_8266.C.aux_lem_33484 K W fr'
  have h_step_26621 : addOrderOf (fr'.aux_sym_283 T) = addOrderOf T :=
    addOrderOf_injective (AddMonoidHom.mk' fr'.aux_sym_283 aux_sym_1264) hbij.1 T
  obtain ⟨m, hm, hms⟩ := aux_sym_8266.C.aux_lem_3361 E aux_sym_7932 (algebraMap E aux_sym_7932) ⟨fr'.lam, hl⟩
  rw [← h_step_26621]
  generalize fr'.aux_sym_283 T = P at hx hy ⊢
  cases P with
  | zero =>
    refine ⟨0, ?_, rfl, rfl⟩
    show addOrderOf (0 : (aux_sym_7379 (⟨fr'.lam, hl⟩ : E)).toAffine.Point) = addOrderOf (0 : (aux_sym_7379 fr'.lam).toAffine.Point)
    simp
  | some x y h =>
    have hW : (aux_sym_7379 (⟨fr'.lam, hl⟩ : E)).toAffine.map (algebraMap E aux_sym_7932) = (aux_sym_7379 fr'.lam).toAffine := by
      ext <;> simp [aux_sym_7379, aux_decl_67]
    have h' : (aux_sym_7379 (⟨fr'.lam, hl⟩ : E)).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ := by
      refine ((aux_sym_7379 (⟨fr'.lam, hl⟩ : E)).toAffine.map_nonsingular (algebraMap E aux_sym_7932).injective
        ⟨x, hx⟩ ⟨y, hy⟩).1 ?_
      rw [hW]
      exact h
    refine ⟨.some ⟨x, hx⟩ ⟨y, hy⟩ h', ?_, rfl, rfl⟩
    obtain ⟨_, he⟩ := hms ⟨x, hx⟩ ⟨y, hy⟩ h'
    rw [← addOrderOf_injective m hm, he]
    rfl

end

end aux_sym_8266.F.WeierstrassGaloisNs2

namespace aux_sym_8266.F

open aux_sym_8266.F.WeierstrassGaloisNs2

theorem aux_lem_11077 : weierstrassGaloisNumberFieldDef := by
  intro K _ _ W _ N T hS fr
  refine ⟨number_field_lem_3 fr T, galois_lem_3 fr T, fun x hx => aux_mem_lem_104 fr T x hx, ?_⟩
  intro fr' h_step_28823
  have he : ∀ j, fr.e j ∈ aux_sym_10258 fr T := fun j => aux_lem_27281 fr T (Or.inl (Or.inr ⟨j, rfl⟩))
  have key : ∀ fr' : Frame W, (∀ j, fr'.e j ∈ aux_sym_10258 fr T) → aux_sym_10735 (fr'.aux_sym_283 T) ∈ aux_sym_10258 fr T →
      aux_sym_3429 (fr'.aux_sym_283 T) ∈ aux_sym_10258 fr T →
      ∃ (hl : fr'.lam ∈ aux_sym_10258 fr T) (aux_sym_2321 : (aux_sym_7379 (⟨fr'.lam, hl⟩ : aux_sym_10258 fr T)).toAffine.Point),
        addOrderOf aux_sym_2321 = N ∧ ((aux_sym_10735 aux_sym_2321 : aux_sym_10258 fr T) : AlgebraicClosure K) = aux_sym_10735 (fr'.aux_sym_283 T) ∧
          ((aux_sym_3429 aux_sym_2321 : aux_sym_10258 fr T) : AlgebraicClosure K) = aux_sym_3429 (fr'.aux_sym_283 T) := by
    intro fr' aux_sym_7719 hx hy
    have hl : fr'.lam ∈ aux_sym_10258 fr T := div_mem (sub_mem (aux_sym_7719 2) (aux_sym_7719 0)) (sub_mem (aux_sym_7719 1) (aux_sym_7719 0))
    obtain ⟨aux_sym_2321, h1, h2, h3⟩ := eq_of_intermediate_field_lem_40 (aux_sym_10258 fr T) fr' T hl hx hy
    exact ⟨hl, aux_sym_2321, h1.trans hS.2.1, h2, h3⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h_step_28823
  rcases h_step_28823 with rfl | rfl | rfl
  · exact key _ he (aux_lem_27281 _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      (aux_lem_27281 _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact key _ (fun j => he _) (aux_lem_27281 _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      (aux_lem_27281 _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  · exact key _ (fun j => he _)
      (aux_lem_27281 _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      (aux_lem_27281 _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))

theorem aux_lem_23692 : weierstrassNumberFieldPolyDef := by
  intro K _ _ W _ N T hS fr n hn g hg
  have aux_sym_1264 : aux_sym_8266.F.WeierstrassIntermediateFieldNs3.weierstrassNumberFieldDef_5 := fun K _ _ W _ fr => (aux_sym_8266.C.aux_lem_33484 K W fr).2.1
  rw [← InfiniteGalois.fixedField_fixingSubgroup (aux_sym_7328 W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  have he : ∀ j, σ (fr.e j) = fr.e j := fun j => hσ _ (fr.aux_sym_10782 j)
  have h_step_27942 : g.map (σ : AlgebraicClosure K →+* AlgebraicClosure K) = g := by
    ext i
    rw [Polynomial.coeff_map]
    exact hσ _ (hg i)
  have key : ∀ a, σ (g.eval a) = g.eval (σ a) := fun a => by
    conv_rhs => rw [← h_step_27942]
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_at_apply (p := g) (σ : AlgebraicClosure K →+* AlgebraicClosure K) a).symm
  have e1 := AddEquiv.map_finsum_mem σ.toRingEquiv.toAddEquiv (fun Q => g.eval (aux_sym_10735 Q))
    (aux_sym_8266.F.WeierstrassIntermediateFieldNs3.aux_lem_8049 aux_sym_1264 hS fr hn)
  change σ.toRingEquiv.toAddEquiv (∑ᶠ S ∈ auxDef_8330 fr.lam (fr.aux_sym_10149 N T n), g.eval (aux_sym_10735 S)) = _
  rw [e1]
  apply finsum_mem_eq_of_bijOn (aux_sym_8266.F.WeierstrassIntermediateFieldNs3.conj σ (aux_sym_8266.F.WeierstrassIntermediateFieldNs3.eq_of_alg_hom_lem_158 fr σ he))
    (aux_sym_8266.F.WeierstrassIntermediateFieldNs3.of_alg_hom_lem_136 aux_sym_1264 hS fr n σ he)
  intro Q _
  rw [aux_sym_8266.F.WeierstrassIntermediateFieldNs3.eq_of_alg_hom_lem_161]
  exact key _

end aux_sym_8266.F
