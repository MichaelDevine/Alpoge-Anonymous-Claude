module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixEqZero
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixEq7
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixEq10
public import Proofs.NumberField.NumberFieldMatrixFinrankNeZero5

@[expose] public section

namespace AuxNs3019.AuxNs273

open AuxNs3019 aux_sym_4157 NumberField Module Matrix
open scoped MatrixGroups Classical

private theorem weierstrass_eq_of_alg_hom_lem_2 {R S A B : Type} [CommRing R] [CommRing S] [Field A] [Field B]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A] [Algebra R B] [Algebra S B]
    [IsScalarTower R S B] {V : WeierstrassCurve R} (f : A →ₐ[S] B)
    (P : (V.baseChange A).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := V) f P).xRep 0 = f (P.xRep 0) := by
  cases P with
  | zero => exact (map_one f).symm
  | some h => rfl

private theorem weierstrass_eq_of_alg_hom_lem {R S A : Type} [CommRing R] [CommRing S] [Field A]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A] {V : WeierstrassCurve R}
    (f : A →ₐ[S] A) (hf : ∀ x, f x = x) (P : (V.baseChange A).toAffine.Point) :
    WeierstrassCurve.Affine.Point.map (W' := V) f P = P := by
  cases P with
  | zero => rfl
  | some h => simp only [WeierstrassCurve.Affine.Point.map_some, hf]

private theorem ne_zero_of_weierstrass_lem_10 (h_step_9551 : weierstrassDef_73) {L : Type} [Field L]
    {A B : WeierstrassCurve L} {C : WeierstrassCurve.VariableChange L} (h : C • A = B) :
    ∃ ψ : B.toAffine.Point ≃+ A.toAffine.Point, ∀ P, P ≠ 0 →
      (ψ P).xRep 0 = (C.u : L) ^ 2 * P.xRep 0 + C.r := by
  subst h
  exact h_step_9551 L A C

private theorem eq_of_weierstrass_lem_6 {L : Type} [Field L] (E : WeierstrassCurve L) [E.IsElliptic] :
    aux_sym_4971 E = E.j := by
  rw [WeierstrassCurve.j_eq, aux_sym_4971, div_eq_inv_mul]

private theorem eq_of_weierstrass_ring_hom_lem_12 {L M : Type} [Field L] [Field M] (E : WeierstrassCurve L) (f : L →+* M) :
    aux_sym_4971 (E.map f) = f (aux_sym_4971 E) := by
  simp only [aux_sym_4971, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]

theorem finrank_alg_hom_le_of_weierstrass_lem (h_step_9551 : weierstrassDef_73) {K F : Type} [Field K]
    [Field F] [CharZero K] [Algebra K F] [FiniteDimensional K F] {p : ℕ} [Fact p.Prime]
    {V : WeierstrassCurve K} {W : WeierstrassCurve F} (hV : V.Δ ≠ 0) (hW : W.Δ ≠ 0)
    (hj : algebraMap K F (aux_sym_4971 V) = aux_sym_4971 W) (aux_sym_1391 : aux_sym_4971 W ≠ 0) (hj₁ : aux_sym_4971 W ≠ 1728)
    {aux_sym_10544 : (Fin 2 → ZMod p) →+ auxDef_4766 V} (h_step_36868 : weierstrassZmodDef_3 V p aux_sym_10544) :
    ∃ (h_step_35953 : (Fin 2 → ZMod p) →+ auxDef_4766 W) (h_step_39866 : weierstrassZmodDef_3 W p h_step_35953)
      (ρ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)),
      ((aux_sym_10531 h_step_36868).comp ρ).range.relIndex (aux_sym_10531 h_step_36868).range ≤ finrank K F ∧
        ∀ σ, aux_sym_10531 h_step_36868 (ρ σ) = aux_sym_10531 h_step_39866 σ ∨ aux_sym_10531 h_step_36868 (ρ σ) = -aux_sym_10531 h_step_39866 σ := by
  obtain ⟨ι, ρ, h_step_5537, h_step_8417, hρ⟩ := finrank_alg_hom_ne_zero_lem_2 K F
  have h_step_38991 : (V.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (algebraMap K (AlgebraicClosure F)).injective).mpr hV
  have h_step_24408 : (W.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr hW
  have h_step_36254 : aux_sym_4971 (V.baseChange (AlgebraicClosure F)) = aux_sym_4971 (W.baseChange (AlgebraicClosure F)) := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, eq_of_weierstrass_ring_hom_lem_12, eq_of_weierstrass_ring_hom_lem_12, ← hj,
      ← IsScalarTower.algebraMap_apply]
  have : (V.baseChange (AlgebraicClosure F)).IsElliptic := ⟨isUnit_iff_ne_zero.mpr h_step_38991⟩
  have : (W.baseChange (AlgebraicClosure F)).IsElliptic := ⟨isUnit_iff_ne_zero.mpr h_step_24408⟩
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq (V.baseChange (AlgebraicClosure F))
    (W.baseChange (AlgebraicClosure F)) (by rw [← eq_of_weierstrass_lem_6, ← eq_of_weierstrass_lem_6, h_step_36254])
  obtain ⟨ψ, hψ⟩ := ne_zero_of_weierstrass_lem_10 h_step_9551 hC
  let h_step_14331 : auxDef_4766 V →+ (V.baseChange (AlgebraicClosure F)).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := V) (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)
  have h_step_12646 : Function.Injective h_step_14331 := WeierstrassCurve.Affine.Point.map_injective _
  have h_step_39928 : Function.Surjective h_step_14331 := fun Q ↦
    ⟨WeierstrassCurve.Affine.Point.map (W' := V) (ι.symm : AlgebraicClosure F →ₐ[K] AlgebraicClosure K) Q, by
      simp only [h_step_14331]
      rw [WeierstrassCurve.Affine.Point.map_map]
      exact weierstrass_eq_of_alg_hom_lem _ (fun x ↦ by simp) Q⟩
  let h_step_35953 : (Fin 2 → ZMod p) →+ auxDef_4766 W := ψ.symm.toAddMonoidHom.comp (h_step_14331.comp aux_sym_10544)
  have h_step_39866 : weierstrassZmodDef_3 W p h_step_35953 := by
    refine ⟨ψ.symm.injective.comp (h_step_12646.comp h_step_36868.1), fun T hT ↦ ?_⟩
    obtain ⟨Q, hQ⟩ := h_step_39928 (ψ T)
    have hQp : p • Q = 0 := h_step_12646 (by rw [map_nsmul, hQ, ← map_nsmul, hT, map_zero, map_zero])
    obtain ⟨v, rfl⟩ := h_step_36868.2 Q hQp
    exact ⟨v, by simp [h_step_35953, hQ]⟩
  refine ⟨h_step_35953, h_step_39866, ρ, ?_, fun σ ↦ ?_⟩
  · rw [MonoidHom.range_comp, (aux_sym_10531 h_step_36868).range_eq_map, Subgroup.relIndex_map_map, top_sup_eq,
      Subgroup.relIndex_top_right]
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero h_step_8417) (Subgroup.index_dvd_of_le le_sup_left)).trans hρ
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have h_step_24634 : aux_sym_4971 (W.baseChange (AlgebraicClosure F)) = algebraMap F (AlgebraicClosure F) (aux_sym_4971 W) :=
    eq_of_weierstrass_ring_hom_lem_12 W _
  have hc₄ : (V.baseChange (AlgebraicClosure F)).c₄ ≠ 0 := fun h ↦ aux_sym_1391 <|
    (algebraMap F (AlgebraicClosure F)).injective <| by rw [← h_step_24634, ← h_step_36254, aux_sym_4971, h, map_zero]; simp
  have h_step_48336 : (V.baseChange (AlgebraicClosure F)).c₆ ≠ 0 := fun h ↦ hj₁ <|
    (algebraMap F (AlgebraicClosure F)).injective <| by
      have hrel := (V.baseChange (AlgebraicClosure F)).c_relation
      rw [h] at hrel
      rw [← h_step_24634, ← h_step_36254, aux_sym_4971, map_ofNat, div_eq_iff h_step_38991]
      linear_combination -hrel
  have h_step_55888 : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ (C.u : AlgebraicClosure F) ^ 2 = (C.u : AlgebraicClosure F) ^ 2 ∧ σ C.r = C.r := by
    intro σ
    have h_step_10905 : (V.baseChange (AlgebraicClosure F)).map (σ : AlgebraicClosure F →+* AlgebraicClosure F) =
        V.baseChange (AlgebraicClosure F) := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      congr 1
      ext x
      simp [IsScalarTower.algebraMap_apply K F (AlgebraicClosure F)]
    have h_step_27321 : (W.baseChange (AlgebraicClosure F)).map (σ : AlgebraicClosure F →+* AlgebraicClosure F) =
        W.baseChange (AlgebraicClosure F) := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      congr 1
      ext x
      simp
    have hC' : C.map (σ : AlgebraicClosure F →+* AlgebraicClosure F) • V.baseChange (AlgebraicClosure F) =
        W.baseChange (AlgebraicClosure F) := by
      rw [← h_step_10905, WeierstrassCurve.map_variableChange, hC, h_step_27321]
    exact eq_of_weierstrass_lem_53 hc₄ h_step_48336 hC hC'
  let h_step_15318 : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → (AlgebraicClosure F →ₐ[K] AlgebraicClosure F) :=
    fun σ ↦ (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).restrictScalars K
  have hA : ∀ σ Q, h_step_14331 (aux_sym_5431 V (ρ σ) Q) = WeierstrassCurve.Affine.Point.map (W' := V) (h_step_15318 σ) (h_step_14331 Q) := by
    intro σ Q
    have h : (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure F).comp
        ((ρ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) =
        (h_step_15318 σ).comp (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure F) :=
      AlgHom.ext (h_step_5537 σ)
    simp only [h_step_14331, aux_sym_5431, WeierstrassCurve.Affine.Point.map_map, h]
  have hB : ∀ σ R, aux_sym_5431 W σ (ψ.symm R) = ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (h_step_15318 σ) R) ∨
      aux_sym_5431 W σ (ψ.symm R) = -ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (h_step_15318 σ) R) := by
    intro σ R
    obtain ⟨hu, hr⟩ := h_step_55888 σ
    rcases eq_or_ne R 0 with rfl | hR
    · left
      simp only [map_zero]
    have hS : ψ.symm R ≠ 0 := (map_ne_zero_iff _ ψ.symm.injective).mpr hR
    have hT : ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (h_step_15318 σ) R) ≠ 0 :=
      (map_ne_zero_iff _ ψ.symm.injective).mpr
        ((map_ne_zero_iff _ (WeierstrassCurve.Affine.Point.map_injective _)).mpr hR)
    have h_step_2469 : aux_sym_5431 W σ (ψ.symm R) ≠ 0 :=
      (map_ne_zero_iff _ (WeierstrassCurve.Affine.Point.map_injective _)).mpr hS
    refine eq_of_weierstrass_lem_36 h_step_2469 hT ?_
    have h1 := hψ _ hT
    have h2 := hψ _ hS
    rw [ψ.apply_symm_apply, weierstrass_eq_of_alg_hom_lem_2] at h1
    rw [ψ.apply_symm_apply] at h2
    rw [h2] at h1
    have h_step_22970 : (C.u : AlgebraicClosure F) ^ 2 ≠ 0 := pow_ne_zero _ C.u.ne_zero
    show (WeierstrassCurve.Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)
      (ψ.symm R)).xRep 0 = _
    rw [weierstrass_eq_of_alg_hom_lem_2]
    refine mul_left_cancel₀ h_step_22970 ?_
    simp only [h_step_15318, AlgHom.coe_restrictScalars', map_add, map_mul, map_pow, AlgEquiv.coe_toAlgHom] at h1 ⊢
    linear_combination h1 - (σ ((ψ.symm R).xRep 0)) * hu - hr
  have key : ∀ v, aux_sym_5431 W σ (h_step_35953 v) = h_step_35953 ((aux_sym_10531 h_step_36868 (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) ∨
      aux_sym_5431 W σ (h_step_35953 v) = -h_step_35953 ((aux_sym_10531 h_step_36868 (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) := by
    intro v
    have h : h_step_35953 ((aux_sym_10531 h_step_36868 (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) =
        ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (h_step_15318 σ) (h_step_14331 (aux_sym_10544 v))) := by
      simp only [h_step_35953, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        ← matrix_zmod_eq_of_alg_hom_lem_2, hA]
    rw [h]
    exact hB σ (h_step_14331 (aux_sym_10544 v))
  rcases aux_sym_6099 ((aux_sym_5431 W σ).comp h_step_35953)
      (h_step_35953.comp (Matrix.mulVecLin (aux_sym_10531 h_step_36868 (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p))).toAddMonoidHom)
      key with h | h
  · left
    exact (eq_of_matrix_alg_hom_lem_6 h_step_39866 fun v ↦ DFunLike.congr_fun h v).symm
  · right
    rw [eq_of_matrix_alg_hom_lem_6 h_step_39866 (g := -aux_sym_10531 h_step_36868 (ρ σ)) fun v ↦ ?_, neg_neg]
    rw [Units.val_neg, Matrix.neg_mulVec, map_neg]
    exact DFunLike.congr_fun h v

end AuxNs3019.AuxNs273
