module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq
public import Proofs.MatrixLinear.MatrixLinearNs1694MatrixLinearEq
public import Proofs.ArtinGalois.ArtinGaloisNs2158PolynomialRingsEq
public import Proofs.ArtinGalois.ArtinGaloisNs2158ArtinGalois2002

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2158
open MvPolynomial Arithmetic2.V.EffectiveForm PolynomialRingsNs1216

variable (S : MatrixLinearNs708) {K₀ L : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem polynomial_rings_prop_lem_248 {P : S.G.CoreArithmeticNs62 K₀} (hP : S.abelianHeightsDef_224 P = Set.univ) (M : Type) [Field M]
    [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.CoreArithmeticNs62 M) : P.Specialises S.E X := by
  rw [← MatrixLinearNs708.matrix_linear_iff_lem_322, hP]
  intro q e hq h_mem_hyp_1406
  exact (MatrixLinearNs708.matrix_linear_iff_lem_322 S X X).2 (fun q e hq h0 => h0) q e hq fun p _ => h_mem_hyp_1406 p (Set.mem_univ p)

private theorem artin_galois_ne_zero_lem_766 {E A : Type} [Field E] [IsAlgClosed E] [CommRing A] [IsDomain A]
    [Algebra E A] [Algebra.FiniteType E A] {a : A} (ha : a ≠ 0) : ∃ φ : A →ₐ[E] E, φ a ≠ 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := E)
  have hbot : (⊥ : Ideal A).jacobson = ⊥ := IsJacobsonRing.out' _ Ideal.isPrime_bot.isRadical
  have hmem : a ∉ (⊥ : Ideal A).jacobson := by rw [hbot]; exact ha
  obtain ⟨J, ⟨-, matrix_eq_zero_lem_168⟩, haJ⟩ : ∃ J ∈ {J : Ideal A | ⊥ ≤ J ∧ J.IsMaximal}, a ∉ J := by
    by_contra! h
    exact hmem (Ideal.mem_sInf.2 fun J matrix_eq_zero_lem_168 => h J matrix_eq_zero_lem_168)
  letI := Ideal.Quotient.field J
  haveI : Algebra.FiniteType E (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ E J) (Ideal.Quotient.mkₐ_surjective E J)
  haveI := finite_of_finite_type_of_isJacobsonRing E (A ⧸ J)
  let ψ : (A ⧸ J) →ₐ[E] E := IsAlgClosed.lift
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ E J), ?_⟩
  have hq : Ideal.Quotient.mk J a ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  simpa using (map_ne_zero ψ).2 hq

theorem artin_galois_eq_lem_2942 (δ : S.G.CoreArithmeticNs62 L) : ∃ e : S.G.CoreArithmeticNs62 S.E, δ.Specialises S.E e := by
  classical
  obtain ⟨o, b, hbc, hb⟩ := CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous δ
  let A : Subalgebra S.E L := Algebra.adjoin S.E (Set.range b)
  haveI : Algebra.FiniteType S.E A :=
    (Subalgebra.fg_iff_finiteType A).1 ⟨(Set.finite_range b).toFinset, by simp [A]⟩
  obtain ⟨ψ, -⟩ := artin_galois_ne_zero_lem_766 (E := S.E) (A := A) (one_ne_zero (α := A))
  let mvpoly_poly_card_le_lem_30 : Fin (S.r + 1) → A := fun l => ⟨b l, Algebra.subset_adjoin ⟨l, rfl⟩⟩
  have hρ : ∀ i, aeval (fun l => ψ (mvpoly_poly_card_le_lem_30 l)) (S.ρ i) = 0 := fun i => by
    have h0 : aeval mvpoly_poly_card_le_lem_30 (S.ρ i) = 0 := by
      apply Subtype.val_injective
      rw [ZeroMemClass.coe_zero]
      exact (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (A.val.restrictScalars S.k) mvpoly_poly_card_le_lem_30 (S.ρ i)).symm.trans (hbc.2.2 i)
    exact (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (ψ.restrictScalars S.k) mvpoly_poly_card_le_lem_30 (S.ρ i)).trans (by rw [h0, map_zero])
  have hbo : mvpoly_poly_card_le_lem_30 o = 1 := Subtype.ext hbc.2.1
  obtain ⟨e, he⟩ : ∃ e : S.G.CoreArithmeticNs62 S.E, e.ConvexMeasureNs74 fun l => ψ (mvpoly_poly_card_le_lem_30 l) :=
    CoreArithmeticNs62.polynomial_rings_prop_lem_754 S.homogeneous hρ ⟨o, hbc.1, by simp [hbo]⟩
  exact ⟨e, CoreArithmeticNs62.artin_galois_prop_of_inj_lem_4 A.val Subtype.val_injective ψ mvpoly_poly_card_le_lem_30 hb he⟩

theorem artin_galois_mem_of_mvpoly_poly_lem_28 {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (F : IntermediateField S.E K) {n : Type} (v : n → K) (core_arithmetic_eq_lem_15176 : ∀ s, v s ∈ F) (p : MvPolynomial n S.k) :
    aeval v p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, IsScalarTower.algebraMap_apply S.k S.E K]; exact F.algebraMap_mem _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (core_arithmetic_eq_lem_15176 i)

theorem artin_galois_prop_lem_2792 {g : ℕ} (Z : S.G.CoreArithmeticNs62 K₀) (h_eq_hyp_7248 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (hZc : S.ω.IsAbelianHeightsEqZeroPred8 h_eq_hyp_7248 ζ) (IsConvexMeasureExistsPred82 : Z.ConvexMeasureNs74 ζ)
    (h_step_hyp_14122 : AlgebraicIndependent S.E fun t : T₀ => ζ t) (h_le_hyp_12500 : ∀ l, AlgOfSize g (fun t : T₀ => ζ t) (ζ l))
    (h_step_hyp_21332 : S.abelianHeightsDef_224 Z = Set.univ) (δ : S.G.CoreArithmeticNs62 L) (o : Fin (S.r + 1)) (b : Fin (S.r + 1) → L)
    (T : Finset (Fin (S.r + 1))) (hbc : S.ω.IsAbelianHeightsEqZeroPred8 o b) (hb : δ.ConvexMeasureNs74 b)
    (matrix_linear_eq_lem_7622 : AlgebraicIndependent S.E fun t : T => b t) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra S.k Ω) (_ : Algebra S.E Ω)
      (_ : IsScalarTower S.k S.E Ω) (i₀ : K₀ →ₐ[S.E] Ω) (i₁ : L →ₐ[S.E] Ω) (wittSubspaceDef_1026 : Fin (S.r + 1) → Ω)
      (t : Finset (Fin (S.r + 1))),
      (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z + S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).ConvexMeasureNs74 wittSubspaceDef_1026 ∧
      wittSubspaceDef_1026 h_eq_hyp_7248 = 1 ∧ PolynomialRingsNs808 S.E ζ wittSubspaceDef_1026 ∧ PolynomialRingsNs808 S.E wittSubspaceDef_1026 ζ ∧ t ⊆ T₀ ∧ T.card ≤ t.card ∧
      AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => wittSubspaceDef_1026 s) fun s : t => i₀ (ζ s)) ∧
      (∀ l, IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => wittSubspaceDef_1026 s) fun s : t => i₀ (ζ s)))) (i₀ (ζ l)) ∧
        IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => wittSubspaceDef_1026 s) fun s : t => i₀ (ζ s)))) (i₁ (b l))) ∧
      AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨K₂, _, _, _, _, j₀, j₁, hinj⟩ := MatrixLinearNs2620.InjStruct32 S.k S.E K₀ L
  haveI : IsScalarTower S.k S.E (AlgebraicClosure K₂) := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S.k K₂ (AlgebraicClosure K₂), IsScalarTower.algebraMap_apply S.k S.E K₂,
      ← IsScalarTower.algebraMap_apply S.E K₂ (AlgebraicClosure K₂)]
  let ι₂ : K₂ →ₐ[S.E] AlgebraicClosure K₂ := IsScalarTower.toAlgHom S.E K₂ _
  let i₀ : K₀ →ₐ[S.E] AlgebraicClosure K₂ := ι₂.comp j₀
  let i₁ : L →ₐ[S.E] AlgebraicClosure K₂ := ι₂.comp j₁
  have h_inj_hyp_148 : Function.Injective (Algebra.TensorProduct.productMap i₀ i₁) := by
    have e : Algebra.TensorProduct.productMap i₀ i₁ = ι₂.comp (Algebra.TensorProduct.productMap j₀ j₁) :=
      Algebra.TensorProduct.ext' fun a c => by simp [i₀, i₁]
    rw [e]
    exact ι₂.toRingHom.injective.comp hinj
  set Z' := S.G.map S.homogeneous (i₀.restrictScalars S.k) Z with hZ'
  set δ' := S.G.map S.homogeneous (i₁.restrictScalars S.k) δ with prop_fld_1140
  obtain ⟨e, he⟩ := artin_galois_eq_lem_2942 S δ
  have h_step_hyp_31736 : ∀ p : S.G.CoreArithmeticNs62 S.E, (Z' + δ').Specialises S.E p := fun p => by
    have h1 : Z.Specialises S.E (p - e) := by
      have : p - e ∈ S.abelianHeightsDef_224 Z := by rw [h_step_hyp_21332]; trivial
      exact this
    have h2 : (-δ).Specialises S.E (-e) := by simpa using MatrixLinearNs708.matrix_linear_prop_lem_1904 S he (-1)
    have h3 := PolynomialRingsNs1216.PolynomialRingsNs1508.polynomial_rings_prop_of_inj_lem_60 S.G S.homogeneous i₀ i₁ h_inj_hyp_148 h1 h2
    simpa [map_neg, sub_neg_eq_add] using h3
  have hxu : S.abelianHeightsDef_224 (Z' + δ') = Set.univ := Set.eq_univ_of_forall h_step_hyp_31736
  have h_step_hyp_54742 : (Z' + δ').Specialises S.E Z := polynomial_rings_prop_lem_248 S hxu K₀ Z
  have h_step_hyp_59316 : Z.Specialises S.E (Z' + δ') := polynomial_rings_prop_lem_248 S h_step_hyp_21332 _ _
  have hx0 : (Z' + δ').1.rep h_eq_hyp_7248 ≠ 0 :=
    h_step_hyp_54742.matrix_linear_ne_zero_lem_18 (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _) IsConvexMeasureExistsPred82 (by rw [hZc.2.1]; exact one_ne_zero)
  set wittSubspaceDef_1026 := ((Z' + δ').1.rep h_eq_hyp_7248)⁻¹ • (Z' + δ').1.rep with h_step_hyp_36404
  have hxh : (Z' + δ').ConvexMeasureNs74 wittSubspaceDef_1026 := (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _).smul (inv_ne_zero hx0)
  have hxo : wittSubspaceDef_1026 h_eq_hyp_7248 = 1 := by simp [wittSubspaceDef_1026, hx0]
  have h_step_hyp_9010 : PolynomialRingsNs808 S.E ζ wittSubspaceDef_1026 := (CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 IsConvexMeasureExistsPred82 hxh hZc.2.1 hxo).1 h_step_hyp_59316
  have h_step_hyp_54612 : PolynomialRingsNs808 S.E wittSubspaceDef_1026 ζ := (CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 hxh IsConvexMeasureExistsPred82 hxo hZc.2.1).1 h_step_hyp_54742
  have hyi := MatrixLinearNs1694.matrix_linear_eq_of_inj_lem_6 i₀ i₁ h_inj_hyp_148 h_step_hyp_14122 matrix_linear_eq_lem_7622
  let ζ' : Fin (S.r + 1) → AlgebraicClosure K₂ := fun l => i₀ (ζ l)
  let b₁ : Fin (S.r + 1) → AlgebraicClosure K₂ := fun l => i₁ (b l)
  have hxi : AlgebraicIndependent S.E fun s : T₀ => wittSubspaceDef_1026 s := by
    rw [algebraicIndependent_iff] at h_step_hyp_14122 ⊢
    intro q hq
    apply h_step_hyp_14122 q
    have h := h_step_hyp_54612 (rename Subtype.val q) (by rw [aeval_rename]; exact hq)
    rwa [aeval_rename] at h
  have hxs : ∀ l, AlgOfSize g (fun s : T₀ => wittSubspaceDef_1026 s) (wittSubspaceDef_1026 l) := fun l => by
    obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩ := h_le_hyp_12500 l
    refine ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, ?_⟩
    have e : ∀ {K : Type} [CommRing K] (f : Fin (S.r + 1) → K),
        (fun o : Option T₀ => o.elim (f l) fun s : T₀ => f s) =
          f ∘ fun o : Option T₀ => o.elim l Subtype.val := fun f => by
      funext o
      cases o <;> rfl
    have h1 := h_step_hyp_9010 (MvPolynomial.map (algebraMap ℤ S.E) (rename (fun o : Option T₀ => o.elim l Subtype.val) H))
      (by rw [aeval_map_algebraMap, aeval_rename, ← e ζ]; exact h_step_hyp_24646)
    rw [aeval_map_algebraMap, aeval_rename, ← e wittSubspaceDef_1026] at h1
    exact h1
  have h_step_hyp_55288 : ∀ l, AlgOfSize g (fun s : T₀ => ζ' s) (ζ' l) := fun l => by
    obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩ := h_le_hyp_12500 l
    refine ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, ?_⟩
    have h := MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (i₀.restrictScalars ℤ)
      (fun o : Option T₀ => o.elim (ζ l) fun s : T₀ => ζ s) H
    rw [h_step_hyp_24646, map_zero] at h
    have e : (fun o : Option T₀ => o.elim (ζ' l) fun s : T₀ => ζ' s) =
        fun o => (i₀.restrictScalars ℤ) (o.elim (ζ l) fun s : T₀ => ζ s) := by
      funext o
      cases o <;> rfl
    rw [e]
    exact h
  have h_step_hyp_35178 : AlgebraicIndependent S.E fun s : T₀ => ζ' s := hyi.comp Sum.inl Sum.inl_injective
  let B : Set (AlgebraicClosure K₂) := Set.range (fun s : T₀ => wittSubspaceDef_1026 s) ∪ ζ' '' ↑T₀
  have h_step_hyp_38104 : ∀ a ∈ B, IsAlgebraic (IntermediateField.adjoin S.E B) a := fun a ha =>
    isAlgebraic_algebraMap (⟨a, IntermediateField.subset_adjoin _ _ ha⟩ : IntermediateField.adjoin S.E B)
  have hxa : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E B) (wittSubspaceDef_1026 l) := fun l =>
    artin_galois_prop_lem_2002 B _ (by rintro a ⟨s, rfl⟩; exact h_step_hyp_38104 _ (Or.inl ⟨s, rfl⟩))
      (artin_galois_prop_lem_1890 hxi (hxs l))
  have h_norm_lt_hyp_52 : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E B) (ζ' l) := fun l =>
    artin_galois_prop_lem_2002 B _ (by rintro a ⟨s, rfl⟩; exact h_step_hyp_38104 _ (Or.inr ⟨s, s.2, rfl⟩))
      (artin_galois_prop_lem_1890 h_step_hyp_35178 (h_step_hyp_55288 l))
  let F : IntermediateField S.E (AlgebraicClosure K₂) :=
    IntermediateField.adjoin S.E (Set.range wittSubspaceDef_1026 ∪ Set.range ζ')
  have hbF : ∀ l, b₁ l ∈ F := by
    have h_step_hyp_42546 : Z'.ConvexMeasureNs74 ζ' := S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ IsConvexMeasureExistsPred82
    have h_step_hyp_55318 : δ'.ConvexMeasureNs74 b₁ := S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ hb
    obtain ⟨j, l₀, hjl⟩ := S.G.complete _ (Z' + δ') Z' _ _ hxh h_step_hyp_42546
    have hw : (Z' + δ' - Z').ConvexMeasureNs74 fun m => aeval (Sum.elim wittSubspaceDef_1026 ζ') (S.G.law j m) :=
      S.G.sound _ (Z' + δ') Z' _ _ hxh h_step_hyp_42546 j l₀ hjl
    rw [add_sub_cancel_left] at hw
    have h_step_hyp_40286 : ∀ m, aeval (Sum.elim wittSubspaceDef_1026 ζ') (S.G.law j m) ∈ F := fun m =>
      artin_galois_mem_of_mvpoly_poly_lem_28 S F _ (by
        rintro (s | s)
        · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨s, rfl⟩)
        · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨s, rfl⟩)) _
    obtain ⟨u, -, hu⟩ := hw.artin_galois_ne_zero_lem_280 h_step_hyp_55318
    have hu' : u = (aeval (Sum.elim wittSubspaceDef_1026 ζ') (S.G.law j o))⁻¹ := by
      have := congrFun hu o
      simp only [Pi.smul_apply, smul_eq_mul] at this
      have h1 : b₁ o = 1 := by simp [b₁, hbc.2.1]
      rw [h1] at this
      exact eq_inv_of_mul_eq_one_left this.symm
    intro l
    rw [show b₁ l = u * aeval (Sum.elim wittSubspaceDef_1026 ζ') (S.G.law j l) from by
      have := congrFun hu l; simpa using this, hu']
    exact mul_mem (inv_mem (h_step_hyp_40286 o)) (h_step_hyp_40286 l)
  have hba : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E B) (b₁ l) := fun l =>
    artin_galois_prop_lem_2002 B (Set.range wittSubspaceDef_1026 ∪ Set.range ζ')
      (by rintro a (⟨m, rfl⟩ | ⟨m, rfl⟩); exacts [hxa m, h_norm_lt_hyp_52 m])
      (isAlgebraic_algebraMap (⟨b₁ l, hbF l⟩ : F))
  obtain ⟨t, h_subset_hyp_256, h_eq_hyp_7176, hva, hcard⟩ := MatrixDetLinIndepStruct2 (fun s : T₀ => wittSubspaceDef_1026 s) ζ' T₀
    (Sum.elim (fun s : T₀ => ζ' s) fun s : T => b₁ s) hxi hyi
    (by rintro (s | s); exacts [h_step_hyp_38104 _ (Or.inr ⟨s, s.2, rfl⟩), hba s])
  refine ⟨AlgebraicClosure K₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, i₀, i₁, wittSubspaceDef_1026,
    t, hxh, hxo, h_step_hyp_9010, h_step_hyp_54612, h_subset_hyp_256, ?_, h_eq_hyp_7176, fun l => ⟨hva _ (h_norm_lt_hyp_52 l), hva _ (hba l)⟩, hyi⟩
  simp only [Fintype.card_sum, Fintype.card_coe] at hcard
  omega

end Corollaries.LogCotangent.ArtinGaloisNs2158
