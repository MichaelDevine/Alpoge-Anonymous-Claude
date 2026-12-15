module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart11
public import Proofs.ArtinGalois.MatrixLinearNs1844Inj152
public import Proofs.ArtinGalois.MatrixLinearNs1844MvpolyPolyExists
import Proofs.PolynomialRings.MatrixLinearNs708PolynomialRingsLe
import Proofs.ArtinGalois.ArtinGaloisNs2158PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs1844
open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem artin_galois_eq_of_mvpoly_poly_lem_398 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) (b : τ → A)
    (H : MvPolynomial (Option τ) ℤ) :
    φ (aeval (fun o : Option τ => o.elim a b) H) = aeval (fun o : Option τ => o.elim (φ a) fun t => φ (b t)) H := by
  refine (MvPolynomial.comp_aeval_apply (f := fun o : Option τ => o.elim a b) φ.toIntAlgHom H).trans
    (congrArg (fun z => aeval z H) (funext fun o => ?_))
  cases o <;> rfl

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem polynomial_rings_prop_lem_1800 {E Ω n : Type} [Field E] [CharZero E] [Field Ω] [Algebra E Ω] {ξ η : n → Ω}
    {T : Finset n} (hT : AlgebraicIndependent E fun t : T => ξ t) {g : ℕ}
    (hη : ∀ l, AlgOfSize g (fun t : T => ξ t) (η l)) (y : IntermediateField.adjoin E (Set.range ξ ∪ Set.range η)) :
    IsAlgebraic (IntermediateField.adjoin E (Set.range ξ)) (y : Ω) := by
  set F := IntermediateField.adjoin E (Set.range ξ)
  have hle : (IntermediateField.adjoin E (Set.range fun t : T => ξ t)).toSubalgebra ≤ F.toSubalgebra :=
    IntermediateField.toSubalgebra_le_toSubalgebra.mpr
      (IntermediateField.adjoin.mono E _ _ (Set.range_subset_iff.mpr fun t => Set.mem_range_self _))
  have hgen : ∀ z ∈ Set.range ξ ∪ Set.range η, IsAlgebraic F z := by
    rintro _ (⟨l, rfl⟩ | ⟨l, rfl⟩)
    · exact isAlgebraic_algebraMap (⟨ξ l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩ : F)
    · exact IsAlgebraic.tower_top_of_subalgebra_le hle (ArtinGaloisNs2158.artin_galois_prop_lem_1890 hT (hη l))
  have hadj := (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic (F := F)
    (S := Set.range ξ ∪ Set.range η)).mpr hgen
  have hmem : (y : Ω) ∈ IntermediateField.adjoin F (Set.range ξ ∪ Set.range η) :=
    (IntermediateField.adjoin_le_iff (T := (IntermediateField.adjoin F (Set.range ξ ∪ Set.range η)).restrictScalars E)).mpr
      (fun z hz => by
        rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
        exact IntermediateField.subset_adjoin F _ hz) y.2
  exact IntermediateField.isAlgebraic_iff.mp (hadj.isAlgebraic ⟨y, hmem⟩)

private theorem artin_galois_eq_lem_182 (S : MatrixLinearNs708) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (K : IntermediateField S.E Ω) {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    (ho : S.ω.IsAbelianHeightsEqZeroPred8 o ξ) (h_eq_hyp_8486 : ∀ l, ξ l ∈ K) : ∃ P : S.G.CoreArithmeticNs62 K, P.ConvexMeasureNs74 fun l => ⟨ξ l, h_eq_hyp_8486 l⟩ := by
  refine PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 S.homogeneous (fun i => ?_) ⟨o, ho.1, fun h => ?_⟩
  · apply Subtype.val_injective
    have h := MvPolynomial.comp_aeval_apply (f := fun l => (⟨ξ l, h_eq_hyp_8486 l⟩ : K)) (K.val.restrictScalars S.k) (S.ρ i)
    exact h.trans ((ho.2.2 i).trans rfl)
  · have h' := congrArg Subtype.val h
    exact one_ne_zero ((ho.2.1.symm.trans h').trans rfl)

theorem core_arithmetic_exists_lem_388 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : PolynomialRingsNs54 G) (h_ne_zero_hyp_832 : PolynomialRingsNs1600 G) (S : MatrixLinearNs708) (g : ℕ)
    {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))}
    (Ψ : S.PolynomialRingsNs368 g P o ξ T) {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [IsAlgClosed Ω₁] [Algebra S.k Ω₁]
    [Algebra S.E Ω₁] [IsScalarTower S.k S.E Ω₁] {ι : Type} [Fintype ι] (W : ι → Ω₁) (T' : Finset ι)
    (artinGaloisDef_1172 : ι → S.E) (m : ℕ) (hind : AlgebraicIndependent S.E fun t : T' => W t)
    (hsize : ∀ i, AlgOfSize m (fun t : T' => W t) (W i)) (hspec : PolynomialRingsNs808 S.E W artinGaloisDef_1172)
    (h_eq_hyp_1274 : ∀ h : MvPolynomial ι ℤ, Bounded2 (G^[50] m) h → aeval W h ≠ 0 → aeval artinGaloisDef_1172 h ≠ 0)
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) (hr : S.r + 1 ≤ m) (h_step_hyp_25454 : Fin (S.r + 1) → ι) (h_step_hyp_48092 : S.G.CoreArithmeticNs62 Ω₁)
    (h_step_hyp_62366 : h_step_hyp_48092.ConvexMeasureNs74 fun l => W (h_step_hyp_25454 l)) (h_step_hyp_15870 : S.ω.IsAbelianHeightsEqZeroPred8 o fun l => W (h_step_hyp_25454 l)) (x : S.G.CoreArithmeticNs62 S.E)
    (w : Fin (S.r + 1) → S.E) (hxw : x.ConvexMeasureNs74 w) (h_le_hyp_11880 : ∀ l, artinGaloisDef_1172 (h_step_hyp_25454 l) = w l) {e : ℕ} (he : G m ≤ e)
    (hgen : General e ξ T w) :
    ∃ (h_eq_hyp_66 : Fin (S.r + 1) → Ω₁) (Q₀ : S.G.CoreArithmeticNs62 Ω₁), Q₀.ConvexMeasureNs74 h_eq_hyp_66 ∧ S.ω.IsAbelianHeightsEqZeroPred8 o h_eq_hyp_66 ∧ S.abelianHeightsDef_224 (h_step_hyp_48092 - Q₀) = Ψ.H ∧
      (∀ D : Derivation S.E Ω₁ Ω₁, (∀ b, ∑ a, Ψ.lam b a • S.artinGaloisDef_1510 D h_step_hyp_48092 a = 0) → ∀ l, D (h_eq_hyp_66 l) = 0) ∧
      (∀ v : Fin S.ω.g → S.E, (∀ b, ∑ a, Ψ.lam b a * v a = 0) ↔
        ∃ D : Derivation S.E Ω₁ Ω₁, S.artinGaloisDef_1510 D h_step_hyp_48092 = fun a => algebraMap S.E Ω₁ (v a)) ∧
      AlgebraicIndependent ℚ (fun t : T => W (h_step_hyp_25454 t)) ∧ ∀ l, AlgOfSize g (fun t : T => W (h_step_hyp_25454 t)) (h_eq_hyp_66 l) := by
  classical
  obtain ⟨h_step_hyp_27410, h_step_hyp_44974, h_step_hyp_1366, h_step_hyp_63358⟩ := Ψ.sized
  have h_measurable_hyp_90 : G m ≤ G^[50] m := by
    have h := hG.core_arithmetic_le_lem_2330 (i := 1) (j := 50) (b := m) (b' := m) (by norm_num) le_rfl
    rwa [Function.iterate_one] at h
  have h_step_hyp_58604 : General (G m) W T' artinGaloisDef_1172 := polynomial_rings_prop_of_mvpoly_poly_lem_750 hspec hind fun h hb => h_eq_hyp_1274 h (hb.mono h_measurable_hyp_90)
  have h_eq_hyp_8942 : W (h_step_hyp_25454 o) = 1 := h_step_hyp_15870.2.1
  have hwo : w o = 1 := by
    have h1 := hspec (X (h_step_hyp_25454 o) - 1) (by simp [h_eq_hyp_8942])
    rw [← h_le_hyp_11880 o]
    simpa [sub_eq_zero] using h1
  have hx : x ∈ S.abelianHeightsDef_224 P := (PolynomialRingsNs1216.CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 h_step_hyp_44974 hxw h_step_hyp_27410.2.1 hwo).2 hgen.1
  have hPs : P.Specialises S.E h_step_hyp_48092 :=
    h_ne_zero_hyp_832 S m Ω Ω₁ P o ξ T hr (Ψ.sized.mono hgm) ι W T' artinGaloisDef_1172 hcard hind h_step_hyp_58604 h_step_hyp_48092 x (fun l => X (h_step_hyp_25454 l))
      (fun l => W (h_step_hyp_25454 l)) (by simpa using h_step_hyp_62366) (by simpa [h_le_hyp_11880] using hxw) h_step_hyp_62366 (fun l => hsize (h_step_hyp_25454 l)) hx
  have h_step_hyp_4312 : PolynomialRingsNs808 S.E ξ fun l => W (h_step_hyp_25454 l) :=
    (PolynomialRingsNs1216.CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 h_step_hyp_44974 h_step_hyp_62366 h_step_hyp_27410.2.1 h_eq_hyp_8942).1 hPs
  have h_eq_hyp_6332 : AlgebraicIndependent ℚ fun t : T => W (h_step_hyp_25454 t) := by
    by_contra h_lin_indep_not_hyp
    have h_step_hyp_33492 : AlgebraicIndependent ℚ fun t : T' => W t := (S.artin_galois_iff_lem_510 _).1 hind
    have sumDef_588 : ArtinGaloisNs758.ConvexMeasureNs1988 { K := Ω₁, τ := T', y := fun t : T' => W t, indep := h_step_hyp_33492 } m
        (fun t : T => W (h_step_hyp_25454 t)) := by
      refine ⟨?_, ?_, fun t => hsize _⟩
      · exact (Fintype.card_subtype_le _).trans hcard
      · exact (Fintype.card_subtype_le _).trans ((Fintype.card_fin _).le.trans hr)
    obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩ := (hT.1.2.2.1 : PolynomialRingsNs10.WittSubspaceStruct6 G) _ m T _ sumDef_588 h_lin_indep_not_hyp
    refine hgen.2 ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686.mono he, ?_⟩
    have h1 := hspec (MvPolynomial.map (algebraMap ℤ S.E) (rename (fun t : T => h_step_hyp_25454 t) H))
      (by rw [aeval_map_algebraMap, aeval_rename]; exact h_step_hyp_24646)
    rw [aeval_map_algebraMap, aeval_rename] at h1
    simpa [Function.comp_def, h_le_hyp_11880] using h1
  have h_step_hyp_17060 : AlgebraicIndependent S.E fun t : T => W (h_step_hyp_25454 t) := (S.artin_galois_iff_lem_510 _).2 h_eq_hyp_6332
  set K := IntermediateField.adjoin S.E (Set.range ξ ∪ Set.range Ψ.η)
  have h_eq_hyp_8486 : ∀ l, ξ l ∈ K := fun l => IntermediateField.subset_adjoin _ _ (Or.inl ⟨l, rfl⟩)
  have h_le_hyp_11104 : ∀ l, Ψ.η l ∈ K := fun l => IntermediateField.subset_adjoin _ _ (Or.inr ⟨l, rfl⟩)
  have hK : ∀ y : K, IsAlgebraic (IntermediateField.adjoin S.E (Set.range ξ)) (y : Ω) :=
    polynomial_rings_prop_lem_1800 h_step_hyp_1366 Ψ.convex_measure_prop_lem_1812.2.2
  obtain ⟨f, hf⟩ := inj_eq_of_abs_lem ξ (fun l => W (h_step_hyp_25454 l)) T
    (fun l => ArtinGaloisNs2158.artin_galois_prop_lem_1890 h_step_hyp_1366 (h_step_hyp_63358 l)) h_step_hyp_4312 h_step_hyp_17060 K h_eq_hyp_8486 hK
  obtain ⟨MatrixLinearSpanNs2, hPK⟩ := artin_galois_eq_lem_182 S K h_step_hyp_27410 h_eq_hyp_8486
  obtain ⟨IsContExistsPred12, h_ne_zero_hyp_738⟩ := artin_galois_eq_lem_182 S K Ψ.convex_measure_prop_lem_1812.1 h_le_hyp_11104
  have h_eq_hyp_7744 : S.G.map S.homogeneous (K.val.restrictScalars S.k) MatrixLinearSpanNs2 = P :=
    (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ hPK).ext h_step_hyp_44974
  have h_step_hyp_59266 : S.G.map S.homogeneous (K.val.restrictScalars S.k) IsContExistsPred12 = Ψ.Q :=
    (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ h_ne_zero_hyp_738).ext Ψ.convex_measure_prop_lem_1812.2.1
  have h_step_hyp_27870 : h_step_hyp_48092.ConvexMeasureNs74 fun l => f ⟨ξ l, h_eq_hyp_8486 l⟩ := by simpa only [hf] using h_step_hyp_62366
  have h_step_hyp_52546 : S.G.map S.homogeneous (f.restrictScalars S.k) MatrixLinearSpanNs2 = h_step_hyp_48092 :=
    (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ hPK).ext h_step_hyp_27870
  obtain ⟨Q₀, h_step_hyp_43780⟩ : ∃ Q₀, S.G.map S.homogeneous (f.restrictScalars S.k) IsContExistsPred12 = Q₀ := ⟨_, rfl⟩
  have h_step_hyp_6082 : Q₀.ConvexMeasureNs74 fun l => f ⟨Ψ.η l, h_le_hyp_11104 l⟩ := h_step_hyp_43780 ▸ S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ h_ne_zero_hyp_738
  refine ⟨fun l => f ⟨Ψ.η l, h_le_hyp_11104 l⟩, Q₀, h_step_hyp_6082, ⟨Ψ.convex_measure_prop_lem_1812.1.1, ?_, PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.mvpoly_poly_iff_lem_6 S.homogeneous h_step_hyp_6082⟩,
    ?_, fun D hD l => ?_, fun v => ?_, h_eq_hyp_6332, fun l => ?_⟩
  · change f ⟨Ψ.η o, h_le_hyp_11104 o⟩ = 1
    rw [show (⟨Ψ.η o, h_le_hyp_11104 o⟩ : K) = 1 from Subtype.ext Ψ.convex_measure_prop_lem_1812.1.2.1, map_one]
  · have h1 : P - Ψ.Q = S.G.map S.homogeneous (K.val.restrictScalars S.k) (MatrixLinearSpanNs2 - IsContExistsPred12) := by
      rw [map_sub, h_eq_hyp_7744, h_step_hyp_59266]
    have h2 : h_step_hyp_48092 - Q₀ = S.G.map S.homogeneous (f.restrictScalars S.k) (MatrixLinearSpanNs2 - IsContExistsPred12) := by
      rw [map_sub, h_step_hyp_52546, h_step_hyp_43780]
    rw [h2, S.matrix_linear_eq_lem_944, ← Ψ.val_fld_3694, h1, S.matrix_linear_eq_lem_944]
  · exact artin_galois_prop_lem_1062 S K f h_step_hyp_44974 h_step_hyp_27410 h_eq_hyp_8486 Ψ.lam ⟨Ψ.η l, h_le_hyp_11104 l⟩ (fun D' hD' => Ψ.val_fld_412 D' hD' l) h_step_hyp_27870 D hD
  · have e1 := S.matrix_linear_eq_lem_11296 K.val MatrixLinearSpanNs2 v
    rw [h_eq_hyp_7744] at e1
    have e2 := S.matrix_linear_eq_lem_11296 f MatrixLinearSpanNs2 v
    rw [h_step_hyp_52546] at e2
    exact (Ψ.frame v).trans (e1.trans e2.symm)
  · obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩ := Ψ.convex_measure_prop_lem_1812.2.2 l
    refine ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, ?_⟩
    have hK0 : aeval (fun o : Option T => o.elim (⟨Ψ.η l, h_le_hyp_11104 l⟩ : K) fun t => ⟨ξ t, h_eq_hyp_8486 t⟩) H = 0 :=
      Subtype.val_injective ((artin_galois_eq_of_mvpoly_poly_lem_398 K.val.toRingHom _ _ H).trans h_step_hyp_24646)
    have h := artin_galois_eq_of_mvpoly_poly_lem_398 f.toRingHom (⟨Ψ.η l, h_le_hyp_11104 l⟩ : K) (fun t : T => ⟨ξ t, h_eq_hyp_8486 t⟩) H
    rw [hK0, map_zero] at h
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hf] at h
    exact h.symm

end Corollaries.LogCotangent.MatrixLinearNs1844
