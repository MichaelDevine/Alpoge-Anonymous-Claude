import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



open CategoryTheory AlgebraicGeometry SchemesCurvesNs914

def schemesCurvesDef_672 {A B k : Type} [CommRing A] [CommRing B] [Field k] [Algebra A B]
    [Algebra A k] [Algebra B k] [IsScalarTower A B k] (d : Derivation A B k) :
    B →+* DualNumber k where
  toFun b := TrivSqZeroExt.inl (algebraMap B k b) + TrivSqZeroExt.inr (d b)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' x y := by
    refine TrivSqZeroExt.ext (by simp) ?_
    rw [DualNumber.snd_mul]
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, add_zero, zero_add]
    rw [Derivation.leibniz, Algebra.smul_def, Algebra.smul_def]
    ring
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' x y := TrivSqZeroExt.ext (by simp) (by simp)

def schemesCurvesDef_626 {E R k : Type} [Field E] [CommRing R] [Field k] [Algebra E R]
    [Algebra R k] [Algebra E k] [IsScalarTower E R k] (μ : R →ₐ[E] DualNumber k)
    (h : ∀ r, (μ r).fst = algebraMap R k r) : Derivation E R k where
  toFun r := (μ r).snd
  map_add' x y := by simp
  map_smul' c x := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change (μ (x * y)).snd = x • (μ y).snd + y • (μ x).snd
    rw [map_mul, DualNumber.snd_mul, h, h, Algebra.smul_def, Algebra.smul_def]
    ring

theorem schemes_curves_prop_lem_1178 (G : CoreArithmeticStruct36) (rank : ConvexMeasureNs60) (tangent : Tangent2)
    (SchemesCurvesNs606 : IsAbsSchemeIffPred) (core_arithmetic_eq_lem_6184 : SchemesCurvesNs258) (restrict : CoreArithmeticNs102)
    (val_fld_1500 : SchemesCurvesStruct110)
    (val_fld_1066 : IsPolynomialRingsNeZeroPred34) (h_step_hyp_18384 : IsSchemesCurvesExistsPred8) (Φ : SchemesCurvesNs914) (E : Type) [Field E]
    [CharZero E] (φ : Φ.CoreArithmeticNs1128 E) (z : φ.C.X) : Φ.IsSchemesCurvesExistsPred2 (φ.i z) := by
  obtain ⟨χ, hy⟩ := Φ.convex_measure_exists_lem_112 (φ.i z)
  rw [(val_fld_1066 Φ).2.2 χ _ hy]
  by_contra hns
  push Not at hns
  have hgen : sum_eq_lem_44 φ.q = φ.i (genericPoint φ.C.X) := (restrict φ.C.X Φ.X φ.i).1
  have h_mem_hyp_1992 : z ∈ φ.i ⁻¹ᵁ χ.U := hy
  have hgU : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ χ.U :=
    ((genericPoint_spec φ.C.X).mem_open_set_iff (φ.i ⁻¹ᵁ χ.U).isOpen).2 ⟨z, trivial, h_mem_hyp_1992⟩
  have hq : sum_eq_lem_44 φ.q ∈ χ.U := hgen ▸ hgU
  obtain ⟨h_finrank_hyp_46, h_finrank_hyp_34⟩ := h_step_hyp_18384 Φ E φ χ.toArtinGaloisNs1844
  obtain ⟨t, ρ, hR⟩ := h_finrank_hyp_46 hq
  obtain ⟨hG, h_step_hyp_45892, h_step_hyp_7254, hlift⟩ := h_finrank_hyp_34 t ρ hR
  set MatrixLinearNs1918 := Algebra.adjoin E (Set.range ρ) with h_step_hyp_14068
  let k : Type := φ.C.X.residueField z
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∃ wittWittMvpolyDef_10 : localRing z →+* k, ∀ f, wittWittMvpolyDef_10 f ≠ 0 ↔ IsUnitAt z f.1 := by
    have mvpoly_poly_ideal_exists_lem_42 : sum_eq_lem_44 (φ.C.X.fromSpecResidueField z) = z := Scheme.fromSpecResidueField_apply _ _
    obtain ⟨ψ, -, hψ⟩ := (core_arithmetic_eq_lem_6184 φ.C.X k (φ.C.X.fromSpecResidueField z)).1
    have h : localRing z ≤ localRing (sum_eq_lem_44 (φ.C.X.fromSpecResidueField z)) := by rw [mvpoly_poly_ideal_exists_lem_42]
    have hu : ∀ g, IsUnitAt (sum_eq_lem_44 (φ.C.X.fromSpecResidueField z)) g ↔ IsUnitAt z g := by
      rw [mvpoly_poly_ideal_exists_lem_42]; simp
    exact ⟨ψ.comp (Subring.inclusion h), fun f => (hψ ⟨f.1, h f.2⟩).trans (hu _)⟩
  obtain ⟨wittWittMvpolyDef_10, h_step_hyp_13654⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12
  have hle : ∀ r ∈ MatrixLinearNs1918, r ∈ localRing z := by
    intro r hr
    have hr' : r ∈ submoduleDef_2 (φ.i ⁻¹ᵁ χ.U) := by rw [← h_step_hyp_7254]; exact hr
    obtain ⟨h, a, rfl⟩ := hr'
    exact ((SchemesCurvesNs606 φ.C.X).2.2 _ h a z h_mem_hyp_1992).1
  let ev : MatrixLinearNs1918 →+* k :=
    { toFun := fun r => wittWittMvpolyDef_10 ⟨r.1, hle r.1 r.2⟩
      map_one' := wittWittMvpolyDef_10.map_one
      map_mul' := fun x y => wittWittMvpolyDef_10.map_mul ⟨x.1, hle _ x.2⟩ ⟨y.1, hle _ y.2⟩
      map_zero' := wittWittMvpolyDef_10.map_zero
      map_add' := fun x y => wittWittMvpolyDef_10.map_add ⟨x.1, hle _ x.2⟩ ⟨y.1, hle _ y.2⟩ }
  let ρ' : χ.toArtinGaloisNs1844.B →+* MatrixLinearNs1918 := ρ.codRestrict MatrixLinearNs1918 (fun a => Algebra.subset_adjoin ⟨a, rfl⟩)
  let iR : Algebra MatrixLinearNs1918 k := ev.toAlgebra
  let h_step_hyp_43428 : Algebra E k := (ev.comp (algebraMap E MatrixLinearNs1918)).toAlgebra
  let abs_mem_lem_250 : Algebra χ.toArtinGaloisNs1844.B k := (ev.comp ρ').toAlgebra
  let iA : Algebra χ.toArtinGaloisNs1844.A k :=
    ((ev.comp ρ').comp (algebraMap χ.toArtinGaloisNs1844.A χ.toArtinGaloisNs1844.B)).toAlgebra
  have : IsScalarTower E MatrixLinearNs1918 k := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower χ.toArtinGaloisNs1844.A χ.toArtinGaloisNs1844.B k := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h_mem_hyp_1406 : ∀ b, algebraMap χ.toArtinGaloisNs1844.B k (χ.δ b) = 0 := by
    intro b
    have hloc := (SchemesCurvesNs606 Φ.X).2.2 χ.U χ.mem (χ.δ b) _ hy
    obtain ⟨f', core_arithmetic_eq_lem_15176, -, hu, -⟩ := (restrict φ.C.X Φ.X φ.i).2 z _ hloc.1
    obtain ⟨ψ, hψ, -⟩ := (core_arithmetic_eq_lem_6184 Φ.X φ.C.field φ.q).1
    obtain ⟨_, h1⟩ := (hψ _ _).1 core_arithmetic_eq_lem_15176
    obtain ⟨_, h2⟩ := (hψ _ _).1 (hR.2.2 (χ.δ b))
    have hf' : f' = ρ (χ.δ b) := h1.symm.trans h2
    by_contra coeff_ne_zero_of_val_lem
    apply hns b
    rw [← hloc.2, ← hu, hf']
    exact (h_step_hyp_13654 _).1 coeff_ne_zero_of_val_lem
  have hfst : ∀ x, ρ (algebraMap χ.toArtinGaloisNs1844.A χ.toArtinGaloisNs1844.B x) = algebraMap E φ.C.field (t x) :=
    fun x => RingHom.congr_fun hG.1 x
  have lift : ∀ d : Derivation χ.toArtinGaloisNs1844.A χ.toArtinGaloisNs1844.B k, ∃ D : Derivation E MatrixLinearNs1918 k,
      ∀ a, D (ρ' a) = d a := by
    intro d
    obtain ⟨μ, hμ⟩ := hlift (DualNumber k) (schemesCurvesDef_672 d) (by
      refine RingHom.ext fun x => TrivSqZeroExt.ext ?_ ?_
      · simp only [RingHom.comp_apply, schemesCurvesDef_672, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
          add_zero,           TrivSqZeroExt.algebraMap_eq_inl']
        exact congrArg wittWittMvpolyDef_10 (Subtype.ext (hfst x))
      · simp only [RingHom.comp_apply, schemesCurvesDef_672, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
          zero_add,           TrivSqZeroExt.algebraMap_eq_inl', Derivation.map_algebraMap])
    have hμf : ∀ r, (μ r).fst = algebraMap MatrixLinearNs1918 k r := by
      rintro ⟨r, hr⟩
      induction hr using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        rw [hμ a]
        simp [schemesCurvesDef_672]
        rfl
      | algebraMap r =>
        change (μ (algebraMap E MatrixLinearNs1918 r)).fst = _
        rw [μ.commutes]
        rfl
      | add x y hx hy ihx ihy =>
        change (μ (⟨x, hx⟩ + ⟨y, hy⟩)).fst = algebraMap MatrixLinearNs1918 k (⟨x, hx⟩ + ⟨y, hy⟩)
        rw [map_add, map_add, TrivSqZeroExt.fst_add, ihx, ihy]
      | mul x y hx hy ihx ihy =>
        change (μ (⟨x, hx⟩ * ⟨y, hy⟩)).fst = algebraMap MatrixLinearNs1918 k (⟨x, hx⟩ * ⟨y, hy⟩)
        rw [map_mul, map_mul, TrivSqZeroExt.fst_mul, ihx, ihy]
    refine ⟨schemesCurvesDef_626 μ hμf, fun a => ?_⟩
    change (μ ⟨ρ a, _⟩).snd = d a
    rw [hμ a]
    simp [schemesCurvesDef_672]
  obtain ⟨d, d', u, f, coeff_ne_zero_of_val_lem⟩ := rank _ _ χ.δ χ.val_fld_5656 k h_mem_hyp_1406
  obtain ⟨D, hD⟩ := lift d
  obtain ⟨D', hD'⟩ := lift d'
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := (G.val_fld_6500 E φ.C.field (G.val_fld_5968 E φ.C).1 MatrixLinearNs1918
    (val_fld_1500 E φ.C _ MatrixLinearNs1918 h_step_hyp_45892 h_step_hyp_7254)).2
  have := tangent E MatrixLinearNs1918 k polynomial_rings_eq_of_mvpoly_poly_lem_560 D D' (ρ' u) (ρ' f)
  rw [hD, hD', hD, hD'] at this
  exact coeff_ne_zero_of_val_lem this

theorem schemes_curves_eq_lem_1124 : IsCoreArithmeticEqPred1392 := by
  intro G rank tangent SchemesCurvesNs606 core_arithmetic_eq_lem_6184 restrict val_fld_1500 val_fld_1066 h_step_hyp_18384 Φ E _ _ φ
  have key := schemes_curves_prop_lem_1178 G rank tangent SchemesCurvesNs606 core_arithmetic_eq_lem_6184 restrict val_fld_1500
    val_fld_1066 h_step_hyp_18384 Φ E φ
  refine ⟨key, fun y hy => ?_⟩
  obtain ⟨w, hw, -⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := Φ.π) (g := φ.t) y
      (IsLocalRing.closedPoint E) hy
  have : φ.i (φ.isPullback.isoPullback.inv w) = y := by
    rw [← Scheme.Hom.comp_apply, φ.isPullback.isoPullback_inv_fst, hw]
  exact this ▸ key _

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
