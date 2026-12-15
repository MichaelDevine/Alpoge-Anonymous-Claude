import Proofs.SchemesCurves.SchemeSchemesCurvesStruct36

noncomputable section

namespace Arithmetic2.Parshin.Scheme

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace SchemesCurvesNs488

theorem ideal_val_iff_of_fin_place_lem {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (a : F) :
    a ∈ (w.maximalIdeal.valuation F).valuationSubring ↔ w a ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← FinitePlace.norm_embedding_eq,
    FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]

theorem core_arithmetic_exists_lem_6 {F : Type} [Field F] [NumberField F]
    (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    (l.valuation F).valuationSubring ≠ ⊤ := by
  intro h
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot l.ne_bot
  have hlt : l.valuation F (algebraMap (𝓞 F) F x) < 1 := (l.valuation_lt_one_iff_mem x).2 hx
  have coeff_ne_zero_of_val_lem : algebraMap (𝓞 F) F x ≠ 0 := by
    simpa using hx0
  have hinv : (algebraMap (𝓞 F) F x)⁻¹ ∈ (l.valuation F).valuationSubring := by
    rw [h]; trivial
  rw [Valuation.mem_valuationSubring_iff, map_inv₀] at hinv
  have hpos : 0 < l.valuation F (algebraMap (𝓞 F) F x) := (Valuation.pos_iff _).2 coeff_ne_zero_of_val_lem
  exact absurd hlt (not_lt.2 ((inv_le_one₀ hpos).1 hinv))

theorem submodule_iff_of_inj_lem {k L M : Type} [Field k] [Field L] [Algebra k L] [AddCommGroup M]
    [Module L M] [Module k M] [IsScalarTower k L M] (ω : M)
    (hω : Function.Injective fun φ : L => φ • ω) {ι : Type} (f : ι → L) (φ : L) :
    φ • ω ∈ Submodule.span k (Set.range fun j => f j • ω) ↔
      φ ∈ Submodule.span k (Set.range f) := by
  let Φ : L →ₗ[k] M :=
    { toFun := fun φ => φ • ω
      map_add' := fun a b => add_smul a b ω
      map_smul' := fun a φ => by rw [RingHom.id_apply, smul_assoc] }
  have hr : (Set.range fun j => f j • ω) = Φ '' Set.range f := by
    rw [← Set.range_comp]; rfl
  rw [hr, Submodule.span_image, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, h_step_hyp_47584⟩
    rwa [hω h_step_hyp_47584] at hy
  · intro h
    exact ⟨φ, h, rfl⟩

theorem submodule_mem_lem_272 {E K₁ K : Type} [Field E] [Field K₁] [Field K] [Algebra E K₁] [Algebra E ArtinGaloisStruct462]
    [Algebra ArtinGaloisStruct462 K] [Algebra K₁ K] [Algebra E K] [IsScalarTower E K₁ K] [IsScalarTower E ArtinGaloisStruct462 K]
    (T : Set K₁) : Submodule.span ArtinGaloisStruct462 (algebraMap K₁ K '' (Submodule.span E T : Set K₁)) =
      Submodule.span ArtinGaloisStruct462 (algebraMap K₁ K '' T) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    induction hy using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply E ArtinGaloisStruct462 K, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

theorem abelian_heights_le_of_abs_lem (PolynomialRingsNs1080 Q M R L complexAnalyticDef_62 H h_step_hyp_30924 h_step_hyp_62834 ε ε' d G : ℝ) (hEF : 0 ≤ PolynomialRingsNs1080) (hQ : 1 ≤ Q) (h_step_hyp_19510 : Q ≤ d)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hD : 0 ≤ complexAnalyticDef_62) (hε' : 0 < ε') (h_step_hyp_15482 : ε' * (|h_step_hyp_62834| + 1) = ε)
    (h_eq_hyp_4530 : Q * H ≤ h_step_hyp_62834 * L + h_step_hyp_62834 * complexAnalyticDef_62 + h_step_hyp_62834) :
    PolynomialRingsNs1080 * Q * (M * ((R + (G + ε') * complexAnalyticDef_62) / Q + ε' * H) + h_step_hyp_30924) ≤
      PolynomialRingsNs1080 * (M * (R + ε * L + (G + ε) * complexAnalyticDef_62) + (d * |h_step_hyp_30924| + M * (ε' * |h_step_hyp_62834|))) := by
  have h_ne_zero_hyp_604 : Q ≠ 0 := by positivity
  have h1 : Q * h_step_hyp_30924 ≤ d * |h_step_hyp_30924| := (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans
    (mul_le_mul_of_nonneg_right h_step_hyp_19510 (abs_nonneg _))
  have h2 : h_step_hyp_62834 * L + h_step_hyp_62834 * complexAnalyticDef_62 + h_step_hyp_62834 ≤ |h_step_hyp_62834| * L + |h_step_hyp_62834| * complexAnalyticDef_62 + |h_step_hyp_62834| := by
    have := le_abs_self h_step_hyp_62834
    nlinarith [mul_le_mul_of_nonneg_right this hL, mul_le_mul_of_nonneg_right this hD]
  have h3 : ε' * (Q * H) ≤ ε' * (|h_step_hyp_62834| * L + |h_step_hyp_62834| * complexAnalyticDef_62 + |h_step_hyp_62834|) :=
    mul_le_mul_of_nonneg_left (h_eq_hyp_4530.trans h2) hε'.le
  have h5 : ε * L = ε' * |h_step_hyp_62834| * L + ε' * L := by rw [← h_step_hyp_15482]; ring
  have core_arithmetic_eq_lem_23628 : ε * complexAnalyticDef_62 = ε' * |h_step_hyp_62834| * complexAnalyticDef_62 + ε' * complexAnalyticDef_62 := by rw [← h_step_hyp_15482]; ring
  have h4 : ε' * complexAnalyticDef_62 + ε' * (Q * H) ≤ ε * L + ε * complexAnalyticDef_62 + ε' * |h_step_hyp_62834| := by
    nlinarith [mul_nonneg hε'.le hL]
  have h7 : PolynomialRingsNs1080 * Q * (M * ((R + (G + ε') * complexAnalyticDef_62) / Q + ε' * H) + h_step_hyp_30924) =
      PolynomialRingsNs1080 * (M * (R + (G + ε') * complexAnalyticDef_62 + ε' * (Q * H)) + Q * h_step_hyp_30924) := by
    field_simp
  rw [h7]
  apply mul_le_mul_of_nonneg_left _ hEF
  nlinarith [mul_le_mul_of_nonneg_left h4 hM]

theorem ideal_exists_of_prime_lem : WittSubspaceNs1038 := by
  intro hK h_step_hyp_12352 h_step_hyp_55074 h_step_hyp_32752 h_eq_hyp_8870 h_le_hyp_8554 h_step_hyp_23084 h_step_hyp_14360 hPL coeffSumPolyDef h_step_hyp_20566 hSP h_step_hyp_48964 g d ε hg hε
  obtain ⟨n, h_step_hyp_62834, h_step_hyp_60992⟩ := hSP g hg d
  have hA1 : (0 : ℝ) < |h_step_hyp_62834| + 1 := by positivity
  set ε' : ℝ := ε / (|h_step_hyp_62834| + 1) with h_step_hyp_10918
  have hε' : 0 < ε' := div_pos hε hA1
  have h_step_hyp_15482 : ε' * (|h_step_hyp_62834| + 1) = ε := div_mul_cancel₀ ε (ne_of_gt hA1)
  obtain ⟨m₀, hm₀⟩ := h_step_hyp_48964 g d n ε' hg hε'
  refine ⟨max m₀ 2, fun m hm => ?_⟩
  obtain ⟨h_step_hyp_30924, h_step_hyp_6478⟩ := hm₀ m (le_trans (le_max_left _ _) hm)
  have matrix_linear_eq_zero_lem_508 : 2 ≤ m := le_trans (le_max_right _ _) hm
  refine ⟨d * |h_step_hyp_30924| + (m : ℝ) ^ 2 / 2 * (ε' * |h_step_hyp_62834|), ?_⟩
  intro F E _ _ _ _ _ C C' p S r hd h_poly_hyp_80 hbase h_step_hyp_58940 hS N t s γ γ' ht hs h_mem_hyp_2074 hinf hfin hfinite
  have h_le_hyp_2188 := (hK.IsCombinatoricsGraphIffPred16 F C).1
  have h_le_hyp_7008 := (hK.IsCombinatoricsGraphIffPred16 E C').1
  obtain ⟨i, h_step_hyp_61480, h_step_hyp_16440, -⟩ := hK.val_fld_248 F E C C' p hbase
  obtain ⟨t₀, ht₀, -⟩ := h_le_hyp_2188.1
  have ht' : Transcendental E (i t₀) := by
    intro halg
    let _ : Algebra F C'.field := ((algebraMap E C'.field).comp (algebraMap F E)).toAlgebra
    have _ : IsScalarTower F E C'.field := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have h2 : IsAlgebraic F (i t₀) := halg.restrictScalars F
    let h_step_hyp_48996 : C.field →ₐ[F] C'.field := { i with commutes' := fun a => h_step_hyp_61480 a }
    exact ht₀ ((isAlgebraic_algHom_iff h_step_hyp_48996 h_step_hyp_48996.toRingHom.injective).1 h2)
  obtain ⟨d₀, h_step_hyp_9906, -, -, h_step_hyp_53392, -⟩ := h_step_hyp_32752 F C t₀ ht₀
  obtain ⟨d₁, h_step_hyp_36088, -, h_step_hyp_43550, -, h_step_hyp_25212⟩ := h_step_hyp_32752 E C' (i t₀) ht'
  have h_ne_zero_hyp_492 : d₀ ≠ 0 := by
    intro h0; rw [h0] at h_step_hyp_9906; simp at h_step_hyp_9906
  obtain ⟨K, _, _, _, _, _, _, _, _, _, _, _, _, _, X, mvpoly_poly_ideal_exists_lem_42, h_step_hyp_53404, hadj, h_step_hyp_31624, h_step_hyp_49704, h_step_hyp_39312⟩ :=
    h_step_hyp_20566 F E C.field C'.field i t₀ d₀ d₁ h_le_hyp_2188 h_le_hyp_7008 h_step_hyp_61480 h_step_hyp_16440 h_step_hyp_9906 h_step_hyp_36088
  have hx0 : X.x ∈ Set.range (algebraMap C.field K) := ⟨t₀, h_step_hyp_31624.symm⟩
  have hadj1 : IntermediateField.adjoin ArtinGaloisStruct462 (Set.range (algebraMap C'.field K)) = ⊤ := by
    rw [eq_top_iff, ← hadj]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨b, rfl⟩
    exact ⟨i b, h_step_hyp_53404 b⟩
  have hx1 : X.x ∈ Set.range (algebraMap C'.field K) := ⟨i t₀, by rw [h_step_hyp_53404, h_step_hyp_31624]⟩
  have h_step_hyp_9670 : ∀ a : E, algebraMap C'.field K (algebraMap E C'.field a) = algebraMap ArtinGaloisStruct462 K (up a) :=
    fun a => (IsScalarTower.algebraMap_apply E C'.field K a).symm.trans
      (IsScalarTower.algebraMap_apply E ArtinGaloisStruct462 K a)
  obtain ⟨z, G, h_step_hyp_24340, hGH⟩ := h_step_hyp_60992 F C S hd h_poly_hyp_80 h_step_hyp_58940
  obtain ⟨IsMatrixLinearExistsPred170, h_eq_hyp_7448, h_ne_zero_hyp_280, h_step_hyp_2958, h_step_hyp_36972⟩ := hPL F C.field h_le_hyp_2188 K X d₀ hadj hx0 h_step_hyp_49704 n z G h_step_hyp_24340

  have h_step_hyp_21130 : genus ArtinGaloisStruct462 K = g := by
    have h_eq_hyp_1252 := h_le_hyp_8554 F C.field h_le_hyp_2188 K X d₀ hadj hx0 h_step_hyp_49704 1
    have hsep : IsDerivCoeffExistsPred2 F t₀ := by
      have _ := (hK.IsMvpolyPolyExistsPred114 F C.field h_le_hyp_2188.1).1 t₀ ht₀
      exact ⟨ht₀, inferInstance⟩
    have hbij := (hK.IsMvpolyPolyExistsPred114 F C.field h_le_hyp_2188.1).2.2 t₀ hsep
    let Φ : C.field →ₗ[F] Ω[C.field⁄F] :=
      { toFun := fun φ => φ • D F C.field t₀
        map_add' := fun a b => add_smul a b _
        map_smul' := fun a φ => by rw [RingHom.id_apply, smul_assoc] }
    let V : Submodule F C.field := C.forms.comap Φ
    have hV : {φ | MatrixLinearNs2330 d₀ 1 φ} = (V : Set C.field) := by
      ext φ; exact (h_step_hyp_53392 φ).symm
    have h_step_hyp_4658 : finrank F V = C.genus := by
      have e := Submodule.equivMapOfInjective Φ hbij.injective V
      rw [e.finrank_eq, Submodule.map_comap_eq_of_surjective hbij.surjective]
      rfl
    have _ : Module.Finite F V := Module.finite_of_finrank_pos (by rw [h_step_hyp_4658, h_poly_hyp_80]; omega)
    let b := Module.finBasis F V
    let e : Fin (finrank F V) → C.field := fun j => (b j : C.field)
    have hli : LinearIndependent F e := b.linearIndependent.map' V.subtype V.ker_subtype
    have h_step_hyp_40112 : Submodule.span F (Set.range e) = V := by
      have : Set.range e = V.subtype '' Set.range b := by rw [← Set.range_comp]; rfl
      rw [this, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
    have h_lin_indep_hyp_58 := (h_eq_hyp_8870 F C.field h_le_hyp_2188 K X d₀ hadj hx0 h_step_hyp_49704).2.2 _ e hli
    have hR1 := h_eq_hyp_1252.1
    rw [Nat.cast_one] at hR1
    rw [← h_eq_hyp_1252.2.1, hR1, hV, ← h_step_hyp_40112, submodule_mem_lem_272, ← Set.range_comp, finrank_span_eq_card h_lin_indep_hyp_58,
      Fintype.card_fin, h_step_hyp_4658, h_poly_hyp_80]

  let r' : FinitePlace F →₀ ℕ := Finsupp.onFinset (S.image FinitePlace.mk)
    (fun w => if w.maximalIdeal ∈ S then r w.maximalIdeal else 0) (by
      intro w hw
      by_cases h : w.maximalIdeal ∈ S
      · exact Finset.mem_image.2 ⟨_, h, FinitePlace.mk_maximalIdeal w⟩
      · simp [h] at hw)
  have hr' : ∀ w, r' w = if w.maximalIdeal ∈ S then r w.maximalIdeal else 0 :=
    fun w => Finsupp.onFinset_apply
  have hsum : r'.sum (fun l k => (k : ℝ) * Real.log (Ideal.absNorm l.maximalIdeal.asIdeal)) =
      ∑ l ∈ S, (r l : ℝ) * Real.log (Ideal.absNorm l.asIdeal) := by
    rw [Finsupp.onFinset_sum _ (fun _ => by simp), Finset.sum_image
      (fun a _ b _ h => FinitePlace.mk_eq_iff.1 h)]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp [FinitePlace.maximalIdeal_mk, hl]
  have h_step_hyp_49282 : ∀ w : FinitePlace F, 2 * g - 2 ≤ r' w ∨ ∃ ν, IsSubmoduleSumFinPlaceIffPred IsMatrixLinearExistsPred170 X g w ν ∧ 3 * ν ≤ r' w := by
    intro w
    have mk : ∀ ν, IsSchemeExistsPred8 C (w.maximalIdeal.valuation F).valuationSubring ν →
        IsSubmoduleSumFinPlaceIffPred IsMatrixLinearExistsPred170 X g w ν := by
      intro ν hν
      obtain ⟨k, B, θ, ch, hat⟩ := h_step_hyp_12352 F C _ ν d₀ (core_arithmetic_exists_lem_6 _) h_ne_zero_hyp_492 hν
      have := h_step_hyp_23084 F C.field h_le_hyp_2188 K X d₀ hadj hx0 h_step_hyp_49704 n IsMatrixLinearExistsPred170 w _ k ν B θ ch (by omega)
        (ideal_val_iff_of_fin_place_lem w) h_step_hyp_2958 hat
      rwa [h_step_hyp_21130] at this
    by_cases hS' : w.maximalIdeal ∈ S
    · have hr : r' w = r w.maximalIdeal := by rw [hr']; simp [hS']
      rcases hS _ hS' with h | ⟨ν, hν, h3⟩
      · left; rw [hr]; exact h
      · right; exact ⟨ν, mk ν hν, hr ▸ h3⟩
    · right
      refine ⟨0, mk 0 (h_step_hyp_55074 F C _ (core_arithmetic_exists_lem_6 _) (h_step_hyp_58940 _ hS')), by omega⟩

  obtain ⟨c, hc0, hc⟩ := coeffSumPolyDef E C' m t (i t₀) (by omega) ht ht'
  have h_mem_hyp_1494 : ∀ y, IsMatrixLinearExistsPred170.WittSubspaceNs42 F y → y ∈ Set.range (algebraMap C'.field K) := fun y hy => by
    obtain ⟨b, hb⟩ := (h_step_hyp_2958 y).1 hy
    exact ⟨i b, (h_step_hyp_53404 b).trans hb⟩
  have hxt : algebraMap C'.field K (i t₀) = X.x := (h_step_hyp_53404 t₀).trans h_step_hyp_31624.symm
  have h_sum_mem_hyp_140 : ∀ a : Fin N → E, ∑ j, up (a j) • algebraMap C'.field K (s j * c) =
      algebraMap C'.field K ((∑ j, a j • s j) * c) := by
    intro a
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, Algebra.smul_def (a j) (s j * c),
      map_mul (algebraMap C'.field K) (algebraMap E C'.field (a j)), h_step_hyp_9670, Algebra.smul_def]
  have h_step_hyp_32710 : ∀ y : C'.field, algebraMap C'.field K y ∈ Subfield.closure
      (Set.range (algebraMap C.field K) ∪ Set.range fun a : E => algebraMap ArtinGaloisStruct462 K (up a)) := by
    intro y
    have hy : y ∈ (IntermediateField.adjoin E (Set.range i)).toSubfield := by
      rw [h_step_hyp_16440]; trivial
    rw [IntermediateField.adjoin_toSubfield] at hy
    have hle : Subfield.closure (Set.range (algebraMap E C'.field) ∪ Set.range i) ≤
        (Subfield.closure (Set.range (algebraMap C.field K) ∪
          Set.range fun a : E => algebraMap ArtinGaloisStruct462 K (up a))).comap (algebraMap C'.field K) := by
      rw [Subfield.closure_le]
      rintro x (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact Subfield.subset_closure (Or.inr ⟨a, (h_step_hyp_9670 a).symm⟩)
      · exact Subfield.subset_closure (Or.inl ⟨b, (h_step_hyp_53404 b).symm⟩)
    exact hle hy
  have mvpoly_poly_supp_mem_lem_114 : LinearIndependent E fun j => s j * c :=
    hs.map' (LinearMap.mulRight E c) (LinearMap.ker_eq_bot.2 (mul_left_injective₀ hc0))
  have h_eq_hyp_9202 := (h_eq_hyp_8870 E C'.field h_le_hyp_7008 K X d₁ hadj1 hx1 h_step_hyp_39312).2.2 N _ mvpoly_poly_supp_mem_lem_114
  have hsep : IsDerivCoeffExistsPred2 E (i t₀) := by
    have _ := (hK.IsMvpolyPolyExistsPred114 E C'.field h_le_hyp_7008.1).1 (i t₀) ht'
    exact ⟨ht', inferInstance⟩
  have hinj := ((hK.powers E C'.field h_le_hyp_7008.1 (i t₀) m hsep).1).injective
  have hc1 : ∀ x : C'.field, x • power_2 E m (D E C'.field t) =
      (x * c) • power_2 E m (D E C'.field (i t₀)) := fun x => (hc x).1
  simp only [hc1] at h_mem_hyp_2074
  have h_step_hyp_4060 : {φ | MatrixLinearNs2330 d₁ m φ} =
      (Submodule.span E (Set.range fun j => s j * c) : Set C'.field) := by
    ext φ
    change MatrixLinearNs2330 d₁ m φ ↔ _
    rw [← h_step_hyp_43550 m φ, ← h_mem_hyp_2074]
    exact submodule_iff_of_inj_lem _ hinj _ φ
  have hsspan : Submodule.span ArtinGaloisStruct462 (Set.range fun j => algebraMap C'.field K (s j * c)) =
      X.R m 0 := by
    rw [(h_le_hyp_8554 E C'.field h_le_hyp_7008 K X d₁ hadj1 hx1 h_step_hyp_39312 m).1, h_step_hyp_4060, submodule_mem_lem_272, ← Set.range_comp]
    rfl

  have h_sum_hyp_258 : ∀ v : InfinitePlace E, (γ v).det ≠ 0 ∧ ∀ i' (σ : ArtinGaloisStruct462 →+* ℂ),
      (∀ a : E, ‖σ (up a)‖ = v a) →
        IsPolyNormIntegralLePred IsMatrixLinearExistsPred170 X σ m (∑ j, up (γ v i' j) • algebraMap C'.field K (s j * c)) := by
    intro v
    refine ⟨(hinf v).1, fun i' σ hσ => ?_⟩
    have artin_galois_eq_lem_782 : InfinitePlace.mk (σ.comp (algebraMap E ArtinGaloisStruct462)) = v :=
      InfinitePlace.ext _ _ fun a => by rw [InfinitePlace.apply]; exact hσ a
    have h1 := (hinf v).2 i' _ artin_galois_eq_lem_782
    rw [(hc _).2] at h1
    rw [h_sum_mem_hyp_140]
    exact h_step_hyp_14360 E C'.field h_le_hyp_7008 K X d₁ hadj1 hx1 h_step_hyp_39312 F n IsMatrixLinearExistsPred170 σ m _ (i t₀) matrix_linear_eq_zero_lem_508 hxt h_mem_hyp_1494 h1
  have diff_on_diff_exists_lem_8 : ∀ v : FinitePlace E, (γ' v).det ≠ 0 ∧ ∀ i' (v' : AbsoluteValue ArtinGaloisStruct462 ℝ)
      (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) → IsArtinGaloisPropPred20 V v' →
        IsFinPlaceExistsPred6 X V m (∑ j, up (γ' v i' j) • algebraMap C'.field K (s j * c)) := by
    intro v
    refine ⟨(hfin v).1, fun i' v' V hv' hV => ?_⟩
    have h1 := (hfin v).2 i'
    rw [hc1] at h1
    obtain ⟨c', hc', u, hu⟩ := h_step_hyp_25212 m _ v.1 h1 (V.comap (algebraMap C'.field K)) fun a => by
      rw [ValuationSubring.mem_comap, h_step_hyp_9670, hV (up a), hv' a, FinitePlace.coe_apply]
    refine ⟨algebraMap C'.field K c', hc', algebraMap C'.field K u, ?_⟩
    rw [h_sum_mem_hyp_140, hu, map_mul, map_pow, map_div₀, h_step_hyp_39312]
  have key := h_step_hyp_6478 F E K IsMatrixLinearExistsPred170 X r' N (fun j => algebraMap C'.field K (s j * c)) γ γ'
    (fun a ha => by
      obtain ⟨b, hb⟩ := ha
      exact ⟨algebraMap F E b, by rw [mvpoly_poly_ideal_exists_lem_42]; exact hb⟩)
    hd h_step_hyp_21130 ((h_step_hyp_2958 X.x).2 hx0) h_step_hyp_49282 (fun j => h_step_hyp_36972 E _ (h_step_hyp_32710 _)) h_eq_hyp_9202 hsspan h_sum_hyp_258 diff_on_diff_exists_lem_8
    hfinite
  rw [hsum] at key
  refine key.trans ?_

  have h_le_hyp_1350 : (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  have hdist : ∑ l ∈ S, ((r l : ℝ) + ε) * Real.log (Ideal.absNorm l.asIdeal : ℝ) =
      ∑ l ∈ S, (r l : ℝ) * Real.log (Ideal.absNorm l.asIdeal : ℝ) +
        ε * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => add_mul _ _ _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rcases eq_or_ne (discr F) 0 with h | h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast Int.one_le_abs h)
  simp only [bound] at hGH
  rw [h_le_hyp_1350, hdist]
  exact abelian_heights_le_of_abs_lem _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.cast_nonneg _) (by exact_mod_cast Module.finrank_pos)
    (by exact_mod_cast hd) (by positivity)
    (Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _) hD hε' h_step_hyp_15482 (h_eq_hyp_7448.trans hGH)

end SchemesCurvesNs488

theorem SchemesCurvesNs488 : WittSubspaceNs1038 := by
  exact Arithmetic2.Parshin.Scheme.SchemesCurvesNs488.ideal_exists_of_prime_lem

end Arithmetic2.Parshin.Scheme
