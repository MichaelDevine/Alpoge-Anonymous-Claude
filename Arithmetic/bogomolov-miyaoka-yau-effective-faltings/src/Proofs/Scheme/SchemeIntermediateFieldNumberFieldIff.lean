import Proofs.Scheme.IntegralSchemeIntermediateFieldDefs

noncomputable section

namespace aux_sym_5167.AuxNs6225.Scheme

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs2369 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace AuxNs3421

theorem aux_iff_lem_58 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (a : F) :
    a ∈ (w.maximalIdeal.valuation F).valuationSubring ↔ w a ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← FinitePlace.norm_embedding_eq,
    FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]

theorem aux_lem_149 {F : Type} [Field F] [NumberField F]
    (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    (l.valuation F).valuationSubring ≠ ⊤ := by
  intro h
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot l.ne_bot
  have hlt : l.valuation F (algebraMap (𝓞 F) F x) < 1 := (l.valuation_lt_one_iff_mem x).2 hx
  have aux_sym_8036 : algebraMap (𝓞 F) F x ≠ 0 := by
    simpa using hx0
  have hinv : (algebraMap (𝓞 F) F x)⁻¹ ∈ (l.valuation F).valuationSubring := by
    rw [h]; trivial
  rw [Valuation.mem_valuationSubring_iff, map_inv₀] at hinv
  have hpos : 0 < l.valuation F (algebraMap (𝓞 F) F x) := (Valuation.pos_iff _).2 aux_sym_8036
  exact absurd hlt (not_lt.2 ((inv_le_one₀ hpos).1 hinv))

theorem submodule_iff_lem_13 {k L M : Type} [Field k] [Field L] [Algebra k L] [AddCommGroup M]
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
  · rintro ⟨y, hy, h_step_42075⟩
    rwa [hω h_step_42075] at hy
  · intro h
    exact ⟨φ, h, rfl⟩

theorem aux_lem_20155 {E K₁ K : Type} [Field E] [Field K₁] [Field K] [Algebra E K₁] [Algebra E aux_sym_7787]
    [Algebra aux_sym_7787 K] [Algebra K₁ K] [Algebra E K] [IsScalarTower E K₁ K] [IsScalarTower E aux_sym_7787 K]
    (T : Set K₁) : Submodule.span aux_sym_7787 (algebraMap K₁ K '' (Submodule.span E T : Set K₁)) =
      Submodule.span aux_sym_7787 (algebraMap K₁ K '' T) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    induction hy using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply E aux_sym_7787 K, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

theorem aux_lem_358 (aux_sym_4970 Q M R L aux_sym_4596 H h_step_27292 h_step_55622 ε ε' d G : ℝ) (hEF : 0 ≤ aux_sym_4970) (hQ : 1 ≤ Q) (h_step_17269 : Q ≤ d)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hD : 0 ≤ aux_sym_4596) (hε' : 0 < ε') (h_step_13664 : ε' * (|h_step_55622| + 1) = ε)
    (h_step_26224 : Q * H ≤ h_step_55622 * L + h_step_55622 * aux_sym_4596 + h_step_55622) :
    aux_sym_4970 * Q * (M * ((R + (G + ε') * aux_sym_4596) / Q + ε' * H) + h_step_27292) ≤
      aux_sym_4970 * (M * (R + ε * L + (G + ε) * aux_sym_4596) + (d * |h_step_27292| + M * (ε' * |h_step_55622|))) := by
  have h_step_17208 : Q ≠ 0 := by positivity
  have h1 : Q * h_step_27292 ≤ d * |h_step_27292| := (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans
    (mul_le_mul_of_nonneg_right h_step_17269 (abs_nonneg _))
  have h2 : h_step_55622 * L + h_step_55622 * aux_sym_4596 + h_step_55622 ≤ |h_step_55622| * L + |h_step_55622| * aux_sym_4596 + |h_step_55622| := by
    have := le_abs_self h_step_55622
    nlinarith [mul_le_mul_of_nonneg_right this hL, mul_le_mul_of_nonneg_right this hD]
  have h3 : ε' * (Q * H) ≤ ε' * (|h_step_55622| * L + |h_step_55622| * aux_sym_4596 + |h_step_55622|) :=
    mul_le_mul_of_nonneg_left (h_step_26224.trans h2) hε'.le
  have h5 : ε * L = ε' * |h_step_55622| * L + ε' * L := by rw [← h_step_13664]; ring
  have aux_sym_10106 : ε * aux_sym_4596 = ε' * |h_step_55622| * aux_sym_4596 + ε' * aux_sym_4596 := by rw [← h_step_13664]; ring
  have h4 : ε' * aux_sym_4596 + ε' * (Q * H) ≤ ε * L + ε * aux_sym_4596 + ε' * |h_step_55622| := by
    nlinarith [mul_nonneg hε'.le hL]
  have h7 : aux_sym_4970 * Q * (M * ((R + (G + ε') * aux_sym_4596) / Q + ε' * H) + h_step_27292) =
      aux_sym_4970 * (M * (R + (G + ε') * aux_sym_4596 + ε' * (Q * H)) + Q * h_step_27292) := by
    field_simp
  rw [h7]
  apply mul_le_mul_of_nonneg_left _ hEF
  nlinarith [mul_le_mul_of_nonneg_left h4 hM]

theorem aux_decl_21 : AuxNs5878 := by
  intro hK h_step_10884 h_step_48755 h_step_28865 h_step_50758 h_step_30675 h_step_20440 h_step_12658 hPL aux_sym_6448 h_step_18195 hSP h_step_43326 g d ε hg hε
  obtain ⟨n, h_step_55622, h_step_53966⟩ := hSP g hg d
  have hA1 : (0 : ℝ) < |h_step_55622| + 1 := by positivity
  set ε' : ℝ := ε / (|h_step_55622| + 1) with h_step_9592
  have hε' : 0 < ε' := div_pos hε hA1
  have h_step_13664 : ε' * (|h_step_55622| + 1) = ε := div_mul_cancel₀ ε (ne_of_gt hA1)
  obtain ⟨m₀, hm₀⟩ := h_step_43326 g d n ε' hg hε'
  refine ⟨max m₀ 2, fun m hm => ?_⟩
  obtain ⟨h_step_27292, h_step_5660⟩ := hm₀ m (le_trans (le_max_left _ _) hm)
  have aux_sym_3668 : 2 ≤ m := le_trans (le_max_right _ _) hm
  refine ⟨d * |h_step_27292| + (m : ℝ) ^ 2 / 2 * (ε' * |h_step_55622|), ?_⟩
  intro F E _ _ _ _ _ C C' p S r hd h_step_46364 hbase h_step_52168 hS N t s γ γ' ht hs h_step_26873 hinf hfin hfinite
  have h_step_8023 := (hK.aux_sym_4681 F C).1
  have h_step_25124 := (hK.aux_sym_4681 E C').1
  obtain ⟨i, h_step_54402, h_step_14469, -⟩ := hK.fld_113 F E C C' p hbase
  obtain ⟨t₀, ht₀, -⟩ := h_step_8023.1
  have ht' : Transcendental E (i t₀) := by
    intro halg
    let _ : Algebra F C'.field := ((algebraMap E C'.field).comp (algebraMap F E)).toAlgebra
    have _ : IsScalarTower F E C'.field := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have h2 : IsAlgebraic F (i t₀) := halg.restrictScalars F
    let h_step_43354 : C.field →ₐ[F] C'.field := { i with commutes' := fun a => h_step_54402 a }
    exact ht₀ ((isAlgebraic_algHom_iff h_step_43354 h_step_43354.toRingHom.injective).1 h2)
  obtain ⟨d₀, h_step_8719, -, -, h_step_47279, -⟩ := h_step_28865 F C t₀ ht₀
  obtain ⟨d₁, h_step_31834, -, h_step_38453, -, h_step_22313⟩ := h_step_28865 E C' (i t₀) ht'
  have h_step_14478 : d₀ ≠ 0 := by
    intro h0; rw [h0] at h_step_8719; simp at h_step_8719
  obtain ⟨K, _, _, _, _, _, _, _, _, _, _, _, _, _, X, aux_sym_10764, h_step_47289, hadj, h_step_27892, h_step_44005, h_step_34742⟩ :=
    h_step_18195 F E C.field C'.field i t₀ d₀ d₁ h_step_8023 h_step_25124 h_step_54402 h_step_14469 h_step_8719 h_step_31834
  have hx0 : X.x ∈ Set.range (algebraMap C.field K) := ⟨t₀, h_step_27892.symm⟩
  have hadj1 : IntermediateField.adjoin aux_sym_7787 (Set.range (algebraMap C'.field K)) = ⊤ := by
    rw [eq_top_iff, ← hadj]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨b, rfl⟩
    exact ⟨i b, h_step_47289 b⟩
  have hx1 : X.x ∈ Set.range (algebraMap C'.field K) := ⟨i t₀, by rw [h_step_47289, h_step_27892]⟩
  have h_step_8498 : ∀ a : E, algebraMap C'.field K (algebraMap E C'.field a) = algebraMap aux_sym_7787 K (up a) :=
    fun a => (IsScalarTower.algebraMap_apply E C'.field K a).symm.trans
      (IsScalarTower.algebraMap_apply E aux_sym_7787 K a)
  obtain ⟨z, G, h_step_21571, hGH⟩ := h_step_53966 F C S hd h_step_46364 h_step_52168
  obtain ⟨aux_sym_3136, h_step_42719, h_step_8519, h_step_2558, h_step_32655⟩ := hPL F C.field h_step_8023 K X d₀ hadj hx0 h_step_44005 n z G h_step_21571

  have h_step_18697 : aux_sym_2928 aux_sym_7787 K = g := by
    have h_step_7230 := h_step_30675 F C.field h_step_8023 K X d₀ hadj hx0 h_step_44005 1
    have hsep : auxDef_12956 F t₀ := by
      have _ := (hK.aux_sym_4098 F C.field h_step_8023.1).1 t₀ ht₀
      exact ⟨ht₀, inferInstance⟩
    have hbij := (hK.aux_sym_4098 F C.field h_step_8023.1).2.2 t₀ hsep
    let Φ : C.field →ₗ[F] Ω[C.field⁄F] :=
      { toFun := fun φ => φ • D F C.field t₀
        map_add' := fun a b => add_smul a b _
        map_smul' := fun a φ => by rw [RingHom.id_apply, smul_assoc] }
    let V : Submodule F C.field := C.aux_sym_4531.comap Φ
    have hV : {φ | aux_sym_8954 d₀ 1 φ} = (V : Set C.field) := by
      ext φ; exact (h_step_47279 φ).symm
    have h_step_4081 : finrank F V = C.aux_sym_2928 := by
      have e := Submodule.equivMapOfInjective Φ hbij.injective V
      rw [e.finrank_eq, Submodule.map_comap_eq_of_surjective hbij.surjective]
      rfl
    have _ : Module.Finite F V := Module.finite_of_finrank_pos (by rw [h_step_4081, h_step_46364]; omega)
    let b := Module.finBasis F V
    let e : Fin (finrank F V) → C.field := fun j => (b j : C.field)
    have hli : LinearIndependent F e := b.linearIndependent.map' V.subtype V.ker_subtype
    have h_step_35397 : Submodule.span F (Set.range e) = V := by
      have : Set.range e = V.subtype '' Set.range b := by rw [← Set.range_comp]; rfl
      rw [this, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
    have h_step_21558 := (h_step_50758 F C.field h_step_8023 K X d₀ hadj hx0 h_step_44005).2.2 _ e hli
    have hR1 := h_step_7230.1
    rw [Nat.cast_one] at hR1
    rw [← h_step_7230.2.1, hR1, hV, ← h_step_35397, aux_lem_20155, ← Set.range_comp, finrank_span_eq_card h_step_21558,
      Fintype.card_fin, h_step_4081, h_step_46364]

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
  have h_step_43605 : ∀ w : FinitePlace F, 2 * g - 2 ≤ r' w ∨ ∃ ν, auxDef_2616 aux_sym_3136 X g w ν ∧ 3 * ν ≤ r' w := by
    intro w
    have mk : ∀ ν, schemeDef_136 C (w.maximalIdeal.valuation F).valuationSubring ν →
        auxDef_2616 aux_sym_3136 X g w ν := by
      intro ν hν
      obtain ⟨k, B, θ, ch, hat⟩ := h_step_10884 F C _ ν d₀ (aux_lem_149 _) h_step_14478 hν
      have := h_step_20440 F C.field h_step_8023 K X d₀ hadj hx0 h_step_44005 n aux_sym_3136 w _ k ν B θ ch (by omega)
        (aux_iff_lem_58 w) h_step_2558 hat
      rwa [h_step_18697] at this
    by_cases hS' : w.maximalIdeal ∈ S
    · have hr : r' w = r w.maximalIdeal := by rw [hr']; simp [hS']
      rcases hS _ hS' with h | ⟨ν, hν, h3⟩
      · left; rw [hr]; exact h
      · right; exact ⟨ν, mk ν hν, hr ▸ h3⟩
    · right
      refine ⟨0, mk 0 (h_step_48755 F C _ (aux_lem_149 _) (h_step_52168 _ hS')), by omega⟩

  obtain ⟨c, hc0, hc⟩ := aux_sym_6448 E C' m t (i t₀) (by omega) ht ht'
  have h_step_18398 : ∀ y, aux_sym_3136.AuxNs243 F y → y ∈ Set.range (algebraMap C'.field K) := fun y hy => by
    obtain ⟨b, hb⟩ := (h_step_2558 y).1 hy
    exact ⟨i b, (h_step_47289 b).trans hb⟩
  have hxt : algebraMap C'.field K (i t₀) = X.x := (h_step_47289 t₀).trans h_step_27892.symm
  have h_step_46680 : ∀ a : Fin N → E, ∑ j, up (a j) • algebraMap C'.field K (s j * c) =
      algebraMap C'.field K ((∑ j, a j • s j) * c) := by
    intro a
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, Algebra.smul_def (a j) (s j * c),
      map_mul (algebraMap C'.field K) (algebraMap E C'.field (a j)), h_step_8498, Algebra.smul_def]
  have h_step_28830 : ∀ y : C'.field, algebraMap C'.field K y ∈ Subfield.closure
      (Set.range (algebraMap C.field K) ∪ Set.range fun a : E => algebraMap aux_sym_7787 K (up a)) := by
    intro y
    have hy : y ∈ (IntermediateField.adjoin E (Set.range i)).toSubfield := by
      rw [h_step_14469]; trivial
    rw [IntermediateField.adjoin_toSubfield] at hy
    have hle : Subfield.closure (Set.range (algebraMap E C'.field) ∪ Set.range i) ≤
        (Subfield.closure (Set.range (algebraMap C.field K) ∪
          Set.range fun a : E => algebraMap aux_sym_7787 K (up a))).comap (algebraMap C'.field K) := by
      rw [Subfield.closure_le]
      rintro x (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact Subfield.subset_closure (Or.inr ⟨a, (h_step_8498 a).symm⟩)
      · exact Subfield.subset_closure (Or.inl ⟨b, (h_step_47289 b).symm⟩)
    exact hle hy
  have aux_sym_9897 : LinearIndependent E fun j => s j * c :=
    hs.map' (LinearMap.mulRight E c) (LinearMap.ker_eq_bot.2 (mul_left_injective₀ hc0))
  have h_step_52664 := (h_step_50758 E C'.field h_step_25124 K X d₁ hadj1 hx1 h_step_34742).2.2 N _ aux_sym_9897
  have hsep : auxDef_12956 E (i t₀) := by
    have _ := (hK.aux_sym_4098 E C'.field h_step_25124.1).1 (i t₀) ht'
    exact ⟨ht', inferInstance⟩
  have hinj := ((hK.powers E C'.field h_step_25124.1 (i t₀) m hsep).1).injective
  have hc1 : ∀ x : C'.field, x • aux_decl_196 E m (D E C'.field t) =
      (x * c) • aux_decl_196 E m (D E C'.field (i t₀)) := fun x => (hc x).1
  simp only [hc1] at h_step_26873
  have h_step_3579 : {φ | aux_sym_8954 d₁ m φ} =
      (Submodule.span E (Set.range fun j => s j * c) : Set C'.field) := by
    ext φ
    change aux_sym_8954 d₁ m φ ↔ _
    rw [← h_step_38453 m φ, ← h_step_26873]
    exact submodule_iff_lem_13 _ hinj _ φ
  have hsspan : Submodule.span aux_sym_7787 (Set.range fun j => algebraMap C'.field K (s j * c)) =
      X.R m 0 := by
    rw [(h_step_30675 E C'.field h_step_25124 K X d₁ hadj1 hx1 h_step_34742 m).1, h_step_3579, aux_lem_20155, ← Set.range_comp]
    rfl

  have h_step_42243 : ∀ v : InfinitePlace E, (γ v).det ≠ 0 ∧ ∀ i' (σ : aux_sym_7787 →+* ℂ),
      (∀ a : E, ‖σ (up a)‖ = v a) →
        integralPolyTraceDef aux_sym_3136 X σ m (∑ j, up (γ v i' j) • algebraMap C'.field K (s j * c)) := by
    intro v
    refine ⟨(hinf v).1, fun i' σ hσ => ?_⟩
    have aux_sym_1068 : InfinitePlace.mk (σ.comp (algebraMap E aux_sym_7787)) = v :=
      InfinitePlace.ext _ _ fun a => by rw [InfinitePlace.apply]; exact hσ a
    have h1 := (hinf v).2 i' _ aux_sym_1068
    rw [(hc _).2] at h1
    rw [h_step_46680]
    exact h_step_12658 E C'.field h_step_25124 K X d₁ hadj1 hx1 h_step_34742 F n aux_sym_3136 σ m _ (i t₀) aux_sym_3668 hxt h_step_18398 h1
  have aux_sym_5417 : ∀ v : FinitePlace E, (γ' v).det ≠ 0 ∧ ∀ i' (v' : AbsoluteValue aux_sym_7787 ℝ)
      (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) → algHomDef_30 V v' →
        auxDef_7111 X V m (∑ j, up (γ' v i' j) • algebraMap C'.field K (s j * c)) := by
    intro v
    refine ⟨(hfin v).1, fun i' v' V hv' hV => ?_⟩
    have h1 := (hfin v).2 i'
    rw [hc1] at h1
    obtain ⟨c', hc', u, hu⟩ := h_step_22313 m _ v.1 h1 (V.comap (algebraMap C'.field K)) fun a => by
      rw [ValuationSubring.mem_comap, h_step_8498, hV (up a), hv' a, FinitePlace.coe_apply]
    refine ⟨algebraMap C'.field K c', hc', algebraMap C'.field K u, ?_⟩
    rw [h_step_46680, hu, map_mul, map_pow, map_div₀, h_step_34742]
  have key := h_step_5660 F E K aux_sym_3136 X r' N (fun j => algebraMap C'.field K (s j * c)) γ γ'
    (fun a ha => by
      obtain ⟨b, hb⟩ := ha
      exact ⟨algebraMap F E b, by rw [aux_sym_10764]; exact hb⟩)
    hd h_step_18697 ((h_step_2558 X.x).2 hx0) h_step_43605 (fun j => h_step_32655 E _ (h_step_28830 _)) h_step_52664 hsspan h_step_42243 aux_sym_5417
    hfinite
  rw [hsum] at key
  refine key.trans ?_

  have h_step_4984 : (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F := by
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
  rw [h_step_4984, hdist]
  exact aux_lem_358 _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.cast_nonneg _) (by exact_mod_cast Module.finrank_pos)
    (by exact_mod_cast hd) (by positivity)
    (Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _) hD hε' h_step_13664 (h_step_42719.trans hGH)

end AuxNs3421

theorem AuxNs3421 : AuxNs5878 := by
  exact aux_sym_5167.AuxNs6225.Scheme.AuxNs3421.aux_decl_21

end aux_sym_5167.AuxNs6225.Scheme
