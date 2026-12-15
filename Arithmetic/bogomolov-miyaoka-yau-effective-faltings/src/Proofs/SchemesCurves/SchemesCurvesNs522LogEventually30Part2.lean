import Proofs.SchemesCurves.SchemesCurvesNs522Mul

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12

namespace SchemesCurvesNs772

theorem log_eventually_lem_30 {L : Type} [Field L] {O : ValuationSubring L} {k n₁ n₂ : ℕ} {A α : Fin n₁ → L} {B β : Fin n₂ → L}
    {γ γ' ν : L} (h0 : γ' ≠ 0) (e : O.valuation γ' = O.valuation γ) (hA : ∀ i, A i = γ ^ k * ν * α i)
    (hB : ∀ j, B j = ν * β j) (hα : (∀ i, α i ∈ O) ∧ ∃ i, O.valuation (α i) = 1)
    (hβ : (∀ j, β j ∈ O) ∧ ∃ j, O.valuation (β j) = 1) : ConvexMeasureNs764 O k A B γ' := by
  obtain ⟨m, i, hi⟩ := hα
  obtain ⟨m', j, hj⟩ := hβ
  refine ⟨h0, i, j, fun i' => ?_, fun j' => ?_, ?_⟩
  · rw [hA, hA, map_mul _ _ (α i), map_mul _ _ (α i'), hi]
    exact mul_le_mul_right ((O.valuation_le_one_iff _).2 (m i')) _
  · rw [hB, hB, map_mul, map_mul, hj]
    exact mul_le_mul_right ((O.valuation_le_one_iff _).2 (m' j')) _
  · rw [hA, hB, map_mul, map_mul, map_mul, map_pow, hi, hj, e, mul_assoc]

theorem mvpoly_poly_tot_deg_iff_lem_10 {Y : Scheme.{0}} [IsIntegral Y] {z : Y} {O : ValuationSubring Y.functionField}
    (hO : O.toSubring = localRing z) {f : Y.functionField} : IsUnitAt z f ↔ O.valuation f = 1 := by
  have m : ∀ g, g ∈ localRing z ↔ O.valuation g ≤ 1 := fun g => by rw [← hO, O.valuation_le_one_iff]; rfl
  rw [IsUnitAt, m, m, map_inv₀]
  refine ⟨fun h => h.2.1.antisymm ((inv_le_one₀ ((Valuation.pos_iff _).2 h.1)).1 h.2.2), fun h => ⟨?_, h.le, ?_⟩⟩
  · rintro rfl
    simp at h
  · rw [h, inv_one]

variable {Φ : CoreArithmeticStruct470} {K : Type} [Field K] [CharZero K] (φ : Φ.CoreArithmeticNs1128 K) {z : φ.C.X}
  {O : ValuationSubring φ.C.field} {d : Derivation K φ.C.field φ.C.field}

omit [CharZero K] in
theorem core_arithmetic_prop_of_inj_lem (hO : O.toSubring = localRing z) {f : Φ.K} (hf : f ∈ localRing (φ.i z)) :
    ∃ f', Value2 φ.q f f' ∧ f' ∈ O ∧ (O.valuation f' = 1 ↔ IsUnitAt (φ.i z) f) := by
  obtain ⟨f', h1, h2, h3, -⟩ := (core_arithmetic_eq_lem_13762.val_fld_3546 φ.C.X Φ.X φ.i).2 z f hf
  exact ⟨f', h1, show f' ∈ O.toSubring from hO ▸ h2, (mvpoly_poly_tot_deg_iff_lem_10 hO).symm.trans h3⟩

omit [CharZero K] in
theorem val_exists_lem_70 (hO : O.toSubring = localRing z) {n : ℕ} {s : Fin n → Φ.K} {u : Φ.K}
    (h : IsFrame (φ.i z) s u) : ∃ α : Fin n → φ.C.field, (∀ i, Value2 φ.q (u * s i) (α i)) ∧ (∀ i, α i ∈ O) ∧
      ∃ i, O.valuation (α i) = 1 := by
  choose α h1 h2 h3 using fun i => core_arithmetic_prop_of_inj_lem φ hO (h.1 i)
  obtain ⟨i, hi⟩ := h.2
  exact ⟨α, h1, h2, i, (h3 i).2 hi⟩

def WittSubspaceNs784 (d : Derivation K φ.C.field φ.C.field) (l : φ.C.field) : Prop := l ≠ 0 ∧
  (∀ f e f' e', Φ.WittSubspaceWeightsNs (Φ.c (sum_eq_lem_44 φ.q)) f e → Value2 φ.q f f' → Value2 φ.q e e' → d f' = e' * l) ∧ ∀ z : φ.C.X, ∃ κ ≠ 0,
    Value2 φ.q (Φ.c (φ.i z) / Φ.c (sum_eq_lem_44 φ.q)) κ ∧ (∀ f ∈ localRing z, ∃ e ∈ localRing z, d f = e * (κ * l)) ∧
      ∃ f ∈ localRing z, ∃ e, IsUnitAt z e ∧ d f = e * (κ * l)

theorem core_arithmetic_lt_of_matrix_lem (hd : d ≠ 0) : ∃ l, WittSubspaceNs784 φ d l := by
  obtain ⟨ϑ, val_fld_2606⟩ := core_arithmetic_eq_lem_13762.val_fld_6280 _ K φ
  have key : ∀ f e : φ.C.field, D K φ.C.field f = e • ϑ → d f = e * d.liftKaehlerDifferential ϑ := fun f e h => by
    rw [← d.liftKaehlerDifferential_comp_D, h, map_smul, smul_eq_mul]
  refine ⟨d.liftKaehlerDifferential ϑ, fun convexMeasureDef_642 => hd ?_, fun f e f' e' h1 h2 h3 => key _ _ (val_fld_2606.2 f e f' e' h1 h2 h3),
    fun z => ?_⟩
  · obtain ⟨-, e, he⟩ := core_arithmetic_eq_lem_13762.val_fld_5968 K φ.C
    obtain ⟨z, hz⟩ := e.surjective ⟨⊤, fun _ => trivial⟩
    obtain ⟨κ, -, -, h, -⟩ := core_arithmetic_eq_lem_13762.val_fld_3090 _ K φ ϑ val_fld_2606 z
    ext f
    obtain ⟨e', -, h'⟩ := h f (by rw [← (he z).1, hz]; trivial)
    rw [key _ _ h', convexMeasureDef_642, mul_zero, Derivation.zero_apply]
  · obtain ⟨κ, linear_recurrence_eq_lem_476, hκ, h, f, hf, e, he, h'⟩ := core_arithmetic_eq_lem_13762.val_fld_3090 _ K φ ϑ val_fld_2606 z
    refine ⟨κ, linear_recurrence_eq_lem_476, hκ, fun g hg => ?_, f, hf, e, he, by rw [key _ _ h', mul_assoc]⟩
    obtain ⟨e', m, h''⟩ := h g hg
    exact ⟨e', m, by rw [key _ _ h'', mul_assoc]⟩

omit [CharZero K] in
theorem IsTensorLiouvilleLtPred (h : φ.i z ∉ Set.range Φ.z) : sum_eq_lem_44 φ.q ∉ Set.range Φ.z := fun m => by
  rw [(core_arithmetic_eq_lem_13762.val_fld_3546 φ.C.X Φ.X φ.i).1] at m
  exact h (((genericPoint_specializes z).map φ.i.continuous).mem_closed Φ.z.isClosedEmbedding.isClosed_range m)

omit [CharZero K] in
theorem ArtinGaloisStruct12 (x : φ.C.CoreArithmeticNs62) : φ.q ≫ Φ.π = spec (algebraMap K φ.C.field) ≫ (x.1 ≫ φ.i) ≫ Φ.π := by
  rw [Category.assoc, Category.assoc, φ.isPullback.w, ← Category.assoc, ← Category.assoc x.1, x.2, Category.id_comp,
    (core_arithmetic_eq_lem_13762.val_fld_1456 K φ.C).1]

omit [CharZero K] in
theorem tensorLiouvilleDef_8 {l f₀ : φ.C.field} (hl : WittSubspaceNs784 φ d l) (h₀ : Value2 φ.q (Φ.f (sum_eq_lem_44 φ.q)) f₀) (n₀ : f₀ ≠ 0)
    {u₀ u f g s r : Φ.K} {α β f' a b : φ.C.field} (hα : Value2 φ.q (u₀ * s) α)
    (hβ : Value2 φ.q (u₀ * Φ.log_eq_lem_2 (sum_eq_lem_44 φ.q) ^ Φ.k * r) β) (hg : D (Base Φ.π) Φ.K f = g • Φ.θ) (hf : Value2 φ.q f f')
    (ha : Value2 φ.q (u * s) a) (hb : Value2 φ.q (u * g ^ Φ.k * r) b) : (l / f₀) ^ Φ.k * α * b = d f' ^ Φ.k * a * β := by
  obtain ⟨e, m, he⟩ := (core_arithmetic_eq_lem_13762.val_fld_5828 _ (sum_eq_lem_44 φ.q)).2.2.2 f (convex_measure_mem_lem_12 hf)
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := ex m
  obtain rfl : g = e * Φ.c (sum_eq_lem_44 φ.q) := smul_left_injective Φ.K Φ.ne (hg.symm.trans he)
  have n := ((mvpoly_poly_iff_lem h₀).1 n₀).1
  have key := convex_measure_mem_lem_14 (mul hα hb) (mul (pow (mul matrix_linear_eq_zero_lem_1192 h₀) Φ.k) (mul ha hβ)) (by
    simp only [AbelianHeightsNs544.log_eq_lem_2, mul_pow, div_pow]
    field_simp)
  rw [hl.2.1 f e f' e' he hf matrix_linear_eq_zero_lem_1192, mul_assoc, key]
  simp only [mul_pow, div_pow]
  field_simp

omit [CharZero K] in
theorem size (hO : O.toSubring = localRing z) {l f₀ κ a γ : φ.C.field} (h₀ : Value2 φ.q (Φ.f (sum_eq_lem_44 φ.q)) f₀)
    (n₀ : f₀ ≠ 0) (hκ : Value2 φ.q (Φ.c (φ.i z) / Φ.c (sum_eq_lem_44 φ.q)) κ) (linear_recurrence_eq_lem_476 : κ ≠ 0) (ha : Value2 φ.q (Φ.f (φ.i z)) a)
    (a0 : a ≠ 0) {u₀ : Φ.K} {α₀ : Fin Φ.ν → φ.C.field} {β₀ : Fin Φ.ν' → φ.C.field}
    (hα₀ : ∀ i, Value2 φ.q (u₀ * Φ.s i) (α₀ i)) {i₀ : Fin Φ.ν} (hi₀ : α₀ i₀ ≠ 0)
    (hβ₀ : ∀ j, Value2 φ.q (u₀ * Φ.log_eq_lem_2 (sum_eq_lem_44 φ.q) ^ Φ.k * Φ.r j) (β₀ j)) (matrixLinearDef_936 : γ ≠ 0)
    (hγ : O.valuation γ = O.valuation (κ * l / a)) : ConvexMeasureNs764 O Φ.k (fun i => (l / f₀) ^ Φ.k * α₀ i) β₀ γ := by
  obtain ⟨u, hs, hr⟩ := Φ.presentation (φ.i z)
  obtain ⟨α, hα, mα⟩ := val_exists_lem_70 φ hO hs
  obtain ⟨β, hβ, coreArithmeticDef_504⟩ := val_exists_lem_70 φ hO hr
  have e₁ : ∀ i, α i * α₀ i₀ = α i₀ * α₀ i := fun i => convex_measure_mem_lem_14 (mul (hα i) (hα₀ i₀)) (mul (hα i₀) (hα₀ i)) (by ring)
  have n₁ := ((mvpoly_poly_iff_lem h₀).1 n₀).1
  have n₂ := ((mvpoly_poly_iff_lem ha).1 a0).1
  have n₃ := (core_arithmetic_eq_lem_13762.val_fld_5828 Φ.toSchemesCurvesNs914 (sum_eq_lem_44 φ.q)).1
  have e₂ : ∀ j, β j * α₀ i₀ * a ^ Φ.k = α i₀ * β₀ j * (κ * f₀) ^ Φ.k := fun j =>
    convex_measure_mem_lem_14 (mul (mul (hβ j) (hα₀ i₀)) (pow ha _)) (mul (mul (hα i₀) (hβ₀ j)) (pow (mul hκ h₀) _)) (by
      simp only [AbelianHeightsNs544.log_eq_lem_2, mul_pow, div_pow]
      field_simp)
  have n₄ : α i₀ ≠ 0 := fun e => by
    obtain ⟨i, hi⟩ := mα.2
    have := e₁ i
    rw [e, zero_mul, mul_eq_zero, or_iff_left hi₀] at this
    simp [this] at hi
  refine log_eventually_lem_30 (ν := α₀ i₀ * a ^ Φ.k / (α i₀ * (κ * f₀) ^ Φ.k)) matrixLinearDef_936 hγ (fun i => ?_) (fun j => ?_) mα coreArithmeticDef_504
  · rw [eq_div_of_mul_eq hi₀ (e₁ i)]
    simp only [mul_pow, div_pow]
    field_simp
  · rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero n₄ (pow_ne_zero _ (mul_ne_zero linear_recurrence_eq_lem_476 n₀)))]
    linear_combination (e₂ j).symm

theorem mvpolyPolyDef_636 (Φ : CoreArithmeticStruct470) (y : Φ.X) : ∃ g : Φ.K, IsUnitAt y (g / Φ.f y) ∧
    (IsUnitAt y g ∨ ∃ e e', Φ.WittSubspaceWeightsNs (Φ.c y) g (e * e') ∧ IsUnitAt y e ∧ IsUnitAt y e') := by
  have E := SchemesCurvesNs314 core_arithmetic_eq_lem_13762
  obtain ⟨ν, U, P, a, hU, h⟩ := SchemesCurvesNs594 core_arithmetic_eq_lem_13762 E (SchemesCurvesNs514 core_arithmetic_eq_lem_13762 (SchemesCurvesNs140 core_arithmetic_eq_lem_13762) E)
    Φ.toAbelianHeightsNs544
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (show y ∈ ⨆ j, U j from hU ▸ trivial)
  obtain ⟨-, le, h1, h2⟩ := h j
  refine ⟨_, h1 y hj, h2.imp (fun h => h y hj) fun h => ⟨_, _, ?_, h y hj, (P j).unit y (le hj)⟩⟩
  have := (P j).slope (a j)
  rw [SchemesCurvesNs914.WittSubspaceWeightsNs] at this ⊢
  rw [this, mul_assoc, div_mul_cancel₀ _ (core_arithmetic_eq_lem_13762.val_fld_5828 Φ.toSchemesCurvesNs914 y).1]

end SchemesCurvesNs772
open SchemesCurvesNs772

theorem schemes_curves_eq_lem_2650 (_h : SchemesCurvesStruct184) : IsValIffPred28 := by
  intro Φ K _ _ φ x d hd hx
  obtain ⟨l, hl⟩ := core_arithmetic_lt_of_matrix_lem φ hd
  obtain ⟨co, -, E⟩ := SchemesCurvesNs314 core_arithmetic_eq_lem_13762 Φ.toAbelianHeightsNs544
  have gen := (core_arithmetic_eq_lem_13762.val_fld_3546 φ.C.X Φ.X φ.i).1
  obtain ⟨f₀, h₀⟩ := ex (q := φ.q) (E _).1
  have n₀ := (mvpoly_poly_iff_lem h₀).2 ((E _).2.2 (IsTensorLiouvilleLtPred φ hx))
  obtain ⟨u₀, hs, hr⟩ := Φ.presentation (sum_eq_lem_44 φ.q)
  obtain ⟨α₀, hα₀, i₀, hi₀⟩ := matrixDef_10 hs
  obtain ⟨β₀, hβ₀, j₀, prop_fld_236⟩ := matrixDef_10 hr
  refine ⟨⟨φ.q, x.1 ≫ φ.i, fun i => (l / f₀) ^ Φ.k * α₀ i, β₀, ArtinGaloisStruct12 φ x, gen ▸ (core_arithmetic_eq_lem_13762.val_fld_5278 _ K φ).1 _, IsTensorLiouvilleLtPred φ hx,
    Function.ne_iff.2 ⟨i₀, mul_ne_zero (pow_ne_zero _ (div_ne_zero hl.1 n₀)) hi₀⟩, Function.ne_iff.2 ⟨j₀, prop_fld_236⟩,
    fun u f g f' a b i j => tensorLiouvilleDef_8 φ hl h₀ n₀ (hα₀ i) (hβ₀ j)⟩, rfl, fun z O hO => ?_⟩
  have h_mem_hyp_4180 : ∀ f, f ∈ localRing z ↔ f ∈ O := fun f => by rw [← hO]; rfl
  obtain ⟨κ, linear_recurrence_eq_lem_476, hκ, h₁, f, hf, e, he, h₂⟩ := hl.2.2 z
  obtain ⟨a, ha, matrix_eq_lem_2602, matrixLinearDef_96⟩ := core_arithmetic_prop_of_inj_lem φ hO (E (φ.i z)).1
  have sp : sum_eq_lem_44 φ.q ⤳ φ.i z := gen ▸ (genericPoint_specializes z).map φ.i.continuous
  have matrix_linear_eq_lem_2250 : IsUnitAt (sum_eq_lem_44 φ.q) (Φ.f (φ.i z) / Φ.f (sum_eq_lem_44 φ.q)) := ((co (φ.i z)).filter_mono sp).self_of_nhds
  have a0 : a ≠ 0 := left_ne_zero_of_mul ((mvpoly_poly_iff_lem (mul ha (core_arithmetic_eq_lem_90 h₀ n₀))).2 (div_eq_mul_inv (G := Φ.K) _ _ ▸ matrix_linear_eq_lem_2250))
  obtain ⟨g, hg, hg'⟩ := mvpolyPolyDef_636 Φ (φ.i z)
  obtain ⟨w, hw, submodule_eq_lem_196, zmodZmodDef_172⟩ := core_arithmetic_prop_of_inj_lem φ hO hg.2.1
  have abelianHeightsDef_260 := zmodZmodDef_172.2 hg
  have polynomial_rings_lt_lem_158 : w ≠ 0 := fun e => by simp [e] at abelianHeightsDef_260
  have eg : g / Φ.f (φ.i z) * Φ.f (φ.i z) = g := div_mul_cancel₀ _ ((mvpoly_poly_iff_lem ha).1 a0).1
  have polynomial_rings_eq_of_inj_prod_lem : Value2 φ.q g (w * a) := eg ▸ mul hw ha
  have coreArithmeticDef_1110 : O.valuation (w * a) = O.valuation a := by rw [map_mul, abelianHeightsDef_260, one_mul]
  refine ⟨κ * l, w * a, mul_mem submodule_eq_lem_196 matrix_eq_lem_2602, size φ hO h₀ n₀ hκ linear_recurrence_eq_lem_476 ha a0 hα₀ hi₀ hβ₀
    (div_ne_zero (mul_ne_zero linear_recurrence_eq_lem_476 hl.1) (mul_ne_zero polynomial_rings_lt_lem_158 a0)) (by rw [map_div₀, map_div₀, coreArithmeticDef_1110]), fun f hf => ?_,
    ⟨f, (h_mem_hyp_4180 f).1 hf, by rw [h₂, map_mul, (mvpoly_poly_tot_deg_iff_lem_10 hO).1 he, one_mul]⟩, fun lt => ?_, ?_⟩
  · obtain ⟨e, m, h⟩ := h₁ f ((h_mem_hyp_4180 f).2 hf)
    rw [h, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ((h_mem_hyp_4180 e).1 m))
  · rcases hg' with u | ⟨e₁, e₂, s, u₁, tensorLiouvilleDef_56⟩
    · obtain ⟨g', v, -, complexAnalyticDef_138⟩ := core_arithmetic_prop_of_inj_lem φ hO u.2.1
      exact absurd (convex_measure_mem_lem_14 polynomial_rings_eq_of_inj_prod_lem v rfl ▸ complexAnalyticDef_138.2 u) lt.ne
    · obtain ⟨ε₁, v₁, -, x₁⟩ := core_arithmetic_prop_of_inj_lem φ hO u₁.2.1
      obtain ⟨ε₂, v₂, -, x₂⟩ := core_arithmetic_prop_of_inj_lem φ hO tensorLiouvilleDef_56.2.1
      rw [hl.2.1 g _ _ _ ?_ polynomial_rings_eq_of_inj_prod_lem (mul (mul v₁ v₂) hκ), mul_assoc, map_mul, map_mul, x₁.2 u₁, x₂.2 tensorLiouvilleDef_56, one_mul, one_mul]
      rw [SchemesCurvesNs914.WittSubspaceWeightsNs] at s ⊢
      rw [s, mul_assoc (e₁ * e₂), div_mul_cancel₀ _ (core_arithmetic_eq_lem_13762.val_fld_5828 Φ.toSchemesCurvesNs914 _).1]
  · rw [coreArithmeticDef_1110, ((O.valuation_le_one_iff _).2 matrix_eq_lem_2602).lt_iff_ne, Ne, matrixLinearDef_96, (E _).2, not_not]

end Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
