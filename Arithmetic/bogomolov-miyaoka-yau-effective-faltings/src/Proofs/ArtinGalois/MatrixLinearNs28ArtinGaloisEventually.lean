import Proofs.MatrixLinear.MatrixLinearNs28BaseMatrixLinearEq
import Proofs.CoreArithmetic.Data2Done

noncomputable section

namespace Arithmetic2.Parshin.AbelianHeightsNs112.MatrixLinearNs28

open Module CoreArithmeticNs3662 LinearRecurrenceNs8 CoreArithmeticNs48 Data2 DynamicalSetting Filter IntermediateField NumberField
open scoped Classical

variable {g s M N : ℕ}

theorem ArtinGaloisNs2840.artin_galois_eventually_lem_10 (sp : CoreArithmeticNs48.CoreArithmeticNs134) {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀]
    [Field F₀] [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [MatrixLinearNs232 k₀ F₀]
    [∀ i, MatrixLinearNs232 k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} (hl : MatrixLinearNs2860 U φ Φ) {σ : ∀ i, Place k₀ F₀ → Place k (F i)}
    (hσ : PolynomialRingsNs660 U φ Φ σ) {X : ∀ i, Frame k (F i)} {D : ArtinGaloisNs2840 k₀ F₀ g s M} (hX : ∀ᶠ i in U, (X i).x = Φ i D.X.x)
    (h : D.MatrixLinearNs1792 N) : ∀ᶠ i in U, (D.push (X i) (φ i) (Φ i) (σ i)).MatrixLinearNs1792 N ∧
      (D.push (X i) (φ i) (Φ i) (σ i)).tensor_liouville_eq_lem_910 = D.tensor_liouville_eq_lem_910.map (φ i) := by
  have polynomial_rings_eq_lem_4466 (w) := (sp.forms I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ w).2 (h.genus ▸ h.two)
  filter_upwards [artin_galois_eventually_lem_14 hσ D.Q D.f₁, artin_galois_eventually_lem_14 hσ D.Q D.f₂, artin_galois_eventually_lem_14 hσ D.Q D.p, artin_galois_eventually_lem_14 hσ D.Q fun j => D.X.D (D.p j),
    artin_galois_eventually_lem_14 hσ D.Q D.q, artin_galois_eventually_lem_108 hσ hX D.Q, hX,
    eventually_all.mpr fun j => sp.deriv I U k₀ F₀ k F φ Φ hl D.X (fun i => (X i).D) (D.p j),
    (sp.canon I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ).2.2, (sp.val_fld_442 I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ s D.b).1,
    artin_galois_eventually_lem_88 sp hl hσ hX h.measurableDef_6, artin_galois_eventually_lem_26 sp hl hX, polynomial_rings_eq_lem_4466 1 (by omega) _ _ h.one, polynomial_rings_eq_lem_4466 2 (by omega) _ _ h.convexMeasureDef_116,
    polynomial_rings_eq_lem_4466 7 (by omega) _ _ h.p, polynomial_rings_eq_lem_4466 17 (by omega) _ _ h.q] with i h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 h_step_hyp_48100 h_step_hyp_13094 h12 h13 h_step_hyp_27294 h_norm_lt_hyp_10 h_norm_lt_hyp_22
  simp only [← h7, (X i).hD, mul_one] at h_dvd_hyp_98
  refine ⟨⟨h.two, h_eq_hyp_32.trans h.genus, h_step_hyp_48100.mpr h.branch, h_step_hyp_13094, ?_, h13, h_step_hyp_27294, h_norm_lt_hyp_10, h_norm_lt_hyp_22⟩, ?_⟩
  · have := h.coreArithmeticDef_826
    simp only [ConvexMeasureNs1206, ← h12] at this
    exact this
  · simp only [ArtinGaloisNs2840.tensor_liouville_eq_lem_910, ArtinGaloisNs2840.push, AbelianHeightsNs136.map, h1, h2, h3, h5, core_arithmetic_eq_lem_23628, h_dvd_hyp_98, h4]

def MatrixLinearFormNs (Z : Finset ArtinGaloisStruct462) (y : AbsoluteValue ArtinGaloisStruct462 ℝ → ℝ) (V : ℝ) : Prop := WittSubspaceNs2.FinPlaceStruct2 fun E _ _ _ =>
  ∀ T : Ext E, (∀ a ∈ Z, ArtinGaloisNs846 E a) → mvpolyPolyDef_48 T y ∧ T.matrix_linear_eq_lem_60 y = finrank ℚ E * V

section WittSubspaceNs1120

variable (core_arithmetic_eq_lem_17194 : LinearRecurrenceNs8.CoreArithmeticNs134) {I : Type} {U : Filter I} {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  {φ : I → K → ArtinGaloisStruct462} {κ : Type} [Finite κ] {a : κ → K} (hφ : TensorLiouvilleNs154 U (B := fun _ => ArtinGaloisStruct462) φ)
  (ha : Algebra.IsAlgebraic (adjoin ℚ (Set.range a)) K)
include core_arithmetic_eq_lem_17194 hφ ha

theorem artin_galois_eventually_lem_122 {f : ConvexMeasureNs42 K → ℝ} (hf : MatrixLinearRingNs2 ⊤ f) : ∀ᶠ i in U, ∃ Z V, MatrixLinearFormNs Z (fun v => f ⟨ArtinGaloisStruct462, φ i, v⟩) V := by
  obtain ⟨S, T, -, -, hS, hT, h⟩ := hf
  filter_upwards [core_arithmetic_eq_lem_17194.totals I U K φ κ a hφ ha S T hS hT _ h] with i hi
  exact ⟨(S ∪ T).image (φ i), _, fun E _ _ _ T' IsConvexMeasureExistsPred82 => hi E T' fun c hc => IsConvexMeasureExistsPred82 _ (Finset.mem_image_of_mem _ hc)⟩

theorem card_norm_le_of_coeff_lem (ad : DegStruct10) (hp : WittSubspaceNs2.WittSubspaceNs188) (mvpoly_poly_ideal_mem_lem_34 : IsFinrankLePred) {f₁ f₂ f₃ : ConvexMeasureNs42 K → ℝ} (h₁ : MatrixLinearRingNs2 ⊤ f₁)
    (h₂ : MatrixLinearRingNs2 ⊤ f₂) (h₃ : MatrixLinearRingNs2 ⊤ f₃) (n₁ n₂ n₃ : ℤ)
    (h : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t → ∀ i : K →+* Ω,
      0 ≤ n₁ * integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L t => f₁ ⟨Ω, i, IsIntegralExistsPred b.1⟩) + n₂ * integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L t => f₂ ⟨Ω, i, IsIntegralExistsPred b.1⟩) +
        n₃ * integrable_integral_eq_of_tendsto_lem fun b : ArtinGaloisDefsNs6 L t => f₃ ⟨Ω, i, IsIntegralExistsPred b.1⟩) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ i in U, ∀ Z₁ Z₂ Z₃ V₁ V₂ V₃, MatrixLinearFormNs Z₁ (fun v => f₁ ⟨ArtinGaloisStruct462, φ i, v⟩) V₁ →
      MatrixLinearFormNs Z₂ (fun v => f₂ ⟨ArtinGaloisStruct462, φ i, v⟩) V₂ → MatrixLinearFormNs Z₃ (fun v => f₃ ⟨ArtinGaloisStruct462, φ i, v⟩) V₃ →
        -(ε * ht (fun t => φ i (a t)) + C) ≤ n₁ * V₁ + n₂ * V₂ + n₃ * V₃ := by
  have tr := core_arithmetic_eq_lem_17194.trop K ⊤
  obtain ⟨C, Z, -, hC⟩ := core_arithmetic_eq_lem_17194.transfer I U K φ κ a hφ ha ⊤ _
    (tr.add _ _ (tr.add _ _ (tr.int _ n₁ h₁) (tr.int _ n₂ h₂)) (tr.int _ n₃ h₃)) (fun L Ω _ _ _ t hB i => by
      have m := (ad.mean L Ω t hB).val_fld_2324
      have sum_eq_lem_636 := (core_arithmetic_eq_lem_17194.artin_galois_eq_lem_4804 K L Ω t hB i).1 ⊤
      have e1 := m.add _ _ (sum_eq_lem_636 _ (tr.add _ _ (tr.int _ n₁ h₁) (tr.int _ n₂ h₂))) (sum_eq_lem_636 _ (tr.int _ n₃ h₃))
      have e2 := m.add _ _ (sum_eq_lem_636 _ (tr.int _ n₁ h₁)) (sum_eq_lem_636 _ (tr.int _ n₂ h₂))
      exact (h L Ω t hB i).trans_eq (e1.trans (congrArg₂ _ (e2.trans (congrArg₂ _ (m.smul n₁ _ (sum_eq_lem_636 _ h₁))
        (m.smul n₂ _ (sum_eq_lem_636 _ h₂)))) (m.smul n₃ _ (sum_eq_lem_636 _ h₃)))).symm) ε hε
  refine ⟨C, hC.mono fun i hi Z₁ Z₂ Z₃ V₁ V₂ V₃ a₁ a₂ a₃ => ?_⟩
  obtain ⟨E, _, _, _, T, hE, IsConvexMeasureExistsPred82⟩ := coeff_eq_zero_of_mvpoly_poly_lem_50 hp (Z.image (φ i) ∪ (Z₁ ∪ Z₂ ∪ Z₃))
  obtain ⟨-, s1, s2, -⟩ := mvpoly_poly_ideal_mem_lem_34 E T
  obtain ⟨b₁, c₁⟩ := a₁ E T fun x hx => IsConvexMeasureExistsPred82 x (by simp [hx])
  obtain ⟨b₂, c₂⟩ := a₂ E T fun x hx => IsConvexMeasureExistsPred82 x (by simp [hx])
  obtain ⟨b₃, c₃⟩ := a₃ E T fun x hx => IsConvexMeasureExistsPred82 x (by simp [hx])
  have h1 := (hi E T fun c hc => IsConvexMeasureExistsPred82 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc))).2
  obtain ⟨d1, d2, -⟩ := s1 _ _ (s2 _ n₁ b₁).1 (s2 _ n₂ b₂).1
  rw [(s1 _ _ d1 (s2 _ n₃ b₃).1).2.1, d2, (s2 _ n₁ b₁).2, (s2 _ n₂ b₂).2, (s2 _ n₃ b₃).2, c₁, c₂, c₃] at h1
  exact le_of_mul_le_mul_left (by linarith) hE

end WittSubspaceNs1120

theorem sum_le_of_fin_place_lem_2 {E : Type} [Field E] [NumberField E] [Algebra E ArtinGaloisStruct462] (T : Ext E)
    {y : AbsoluteValue ArtinGaloisStruct462 ℝ → ℝ} (h : mvpolyPolyDef_48 T y) (h0 : ∀ v, 0 ≤ y v) (S : Finset (FinitePlace E)) :
    ∑ v ∈ S, y (T.fin v) ≤ T.matrix_linear_eq_lem_60 y := by
  rw [Ext.matrix_linear_eq_lem_60, finsum_eq_sum_of_support_subset (s := S ∪ h.toFinset) _ fun v core_arithmetic_eq_lem_15176 =>
    Finset.mem_coe.mpr (Finset.mem_union_right _ ((Set.Finite.mem_toFinset h).mpr core_arithmetic_eq_lem_15176))]
  exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => h0 _).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (h0 _)))

def CoreArithmeticNs96 (g N : ℕ) {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] (X : Frame ArtinGaloisStruct462 K) (b : Fin s → ArtinGaloisStruct462) (A : ℝ) : Prop :=
  ∃ (V₁ V₂ V₃ : ℝ) (Z : Finset ArtinGaloisStruct462), CoreArithmeticNs2422 X b N 1 V₁ ∧ CoreArithmeticNs2422 X b N 2 V₂ ∧ 4 * (g - 1) * V₁ ≤ g * (V₂ - V₁) + A ∧
    (g - 1) * V₃ ≤ (2 * g + 1) * (V₂ - V₁) + A ∧ WittSubspaceNs2.FinPlaceStruct2 fun E _ _ _ => ∀ (T : Ext E)
      (S : Finset (FinitePlace E)) (y : FinitePlace E → ℝ), (∀ a ∈ Z, ArtinGaloisNs846 E a) →
        (∀ v ∈ S, CoreArithmeticNs198 g (T.fin v) X b N (y v)) → ∑ v ∈ S, y v ≤ finrank ℚ E * V₃

theorem CoreArithmeticNs96.mono {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] {X : Frame ArtinGaloisStruct462 K} {b : Fin s → ArtinGaloisStruct462} {A A' : ℝ}
    (h : CoreArithmeticNs96 g N X b A) (hA : A ≤ A') : CoreArithmeticNs96 g N X b A' := by
  obtain ⟨V₁, V₂, V₃, Z, h1, h2, h3, h4, h5⟩ := h
  exact ⟨V₁, V₂, V₃, Z, h1, h2, by linarith, by linarith, h5⟩

structure ArtinGaloisNs44 (g n N s : ℕ) (A₀ : ℝ) : Type 1 where
  (F K : Type)
  [i₁ : Field F]
  [i₂ : Algebra F ArtinGaloisStruct462]
  [i₃ : Field K]
  [i₄ : Algebra ArtinGaloisStruct462 K]
  [i₅ : MatrixLinearNs232 ArtinGaloisStruct462 K]
  C : Plane F K n
  X : Frame ArtinGaloisStruct462 K
  b : Fin s → ArtinGaloisStruct462
  e : ∀ w, Fin (dim g w) → K
  fixed : ArtinGaloisNs22 g 2 2 N N C.z X b e
  hb : ht b ≤ A₀ * (C.H + 1)

attribute [instance] ArtinGaloisNs44.i₁ ArtinGaloisNs44.i₂ ArtinGaloisNs44.i₃ ArtinGaloisNs44.i₄ ArtinGaloisNs44.i₅

variable {n : ℕ} {A₀ : ℝ}

def ArtinGaloisNs44.a (c : ArtinGaloisNs44 g n N s A₀) : (Fin (n + 1) × Fin (n + 1)) ⊕ Fin s → ArtinGaloisStruct462 :=
  Sum.elim (fun t => c.C.G.coeff (box t)) c.b

variable (k : ArtinGaloisNs206) (no : IsCoreArithmeticEqPred2592) (polynomial_rings_eq_lem_1228 : Val.CoreArithmeticNs134) (hp : WittSubspaceNs2.WittSubspaceNs188) (core_arithmetic_eq_lem_17194 : LinearRecurrenceNs8.CoreArithmeticNs134) (sp : CoreArithmeticNs48.CoreArithmeticNs134)
  (h_step_hyp_60096 : IsArtinGaloisLtPred68) (IsMvpolyPolyMvpolyLePred2 : IsMatrixLinearLePred128) (core_arithmetic_eq_lem_20546 : MatrixLinearNs758) (primeDef_258 : WittSubspaceNs16)
include k no polynomial_rings_eq_lem_1228 hp core_arithmetic_eq_lem_17194 sp h_step_hyp_60096 IsMvpolyPolyMvpolyLePred2 core_arithmetic_eq_lem_20546 primeDef_258

theorem tensor_liouville_iff_of_ideal_lem (U : Ultrafilter ℕ) (c : ℕ → ArtinGaloisNs44 g n N s A₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ i in U, CoreArithmeticNs96 g (33 * N ^ 2) (c i).X (c i).b (ε * ht (c i).a + C) := by
  have re := polynomial_rings_eq_lem_5158 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228.coreArithmeticDef_992
  have core_arithmetic_eq_lem_16174 := artin_galois_eq_lem_6378 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228.val_fld_5240 re (artin_galois_eq_lem_1516 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228 re)
    (artin_galois_eq_lem_7402 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228 polynomial_rings_eq_lem_1228.val_fld_5476 (artin_galois_lt_lem_44 polynomial_rings_eq_lem_1228.poly) re)
  have mvpoly_poly_ideal_mem_lem_34 := witt_subspace_eq_lem_3100 polynomial_rings_eq_lem_1228.val_fld_5240 hp
  have matrixLinearDef_1624 := artin_galois_le_lem_1310 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228.coreArithmeticDef_992 core_arithmetic_eq_lem_17194.polynomial_rings_eq_lem_4394
  obtain ⟨k₀, F₀, _, _, _, _, _, φ, Φ, z₀, a₀, hl, -, hz, halg⟩ := sp.card_exists_fld ℕ U ArtinGaloisStruct462 (fun i => (c i).K)
    (fun i => (c i).C.z) (fun i => (c i).C.G) n _ (fun t i => (c i).a t) (fun i => (c i).C.CombinatoricsGraphNs350) fun μ h0 h1 => by
      obtain ⟨t, rfl⟩ := coeff_le_lem_132 μ h0 h1
      exact ⟨.inl t, fun _ => rfl⟩
  have : IsAlgClosed k₀ := MatrixLinearNs232.val_fld_182 F₀
  have he : ∀ᶠ i in U, (fun j => Φ i (z₀ j)) = (c i).C.z ∧ (fun j => φ i (a₀ (.inr j))) = (c i).b ∧
      (fun t => φ i (a₀ t)) = (c i).a := hz.mono fun i h => ⟨funext h.1, funext fun j => h.2 _, funext h.2⟩
  obtain ⟨X₀, e₀, hf, hx⟩ := artin_galois_eq_lem_10554 k.polynomial_rings_mem_of_has_deriv_deriv_lem sp (sum_eq_lem_1562 core_arithmetic_eq_lem_17194.polynomial_rings_eq_lem_4394 (artin_galois_eq_lem_8478 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228.coreArithmeticDef_992 re)
    (artin_galois_eq_lem_7600 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228 polynomial_rings_eq_lem_1228.val_fld_5476 re)) ℕ U k₀ F₀ ArtinGaloisStruct462 _ φ Φ hl g 2 2 N N z₀ s (fun j => a₀ (.inr j))
    (fun i => (c i).X) (fun i => (c i).e) (he.mono fun i h => by rw [h.1, h.2.1]; exact (c i).fixed)
  obtain ⟨σ, hσ⟩ := sp.card_le_lem_860 ℕ U k₀ F₀ ArtinGaloisStruct462 _ φ Φ hl
  obtain ⟨M, Q, hQ⟩ := artin_galois_eq_lem_3558 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228.coreArithmeticDef_992 k₀ F₀ X₀ s _ hf.branch (33 * N ^ 2)
  obtain ⟨⟨f₁, h₁⟩, hw⟩ := sum_exists_lem sp X₀ hf.genus hf.low.1
  obtain ⟨f₂, h₂⟩ := hw 2 le_rfl
  obtain ⟨p, h₇⟩ := hw 7 (by omega)
  obtain ⟨q, h_step_hyp_11472⟩ := hw 17 (by omega)
  let D : ArtinGaloisNs2840 k₀ F₀ g s M := ⟨X₀, fun j => a₀ (.inr j), Q, f₁, f₂, p, q⟩
  have hD : D.MatrixLinearNs1792 (33 * N ^ 2) := ⟨hf.low.1, hf.genus, hf.branch, hQ,
    le_trans (artin_galois_le_lem_2206 hf.card 32).1 (by nlinarith [Nat.le_mul_self N]), h₁, h₂, h₇, h_step_hyp_11472⟩
  obtain ⟨t₁, t₂, t₃⟩ := D.tensor_liouville_eq_lem_910.matrix_linear_eq_lem_56 core_arithmetic_eq_lem_17194 (artin_galois_eq_lem_212 core_arithmetic_eq_lem_17194 (artin_galois_eq_lem_3088 core_arithmetic_eq_lem_17194))
  have base (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω) (hB : CoreArithmeticValuesNs L t) (i : k₀ →+* Ω) :
      ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : MatrixLinearNs232 Ω F) (D' : ArtinGaloisNs2840 Ω F g s M), D'.MatrixLinearNs1792 (33 * N ^ 2) ∧
        D'.tensor_liouville_eq_lem_910 = D.tensor_liouville_eq_lem_910.map i := by
    have := hB.closed
    obtain ⟨F', _, _, _, j, hl⟩ := (sp.extend k₀ F₀).1 Ω i
    obtain ⟨X, hX⟩ := sp.frames _ _ k₀ F₀ Ω _ _ _ hl D.X
    obtain ⟨σ, hσ⟩ := sp.card_le_lem_860 _ _ k₀ F₀ Ω _ _ _ hl
    obtain ⟨x, h⟩ := (ArtinGaloisNs2840.artin_galois_eventually_lem_10 sp hl hσ hX hD).exists
    exact ⟨F', _, _, inferInstance, _, h⟩
  obtain ⟨C₁, hC₁⟩ := card_norm_le_of_coeff_lem core_arithmetic_eq_lem_17194 hl.const halg k.val_fld_1726 hp mvpoly_poly_ideal_mem_lem_34 t₁ t₂ t₃ (4 - 5 * g) g 0 (fun L Ω _ _ _ t hB i => by
    obtain ⟨F, _, _, _, D', h1, h2⟩ := base L Ω t hB i
    have := polynomial_rings_eq_lem_2166 k h_step_hyp_60096 core_arithmetic_eq_lem_17194 sp re core_arithmetic_eq_lem_16174 primeDef_258 hB h1 no (artin_galois_eq_lem_5374 k.val_fld_1726 h_step_hyp_60096 core_arithmetic_eq_lem_17194 core_arithmetic_eq_lem_16174) IsMvpolyPolyMvpolyLePred2
    rw [h2] at this
    exact (this ((core_arithmetic_eq_lem_17194.artin_galois_eq_lem_4804 k₀ L Ω t hB i).1 ⊤ _ t₃)).1) hε
  obtain ⟨C₂, hC₂⟩ := card_norm_le_of_coeff_lem core_arithmetic_eq_lem_17194 hl.const halg k.val_fld_1726 hp mvpoly_poly_ideal_mem_lem_34 t₁ t₂ t₃ (-(2 * g + 1)) (2 * g + 1) (1 - g)
    (fun L Ω _ _ _ t hB i => by
      obtain ⟨F, _, _, _, D', h1, h2⟩ := base L Ω t hB i
      have := polynomial_rings_eq_lem_2166 k h_step_hyp_60096 core_arithmetic_eq_lem_17194 sp re core_arithmetic_eq_lem_16174 primeDef_258 hB h1 no (artin_galois_eq_lem_5374 k.val_fld_1726 h_step_hyp_60096 core_arithmetic_eq_lem_17194 core_arithmetic_eq_lem_16174) IsMvpolyPolyMvpolyLePred2
      rw [h2] at this
      exact (this ((core_arithmetic_eq_lem_17194.artin_galois_eq_lem_4804 k₀ L Ω t hB i).1 ⊤ _ t₃)).2) hε
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [hC₁, hC₂, he, artin_galois_eventually_lem_122 core_arithmetic_eq_lem_17194 hl.const halg t₁, artin_galois_eventually_lem_122 core_arithmetic_eq_lem_17194 hl.const halg t₂, artin_galois_eventually_lem_122 core_arithmetic_eq_lem_17194 hl.const halg t₃,
    ArtinGaloisNs2840.artin_galois_eventually_lem_10 sp hl hσ (D := D) (hx.mono fun _ h => h.1) hD]
    with i c1 c2 h ⟨Z₁, V₁, a₁⟩ ⟨Z₂, V₂, a₂⟩ ⟨Z₃, V₃, a₃⟩ ⟨ok, e⟩
  replace c1 := c1 _ _ _ _ _ _ a₁ a₂ a₃
  replace c2 := c2 _ _ _ _ _ _ a₁ a₂ a₃
  rw [h.2.2] at c1 c2
  push_cast at c1 c2
  simp only [← e] at a₁ a₂ a₃
  rw [← h.2.1]
  refine ⟨V₁, V₂, V₃, Z₃, ⟨_, _, Z₁, ok.one.1, ok.one.2, fun E _ _ _ T IsConvexMeasureExistsPred82 => ?_⟩,
    ⟨_, _, Z₂, ok.convexMeasureDef_116.1, ok.convexMeasureDef_116.2, fun E _ _ _ T IsConvexMeasureExistsPred82 => ?_⟩, by linarith [le_max_left C₁ C₂],
    by linarith [le_max_right C₁ C₂], fun E _ _ _ T S y IsConvexMeasureExistsPred82 hy => ?_⟩
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (matrixLinearDef_1624 ArtinGaloisStruct462 _ _ s _ ok.branch _ 1 M _ _ _
      one_pos (ok.coreArithmeticDef_826.mono (by omega)) ok.measurableDef_6 (LinearRecurrenceNs4.convex_measure_mem_lem_12 ok.one) v))) (a₁ E T IsConvexMeasureExistsPred82).2
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (matrixLinearDef_1624 ArtinGaloisStruct462 _ _ s _ ok.branch _ 2 M _ _ _
      two_pos (ok.coreArithmeticDef_826.mono (by omega)) ok.measurableDef_6 (LinearRecurrenceNs4.convex_measure_mem_lem_12 ok.convexMeasureDef_116) v))) (a₂ E T IsConvexMeasureExistsPred82).2
  · exact (Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => matrix_linear_le_lem_1796 k.polynomial_rings_mem_of_has_deriv_deriv_lem re core_arithmetic_eq_lem_16174 core_arithmetic_eq_lem_17194.polynomial_rings_eq_lem_4394 matrixLinearDef_1624 sp core_arithmetic_eq_lem_20546 ok _ ((mvpoly_poly_ideal_mem_lem_34 E T).1 v) (hy v core_arithmetic_eq_lem_15176)).trans
      ((sum_le_of_fin_place_lem_2 T (a₃ E T IsConvexMeasureExistsPred82).1 (fun _ => le_max_left _ _) S).trans_eq (a₃ E T IsConvexMeasureExistsPred82).2)

theorem ncard_eq_lem (hA : 0 ≤ A₀) {ε : ℝ} (hε : 0 < ε) (s : ℕ) :
    ∃ A : ℝ, ∀ c : ArtinGaloisNs44 g n N s A₀, CoreArithmeticNs96 g (33 * N ^ 2) c.X c.b (ε * c.C.H + A) := by
  by_contra hc
  push Not at hc
  choose c hc using fun i : ℕ => hc (ε + i)
  set κ : ℝ := Fintype.card ((Fin (n + 1) × Fin (n + 1)) ⊕ Fin s) * (A₀ + 1) with hκ
  have h_le_hyp_5262 : 0 ≤ κ := by positivity
  obtain ⟨C, hC⟩ := tensor_liouville_iff_of_ideal_lem k no polynomial_rings_eq_lem_1228 hp core_arithmetic_eq_lem_17194 sp h_step_hyp_60096 IsMvpolyPolyMvpolyLePred2 core_arithmetic_eq_lem_20546 primeDef_258 (hyperfilter ℕ) c (ε := ε / (κ + 1)) (by positivity)
  obtain ⟨i, h1, h2⟩ := (hC.and (polynomial_rings_eventually_lem_32 C)).exists
  have h3 : 0 ≤ (c i).C.H := log_height_le_lem_88 hp _
  have h4 := artin_galois_eq_lem_3102 hp (witt_subspace_eq_lem_3100 polynomial_rings_eq_lem_1228.val_fld_5240 hp) _ (c i).a ((A₀ + 1) * ((c i).C.H + 1)) (by
    rintro (t | t)
    · exact ((log_height_log_eq_zero_lem_2 hp (fun t => (c i).C.G.coeff (box t)) t).trans (coeff_le_lem_92 hp (c i).C box).2).trans (by nlinarith)
    · exact ((log_height_log_eq_zero_lem_2 hp (c i).b t).trans (c i).hb).trans (by nlinarith))
  rw [← mul_assoc, ← hκ] at h4
  have h5 : ε / (κ + 1) * ht (c i).a ≤ ε * ((c i).C.H + 1) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h4.trans (by nlinarith)) hε.le
  exact hc i (h1.mono (by linarith))

theorem _root_.Arithmetic2.Parshin.AbelianHeightsNs112.IsSumEqZeroPred6 : IsMatrixLinearExistsPred40 := by
  intro g n hg
  have re := polynomial_rings_eq_lem_5158 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228.coreArithmeticDef_992
  have mvpolyPolyDef_182 := sum_eq_lem_1562 core_arithmetic_eq_lem_17194.polynomial_rings_eq_lem_4394 (artin_galois_eq_lem_8478 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228.coreArithmeticDef_992 re) (artin_galois_eq_lem_7600 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228 polynomial_rings_eq_lem_1228.val_fld_5476 re)
  obtain ⟨N, A₀, hA, hS⟩ := matrix_linear_le_lem_1594 hp core_arithmetic_eq_lem_17194 sp (artin_galois_eq_lem_6656 sp (artin_galois_eq_lem_9016 k.polynomial_rings_mem_of_has_deriv_deriv_lem k.val_fld_4818) mvpolyPolyDef_182) (artin_galois_eq_lem_9398 sp)
    (combinatorics_graph_le_lem_2680 sp mvpolyPolyDef_182 (artin_galois_eq_lem_9398 sp)) (artin_galois_eq_lem_4488 core_arithmetic_eq_lem_17194 sp (artin_galois_eq_lem_6378 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228.val_fld_5240 re (artin_galois_eq_lem_1516 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228 re)
      (artin_galois_eq_lem_7402 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228 polynomial_rings_eq_lem_1228.val_fld_5476 (artin_galois_lt_lem_44 polynomial_rings_eq_lem_1228.poly) re)) (artin_galois_eq_lem_3558 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228.coreArithmeticDef_992)
      (artin_galois_eq_lem_212 core_arithmetic_eq_lem_17194 (artin_galois_eq_lem_3088 core_arithmetic_eq_lem_17194)) (artin_galois_eq_lem_9398 sp)) g n 2 2 hg le_rfl le_rfl
  refine ⟨N, A₀, fun ε hε => ?_⟩
  choose A h using ncard_eq_lem (g := g) (n := n) (N := N) k no polynomial_rings_eq_lem_1228 hp core_arithmetic_eq_lem_17194 sp h_step_hyp_60096 IsMvpolyPolyMvpolyLePred2 core_arithmetic_eq_lem_20546 primeDef_258 hA hε
  obtain ⟨B, hB⟩ := ((Set.finite_Iic N).image A).bddAbove
  refine ⟨B, fun F K _ _ _ _ _ _ C hK => ?_⟩
  obtain ⟨L, X, s, b, e, hf, matrix_linear_le_lem_2338⟩ := hS F K C hK
  obtain ⟨V₁, V₂, V₃, Z, h1, h2, h3, h4, h5⟩ := (h s ⟨F, K, C, X, b, e, hf.top, matrix_linear_le_lem_2338.height⟩).mono
    (add_le_add_right (hB ⟨s, le_of_add_le_right matrix_linear_le_lem_2338.card, rfl⟩) _)
  refine ⟨X, s, b, V₁, V₂, Z, ⟨matrix_linear_le_lem_2338.branch, ⟨matrix_linear_le_lem_2338.branch.inj, matrix_linear_le_lem_2338.ne, matrix_linear_le_lem_2338.schemes_curves_eq_lem_248⟩, matrix_linear_le_lem_2338.rat.1, matrix_linear_le_lem_2338.card⟩, matrix_linear_le_lem_2338.height, h1, h2,
    by simpa [add_assoc] using h3, fun E _ _ _ T S y IsConvexMeasureExistsPred82 hy => ?_⟩
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  refine (mul_le_mul_of_nonneg_left (h5 E T S y IsConvexMeasureExistsPred82 hy) (by linarith)).trans ?_
  rw [mul_left_comm, add_assoc]
  exact mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)

end Arithmetic2.Parshin.AbelianHeightsNs112.MatrixLinearNs28
