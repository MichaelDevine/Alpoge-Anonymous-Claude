import Proofs.ArtinGalois.ArtinGaloisNs482WittSubspaceNs122

noncomputable section

namespace Arithmetic2.EffectiveForm

open Module CoreArithmeticNs3662 IntermediateField DynamicalSetting Parshin Parshin.Data2 Parshin.CoreArithmeticNs48 ArtinGaloisNs1816 Parshin.AbelianHeightsNs112.MatrixLinearNs28
open Parshin.LinearRecurrenceNs8 (IsIntegralExistsPred)
open scoped Classical

namespace ArtinGaloisNs482

def IsArtinGaloisExistsPred528 (π : ConvexMeasureNs1122) (y : ConvexMeasureNs106 π → ℂ) : Prop :=
  ∃ C : ArtinGaloisNs1732, C.PolynomialRingsLemmasNs (2 * π.n) ∧ ArtinGaloisNs80 (fun t => y (.inl (.inl t))) C.z ∧ CoreArithmeticNs3494 π y C

theorem card_le_lem_14 (core_arithmetic_eq_lem_17194 : LinearRecurrenceNs8.CoreArithmeticNs134) {g s M : ℕ} (z : AbelianHeightsNs136 ArtinGaloisStruct462 g s M) : (∃ Z V, MatrixLinearFormNs Z (fun v => z.logDef_28 v) V) ∧
    (∃ Z V, MatrixLinearFormNs Z (fun v => z.logDef_44 v) V) ∧ ∃ Z V, MatrixLinearFormNs Z (fun v => z.IsArtinGaloisLtPred2 v) V := by
  obtain ⟨t₁, t₂, t₃⟩ := z.matrix_linear_eq_lem_56 core_arithmetic_eq_lem_17194 (artin_galois_eq_lem_212 core_arithmetic_eq_lem_17194 (artin_galois_eq_lem_3088 core_arithmetic_eq_lem_17194))
  have h {f} (hf : LinearRecurrenceNs8.MatrixLinearRingNs2 ⊤ f) := (artin_galois_eventually_lem_122 core_arithmetic_eq_lem_17194 (U := pure ()) (φ := fun _ => RingHom.id ArtinGaloisStruct462) (a := Empty.elim)
    (TensorLiouvilleNs154.tensor_liouville_eq_lem_142 _ (B := fun _ => ArtinGaloisStruct462) fun _ => RingHom.id ArtinGaloisStruct462)
    (have := AlgebraicClosure.isAlgebraic ℚ; Algebra.IsAlgebraic.tower_top (K := ℚ) _) hf).exists.choose_spec
  exact ⟨h t₁, h t₂, h t₃⟩

theorem le (IsPolynomialRingsIffPred48 : CoreArithmeticNs14) (normSumDef_16 : tensorLiouvilleDef_22) (wl : IsWittSubspaceExistsPred86) (sum_le_lem_556 : ArtinGaloisNs68) (tt : ArtinGaloisStruct646) (core_arithmetic_eq_lem_16174 : PointBounds) (n₁ n₂ n₃ : ℕ → ℤ)
    (t₁ : ArtinGaloisNs2378 fun g => (n₁ g : ℝ)) (t₂ : ArtinGaloisNs2378 fun g => (n₂ g : ℝ)) (t₃ : ArtinGaloisNs2378 fun g => (n₃ g : ℝ))
    (h : ∀ (L : Subfield ℂ) (t : ℂ), CoreArithmeticValuesNs L t → ∀ (g s M N : ℕ) (C : ArtinGaloisNs1732) (D : ArtinGaloisNs2840 ℂ C.K g s M), D.MatrixLinearNs1792 N →
      ConvexMeasureNs18 (fun β : ArtinGaloisDefsNs6 L t => D.tensor_liouville_eq_lem_910.IsArtinGaloisLtPred2 (IsIntegralExistsPred β.1)) → 0 ≤ n₁ g * integrable_integral_eq_of_tendsto_lem (fun β : ArtinGaloisDefsNs6 L t => D.tensor_liouville_eq_lem_910.logDef_28 (IsIntegralExistsPred β.1)) +
        n₂ g * integrable_integral_eq_of_tendsto_lem (fun β : ArtinGaloisDefsNs6 L t => D.tensor_liouville_eq_lem_910.logDef_44 (IsIntegralExistsPred β.1)) + n₃ g * integrable_integral_eq_of_tendsto_lem fun β : ArtinGaloisDefsNs6 L t => D.tensor_liouville_eq_lem_910.IsArtinGaloisLtPred2 (IsIntegralExistsPred β.1)) :
    ∃ C : ConvexMeasureNs1122 → ℝ, ArtinGaloisNs2378 C ∧ ∀ π, 0 < π.ε → ∀ (σ : ArtinGaloisStruct462 →+* ℂ) (y : ConvexMeasureNs106 π → ArtinGaloisStruct462), IsArtinGaloisExistsPred528 π (σ ∘ y) →
      ∀ Z₁ Z₂ Z₃ V₁ V₂ V₃, MatrixLinearFormNs Z₁ (fun v => ((core_arithmetic_le_lem_6 π).map y).logDef_28 v) V₁ →
        MatrixLinearFormNs Z₂ (fun v => ((core_arithmetic_le_lem_6 π).map y).logDef_44 v) V₂ → MatrixLinearFormNs Z₃ (fun v => ((core_arithmetic_le_lem_6 π).map y).IsArtinGaloisLtPred2 v) V₃ →
          -(π.ε * ht (y ∘ .inl) + C π) ≤ n₁ π.g * V₁ + n₂ π.g * V₂ + n₃ π.g * V₃ := by
  obtain ⟨k, -, polynomial_rings_eq_lem_1228, hp, core_arithmetic_eq_lem_17194, -⟩ := IsPolynomialRingsIffPred48
  obtain ⟨tg, mkPlacedTensor, -, core_arithmetic_eq_lem_17954, core_arithmetic_eq_lem_10966, h_step_hyp_25104⟩ := core_arithmetic_prop_of_prime_lem_8 (P := ConvexMeasureNs1122) .id'
  obtain ⟨d, mvpolyPolyDef_720⟩ := core_arithmetic_exists_lem_36 normSumDef_16 wl (V := ConvexMeasureNs106) mkPlacedTensor (fun _ => .inl) (fun _ => .inl) CoreArithmeticNs3494 (artin_galois_eq_lem_2620 normSumDef_16 wl) (artin_galois_eq_lem_6858 core_arithmetic_eq_lem_16174 sum_le_lem_556)
  obtain ⟨u₁, tensorLiouvilleDef_56, u₃⟩ := tt ConvexMeasureNs1122 ConvexMeasureNs106 _ _ _ core_arithmetic_le_lem_6 tg core_arithmetic_eq_lem_17954 core_arithmetic_eq_lem_10966
  have matrix_linear_le_lem_2338 {f} (hf : MatrixLinearRingNs2 ConvexMeasureNs106 f) {n : ℕ → ℤ} (t : ArtinGaloisNs2378 fun g => (n g : ℝ)) : MatrixLinearRingNs2 ConvexMeasureNs106 fun π τ => n π.g * f π τ :=
    normSumDef_16.trop.smul (fun _ => 1) hf (t.comp tg) (.const 1) fun π => ⟨one_ne_zero, n π.g, by simp⟩
  obtain ⟨C, core_arithmetic_mem_lem_348, hC⟩ := normSumDef_16.transfer ConvexMeasureNs1122 ConvexMeasureNs106 _ _ _ ((polynomial_rings_eq_lem_1974 mkPlacedTensor).core_arithmetic_prop_lem_8 (.fin core_arithmetic_eq_lem_17954)) d mvpolyPolyDef_720 _ ConvexMeasureNs1122.ε
    (normSumDef_16.trop.add (normSumDef_16.trop.add (matrix_linear_le_lem_2338 u₁ t₁) (matrix_linear_le_lem_2338 tensorLiouvilleDef_56 t₂)) (matrix_linear_le_lem_2338 u₃ t₃)) h_step_hyp_25104
  refine ⟨C, core_arithmetic_mem_lem_348, fun π hε σ y hy Z₁ Z₂ Z₃ V₁ V₂ V₃ a₁ a₂ a₃ => ?_⟩
  obtain ⟨E, _, _, _, T, hE, IsConvexMeasureExistsPred82⟩ := coeff_eq_zero_of_mvpoly_poly_lem_50 hp (Finset.univ.image y ∪ (Z₁ ∪ Z₂ ∪ Z₃))
  obtain ⟨-, s1, s2, -⟩ := witt_subspace_eq_lem_3100 polynomial_rings_eq_lem_1228.val_fld_5240 hp E T
  obtain ⟨b₁, c₁⟩ := a₁ E T fun x hx => IsConvexMeasureExistsPred82 x (by simp [hx])
  obtain ⟨b₂, c₂⟩ := a₂ E T fun x hx => IsConvexMeasureExistsPred82 x (by simp [hx])
  obtain ⟨b₃, c₃⟩ := a₃ E T fun x hx => IsConvexMeasureExistsPred82 x (by simp [hx])
  have h1 := (hC π hε (fun L t hB x ⟨C, _, _, X, e, hf, Q, hQ⟩ => by
    obtain ⟨D, ok, e, -⟩ := hQ.convex_measure_eq_lem_4656 hf
    obtain ⟨h₁, h₂, h₃⟩ := D.tensor_liouville_eq_lem_910.matrix_linear_eq_lem_56 core_arithmetic_eq_lem_17194 (artin_galois_eq_lem_212 core_arithmetic_eq_lem_17194 (artin_galois_eq_lem_3088 core_arithmetic_eq_lem_17194))
    have tr := core_arithmetic_eq_lem_17194.trop ℂ ⊤
    have m := (k.val_fld_1726.mean L ℂ t hB).val_fld_2324
    have sum_eq_lem_636 := (core_arithmetic_eq_lem_17194.artin_galois_eq_lem_4804 ℂ L ℂ t hB (RingHom.id ℂ)).1 ⊤
    have e1 := m.add _ _ (sum_eq_lem_636 _ (tr.add _ _ (tr.int _ (n₁ π.g) h₁) (tr.int _ (n₂ π.g) h₂))) (sum_eq_lem_636 _ (tr.int _ (n₃ π.g) h₃))
    have e2 := m.add _ _ (sum_eq_lem_636 _ (tr.int _ (n₁ π.g) h₁)) (sum_eq_lem_636 _ (tr.int _ (n₂ π.g) h₂))
    simp only [e]
    exact (h L t hB _ _ _ _ C D ok (sum_eq_lem_636 _ h₃)).trans_eq (e1.trans (congrArg₂ _ (e2.trans (congrArg₂ _
      (m.smul (n₁ π.g) _ (sum_eq_lem_636 _ h₁)) (m.smul (n₂ π.g) _ (sum_eq_lem_636 _ h₂)))) (m.smul (n₃ π.g) _ (sum_eq_lem_636 _ h₃)))).symm) σ y hy E T
    fun c => IsConvexMeasureExistsPred82 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ c)))).2
  obtain ⟨d1, d2, -⟩ := s1 _ _ (s2 _ (n₁ π.g) b₁).1 (s2 _ (n₂ π.g) b₂).1
  rw [(s1 _ _ d1 (s2 _ (n₃ π.g) b₃).1).2.1, d2, (s2 _ (n₁ π.g) b₁).2, (s2 _ (n₂ π.g) b₂).2, (s2 _ (n₃ π.g) b₃).2,
    c₁, c₂, c₃] at h1
  exact le_of_mul_le_mul_left (by linarith) hE

theorem core_arithmetic_eq_zero_lem_8 (IsPolynomialRingsIffPred48 : CoreArithmeticNs14) (normSumDef_16 : tensorLiouvilleDef_22) (h_step_hyp_60096 : IsArtinGaloisLtPred68) (IsMvpolyPolyMvpolyLePred2 : AbelianHeightsNs112.IsMatrixLinearLePred128) (core_arithmetic_eq_lem_20546 : AbelianHeightsNs112.MatrixLinearNs758) (primeDef_258 : AbelianHeightsNs112.WittSubspaceNs16) (wl : IsWittSubspaceExistsPred86)
    (sum_le_lem_556 : ArtinGaloisNs68) (en : IsArtinGaloisExistsPred494) (li : Lift) (tt : ArtinGaloisStruct646) : ∃ B : ℕ → ℕ, ArtinGaloisNs2378 B ∧ ∀ (g n N s : ℕ) (A₀ ε : ℝ), 0 < ε →
      ∀ c : ArtinGaloisNs44 g n N s A₀, CoreArithmeticNs96 g (33 * N ^ 2) c.X c.b
        (ε * ht c.a + B (g + n + N + N + N * N * (33 * N ^ 2 + 1) * N + sz ε⁻¹)) := by
  have ⟨k, no, polynomial_rings_eq_lem_1228, hp, core_arithmetic_eq_lem_17194, sp⟩ := IsPolynomialRingsIffPred48
  have re := polynomial_rings_eq_lem_5158 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228.coreArithmeticDef_992
  have core_arithmetic_eq_lem_16174 := artin_galois_eq_lem_6378 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228.val_fld_5240 re (artin_galois_eq_lem_1516 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228 re)
    (artin_galois_eq_lem_7402 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228 polynomial_rings_eq_lem_1228.val_fld_5476 (artin_galois_lt_lem_44 polynomial_rings_eq_lem_1228.poly) re)
  have mvpoly_poly_ideal_mem_lem_34 := witt_subspace_eq_lem_3100 polynomial_rings_eq_lem_1228.val_fld_5240 hp
  have matrixLinearDef_1624 := artin_galois_le_lem_1310 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228.coreArithmeticDef_992 core_arithmetic_eq_lem_17194.polynomial_rings_eq_lem_4394
  obtain ⟨C₁, t₁, h₁⟩ := le IsPolynomialRingsIffPred48 normSumDef_16 wl sum_le_lem_556 tt core_arithmetic_eq_lem_16174 (fun g => 4 - 5 * g) (fun g => g) (fun _ => 0)
    (by push_cast; fun_prop) (by push_cast; fun_prop) (.const _) fun L t hB g s M N C D ok sum_eq_lem_636 =>
      (polynomial_rings_eq_lem_2166 k h_step_hyp_60096 core_arithmetic_eq_lem_17194 sp re core_arithmetic_eq_lem_16174 primeDef_258 hB ok no (artin_galois_eq_lem_5374 k.val_fld_1726 h_step_hyp_60096 core_arithmetic_eq_lem_17194 core_arithmetic_eq_lem_16174) IsMvpolyPolyMvpolyLePred2 sum_eq_lem_636).1
  obtain ⟨C₂, t₂, h₂⟩ := le IsPolynomialRingsIffPred48 normSumDef_16 wl sum_le_lem_556 tt core_arithmetic_eq_lem_16174 (fun g => -(2 * g + 1)) (fun g => 2 * g + 1) (fun g => 1 - g)
    (by push_cast; fun_prop) (by push_cast; fun_prop) (by push_cast; fun_prop) fun L t hB g s M N C D ok sum_eq_lem_636 =>
      (polynomial_rings_eq_lem_2166 k h_step_hyp_60096 core_arithmetic_eq_lem_17194 sp re core_arithmetic_eq_lem_16174 primeDef_258 hB ok no (artin_galois_eq_lem_5374 k.val_fld_1726 h_step_hyp_60096 core_arithmetic_eq_lem_17194 core_arithmetic_eq_lem_16174) IsMvpolyPolyMvpolyLePred2 sum_eq_lem_636).2
  obtain ⟨B, matrix_linear_le_lem_412, coreArithmeticDef_2210, hB⟩ := (t₁.exp_eq_lem_86 t₂).bound
  refine ⟨B, matrix_linear_le_lem_412, fun g n N s A₀ ε hε c => ?_⟩
  have hf := c.fixed
  have artin_galois_mem_lem_526 := coreArithmeticDef_826 hf.card
  obtain ⟨M, hM, Q, hQ⟩ := en ArtinGaloisStruct462 c.K c.X s c.b hf.branch (33 * N ^ 2)
  obtain ⟨⟨_, b₁⟩, hw⟩ := sum_exists_lem sp c.X hf.genus hf.low.1
  have nm := convex_measure_eq_lem_5998 core_arithmetic_eq_lem_17194.polynomial_rings_eq_lem_4394 core_arithmetic_eq_lem_16174
  obtain ⟨σ₁, A₁, f₁, d₁⟩ := polynomial_rings_eq_lem_2502 hf.branch one_pos (artin_galois_mem_lem_526.mono (by omega)) hQ nm b₁
  obtain ⟨σ₂, A₂, f₂, d₂⟩ := polynomial_rings_eq_lem_2502 hf.branch two_pos (artin_galois_mem_lem_526.mono (by omega)) hQ nm (hw 2 le_rfl).choose_spec
  obtain ⟨σ₃, A₃, f₃, d₃⟩ := polynomial_rings_eq_lem_2502 hf.branch (by omega) (artin_galois_mem_lem_526.mono (by omega)) hQ nm (hw 7 (by omega)).choose_spec
  obtain ⟨σ₄, A₄, f₄, h_step_hyp_28846⟩ := polynomial_rings_eq_lem_2502 hf.branch (by omega) (artin_galois_mem_lem_526.mono (by omega)) hQ nm (hw 17 (by omega)).choose_spec
  let π : ConvexMeasureNs1122 := ⟨g, n, N, s, M, ε, σ₁, σ₂, σ₃, σ₄⟩
  let y : ConvexMeasureNs106 π → ArtinGaloisStruct462 :=
    Sum.elim c.a (Sum.elim (fun j => (Q j).val c.X.x) (Sum.elim (Sum.elim A₁ A₂) (Sum.elim A₃ A₄)))
  obtain ⟨σ, C', j, X', h_exists_hyp_290, hz, hx, hl, hσ, hm, -⟩ := li c.K c.C.z c.X c.C.CombinatoricsGraphNs350.1
  have hX : ∀ᶠ _ : Unit in (pure () : Ultrafilter Unit), X'.x = j c.X.x := .of_forall fun _ => hx
  obtain ⟨_, e1, e2, matrix_linear_eq_lem_9940⟩ := ((artin_galois_eq_lem_9398 sp _ _ _ _ _ _ _ _ hl c.X (fun _ => X') _ hX hσ g 2 2 N N c.C.z s c.b c.e hf).and
    ((artin_galois_eventually_lem_88 sp hl hσ (X := fun _ => X') hX hQ).and (artin_galois_eventually_lem_108 hσ (X := fun _ => X') hX Q))).exists
  have hg : 2 ≤ genus ArtinGaloisStruct462 c.K := hf.low.1.trans_eq hf.genus.symm
  have hR : IsArtinGaloisExistsPred528 π (σ ∘ y) := ⟨C', (hm n _ (convexMeasureDef_26 c.C.CombinatoricsGraphNs350)).2, (hm n _ (convexMeasureDef_26 c.C.CombinatoricsGraphNs350)).1, X',
    fun w i => j (c.e w i), hz ▸ e1, fun i => h_exists_hyp_290 (Q i), ⟨e2, fun i => (congrFun matrix_linear_eq_lem_9940 i).symm⟩,
    ⟨_, d₁.lift one_pos sp hx hl hσ hg⟩, ⟨_, d₂.lift two_pos sp hx hl hσ hg⟩, ⟨_, d₃.lift (by omega) sp hx hl hσ hg⟩,
    _, h_step_hyp_28846.lift (by omega) sp hx hl hσ hg⟩
  obtain ⟨D, ok, e, zmodDef_180⟩ := ConvexMeasureNs6.convex_measure_eq_lem_4656 (π := π) (y := y) hf ⟨⟨hQ, fun _ => rfl⟩, ⟨_, d₁⟩, ⟨_, d₂⟩, ⟨_, d₃⟩, _, h_step_hyp_28846⟩
  obtain ⟨⟨Z₁, V₁, a₁⟩, ⟨Z₂, V₂, a₂⟩, Z₃, V₃, a₃⟩ := card_le_lem_14 core_arithmetic_eq_lem_17194 ((core_arithmetic_le_lem_6 π).map y)
  have c1 : -(ε * ht c.a + C₁ π) ≤ (4 - 5 * g : ℤ) * V₁ + (g : ℤ) * V₂ + (0 : ℤ) * V₃ :=
    h₁ π hε σ y hR _ _ _ _ _ _ a₁ a₂ a₃
  have c2 : -(ε * ht c.a + C₂ π) ≤ (-(2 * g + 1) : ℤ) * V₁ + (2 * g + 1 : ℤ) * V₂ + (1 - g : ℤ) * V₃ :=
    h₂ π hε σ y hR _ _ _ _ _ _ a₁ a₂ a₃
  push_cast at c1 c2
  have hA : max (C₁ π) (C₂ π) ≤ B (g + n + N + N + N * N * (33 * N ^ 2 + 1) * N + sz ε⁻¹) := by
    refine (le_abs_self _).trans ((hB π).trans (Nat.cast_le.2 (coreArithmeticDef_2210 ?_)))
    have hc := hf.card
    have : s * s * (33 * N ^ 2 + 1) * deg_ne_lem c.X ≤ N * N * (33 * N ^ 2 + 1) * N := by gcongr <;> omega
    show g + n + N + s + M + sz ε⁻¹ ≤ _
    omega
  rw [e] at a₁ a₂ a₃
  rw [← zmodDef_180, show c.b = D.b from congrArg AbelianHeightsNs136.b e]
  refine ⟨V₁, V₂, V₃, Z₃, ⟨_, _, Z₁, ok.one.1, ok.one.2, fun E _ _ _ T IsConvexMeasureExistsPred82 => ?_⟩,
    ⟨_, _, Z₂, ok.convexMeasureDef_116.1, ok.convexMeasureDef_116.2, fun E _ _ _ T IsConvexMeasureExistsPred82 => ?_⟩, by linarith [le_max_left (C₁ π) (C₂ π)],
    by linarith [le_max_right (C₁ π) (C₂ π)], fun E _ _ _ T S y IsConvexMeasureExistsPred82 hy => ?_⟩
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (matrixLinearDef_1624 ArtinGaloisStruct462 _ _ s _ ok.branch _ 1 M _ _ _
      one_pos (ok.coreArithmeticDef_826.mono (by omega)) ok.measurableDef_6 (LinearRecurrenceNs4.convex_measure_mem_lem_12 ok.one) v))) (a₁ E T IsConvexMeasureExistsPred82).2
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (matrixLinearDef_1624 ArtinGaloisStruct462 _ _ s _ ok.branch _ 2 M _ _ _
      two_pos (ok.coreArithmeticDef_826.mono (by omega)) ok.measurableDef_6 (LinearRecurrenceNs4.convex_measure_mem_lem_12 ok.convexMeasureDef_116) v))) (a₂ E T IsConvexMeasureExistsPred82).2
  · exact (Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => matrix_linear_le_lem_1796 k.polynomial_rings_mem_of_has_deriv_deriv_lem re core_arithmetic_eq_lem_16174 core_arithmetic_eq_lem_17194.polynomial_rings_eq_lem_4394 matrixLinearDef_1624 sp core_arithmetic_eq_lem_20546 ok _ ((mvpoly_poly_ideal_mem_lem_34 E T).1 v) (hy v core_arithmetic_eq_lem_15176)).trans
      ((sum_le_of_fin_place_lem_2 T (a₃ E T IsConvexMeasureExistsPred82).1 (fun _ => le_max_left _ _) S).trans_eq (a₃ E T IsConvexMeasureExistsPred82).2)

end ArtinGaloisNs482

theorem artin_galois_eq_lem_5100 : IsArtinGaloisEqPred1816 := by
  intro IsPolynomialRingsIffPred48 normSumDef_16 h_step_hyp_60096 IsMvpolyPolyMvpolyLePred2 core_arithmetic_eq_lem_20546 primeDef_258 wl sum_le_lem_556 en li tt ⟨c, c₀, prod_eq_of_matrix_sum_lem, t₀, hS⟩
  obtain ⟨B, matrix_linear_le_lem_412, hB⟩ := ArtinGaloisNs482.core_arithmetic_eq_zero_lem_8 IsPolynomialRingsIffPred48 normSumDef_16 h_step_hyp_60096 IsMvpolyPolyMvpolyLePred2 core_arithmetic_eq_lem_20546 primeDef_258 wl sum_le_lem_556 en li tt
  have hp := IsPolynomialRingsIffPred48.place
  have convexMeasureDef_126 : ArtinGaloisNs2378 fun p : ℕ × ℕ × ArtinGaloisNs2132 => p.2.2.val⁻¹ := .core_arithmetic_eq_lem_6826 (by fun_prop)
  refine ⟨fun p => c (p.1, p.2, 2, 2), fun p => c₀ (p.1, p.2, 2, 2), fun p => p.2.2.val + B (p.1 + p.2.1 +
    c (p.1, p.2.1, 2, 2) + c (p.1, p.2.1, 2, 2) + c (p.1, p.2.1, 2, 2) * c (p.1, p.2.1, 2, 2) *
      (33 * c (p.1, p.2.1, 2, 2) ^ 2 + 1) * c (p.1, p.2.1, 2, 2) + sz (((((p.2.1 + 1) * (p.2.1 + 1) +
        c (p.1, p.2.1, 2, 2) : ℕ) : ℝ) * (c₀ (p.1, p.2.1, 2, 2) + 1) + 1) * p.2.2.val⁻¹)), by fun_prop, by fun_prop,
    ArtinGaloisNs2378.polynomial_rings_eq_lem_6698 (by fun_prop) (matrix_linear_le_lem_412.comp (ArtinGaloisNs2378.add (by fun_prop) (ArtinGaloisNs2378.polynomial_rings_eq_lem_2186 (by fun_prop) convexMeasureDef_126).size)).matrix_det_eq_lem_2,
    fun g n hg => ?_⟩
  obtain ⟨N, A₀, hN, h₀, hA, hS⟩ := hS g n 2 2 hg le_rfl le_rfl
  refine ⟨N, A₀, hN, h₀, fun ε hε => ⟨_, rfl, fun F K _ _ _ _ _ _ C hK => ?_⟩⟩
  simp only [← hN, ← h₀]
  obtain ⟨L, X, s, b, e, hf, matrix_linear_le_lem_2338⟩ := hS F K C hK
  set κ : ℝ := (((n + 1) * (n + 1) + N : ℕ) : ℝ) * (A₀ + 1) with hκ
  have h_le_hyp_5262 : 0 ≤ κ := by positivity
  let z : ArtinGaloisNs44 g n N s A₀ := ⟨F, K, C, X, b, e, hf.top, matrix_linear_le_lem_2338.height⟩
  have h1 := hB g n N s A₀ (ε / (κ + 1)) (by positivity) z
  rw [inv_div, div_eq_mul_inv (κ + 1)] at h1
  have h3 : 0 ≤ C.H := log_height_le_lem_88 hp _
  have h4 := artin_galois_eq_lem_3102 hp (witt_subspace_eq_lem_3100 IsPolynomialRingsIffPred48.val.val_fld_5240 hp) _ z.a ((A₀ + 1) * (C.H + 1)) (by
    rintro (t | t)
    · exact ((log_height_log_eq_zero_lem_2 hp (fun t => C.G.coeff (box t)) t).trans (coeff_le_lem_92 hp C box).2).trans (by nlinarith)
    · exact ((log_height_log_eq_zero_lem_2 hp b t).trans matrix_linear_le_lem_2338.height).trans (by nlinarith))
  replace h4 : ht z.a ≤ κ * (C.H + 1) := by
    rw [hκ, mul_assoc]
    refine h4.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity))
    simpa using le_of_add_le_right matrix_linear_le_lem_2338.card
  have h5 : ε / (κ + 1) * ht z.a ≤ ε * (C.H + 1) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h4.trans (by nlinarith)) hε.le
  obtain ⟨V₁, V₂, V₃, Z, h1, h2, h3, h4, h5⟩ := h1.mono (add_le_add_left h5 _)
  refine ⟨X, s, b, V₁, V₂, Z, ⟨matrix_linear_le_lem_2338.branch, ⟨matrix_linear_le_lem_2338.branch.inj, matrix_linear_le_lem_2338.ne, matrix_linear_le_lem_2338.schemes_curves_eq_lem_248⟩, matrix_linear_le_lem_2338.rat.1, matrix_linear_le_lem_2338.card⟩, matrix_linear_le_lem_2338.height, h1, h2,
    by linarith, fun E _ _ _ T S y IsConvexMeasureExistsPred82 hy => ?_⟩
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  refine (mul_le_mul_of_nonneg_left (h5 E T S y IsConvexMeasureExistsPred82 hy) (by linarith)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end Arithmetic2.EffectiveForm
