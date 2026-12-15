module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureExp
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs476
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2
public import Proofs.ConvexMeasure.Chain2ConvexMeasureConePart5
public import Proofs.CombinatoricsGraph.ConvexMeasureNs72ConvexMeasureNe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs378

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.Filter

private theorem convex_measure_eq_lem_6126 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {A : towerBound → ∀ α, Γ α} {X : towerBound → ∀ α, Δ α} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X)) :
    (∀ α, MatrixLinearNs1134 fun o => (A o α, X o α)) ∧ CombinatoricsGraphNs454 fun α o => (A o α, X o α) := by
  have hu : MatrixLinearNs1134 (fun o (α : σ) => (A o α, X o α)) :=
    MatrixLinearNs1134.comp h (f := fun p α => (p.1 α, p.2 α))
      (convex_measure_eq_lem_4216
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  exact convex_measure_iff_lem_316.1 hu

theorem convex_measure_prop_of_exp_abs_lem_6 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)}
    {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {a : MatrixLinearNs1586 κ m → ℕ → ℝ → ℝ≥0}
    (J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q α.2) (a α)) {Q₂ : MatrixLinearNs1586 κ m → ℕ} [∀ α, NeZero (Q₂ α)]
    (J₂ : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q₂ α) (a α)) (h_step_hyp_51052 : ∀ α : MatrixLinearNs1586 κ m, 4 * (Q α.2 : ℝ) ≤ sc.τ * Q₂ α)
    (hcard : ∀ α : MatrixLinearNs1586 κ m, (Q₂ α : ℝ) ≤ Real.exp sc.T) {IsMatrixLinearNePred4 t : ℝ}
    (h_abs_hyp_42 : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) (ht : ∀ i, IsMatrixLinearNePred4 / Q i ≤ t) (matrix_linear_prop_lem_1010 : t ≤ 1 / 4)
    (B' : towerBound → MatrixLinearNs796 (κ := κ) Q) (X : towerBound → MatrixLinearNs2330 𝓔 N) (D : towerBound → ∀ α : MatrixLinearNs1586 κ m, ZMod (Q₂ α))
    (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 D (mvpoly_poly_eq_lem_28 B' X))) :
    dist ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => convexMeasureDef_326 1 (B' o) (X o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D)
      ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₂ α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o α => D o α + (((B' o α).val : ℕ) : ZMod (Q₂ α)) +
          ((convexMeasureDef_790 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) ≤
      √(Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * (50 * sc.e) +
        Fintype.card (MatrixLinearNs1586 κ m) * (20 * sc.e + 20 * coreArithmeticDef_620 (2 * t + 2 * sc.τ) sc.T) := by
  classical
  set M : ℝ := (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) with hM
  obtain ⟨hD, hBX, h_le_hyp_12454⟩ := (convex_measure_iff_lem_102 (E := D) (E' := mvpoly_poly_eq_lem_28 B' X)).1 hU
  obtain ⟨hB', hX, hB'X⟩ := (convex_measure_iff_lem_102 (E := B') (E' := X)).1 hBX
  set V : towerBound → MatrixLinearNs796 (κ := κ) Q := fun o => convexMeasureDef_326 1 (B' o) (X o) with hV
  have h_le_hyp_6386 : MatrixLinearNs1134 V := PolynomialRingsNs52.convex_measure_eq_lem_5558 convex_measure_prop_lem_1638 _ hBX
  have h_step_hyp_47076 : IsConvexMeasureEqPred184 V (mvpoly_poly_eq_lem_28 B' X) := fun o o' h => by
    have h1 : B' o = B' o' := congrArg Prod.fst h
    have h2 : X o = X o' := congrArg Prod.snd h
    show convexMeasureDef_326 1 (B' o) (X o) = convexMeasureDef_326 1 (B' o') (X o')
    rw [h1, h2]
  have h_step_hyp_26468 : Indep V D := h_le_hyp_12454.symm.mono h_step_hyp_47076 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 D)
  have h_step_hyp_9514 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 D V) := convex_measure_iff_lem_102.2 ⟨hD, h_le_hyp_6386, h_step_hyp_26468.symm⟩
  obtain ⟨hcu, hci⟩ := convex_measure_eq_lem_6126 h_step_hyp_9514
  have hDs := (convex_measure_iff_lem_316 (E := fun α o => D o α)).1 hD
  have hVs := (convex_measure_iff_lem_316 (E := fun α o => V o α)).1 h_le_hyp_6386
  have h_eq_hyp_4810 := (convex_measure_iff_lem_316 (E := fun α o => B' o α)).1 hB'
  have hF : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D = core_arithmetic_prop_lem_1546 Finset.univ fun α => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => D o α :=
    (artin_galois_eq_lem_10080 w.A hDs.2 fun α => (hDs.1 α).1).symm
  set W : ∀ α : MatrixLinearNs1586 κ m, towerBound → ZMod (Q₂ α) := fun α => mvpolyPolyDef_12 (fun o => D o α) (core_arithmetic_iff_lem_206 fun o => V o α) with hW
  have hDiv : ∀ α : MatrixLinearNs1586 κ m, Indep (fun o => D o α) (core_arithmetic_iff_lem_206 fun o => V o α) := fun α =>
    ((convex_measure_iff_lem_102 (E := fun o => D o α) (E' := fun o => V o α)).1 (hcu α)).2.2.mono
      (fun o o' h => h) (fun o o' h => by simp only [core_arithmetic_iff_lem_206, h])
  have h_le_hyp_8298 : ∀ α, MatrixLinearNs1134 (W α) := fun α => PlacedTensorLiouville.MatrixLinearNs370.Chain2.zmod_eq_lem_600 (hDs.1 α) (hDiv α)
  set W₂ : ∀ α : MatrixLinearNs1586 κ m, towerBound → ZMod (Q₂ α) := fun α o => D o α + (((B' o α).val : ℕ) : ZMod (Q₂ α)) +
    ((convexMeasureDef_790 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α)) with hW₂
  have h_step_hyp_40698 : ∀ α, MatrixLinearNs1134 (W₂ α) := fun α => by
    have hi : Indep (fun o => D o α) (fun o => ((B' o α).val : ℤ) + convexMeasureDef_790 𝓔 N (X o) α) :=
      h_le_hyp_12454.mono (fun o o' h => by simp only [h]) (fun o o' h => by
        have h1 : B' o = B' o' := congrArg Prod.fst h
        have h2 : X o = X o' := congrArg Prod.snd h
        simp only [h1, h2])
    have h := PlacedTensorLiouville.MatrixLinearNs370.Chain2.zmod_eq_lem_600 (hDs.1 α) hi
    convert h using 1
    funext o
    simp only [hW₂, mvpolyPolyDef_12]
    push_cast
    ring
  set x : MatrixLinearNs1586 κ m → w.A.M.F := fun α => (J α).Y fun o => V o α with hx
  set y : MatrixLinearNs1586 κ m → w.A.M.F := fun α => (J₂ α).Y (W α) with hy
  set z : MatrixLinearNs1586 κ m → w.A.M.F := fun α => (J₂ α).Y (W₂ α) with hz
  set IsArtinGaloisExistsPred252 : MatrixLinearNs1586 κ m → w.A.M.F := fun α => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => D o α with h_mem_hyp_1680
  have hgoal : dist ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => convexMeasureDef_326 1 (B' o) (X o)) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D)
      ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₂ α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o α => D o α + (((B' o α).val : ℕ) : ZMod (Q₂ α)) +
          ((convexMeasureDef_790 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) =
      dist (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ IsArtinGaloisExistsPred252) (core_arithmetic_prop_lem_1546 Finset.univ z ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ IsArtinGaloisExistsPred252) := by
    rw [hF]; rfl
  rw [hgoal]
  set h_eq_hyp_9606 : ∀ α : MatrixLinearNs1586 κ m, towerBound → ZMod (Q₂ α) × ZMod (Q α.2) := fun α o => (D o α, V o α) with h_step_hyp_7792
  have hmem : ∀ α, x α ∈ absDef_476 w.A (h_eq_hyp_9606 α) ∧ y α ∈ absDef_476 w.A (h_eq_hyp_9606 α) ∧
      IsArtinGaloisExistsPred252 α ∈ absDef_476 w.A (h_eq_hyp_9606 α) := by
    intro α
    refine ⟨⟨((J α).fix _ (hVs.1 α)).mono fun o o' h => congrArg Prod.snd h, (J α).mean _ (hVs.1 α)⟩,
      ⟨((J₂ α).fix _ (h_le_hyp_8298 α)).mono fun o o' h => ?_, (J₂ α).mean _ (h_le_hyp_8298 α)⟩,
      ⟨(convex_measure_eq_lem_6708 (hDs.1 α).1).mono fun o o' h => congrArg Prod.fst h, ?_⟩⟩
    · have h1 : D o α = D o' α := congrArg Prod.fst h
      have h2 : V o α = V o' α := congrArg Prod.snd h
      simp only [hW, mvpolyPolyDef_12, core_arithmetic_iff_lem_206, h1, h2]
    · simpa using ConvexMeasureNs1988.convex_measure_eq_zero_lem_238 (w := w) (1 : ℝ≥0) _ (hDs.1 α)
  have hxf : ∀ α, x α ⊞₂ IsArtinGaloisExistsPred252 α ∈ absDef_476 w.A (h_eq_hyp_9606 α) := fun α =>
    ⟨PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506.convex_measure_eq_lem_178 (hmem α).1.1 (hmem α).2.2.1, by
      rw [FilteredRingGrading.convex_measure_eq_lem_1062, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have hyf : ∀ α, y α ⊞₂ IsArtinGaloisExistsPred252 α ∈ absDef_476 w.A (h_eq_hyp_9606 α) := fun α =>
    ⟨PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506.convex_measure_eq_lem_178 (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [FilteredRingGrading.convex_measure_eq_lem_1062, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  have hxy := (sum_eq_lem_1954 w.A hci hxf hyf).1
  rw [← (sum_eq_lem_1954 w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    ← (sum_eq_lem_1954 w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2] at hxy
  have hA : ∀ α, dist (y α ⊞₂ IsArtinGaloisExistsPred252 α) (x α ⊞₂ IsArtinGaloisExistsPred252 α) ≤ 50 * sc.e := fun α => by
    have h_step_hyp_37252 : Indep (fun o => V o α) (fun o => D o α) :=
      ((convex_measure_iff_lem_102 (E := fun o => D o α) (E' := fun o => V o α)).1 (hcu α)).2.2.symm
    have h_lt_hyp_440 : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α))
    have h_card_hyp_42 : (Fintype.card (ZMod (Q₂ α)) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]; exact hcard α
    refine ArtinDedekindLSeries.PolynomialRingsNs50.convex_measure_prop_of_exp_coprime_lem w (J₂ α) (J α) (CoreArithmeticNs3504 := 1) le_rfl (fun P _ => Nat.coprime_one_left P)
      (hDs.1 α).1 h_card_hyp_42 (hVs.1 α) h_step_hyp_37252 (fun d => ((d.val : ℕ) : ℤ)) (h_le_hyp_8298 α) ?_
    have h_eq_hyp_636 := convex_measure_ne_lem_50 (X := fun o => D o α) (V := core_arithmetic_iff_lem_206 fun o => V o α) (hDs.1 α) (hDiv α) (m := Q α.2)
      (fun o => by
        have h1 : ((V o α).val : ℝ) < Q α.2 := by exact_mod_cast ZMod.val_lt (V o α)
        simp only [core_arithmetic_iff_lem_206]
        rw [abs_of_nonneg (by positivity)]
        push_cast
        exact h1.le)
    have hle : (Q α.2 : ℝ) / Q₂ α ≤ sc.τ / 4 := by
      rw [div_le_div_iff₀ h_lt_hyp_440 (by norm_num)]
      linarith [h_step_hyp_51052 α]
    refine le_trans (le_of_eq ?_) (h_eq_hyp_636.trans hle)
    simp [core_arithmetic_iff_lem_206, W]
  have hB : ∀ α, dist (y α) (z α) ≤ 20 * sc.e + 20 * coreArithmeticDef_620 (2 * t + 2 * sc.τ) sc.T := fun α => by
    refine AnalyticZeroFree.CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_176 w (J₂ α) (J₂ α) (h_le_hyp_8298 α) (h_step_hyp_40698 α) matrix_linear_prop_lem_1010 ?_
    have h_prod_eq_hyp_14 : Indep (fun o => B' o α) (fun o => convexMeasureDef_790 𝓔 N (X o) α) :=
      hB'X.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
    have h_eq_hyp_636 := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_ne_lem_50 (X := fun o => B' o α) (V := fun o => convexMeasureDef_790 𝓔 N (X o) α) (h_eq_hyp_4810.1 α) h_prod_eq_hyp_14
      (b := IsMatrixLinearNePred4) (fun o => h_abs_hyp_42 (X o) α)
    refine le_trans ?_ (h_eq_hyp_636.trans (ht α.2))
    unfold card_abs_prod_le_lem
    refine measureReal_mono (fun o ho => ?_)
    simp only [Set.mem_ofPred_eq] at ho ⊢
    intro coeff_ne_zero_of_val_lem
    apply ho
    have hV' : ((V o α).val : ℤ) = ((B' o α).val : ℤ) + convexMeasureDef_790 𝓔 N (X o) α := by
      have : V o α = B' o α + ((convexMeasureDef_790 𝓔 N (X o) α : ℤ) : ZMod (Q α.2)) := by
        simp [hV, convexMeasureDef_326]
      rw [this]; exact coeff_ne_zero_of_val_lem
    have h_step_hyp_848 : W α o = W₂ α o := by
      simp only [hW, hW₂, mvpolyPolyDef_12, core_arithmetic_iff_lem_206]
      rw [hV']
      push_cast
      ring
    simp only [core_arithmetic_iff_lem_206, h_step_hyp_848]
  have hb₁ : 0 ≤ 50 * sc.e := by have := sc.polynomial_rings_lt_lem_40; positivity
  have core_arithmetic_eq_lem_3242 : dist (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ IsArtinGaloisExistsPred252) (core_arithmetic_prop_lem_1546 Finset.univ y ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ IsArtinGaloisExistsPred252) ≤
      √M * (50 * sc.e) := by
    have hsq : dist (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ IsArtinGaloisExistsPred252) (core_arithmetic_prop_lem_1546 Finset.univ y ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ IsArtinGaloisExistsPred252) ^ 2 ≤
        (√M * (50 * sc.e)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hxy]
      calc ∑ α, dist (x α ⊞₂ IsArtinGaloisExistsPred252 α) (y α ⊞₂ IsArtinGaloisExistsPred252 α) ^ 2 ≤ ∑ _α : MatrixLinearNs1586 κ m, (50 * sc.e) ^ 2 :=
            Finset.sum_le_sum fun α _ => by
              refine pow_le_pow_left₀ dist_nonneg ?_ 2
              rw [dist_comm]
              exact hA α
        _ = M * (50 * sc.e) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h
  have has_deriv_eq_lem_62 : dist (core_arithmetic_prop_lem_1546 Finset.univ y ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ IsArtinGaloisExistsPred252) (core_arithmetic_prop_lem_1546 Finset.univ z ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ IsArtinGaloisExistsPred252) ≤
      M * (20 * sc.e + 20 * coreArithmeticDef_620 (2 * t + 2 * sc.τ) sc.T) := by
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (sum_le_lem_206 _ _ _).trans ?_
    calc ∑ α, dist (y α) (z α) ≤ ∑ _α : MatrixLinearNs1586 κ m, (20 * sc.e + 20 * coreArithmeticDef_620 (2 * t + 2 * sc.τ) sc.T) :=
          Finset.sum_le_sum fun α _ => hB α
      _ = M * (20 * sc.e + 20 * coreArithmeticDef_620 (2 * t + 2 * sc.τ) sc.T) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc dist (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ IsArtinGaloisExistsPred252) (core_arithmetic_prop_lem_1546 Finset.univ z ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ IsArtinGaloisExistsPred252)
      ≤ dist (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ IsArtinGaloisExistsPred252) (core_arithmetic_prop_lem_1546 Finset.univ y ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ IsArtinGaloisExistsPred252) +
        dist (core_arithmetic_prop_lem_1546 Finset.univ y ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ IsArtinGaloisExistsPred252) (core_arithmetic_prop_lem_1546 Finset.univ z ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ IsArtinGaloisExistsPred252) :=
        dist_triangle _ _ _
    _ ≤ √M * (50 * sc.e) + M * (20 * sc.e + 20 * coreArithmeticDef_620 (2 * t + 2 * sc.τ) sc.T) := add_le_add core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62

end ArtinDedekindLSeries.ConvexMeasureNs378
