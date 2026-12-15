import Proofs.CoreArithmetic.WittSubspaceNs904PolynomialRingsNs2308
import Proofs.AbelianHeights.PolynomialRingsNs1794LogHeightSum
import Proofs.PolynomialRings.PolynomialRingsNs1794PolynomialRingsEqPart2

noncomputable section

open MvPolynomial Arithmetic2.V Arithmetic2.V.SchemeSetting NumberField Module Height

namespace Arithmetic2.WittSubspaceNs904.PolynomialRingsNs1794

theorem polynomial_rings_eq_lem_4130 {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ArtinGaloisNs80 k K} (Δ : PolynomialRingsNs1372 Y) {p m : ℕ}
    {τ : Fin p → K} {f : Fin (p + 1) → K} (hΔ : Δ.IsFinPlaceEqZeroPred m τ f) :
    f 0 ≠ 0 ∧ AlgebraicIndependent k fun l : Fin p => f l.succ / f 0 := by
  obtain ⟨-, ⟨h0, g, hg, hgf⟩, -⟩ := hΔ
  have hT : (PiTensorProduct.tprod K fun _ => wedgeD k p τ : PluriForm k K p m) ≠ 0 := by
    intro h
    apply h0
    simp [power_2, h]
  have core_arithmetic_eq_zero_lem_46 : f 0 ≠ 0 := by
    intro h
    apply h0
    simp [power_2, h]
  refine ⟨core_arithmetic_eq_zero_lem_46, ?_⟩
  convert hg using 1
  funext l
  have h1 := hgf l
  simp only [power_2, smul_smul] at h1
  rw [div_eq_iff core_arithmetic_eq_zero_lem_46]
  exact smul_left_injective K hT h1

theorem log_height_exists_lem_6 {K₀ : Type} [Field K₀] [CharZero K₀] {p M : ℕ} {τ₀ : Fin p → K₀}
    (hτ : IsTranscendenceBasis ℚ τ₀) (f₀ : Fin (p + 1) → K₀) (core_arithmetic_eq_zero_lem_46 : f₀ 0 ≠ 0)
    (hind : AlgebraicIndependent ℚ fun l : Fin p => f₀ l.succ / f₀ 0) (x : Fin (M + 1) → K₀) :
    ∃ (G : Finset K₀) (C₃ C₄ : ℝ), 0 ≤ C₃ ∧ ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 K₀ F),
      (∀ a ∈ G, a ∈ z.A) → (∀ q : ℚ, (q : K₀) ∈ z.A ∧ z.val q = q) →
        logHeight (fun i => z.val (x i)) ≤ C₃ * logHeight (fun i => z.val (f₀ i)) + C₄ * finrank ℚ F := by
  classical
  set g : Fin p → K₀ := fun l => f₀ l.succ / f₀ 0
  choose N R hlead hrel using fun i => mvpoly_poly_sum_exists_lem_16 hτ hind (x i)
  choose A E hE h_step_hyp_7626 using fun (i : Fin (M + 1)) (j : Fin (N i + 2)) => MvpolyPolyLogHeightStruct30 (R i j)
  refine ⟨Finset.univ.image f₀ ∪ {(f₀ 0)⁻¹} ∪ Finset.univ.image x ∪
      Finset.univ.image (fun i => (aeval g (R i (Fin.last _)))⁻¹),
    ∑ i, ∑ j, E i j * p, ∑ i, (Real.log (N i + 1) + ∑ j, A i j),
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hE i j) (Nat.cast_nonneg p), ?_⟩
  intro F _ _ z hG hq
  have hf : ∀ j, f₀ j ∈ z.A := fun j => hG _ (by simp)
  have h_mem_hyp_1726 : (f₀ 0)⁻¹ ∈ z.A := hG _ (by simp)
  have hx : ∀ i, x i ∈ z.A := fun i => hG _ (by simp)
  have hli : ∀ i, (aeval g (R i (Fin.last _)))⁻¹ ∈ z.A := fun i => hG _ (by simp)
  have IsSumExistsPred28 : ∀ l, g l = f₀ l.succ * (f₀ 0)⁻¹ := fun l => div_eq_mul_inv _ _
  have hgA : ∀ l, g l ∈ z.A := fun l => by
    rw [IsSumExistsPred28]
    exact z.A.mul_mem (hf _) h_mem_hyp_1726
  set H := logHeight fun i => z.val (f₀ i)
  have abs_sum_le_lem_246 : z.val (f₀ 0) * z.val (f₀ 0)⁻¹ = 1 := by
    rw [← artin_galois_mem_lem_24 z (hf 0) h_mem_hyp_1726, mul_inv_cancel₀ core_arithmetic_eq_zero_lem_46, tensor_liouville_eq_zero_lem_2]
  have h_step_hyp_15664 : ∀ l, z.val (g l) = z.val (f₀ l.succ) / z.val (f₀ 0) := fun l => by
    rw [IsSumExistsPred28, artin_galois_mem_lem_24 z (hf _) h_mem_hyp_1726, eq_div_iff (left_ne_zero_of_mul_eq_one abs_sum_le_lem_246), mul_assoc,
      mul_comm (z.val (f₀ 0)⁻¹), abs_sum_le_lem_246, mul_one]
  have hgh : ∀ l, logHeight₁ (z.val (g l)) ≤ H := fun l => by
    rw [h_step_hyp_15664, logHeight₁_div_eq_logHeight]
    have : ![z.val (f₀ l.succ), z.val (f₀ 0)] = (fun i => z.val (f₀ i)) ∘ ![l.succ, 0] := by
      ext i
      fin_cases i <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  have hsum : ∑ l, logHeight₁ (z.val (g l)) ≤ p * H := by
    calc _ ≤ ∑ _l : Fin p, H := Finset.sum_le_sum fun l _ => hgh l
      _ = p * H := by simp
  have hi : ∀ i, logHeight₁ (z.val (x i)) ≤
      (∑ j, E i j * p) * H + (Real.log (N i + 1) + ∑ j, A i j) * finrank ℚ F := by
    intro i
    have hc := fun j => polynomial_rings_mem_of_mvpoly_poly_lem_264 z hq g hgA (R i j)
    have h_sum_hyp_324 := sum_eq_zero_lem_114 z _ (x i) (fun j => (hc j).1) (hx i) (hrel i)
    have h_eq_hyp_3238 := polynomial_rings_ne_zero_lem_4 z (hlead i) (hc _).1 (hli i)
    have h1 := log_height_log_le_of_sum_lem _ _ h_eq_hyp_3238 h_sum_hyp_324
    have h2 := log_height_sum_le_lem_16 fun j => z.val (aeval g (R i j))
    have h3 : ∀ j, logHeight₁ (z.val (aeval g (R i j))) ≤ finrank ℚ F * A i j + E i j * p * H := fun j => by
      rw [(hc j).2, ← totalWeight_eq_finrank]
      calc _ ≤ _ := h_step_hyp_7626 i j F fun l => z.val (g l)
        _ ≤ totalWeight F * A i j + E i j * (p * H) := by gcongr; exact hE i j
        _ = _ := by ring
    have h4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h3 j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h4
    rw [totalWeight_eq_finrank] at h1
    linarith
  calc logHeight (fun i => z.val (x i)) ≤ ∑ i, logHeight₁ (z.val (x i)) := log_height_sum_le_lem_16 _
    _ ≤ ∑ i, ((∑ j, E i j * p) * H + (Real.log (N i + 1) + ∑ j, A i j) * finrank ℚ F) :=
      Finset.sum_le_sum fun i _ => hi i
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]

end Arithmetic2.WittSubspaceNs904.PolynomialRingsNs1794

namespace Arithmetic2.WittSubspaceNs904

open PolynomialRingsNs1794

theorem polynomial_rings_eq_lem_6430 : IsCoreArithmeticEqPred864 := by
  classical
  intro frames polynomial_rings_eq_lem_3438 val_fld_1170 k K _ _ _ _ Y Δ p m τ f hΔ ε hε
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨P, ι, h, τ₀, f₀, hB⟩ := polynomial_rings_eq_lem_3438 k K Y Δ p m τ f hΔ
  obtain ⟨r, u, G₁, C₁, hu, h_mem_hyp_2840⟩ := val_fld_1170 k K Y Δ p m τ f P ι h τ₀ f₀ hΔ hB
  obtain ⟨-, -, hf, h_eq_hyp_8288, -⟩ := hB
  obtain ⟨h_step_hyp_10268, h_step_hyp_40778⟩ := polynomial_rings_eq_lem_4130 Δ hΔ
  have core_arithmetic_eq_zero_lem_46 : f₀ 0 ≠ 0 := fun h0 => h_step_hyp_10268 (by rw [← hf 0, h0, map_zero])
  have hind : AlgebraicIndependent ℚ fun l : Fin p => f₀ l.succ / f₀ 0 := by
    have h1 : AlgebraicIndependent ℚ fun l : Fin p => f l.succ / f 0 :=
      h_step_hyp_40778.restrictScalars (algebraMap ℚ k).injective
    apply AlgebraicIndependent.of_comp ι.toRatAlgHom
    convert h1 using 1
    funext l
    simp [hf, map_div₀]
  subst h
  obtain ⟨G₀, C₃, C₄, h_lt_hyp_1176, hbound⟩ := log_height_exists_lem_6 h_eq_hyp_8288 f₀ core_arithmetic_eq_zero_lem_46 hind P.x
  set ε' := ε / ((1 + ε) * (m * C₃ + 1)) with h_step_hyp_10918
  have h_lt_hyp_1426 : 0 < (m : ℝ) * C₃ + 1 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) h_lt_hyp_1176
    linarith
  have hε' : 0 < ε' := by positivity
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 => hu β (by
    unfold AbcStatement.Pair.matrixDetDef_90
    exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  obtain ⟨G₂, hG₂⟩ := frames P (Fin r) u hu0 hu ε' hε'
  refine ⟨G₁ ∪ (G₀ ∪ G₂).image ι, fun d => ?_⟩
  obtain ⟨C₂, hC₂⟩ := hG₂ d (Set.mem_univ d)
  refine ⟨(1 + ε) * (m * ε' * |C₄| * d + m * |C₂| + |C₁| * d), fun F _ _ _ hd z hG h_step_hyp_56120 => ?_⟩
  have h_step_hyp_62032 : ∀ a : k, algebraMap k K a ∈ z.A := fun a => by
    by_contra hn
    have h1 := h_step_hyp_56120 a
    rw [polynomial_rings_eq_zero_lem_184 z hn] at h1
    have ha : a = 0 := (map_eq_zero_iff _ (algebraMap k F).injective).mp h1.symm
    exact hn (by rw [ha, map_zero]; exact z.A.zero_mem)
  have h_step_hyp_29984 : ∀ q : ℚ, (q : K) ∈ z.A ∧ z.val q = q := fun q => by
    have e : (q : K) = algebraMap k K (q : k) := (map_ratCast _ q).symm
    refine ⟨e ▸ h_step_hyp_62032 q, ?_⟩
    rw [e, h_step_hyp_56120, map_ratCast]
  set z' := pull ι z
  have hq' : ∀ q : ℚ, (q : P.K) ∈ z'.A ∧ z'.val q = q := fun q => by
    have e : ι q = q := map_ratCast ι q
    refine ⟨show ι q ∈ z.A from e ▸ (h_step_hyp_29984 q).1, ?_⟩
    rw [polynomial_rings_eq_lem_7056, e, (h_step_hyp_29984 q).2]
  have h_step_hyp_15524 : ∀ a ∈ G₀ ∪ G₂, a ∈ z'.A := fun a ha => show ι a ∈ z.A from
    hG _ (Finset.mem_union_right _ (Finset.mem_image_of_mem ι ha))
  have hG₁ : ∀ a ∈ G₁, a ∈ z.A := fun a ha => hG _ (Finset.mem_union_left _ ha)
  obtain ⟨a, b, hH⟩ := h_mem_hyp_2840 F z hG₁ h_step_hyp_56120
  have h_step_hyp_39358 := hC₂ F hd z' (fun g hg => h_step_hyp_15524 g (Finset.mem_union_right _ hg)) (fun q => (hq' q).1) a b
  have hX := hbound F z' (fun g hg => h_step_hyp_15524 g (Finset.mem_union_left _ hg)) hq'
  simp only [z', polynomial_rings_eq_lem_7056, hf] at h_step_hyp_39358 hX
  rw [hd] at hH hX
  set H := logHeight fun i => z.val (f i)
  set X := logHeight fun i => z.val (ι (P.x i))
  set B := Δ.primeSpectrumIdealNormIdealDef_4 fun i => z.val (Y.x i)
  set L := Real.log |(discr F : ℝ)|
  have h_ne_zero_hyp_280 : 0 ≤ H := logHeight_nonneg _
  have hB0 : 0 ≤ B := finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have h_le_hyp_4022 : 0 ≤ L := Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hδ : (1 + ε) * (m * ε' * C₃) ≤ ε := by
    have e : (1 + ε) * (m * ε' * C₃) = ε * (m * C₃) / (m * C₃ + 1) := by
      rw [h_step_hyp_10918]
      field_simp
    rw [e, div_le_iff₀ h_lt_hyp_1426]
    nlinarith
  have e2 := mul_le_mul_of_nonneg_left h_step_hyp_39358 hm0
  have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_left hX (mul_nonneg hm0 hε'.le)
  have matrix_linear_eq_lem_662 : H ≤ m * ε' * C₃ * H + (m * ε' * C₄ * d + m * C₂ * (1 + L) + C₁ * d) + m * B := by nlinarith
  have matrix_linear_eq_lem_8308 := mul_le_mul_of_nonneg_right hδ h_ne_zero_hyp_280
  have core_arithmetic_eq_lem_18972 := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_662 (by linarith : (0 : ℝ) ≤ 1 + ε)
  have hK : m * ε' * C₄ * d + m * C₂ * (1 + L) + C₁ * d ≤
      (m * ε' * |C₄| * d + m * |C₂| + |C₁| * d) * (1 + L) := by
    have linear_recurrence_eq_lem_486 : m * ε' * C₄ * d ≤ m * ε' * |C₄| * d := by
      have := le_abs_self C₄
      have := mul_nonneg (mul_nonneg hm0 hε'.le) core_arithmetic_exists_lem_828
      nlinarith
    have linear_recurrence_eq_lem_500 : m * C₂ ≤ m * |C₂| := mul_le_mul_of_nonneg_left (le_abs_self C₂) hm0
    have linear_recurrence_eq_lem_320 : C₁ * d ≤ |C₁| * d := mul_le_mul_of_nonneg_right (le_abs_self C₁) core_arithmetic_exists_lem_828
    have linear_recurrence_eq_lem_844 : 0 ≤ m * ε' * |C₄| * d := by positivity
    have linear_recurrence_eq_lem_372 : 0 ≤ |C₁| * d := by positivity
    nlinarith [mul_nonneg linear_recurrence_eq_lem_844 h_le_hyp_4022, mul_nonneg linear_recurrence_eq_lem_372 h_le_hyp_4022, mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_500 (by linarith : (0 : ℝ) ≤ 1 + L)]
  have h_eq_hyp_5750 := mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ 1 + ε)
  nlinarith

end Arithmetic2.WittSubspaceNs904
