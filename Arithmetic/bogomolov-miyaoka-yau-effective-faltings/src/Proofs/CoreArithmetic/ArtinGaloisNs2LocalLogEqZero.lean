import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticPred12
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662
open scoped NNReal Classical

namespace HeightGap

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem log_eq_zero_lem_40 {x y : ℝ≥0} (hx : 0 < x) (h : x ≤ y) : matrixLinearDef_900 y ≤ matrixLinearDef_900 x := by
  unfold matrixLinearDef_900
  exact neg_le_neg (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h))

theorem abs_ne_zero_lem_110 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : matrixLinearDef_900 (x ⊔ y) = min (matrixLinearDef_900 x) (matrixLinearDef_900 y) := by
  rcases le_total x y with hxy | hxy
  · rw [sup_eq_right.2 hxy, min_eq_right (log_eq_zero_lem_40 hx hxy)]
  · rw [sup_eq_left.2 hxy, min_eq_left (log_eq_zero_lem_40 hy hxy)]

theorem supp_lt_lem_16 (b : Valuation Ω ℝ≥0) {a : Ω} (ha : a ≠ 0) : 0 < b a :=
  pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ha)

theorem core_arithmetic_eq_lem_23996 (mvpolyPolySumDef_62 : ArtinGaloisStruct332 L t) (A : Finset Ω) (hA : ∀ a ∈ A, a ≠ 0) :
    ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (A.sup b.1) := by
  rcases A.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
  · have := (mvpolyPolySumDef_62.product 1 one_ne_zero).1
    simpa [matrixLinearDef_900] using this
  induction coeff_ne_zero_of_val_lem using Finset.Nonempty.cons_induction with
  | singleton a => simpa using (mvpolyPolySumDef_62.product a (hA a (by simp))).1
  | cons a s ha hs ih =>
    have ih' := ih (fun x hx => hA x (by simp [hx]))
    have ha0 : a ≠ 0 := hA a (by simp)
    have e : (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 ((Finset.cons a s ha).sup b.1)) =
        fun b => min (matrixLinearDef_900 (b.1 a)) (matrixLinearDef_900 (s.sup b.1)) := by
      funext b
      rw [Finset.sup_cons]
      obtain ⟨x, hx⟩ := hs
      exact abs_ne_zero_lem_110 (supp_lt_lem_16 b.1 ha0)
        (lt_of_lt_of_le (supp_lt_lem_16 b.1 (hA x (by simp [hx]))) (Finset.le_sup (f := b.1) hx))
    rw [e]
    exact mvpolyPolySumDef_62.map₂ min _ _ (by simp) (mvpolyPolySumDef_62.product a ha0).1 ih'

theorem core_arithmetic_ne_zero_lem_120 {ι : Type} [Fintype ι] (s : ι → F) (P : Place Ω F) (b : Valuation Ω ℝ≥0) :
    core_arithmetic_eq_lem_236 s P b = ((Finset.univ.image fun i => P.val (s i / P.polynomial_rings_exists_lem_18 ^ low s P)).filter (· ≠ 0)).sup b := by
  unfold core_arithmetic_eq_lem_236
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    by_cases h0 : P.val (s i / P.polynomial_rings_exists_lem_18 ^ low s P) = 0
    · simp [h0]
    · exact Finset.le_sup (f := b) (by simp [h0])
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨hx, -⟩ := Finset.mem_filter.1 hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.le_sup (f := fun i => b (P.val (s i / P.polynomial_rings_exists_lem_18 ^ low s P))) (Finset.mem_univ i)

theorem core_arithmetic_eq_lem_13996 (mvpolyPolySumDef_62 : ArtinGaloisStruct332 L t) {ι : Type} [Fintype ι] (s : ι → F) (P : Place Ω F) :
    ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (core_arithmetic_eq_lem_236 s P b.1) := by
  have e : (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (core_arithmetic_eq_lem_236 s P b.1)) = fun b : ArtinGaloisDefsNs6 L t =>
      matrixLinearDef_900 (((Finset.univ.image fun i => P.val (s i / P.polynomial_rings_exists_lem_18 ^ low s P)).filter (· ≠ 0)).sup b.1) :=
    funext fun b => by rw [core_arithmetic_ne_zero_lem_120]
  rw [e]
  exact core_arithmetic_eq_lem_23996 mvpolyPolySumDef_62 _ fun a ha => (Finset.mem_filter.1 ha).2


section Local

variable [MatrixLinearNs232 Ω F] (hC : LinearRecurrenceNs64) {y : Place Ω F} {b : Valuation Ω ℝ≥0} {V : ValuationSubring F}

include hC

theorem core_arithmetic_eq_lem_25448 {a a' : F} (ha : y.suppSumProdDef 0 a) (ha' : y.suppSumProdDef 0 a') : y.suppSumProdDef 0 (a * a') := by
  simpa using y.matrix_linear_le_lem_176 hC.val_eq_lem_308 ha ha'

theorem abs_eq_lem_1282 {a : F} (ha : y.suppSumProdDef 0 a) (m : ℕ) : y.suppSumProdDef 0 (a ^ m) := by
  induction m with
  | zero => simpa using y.artin_galois_eq_lem_1500 hC.val_fld_270 1
  | succ m ih => rw [pow_succ]; exact core_arithmetic_eq_lem_25448 hC ih ha

theorem artin_galois_eq_zero_lem_8 {a : F} (ha : y.suppSumProdDef 0 a) (m : ℕ) : y.val (a ^ m) = y.val a ^ m := by
  induction m with
  | zero => simpa using y.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 1
  | succ m ih =>
    rw [pow_succ, y.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (abs_eq_lem_1282 hC ha m) ha, ih, pow_succ]

theorem val_iff_lem_56 {u : F} (hu : u ≠ 0) (h : y.nat_deg_exists_lem u = 0) : y.val u ≠ 0 := by
  intro h0
  have := y.matrix_linear_prop_lem_254 hC.val_fld_4816 (show y.suppSumProdDef 0 u from (y.matrix_linear_iff_lem_570 hu).2 h.ge)
  rw [h0, map_zero, sub_zero, y.matrix_linear_iff_lem_570 hu, h] at this
  omega

theorem core_arithmetic_ne_zero_lem_444 {a : F} (ha : a ≠ 0) :
    a / y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem a ≠ 0 ∧ y.nat_deg_exists_lem (a / y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem a) = 0 ∧ y.suppSumProdDef 0 (a / y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem a) := by
  have hπ := y.matrix_linear_ne_zero_lem_230 hC.val_fld_3306
  have coeff_ne_zero_of_val_lem : a / y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem a ≠ 0 := div_ne_zero ha (zpow_ne_zero _ hπ)
  have ho : y.nat_deg_exists_lem (a / y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem a) = 0 := by
    rw [y.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 ha (zpow_ne_zero _ hπ), y.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 hπ, y.matrix_linear_exists_lem_1188 hC.val_fld_3306]
    ring
  exact ⟨coeff_ne_zero_of_val_lem, ho, (y.matrix_linear_iff_lem_570 coeff_ne_zero_of_val_lem).2 ho.ge⟩

variable (hV : ∀ f, f ∈ V ↔ y.suppSumProdDef 0 f ∧ b (y.val f) ≤ 1)

include hV

theorem core_arithmetic_eq_lem_10722 {ι : Type} [Fintype ι] (s : ι → F) (i₀ : ι) (h₀ : s i₀ ≠ 0) (hmax : ∀ i, s i / s i₀ ∈ V) :
    low s y = y.nat_deg_exists_lem (s i₀) ∧ core_arithmetic_eq_lem_236 s y b = b (y.val (s i₀ / y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem (s i₀))) := by
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : low s y = y.nat_deg_exists_lem (s i₀) := by
    apply IsLeast.csInf_eq
    refine ⟨⟨i₀, h₀, rfl⟩, ?_⟩
    rintro m ⟨i, hi, rfl⟩
    have h1 := ((hV _).1 (hmax i)).1
    rw [y.matrix_linear_iff_lem_570 (div_ne_zero hi h₀), y.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 hi h₀] at h1
    linarith
  refine ⟨polynomial_rings_le_of_mvpoly_poly_lem_152, ?_⟩
  have hu := (core_arithmetic_ne_zero_lem_444 (y := y) hC h₀).2.2
  unfold core_arithmetic_eq_lem_236
  rw [polynomial_rings_le_of_mvpoly_poly_lem_152]
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    have e : s i / y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem (s i₀) = s i / s i₀ * (s i₀ / y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem (s i₀)) := by
      rw [div_mul_div_cancel₀ h₀]
    rw [e, y.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 ((hV _).1 (hmax i)).1 hu, map_mul]
    exact mul_le_of_le_one_left' ((hV _).1 (hmax i)).2
  · exact Finset.le_sup (f := fun i => b (y.val (s i / y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem (s i₀)))) (Finset.mem_univ i₀)

theorem core_arithmetic_le_of_val_lem_2 {a₁ a₂ a₃ : F} {c T : Ω} (m : ℕ) (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) (h₃ : a₃ ≠ 0) (hT : T ≠ 0)
    (h_step_hyp_30152 : 3 * y.nat_deg_exists_lem a₃ = 3 * y.nat_deg_exists_lem a₁ + y.nat_deg_exists_lem a₂)
    (hle : (V.valuation (algebraMap Ω F c) * V.valuation a₁) ^ 3 * V.valuation a₂ ≤
      V.valuation a₃ ^ 3 * V.valuation (algebraMap Ω F T) ^ m) :
    b c ^ 3 * b (y.val (a₁ / y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem a₁)) ^ 3 * b (y.val (a₂ / y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem a₂)) ≤
      b (y.val (a₃ / y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem a₃)) ^ 3 * b T ^ m := by
  have hπ := y.matrix_linear_ne_zero_lem_230 hC.val_fld_3306
  obtain ⟨hu₁, -, hg₁⟩ := core_arithmetic_ne_zero_lem_444 (y := y) hC h₁
  obtain ⟨hu₂, -, hg₂⟩ := core_arithmetic_ne_zero_lem_444 (y := y) hC h₂
  obtain ⟨hu₃, -, hg₃⟩ := core_arithmetic_ne_zero_lem_444 (y := y) hC h₃
  set u₁ := a₁ / y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem a₁
  set tensorLiouvilleDef_56 := a₂ / y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem a₂
  set u₃ := a₃ / y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem a₃
  have h_mem_hyp_3206 : algebraMap Ω F T ≠ 0 := by simpa using hT
  have hden : a₃ ^ 3 * algebraMap Ω F T ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ h₃) (pow_ne_zero _ h_mem_hyp_3206)
  have hR : algebraMap Ω F c ^ 3 * a₁ ^ 3 * a₂ / (a₃ ^ 3 * algebraMap Ω F T ^ m) ∈ V := by
    rw [← val_le_lem_4 V hden]
    simpa [map_mul, map_pow, mul_pow] using hle
  obtain ⟨h_step_hyp_14068, hRb⟩ := (hV _).1 hR
  have deriv_coeff_nat_deg_le_lem_6 : (y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem a₁) ^ 3 * y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem a₂ = (y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem a₃) ^ 3 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hπ]
    congr 1
    push_cast
    linarith
  have e₁ : a₁ = u₁ * y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem a₁ := by simp [u₁, div_mul_cancel₀ _ (zpow_ne_zero _ hπ)]
  have e₂ : a₂ = tensorLiouvilleDef_56 * y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem a₂ := by simp [tensorLiouvilleDef_56, div_mul_cancel₀ _ (zpow_ne_zero _ hπ)]
  have e₃ : a₃ = u₃ * y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem a₃ := by simp [u₃, div_mul_cancel₀ _ (zpow_ne_zero _ hπ)]
  have coreArithmeticDef_2274 : algebraMap Ω F c ^ 3 * a₁ ^ 3 * a₂ / (a₃ ^ 3 * algebraMap Ω F T ^ m) *
      (u₃ ^ 3 * algebraMap Ω F T ^ m) = algebraMap Ω F c ^ 3 * u₁ ^ 3 * tensorLiouvilleDef_56 := by
    rw [div_mul_eq_mul_div, div_eq_iff hden]
    rw [e₁, e₂, e₃]
    linear_combination (algebraMap Ω F c ^ 3 * u₁ ^ 3 * tensorLiouvilleDef_56 * u₃ ^ 3 * algebraMap Ω F T ^ m) * deriv_coeff_nat_deg_le_lem_6
  have hvm : ∀ {f f' : F}, y.suppSumProdDef 0 f → y.suppSumProdDef 0 f' → y.val (f * f') = y.val f * y.val f' :=
    fun hf hf' => y.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 hf hf'
  have hvc : ∀ z : Ω, y.val (algebraMap Ω F z) = z := y.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816
  have matrix_linear_mem_lem_2216 : ∀ z : Ω, y.suppSumProdDef 0 (algebraMap Ω F z) := fun z => y.artin_galois_eq_lem_1500 hC.val_fld_270 z
  have core_arithmetic_eq_lem_15176 := congrArg (fun f => b (y.val f)) coreArithmeticDef_2274
  rw [hvm h_step_hyp_14068 (core_arithmetic_eq_lem_25448 hC (abs_eq_lem_1282 hC hg₃ 3) (abs_eq_lem_1282 hC (matrix_linear_mem_lem_2216 T) m)),
    hvm (abs_eq_lem_1282 hC hg₃ 3) (abs_eq_lem_1282 hC (matrix_linear_mem_lem_2216 T) m), artin_galois_eq_zero_lem_8 hC hg₃, artin_galois_eq_zero_lem_8 hC (matrix_linear_mem_lem_2216 T), hvc,
    hvm (core_arithmetic_eq_lem_25448 hC (abs_eq_lem_1282 hC (matrix_linear_mem_lem_2216 c) 3) (abs_eq_lem_1282 hC hg₁ 3)) hg₂,
    hvm (abs_eq_lem_1282 hC (matrix_linear_mem_lem_2216 c) 3) (abs_eq_lem_1282 hC hg₁ 3), artin_galois_eq_zero_lem_8 hC (matrix_linear_mem_lem_2216 c), artin_galois_eq_zero_lem_8 hC hg₁, hvc] at core_arithmetic_eq_lem_15176
  simp only [map_mul, map_pow] at core_arithmetic_eq_lem_15176
  rw [← core_arithmetic_eq_lem_15176]
  exact mul_le_of_le_one_left' hRb

end Local

theorem core_arithmetic_le_lem_6492 {c x₁ x₂ x₃ T : ℝ≥0} (m : ℕ) (hc : 0 < c) (h₁ : 0 < x₁) (h₂ : 0 < x₂) (h₃ : 0 < x₃)
    (hT : 0 < T) (h : c ^ 3 * x₁ ^ 3 * x₂ ≤ x₃ ^ 3 * T ^ m) :
    matrixLinearDef_900 x₃ - matrixLinearDef_900 x₁ - matrixLinearDef_900 x₂ / 3 + m * matrixLinearDef_900 T / 3 ≤ matrixLinearDef_900 c := by
  have hc' : (0 : ℝ) < c := hc
  have h₁' : (0 : ℝ) < x₁ := h₁
  have h₂' : (0 : ℝ) < x₂ := h₂
  have h₃' : (0 : ℝ) < x₃ := h₃
  have hT' : (0 : ℝ) < T := hT
  have hl := Real.log_le_log (by positivity) (show ((c ^ 3 * x₁ ^ 3 * x₂ : ℝ≥0) : ℝ) ≤ (x₃ ^ 3 * T ^ m : ℝ≥0) by
    exact_mod_cast h)
  push_cast at hl
  rw [Real.log_mul (by positivity) h₂'.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hl
  unfold matrixLinearDef_900
  push_cast at hl
  linarith

theorem matrix_linear_exists_lem_8 {ι : Type} (V : ValuationSubring F) (A : Finset ι) (f : ι → F) (coeff_ne_zero_of_val_lem : ∃ i ∈ A, f i ≠ 0) :
    ∃ i ∈ A, f i ≠ 0 ∧ A.sup (fun j => V.valuation (f j)) = V.valuation (f i) ∧ ∀ j ∈ A, f j / f i ∈ V := by
  obtain ⟨i₁, hi₁, hf₁⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨i, hi, hmax⟩ := A.exists_max_image (fun j => V.valuation (f j)) ⟨i₁, hi₁⟩
  have h0 : f i ≠ 0 := by
    intro h0
    have := hmax i₁ hi₁
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hf₁ this
  exact ⟨i, hi, h0, le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun j => V.valuation (f j)) hi),
    fun j hj => (val_le_lem_4 V h0).1 (hmax j hj)⟩

theorem val_eq_lem_348 [MatrixLinearNs232 Ω F] (hC : LinearRecurrenceNs64) {y : Place Ω F} {b : Valuation Ω ℝ≥0} {V : ValuationSubring F}
    (hV : ∀ f, f ∈ V ↔ y.suppSumProdDef 0 f ∧ b (y.val f) ≤ 1) {ι : Type} (A : Finset ι) (f : ι → F) {i : ι} (hi : i ∈ A)
    (h0 : f i ≠ 0) (log_height_le_lem_26 : ∀ j ∈ A, f j / f i ∈ V) :
    A.sup (fun j => y.R.valuation (f j)) = y.R.valuation (f i) :=
  le_antisymm (Finset.sup_le fun j hj => (val_le_lem_4 y.R h0).2 ((hC.val_fld_892 Ω F y _).2 ((hV _).1 (log_height_le_lem_26 j hj)).1))
    (Finset.le_sup (f := fun j => y.R.valuation (f j)) hi)

end HeightGap

open HeightGap in
theorem core_arithmetic_eq_lem_12946 : IsArtinGaloisEqPred656 := by
  intro k abs_exists_lem_148 matrix_eq_of_mvpoly_poly_lem_14 L Ω F _ _ _ _ _ _ t h hg ρ r E η ξ hE n d hd y
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have mvpolyPolySumDef_62 := k.artin_galois_eq_lem_4804 h
  obtain ⟨⟨h_ne_zero_hyp_608, -⟩, artin_galois_eq_of_mvpoly_poly_lem_392⟩ := matrix_eq_of_mvpoly_poly_lem_14 L Ω F t h hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := artin_galois_eq_of_mvpoly_poly_lem_392 n d hd
  obtain ⟨val_fld_5822, val_fld_6406, -⟩ := abs_exists_lem_148.val_fld_4148 L Ω t h
  let φs : ArtinGaloisDefsNs6 L t → ℝ := fun b => matrixLinearDef_900 (core_arithmetic_eq_lem_236 (fun i : d => i.1.s) y b.1)
  let h_step_hyp_28198 : ArtinGaloisDefsNs6 L t → ℝ := fun b => matrixLinearDef_900 (core_arithmetic_eq_lem_236 (fun i : d => i.1.g.2) y b.1)
  let h_step_hyp_44410 : ArtinGaloisDefsNs6 L t → ℝ := fun b => matrixLinearDef_900 (core_arithmetic_eq_lem_236 (fun q : E.l => q.1) y b.1)
  let h_mem_hyp_332 : ArtinGaloisDefsNs6 L t → ℝ := fun b => matrixLinearDef_900 (max 1 (b.1 t))
  have hs : ConvexMeasureNs18 φs := core_arithmetic_eq_lem_13996 mvpolyPolySumDef_62 _ y
  have hgs : ConvexMeasureNs18 h_step_hyp_28198 := core_arithmetic_eq_lem_13996 mvpolyPolySumDef_62 _ y
  have hls : ConvexMeasureNs18 h_step_hyp_44410 := core_arithmetic_eq_lem_13996 mvpolyPolySumDef_62 _ y
  have hTs : ConvexMeasureNs18 h_mem_hyp_332 := val_fld_5822
  have hTm : integrable_integral_eq_of_tendsto_lem h_mem_hyp_332 = -1 := val_fld_6406
  have h_step_hyp_27014 : ∀ {φ ψ : ArtinGaloisDefsNs6 L t → ℝ}, ConvexMeasureNs18 φ → ConvexMeasureNs18 ψ → ConvexMeasureNs18 (φ + ψ) :=
    fun hφ hψ => mvpolyPolySumDef_62.map₂ (· + ·) _ _ (by simp) hφ hψ
  have h_step_hyp_27142 : ∀ (a : ℝ) {φ : ArtinGaloisDefsNs6 L t → ℝ}, ConvexMeasureNs18 φ → ConvexMeasureNs18 (a • φ) :=
    fun a φ hφ => mvpolyPolySumDef_62.map₂ (fun x _ => a * x) φ φ (by simp) hφ hφ
  have h1 := h_step_hyp_27142 (-1) hs
  have h2 := h_step_hyp_27142 (-(1 / 3)) hls
  have h3 := h_step_hyp_27142 ((E.k : ℝ) / 3) hTs
  have h12 := h_step_hyp_27014 hgs h1
  have h_eq_hyp_5674 := h_step_hyp_27014 h12 h2
  refine ⟨h_step_hyp_28198 + (-1 : ℝ) • φs + (-(1 / 3) : ℝ) • h_step_hyp_44410 + ((E.k : ℝ) / 3) • h_mem_hyp_332, h_step_hyp_27014 h_eq_hyp_5674 h3, ?_, ?_⟩
  · have I := mvpolyPolySumDef_62.val_fld_2324
    have sum_eq_lem_1098 : affineHeight L (fun i : d => i.1.s) t y = -integrable_integral_eq_of_tendsto_lem φs := rfl
    have eg : affineHeight L (fun i : d => i.1.g.2) t y = -integrable_integral_eq_of_tendsto_lem h_step_hyp_28198 := rfl
    have el : affineHeight L (fun q : E.l => q.1) t y = -integrable_integral_eq_of_tendsto_lem h_step_hyp_44410 := rfl
    rw [I.add _ _ h_eq_hyp_5674 h3, I.add _ _ h12 h2, I.add _ _ hgs h1, I.smul _ _ hs, I.smul _ _ hls, I.smul _ _ hTs, hTm,
      sum_eq_lem_1098, eg, el]
    ring
  · intro b μ hμ
    obtain ⟨𝒜, h𝒜⟩ := abs_exists_lem_148.atlas L Ω F t h E.X ∅
    obtain ⟨hVc, h_ne_zero_hyp_820, -⟩ := (abs_exists_lem_148.rings L Ω F t h E.X b (𝒜.S b) (𝒜.M b) (h𝒜.model b)).1 y
    obtain ⟨c, hc, h_step_hyp_13680, hcle⟩ := hμ y (IsArtinGaloisIffPred48 y b.1) hVc
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs0
    obtain ⟨j₀, prop_fld_236⟩ := Function.ne_iff.1 hg0
    obtain ⟨q₀, hq₀⟩ := Function.ne_iff.1 h_ne_zero_hyp_608
    obtain ⟨i₁, hi₁, h₁, artin_galois_eq_lem_9628, hd₁⟩ := matrix_linear_exists_lem_8 (IsArtinGaloisIffPred48 y b.1) d (fun i => i.s) ⟨i₀.1, i₀.2, hi₀⟩
    obtain ⟨i₃, hi₃, h₃, hsg, hd₃⟩ := matrix_linear_exists_lem_8 (IsArtinGaloisIffPred48 y b.1) d (fun i => i.g.2) ⟨j₀.1, j₀.2, prop_fld_236⟩
    obtain ⟨a₂, ha₂, h₂, polynomial_rings_eq_lem_5442, hd₂⟩ := matrix_linear_exists_lem_8 (IsArtinGaloisIffPred48 y b.1) E.l (fun q => q) ⟨q₀.1, q₀.2, hq₀⟩
    obtain ⟨-, locs⟩ := core_arithmetic_eq_lem_10722 hC hVc (fun i : d => i.1.s) ⟨i₁, hi₁⟩ h₁ (fun i => hd₁ i.1 i.2)
    obtain ⟨-, h_step_hyp_39646⟩ := core_arithmetic_eq_lem_10722 hC hVc (fun i : d => i.1.g.2) ⟨i₃, hi₃⟩ h₃ (fun i => hd₃ i.1 i.2)
    obtain ⟨-, artin_galois_ne_zero_of_exp_abs_lem⟩ := core_arithmetic_eq_lem_10722 hC hVc (fun q : E.l => q.1) ⟨a₂, ha₂⟩ h₂ (fun q => hd₂ q.1 q.2)
    obtain ⟨e1, e2, -⟩ := hd.sec y.R y.prop_fld_770
    have r1 : mvpoly_poly_ideal_mem_lem_34 d y.R = y.R.valuation i₁.s := val_eq_lem_348 hC hVc d (fun i => i.s) hi₁ h₁ hd₁
    have matrix_linear_le_lem_238 : sumDef_8 d y.R = y.R.valuation i₃.g.2 := val_eq_lem_348 hC hVc d (fun i => i.g.2) hi₃ h₃ hd₃
    have r2 : E.l.sup y.R.valuation = y.R.valuation a₂ := val_eq_lem_348 hC hVc E.l (fun q => q) ha₂ h₂ hd₂
    rw [r1, r2] at e1
    rw [matrix_linear_le_lem_238, r2] at e2
    have h_step_hyp_30152 : 3 * y.nat_deg_exists_lem i₃.g.2 = 3 * y.nat_deg_exists_lem i₁.s + y.nat_deg_exists_lem a₂ := by
      have core_arithmetic_eq_lem_15176 : y.R.valuation (i₃.g.2 ^ 3) = y.R.valuation (i₁.s ^ 3 * a₂) := by
        rw [map_pow, map_mul, map_pow, e2, pow_succ, e1]
      have hA := (val_iff_lem_288 hC y (mul_ne_zero (pow_ne_zero 3 h₁) h₂)).1 core_arithmetic_eq_lem_15176.le
      have hB := (val_iff_lem_288 hC y (pow_ne_zero 3 h₃)).1 core_arithmetic_eq_lem_15176.ge
      rw [y.matrix_linear_iff_lem_570 (pow_ne_zero 3 h₃)] at hA
      rw [y.matrix_linear_iff_lem_570 (mul_ne_zero (pow_ne_zero 3 h₁) h₂)] at hB
      rw [hC.val_eq_lem_308 Ω F y _ _ (pow_ne_zero 3 h₁) h₂, y.artin_galois_eq_lem_18 hC.val_eq_lem_308 h₁, y.artin_galois_eq_lem_18 hC.val_eq_lem_308 h₃] at hA hB
      push_cast at hA hB
      omega
    have h_step_hyp_57022 : ∃ T : Ω, T ≠ 0 ∧ absDef_436 t E (IsArtinGaloisIffPred48 y b.1) = (IsArtinGaloisIffPred48 y b.1).valuation (algebraMap Ω F T) ^ E.k ∧
        b.1 T = max 1 (b.1 t) := by
      unfold absDef_436
      by_cases hbt : b.1 t ≤ 1
      · refine ⟨1, one_ne_zero, ?_, by rw [map_one, max_eq_left hbt]⟩
        rw [map_one, map_one, max_eq_left (((IsArtinGaloisIffPred48 y b.1).valuation_le_one_iff _).2 (h_ne_zero_hyp_820 t hbt))]
      · have matrix_linear_exists_lem_1318 : t ≠ 0 := by
          rintro rfl
          simp at hbt
        have hnot : algebraMap Ω F t ∉ IsArtinGaloisIffPred48 y b.1 := fun hm => hbt (by
          simpa [y.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816] using ((hVc _).1 hm).2)
        refine ⟨t, matrix_linear_exists_lem_1318, ?_, (max_eq_right (not_le.1 hbt).le).symm⟩
        rw [max_eq_right (le_of_lt (not_le.1 (mt ((IsArtinGaloisIffPred48 y b.1).valuation_le_one_iff _).1 hnot)))]
    obtain ⟨T, val_fld_2864, h_step_hyp_57022, h_step_hyp_6868⟩ := h_step_hyp_57022
    have h_step_hyp_39262 : mvpoly_poly_ideal_mem_lem_34 d (IsArtinGaloisIffPred48 y b.1) = (IsArtinGaloisIffPred48 y b.1).valuation i₁.s := artin_galois_eq_lem_9628
    have h_surj_hyp_10 : sumDef_8 d (IsArtinGaloisIffPred48 y b.1) = (IsArtinGaloisIffPred48 y b.1).valuation i₃.g.2 := hsg
    have hsl' : E.l.sup (IsArtinGaloisIffPred48 y b.1).valuation = (IsArtinGaloisIffPred48 y b.1).valuation a₂ := polynomial_rings_eq_lem_5442
    rw [h_step_hyp_39262, h_surj_hyp_10, hsl', h_step_hyp_57022] at hcle
    have hk := core_arithmetic_le_of_val_lem_2 hC hVc E.k h₁ h₂ h₃ val_fld_2864 h_step_hyp_30152 hcle
    have locs' : core_arithmetic_eq_lem_236 (fun i : d => i.1.s) y b.1 = b.1 (y.val (i₁.s / y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem i₁.s)) := locs
    have h_step_hyp_22542 : core_arithmetic_eq_lem_236 (fun i : d => i.1.g.2) y b.1 = b.1 (y.val (i₃.g.2 / y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem i₃.g.2)) := h_step_hyp_39646
    have h_step_hyp_49272 : core_arithmetic_eq_lem_236 (fun q : E.l => q.1) y b.1 = b.1 (y.val (a₂ / y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem a₂)) := artin_galois_ne_zero_of_exp_abs_lem
    have pos : ∀ {a : F}, a ≠ 0 → 0 < b.1 (y.val (a / y.polynomial_rings_exists_lem_18 ^ y.nat_deg_exists_lem a)) := fun ha =>
      supp_lt_lem_16 b.1 (val_iff_lem_56 hC (core_arithmetic_ne_zero_lem_444 (y := y) hC ha).1 (core_arithmetic_ne_zero_lem_444 (y := y) hC ha).2.1)
    rw [h_step_hyp_6868, ← locs', ← h_step_hyp_22542, ← h_step_hyp_49272] at hk
    have hfin := core_arithmetic_le_lem_6492 E.k (supp_lt_lem_16 b.1 hc) (locs' ▸ pos h₁) (h_step_hyp_49272 ▸ pos h₂) (h_step_hyp_22542 ▸ pos h₃)
      (lt_of_lt_of_le one_pos (le_max_left _ _)) hk
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, φs, h_step_hyp_28198, h_step_hyp_44410, h_mem_hyp_332]
    linarith

end Arithmetic2.Parshin.ArtinGaloisNs2
