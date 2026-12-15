import Proofs.CoreArithmetic.MatrixLinearNs184CoreArithmetic3606
import Proofs.MatrixLinear.AbelianHeightsNs16Move

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace MatrixLinearNs184.AbelianHeightsNs16
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

namespace MatrixLinearNs384

theorem submoduleDef_200 {K : Type} [Field K] [NumberField K] {de : ℕ} (g : AbelianHeightsNs180 K de) (T : Finset (Option K)) (J : ℝ)
    (hT : 2 * de < T.card) (matrix_eq_zero_lem_168 : 0 ≤ J)
    (h : ∀ x ∈ T, logHeight (mvpolyPolyMatrixDef_112 x) ≤ J ∧ logHeight (mvpolyPolyMatrixDef_112 (IsAbsExistsPred156 g x)) ≤ J) :
    logHeightMvpolyPolyDef de ![g.F, g.G] ≤ (2 * de + 2) * (de + 1) * J + finrank ℚ K * (2 * de + 2) ^ 2 := by
  obtain ⟨-, -, -, -, -, hact, -, ne, -⟩ := M.coeff_eq_lem_802 K de g
  let row : T → Fin 2 × Fin (de + 1) → K := fun x p =>
    ![mvpolyPolyMatrixDef_112 (IsAbsExistsPred156 g x) 1, -mvpolyPolyMatrixDef_112 (IsAbsExistsPred156 g x) 0] p.1 * M.abelianHeightsDef_288 de (mvpolyPolyMatrixDef_112 x.1) p.2
  have IsSubmoduleMatrixMatrixIffPred : ∀ (x : T) c, row x ⬝ᵥ c = 0 ↔ M.CoreArithmeticOneNs de c (mvpolyPolyMatrixDef_112 x.1) (mvpolyPolyMatrixDef_112 (IsAbsExistsPred156 g x)) := fun x c => by
    refine Iff.trans (Eq.congr_left ?_) sub_eq_zero
    rw [sum_mul, sum_mul, sub_eq_add_neg, ← sum_neg_distrib, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    refine congrArg₂ _ (sum_congr rfl fun k _ => ?_) (sum_congr rfl fun k _ => ?_) <;>
      simp only [row, M.abelianHeightsDef_288, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have own : ∀ x ∈ T, M.CoreArithmeticOneNs de (mvpolyPolyDef_92 de ![g.F, g.G]) (mvpolyPolyMatrixDef_112 x) (mvpolyPolyMatrixDef_112 (IsAbsExistsPred156 g x)) := fun x _ => by
    rw [M.CoreArithmeticOneNs, ← hact, ← hact]; exact M.polynomial_rings_eq_lem_6704 _ _ rfl
  have coreArithmeticDef_2112 : ∀ y : Option K, logHeight ![mvpolyPolyMatrixDef_112 y 1, -mvpolyPolyMatrixDef_112 y 0] = logHeight (mvpolyPolyMatrixDef_112 y) := fun y => by
    rw [logHeight_swap]
    cases y with
    | none => rw [← logHeight_neg]; congr 1; funext i; fin_cases i <;> simp [mvpolyPolyMatrixDef_112]
    | some s => simp [mvpolyPolyMatrixDef_112, ← Height.logHeight₁_eq_logHeight]
  obtain ⟨c, c0, hc, hh⟩ := C.core_arithmetic_eq_lem_1946 K T _ row ((de + 1) * J) (mvpolyPolyDef_92 de ![g.F, g.G]) (by positivity)
    (fun x => by
      have a := logHeight_mul_le (fun p : Fin 2 × Fin (de + 1) => ![mvpolyPolyMatrixDef_112 (IsAbsExistsPred156 g x) 1, -mvpolyPolyMatrixDef_112 (IsAbsExistsPred156 g x) 0] p.1)
        fun p => M.abelianHeightsDef_288 de (mvpolyPolyMatrixDef_112 x.1) p.2
      have a₁ := (logHeight_comp_le (Prod.fst : Fin 2 × Fin (de + 1) → Fin 2) _).trans ((coreArithmeticDef_2112 _).le.trans (h x x.2).2)
      have a₂ := (logHeight_comp_le (Prod.snd : Fin 2 × Fin (de + 1) → _) _).trans ((M.log_height_le_lem de (ArtinGaloisNs1088.abelian_heights_ne_zero_lem_360 x.1)).trans
        (mul_le_mul_of_nonneg_left (h x x.2).1 (Nat.cast_nonneg _)))
      exact a.trans ((add_le_add a₁ a₂).trans (le_of_eq (by ring))))
    (fun h0 => ne _ (ArtinGaloisNs1088.abelian_heights_ne_zero_lem_360 none) (funext fun i => by rw [hact, h0]; simp))
    fun x => (IsSubmoduleMatrixMatrixIffPred x _).2 (own x x.2)
  obtain ⟨μ, rfl⟩ := M.polynomial_rings_eq_of_inj_card_lem M.coeff_eq_lem_802 g T id Function.injective_id (fun x => mvpolyPolyMatrixDef_112 (IsAbsExistsPred156 g x))
    (fun x _ => ArtinGaloisNs1088.abelian_heights_ne_zero_lem_360 _) hT own c fun x hx => (IsSubmoduleMatrixMatrixIffPred ⟨x, hx⟩ c).1 (hc _)
  rw [logHeight_smul_eq_logHeight _ (left_ne_zero_of_smul c0)] at hh
  refine hh.trans (le_of_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

theorem high (val_fld_1812 : MatrixLinearNs2616) {K : Type} [Field K] [NumberField K] {de : ℕ} (hde : 2 ≤ de) (f : AbelianHeightsNs180 K de) {p q r : K}
    (polynomialRingsDef_1072 : p ≠ q) (pr : p ≠ r) (submoduleMatrixMatrixDef_2 : q ≠ r) (T : Finset (Option K)) (J : ℝ) (matrix_eq_zero_lem_168 : 0 ≤ J)
    (hs : finrank ℚ K + ((2 * de + 2) * (de + 1) * J + finrank ℚ K * (2 * de + 2) ^ 2) < size f) :
    T.card ≤ 2 * de +
      (((T ∪ T.image (IsAbsExistsPred156 f)).eraseNone.filter fun z => J ≤ logHeight₁ (sumDef p q r z)).card + 1) * (de + 1) := by
  have d : (!![q - r, -p * (q - r); q - p, -r * (q - p)] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [Matrix.det_fin_two_of, show (q - r) * (-r * (q - p)) - -p * (q - r) * (q - p) = (q - r) * (q - p) * (p - r) by
      ring]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 submoduleMatrixMatrixDef_2) (sub_ne_zero.2 polynomialRingsDef_1072.symm)) (sub_ne_zero.2 pr)
  obtain ⟨u, hu⟩ : ∃ u : GL (Fin 2) K, ∀ x, logHeight (mvpolyPolyMatrixDef_112 (ArtinGaloisNs1088.matrix_linear_eq_lem_120 u (some x))) = logHeight₁ (sumDef p q r x) := by
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ d, fun x => ?_⟩
    have v0 : (Matrix.GeneralLinearGroup.mkOfDetNeZero _ d).1.mulVec ![x, 1] 0 = (x - p) * (q - r) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have v1 : (Matrix.GeneralLinearGroup.mkOfDetNeZero _ d).1.mulVec ![x, 1] 1 = (x - r) * (q - p) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [ArtinGaloisNs1088.matrix_linear_eq_lem_120, show mvpolyPolyMatrixDef_112 (some x) = ![x, 1] from rfl, IsAbelianHeightsExistsPred68, v0, v1, sumDef, Height.logHeight₁_eq_logHeight]
    split_ifs with h0
    · rw [h0, div_zero, logHeight_swap]; rfl
    · rfl
  obtain ⟨g, g₁, -, g₃⟩ := val_fld_1812 de hde K f u
  have comm : ∀ x, IsAbsExistsPred156 g (ArtinGaloisNs1088.matrix_linear_eq_lem_120 u x) = ArtinGaloisNs1088.matrix_linear_eq_lem_120 u (IsAbsExistsPred156 f x) := fun x => by
    obtain ⟨c, hc, h⟩ := ArtinGaloisNs1088.artin_galois_ne_zero_lem_280 (ArtinGaloisNs1088.abelian_heights_ne_zero_of_matrix_lem u (ArtinGaloisNs1088.abelian_heights_ne_zero_lem_360 x))
    rw [IsAbsExistsPred156, IsAbsExistsPred156, ArtinGaloisNs1088.abelian_heights_eq_lem_858 u ((M.coeff_eq_lem_802 K de f).2.2.2.2.2.2.2.1 _ (ArtinGaloisNs1088.abelian_heights_ne_zero_lem_360 x)), ArtinGaloisNs1088.matrix_linear_eq_lem_120, h,
      (M.coeff_eq_lem_802 K de g).2.2.2.2.2.2.2.2, ArtinGaloisNs1088.abelian_heights_exists_lem_40 (pow_ne_zero _ hc), (g₃ _).1]
  set H := (T ∪ T.image (IsAbsExistsPred156 f)).eraseNone.filter fun z => J ≤ logHeight₁ (sumDef p q r z) with hH
  set AbelianHeightsNs314 := insert none (H.image some) with h_step_hyp_16512
  have low : ∀ y ∈ T ∪ T.image (IsAbsExistsPred156 f), y ∉ AbelianHeightsNs314 → logHeight (mvpolyPolyMatrixDef_112 (ArtinGaloisNs1088.matrix_linear_eq_lem_120 u y)) ≤ J := fun y hy hn => by
    cases y with
    | none => exact absurd (mem_insert_self _ _) hn
    | some z =>
      rw [hu]
      exact (not_le.1 fun h => hn (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.2 ⟨mem_eraseNone.2 hy, h⟩)))).le
  have a₀ : (T.filter fun x => x ∉ AbelianHeightsNs314 ∧ IsAbsExistsPred156 f x ∉ AbelianHeightsNs314).card ≤ 2 * de := by
    by_contra hc
    have := submoduleDef_200 g ((T.filter fun x => x ∉ AbelianHeightsNs314 ∧ IsAbsExistsPred156 f x ∉ AbelianHeightsNs314).image (ArtinGaloisNs1088.matrix_linear_eq_lem_120 u)) J
      (by rw [card_image_of_injective _ (ArtinGaloisNs1088.inj_eq_lem_198 u)]; omega) matrix_eq_zero_lem_168 fun y hy => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        obtain ⟨h₁, h₂, h₃⟩ := mem_filter.1 hx
        rw [comm]
        exact ⟨low _ (mem_union_left _ h₁) h₂, low _ (mem_union_right _ (mem_image_of_mem _ h₁)) h₃⟩
    have k := ciInf_le (f := fun u : GL (Fin 2) K => logHeightMvpolyPolyDef de (mvpolyPolyMvpolyDef_282 u f.F f.G))
      ⟨0, by rintro _ ⟨u, rfl⟩; exact logHeight_nonneg _⟩ u
    rw [matrix_linear_le_lem_4] at g₁
    rw [size] at hs
    linarith
  have a₁ : T ⊆ (T.filter fun x => x ∉ AbelianHeightsNs314 ∧ IsAbsExistsPred156 f x ∉ AbelianHeightsNs314) ∪
      (AbelianHeightsNs314 ∪ AbelianHeightsNs314.biUnion fun y => T.filter fun x => IsAbsExistsPred156 f x = y) := fun x hx => by
    by_cases h₁ : x ∈ AbelianHeightsNs314
    · exact mem_union_right _ (mem_union_left _ h₁)
    · by_cases h₂ : IsAbsExistsPred156 f x ∈ AbelianHeightsNs314
      · exact mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨_, h₂, mem_filter.2 ⟨hx, rfl⟩⟩))
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h₁, h₂⟩)
  have artinGaloisDef_92 : AbelianHeightsNs314.card ≤ H.card + 1 := (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
  have a₂ := (card_biUnion_le_card_mul AbelianHeightsNs314 _ de fun y _ => M.combinatorics_graph_eq_lem_428 K de f y (T.filter fun x => IsAbsExistsPred156 f x = y) (by omega)
    fun x hx => (mem_filter.1 hx).2).trans (Nat.mul_le_mul_right _ artinGaloisDef_92)
  have a₃ := (card_le_card a₁).trans ((card_union_le _ _).trans (Nat.add_le_add a₀ (card_union_le _ _)))
  rw [mul_add, mul_one]
  omega

private theorem abelian_heights_le_of_abs_lem {e q κ C s d R E m h : ℝ} (he : 4 ≤ e) (hq : e ^ 2 ≤ 4 * q) (hκ : 0 < κ) (hC : 1 ≤ C)
    (hs : 0 ≤ s) (hd : 1 ≤ d) (matrix_linear_eq_zero_lem_1192 : 832 * κ * C ≤ e) (h₁ : q * (s / (2 * κ)) ≤ m)
    (h₂ : h ≤ 2 * e ^ 2 * (2 * e * (2 * C * s)) + R * d) (h₃ : m / d ≤ 13 / (2 * e ^ 2) * (h / d) + E) :
    s ≤ |R| * d + E * d := by
  have d0 : 0 < d := by linarith
  have a : m ≤ 13 / (2 * e ^ 2) * h + E * d := by
    have := mul_le_mul_of_nonneg_right h₃ d0.le
    rwa [div_mul_cancel₀ _ d0.ne', add_mul, mul_assoc, div_mul_cancel₀ _ d0.ne'] at this
  have b : 13 / (2 * e ^ 2) * h ≤ 52 * e * C * s + |R| * d :=
    calc _ ≤ 13 / (2 * e ^ 2) * (2 * e ^ 2 * (2 * e * (2 * C * s)) + |R| * d) := by
          gcongr; exact h₂.trans (by gcongr; exact le_abs_self R)
      _ = 52 * e * C * s + 13 / (2 * e ^ 2) * (|R| * d) := by field_simp; ring
      _ ≤ _ := add_le_add_right (mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by nlinarith))) _
  have c : 104 * e * C * s ≤ q * (s / (2 * κ)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hq hs, mul_le_mul_of_nonneg_right matrix_linear_eq_zero_lem_1192 (by positivity : 0 ≤ e * s)]
  have : s ≤ 52 * e * C * s := le_mul_of_one_le_left hs (by nlinarith)
  linarith

theorem choice {r : ℕ} (Θ : MvPolynomial (Fin r ⊕ Fin r) ℤ) (hΘ : Θ ≠ 0) : ∃ t : ℕ,
    ∀ (K : Type) [Field K] [NumberField K] (X : Finset K) (J : ℝ),
      (∀ a b c : K, a ≠ b → a ≠ c → b ≠ c → t < (X.filter fun z => J ≤ logHeight₁ (sumDef a b c z)).card) →
      ∃ y : Fin r ⊕ Fin r → K, Function.Injective y ∧ MvPolynomial.aeval y Θ ≠ 0 ∧ (∀ a, y a ∈ X) ∧
        (r / 2 : ℕ) * J ≤ logHeight (prodDef_44 y) := by
  obtain ⟨witt_fld, e'⟩ : ∃ witt_fld, witt_fld = Θ * ∏ p ∈ univ.offDiag, (MvPolynomial.X p.1 - MvPolynomial.X p.2) := ⟨_, rfl⟩
  have h_ne_zero_hyp_1552 : witt_fld ≠ 0 := e' ▸ mul_ne_zero hΘ (prod_ne_zero_iff.2 fun p hp =>
    sub_ne_zero.2 fun h => (mem_offDiag.1 hp).2.2 (MvPolynomial.X_injective h))
  obtain ⟨ε⟩ : Nonempty ((Fin (r / 2) × Fin 2) ⊕ Fin (r % 2) ≃ Fin r) :=
    ⟨Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)⟩
  refine ⟨witt_fld.totalDegree, fun K _ _ X J hH => ?_⟩
  let P := witt_fld.map (algebraMap ℤ K)
  have coeffDef_30 : P.totalDegree ≤ witt_fld.totalDegree := Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  have good : ∀ y, MvPolynomial.eval y P ≠ 0 → Function.Injective y ∧ MvPolynomial.aeval y Θ ≠ 0 := fun y hy => by
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, e', map_mul, map_prod] at hy
    refine ⟨fun a b h => ?_, left_ne_zero_of_mul hy⟩
    by_contra hn
    exact prod_ne_zero_iff.1 (right_ne_zero_of_mul hy) (a, b) (mem_offDiag.2 ⟨mem_univ _, mem_univ _, hn⟩) (by simp [h])
  obtain ⟨y₀, h₀⟩ : ∃ y, MvPolynomial.eval y P ≠ 0 := by
    by_contra hn
    push Not at hn
    exact h_ne_zero_hyp_1552 (MvPolynomial.map_injective _ (algebraMap ℤ K).injective_int
      ((MvPolynomial.funext fun y => by rw [map_zero]; exact hn y).trans (map_zero _).symm))
  obtain ⟨y₁, h₁, -, k₁⟩ := move P (fun _ => X) univ (fun _ _ => coeffDef_30.trans_lt
    ((hH 0 1 2 (by norm_num) (by norm_num) (by norm_num)).trans_le (card_filter_le _ _))) y₀ h₀
  have inj := (good y₁ h₁).1
  let k : Fin (r / 2) → Fin r ⊕ Fin r := fun j => .inl (ε (.inl (j, 0)))
  have matrix_linear_eq_lem_7212 : Function.Injective k := fun a b h => by simpa [k] using h
  let H : Fin (r / 2) → Finset K := fun j => X.filter fun z => J ≤
    logHeight₁ (sumDef (y₁ (.inr (ε (.inl (j, 0))))) (y₁ (.inl (ε (.inl (j, 1))))) (y₁ (.inr (ε (.inl (j, 1))))) z)
  obtain ⟨y, h₂, k₂, k₃⟩ := move P (Function.extend k H fun _ => ∅) (univ.image k) (fun a ha => by
    obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    rw [matrix_linear_eq_lem_7212.extend_apply]
    exact coeffDef_30.trans_lt (hH _ _ _ (inj.ne (by simp)) (inj.ne (by simp)) (inj.ne (by simp)))) y₁ h₁
  have k₄ : ∀ j, y (k j) ∈ H j := fun j => by
    have := k₃ _ (mem_image_of_mem k (mem_univ j))
    rwa [matrix_linear_eq_lem_7212.extend_apply] at this
  refine ⟨y, (good y h₂).1, (good y h₂).2, fun a => ?_, le_trans ?_ (log_height_sum_le_of_inj_lem ε y (good y h₂).1)⟩
  · by_cases h : a ∈ univ.image k
    · obtain ⟨j, -, rfl⟩ := mem_image.1 h
      exact (mem_filter.1 (k₄ j)).1
    · rw [k₂ a h]; exact k₁ a (mem_univ _)
  · refine le_trans (le_of_eq (by simp)) (sum_le_sum (f := fun _ => J) fun j _ => ?_)
    rw [k₂ (.inr _) (by simp [k]), k₂ (.inr _) (by simp [k]), k₂ (.inl (ε (.inl (j, 1)))) (by simp [k])]
    exact (mem_filter.1 (k₄ j)).2

theorem small (abelian_heights_eq_lem_2914 : LinearRecurrenceNs110) {K : Type} [Field K] [NumberField K] {de : ℕ} (hde : 2 ≤ de) (f : AbelianHeightsNs180 K de)
    (T : Finset (Option K)) {a : ℝ} (h : ∀ x ∈ T, de * logHeightDef_4 f x ≤ a) :
    ∀ z ∈ (T ∪ T.image (IsAbsExistsPred156 f)).eraseNone, core_arithmetic_eq_lem_15176 f ![z, 1] ≤ a := by
  obtain ⟨C, -, abelian_heights_eq_lem_2914⟩ := abelian_heights_eq_lem_2914 de hde
  intro z hz
  rw [show ![z, 1] = mvpolyPolyMatrixDef_112 (some z) from rfl]
  rcases mem_union.1 (mem_eraseNone.1 hz) with h' | h'
  · exact (le_mul_of_one_le_left (abelian_heights_eq_lem_2914 K f _ (ArtinGaloisNs1088.abelian_heights_ne_zero_lem_360 (some z))).2.1 (by exact_mod_cast (by omega : 1 ≤ de))).trans
      (h (some z) h')
  · obtain ⟨x, hx, h'⟩ := mem_image.1 h'
    rw [← h', IsAbsExistsPred156, (abelian_heights_eq_lem_2914 K f _ ((M.coeff_eq_lem_802 K de f).2.2.2.2.2.2.2.1 _ (ArtinGaloisNs1088.abelian_heights_ne_zero_lem_360 x))).2.2.2.2.2,
      (abelian_heights_eq_lem_2914 K f _ (ArtinGaloisNs1088.abelian_heights_ne_zero_lem_360 x)).2.2.2.1]
    exact h x hx

private theorem abelian_heights_le_lem {s A R C d L : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hC : 0 ≤ C) (hd : 0 ≤ d) (hL : 0 ≤ L)
    (h : s ≤ A * d ∨ s ≤ R * d + C * (1 + L) * d) : s ≤ (A + R + C) * d * (1 + L) := by
  have a := mul_nonneg hA hd
  have b := mul_nonneg hR hd
  have c := mul_nonneg hC hd
  rcases h with h | h <;> nlinarith [mul_nonneg a hL, mul_nonneg b hL, mul_nonneg c hL]

theorem matrix_linear_mem_of_mvpoly_poly_lem_134 (de : ℕ) : IsAbelianHeightsLePred16 de := by
  intro hde hT
  have t := core_arithmetic_prop_lem_3606
  have abelian_heights_eq_lem_2914 := t.abelian_heights_eq_lem_2914 t.m0 (t.log_sum_prod_exists_lem core_arithmetic_prop_lem_616.combinatoricsGraphDef_634 t.m0)
  have val_fld_1812 := t.val_fld_1812 t.m0 abelian_heights_eq_lem_2914
  obtain ⟨C, hC, sup⟩ := t.val_fld_5732 t.m0 abelian_heights_eq_lem_2914 t.val_fld_5106 (t.val_fld_2816 t.m0) t.val_fld_4224 (t.val_fld_4850 t.m0 t.m1 abelian_heights_eq_lem_2914) de hde
  have D2 : (2 : ℝ) ≤ de := by exact_mod_cast hde
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (2 * de + 2) * (de + 1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (2 * de + 2) ^ 2 := ⟨_, rfl⟩
  have h_ne_zero_hyp_520 : 0 < κ := by rw [hκ]; positivity
  have PolynomialRingsNs498 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (832 * κ * C + 4) (show (1 : ℝ) < de by linarith)
  have h_mem_hyp_2270 : 0 < 832 * κ * C := by positivity
  rw [← Nat.cast_pow] at hi
  have matrix_linear_eq_lem_662 : 4 ≤ de ^ i := by exact_mod_cast (by linarith : (4 : ℝ) ≤ (de ^ i : ℕ))
  have core_arithmetic_le_lem_4728 : 1 ≤ i := Nat.pos_of_ne_zero fun h => by rw [h, pow_zero] at matrix_linear_eq_lem_662; omega
  have polynomial_rings_eq_lem_4394 := fun (K : Type) [Field K] [NumberField K] (f : AbelianHeightsNs180 K de) U h => (sup K f U h).1 i core_arithmetic_le_lem_4728
  generalize de ^ i = e at hi matrix_linear_eq_lem_662 polynomial_rings_eq_lem_4394
  have matrix_le_lem_74 : 16 ≤ e ^ 2 := Nat.pow_le_pow_left matrix_linear_eq_lem_662 2
  have matrix_linear_le_lem_1950 : e ^ 2 ≤ 4 * (e ^ 2 / 2) := by omega
  have e0 : (0 : ℝ) < e := by linarith
  have e1 : 832 * κ * C ≤ e := by linarith
  obtain ⟨Θ, C₀, B, hΘ, hT⟩ := hT _ matrix_le_lem_74
  obtain ⟨R, hR⟩ := LogHeightFinrankSubmoduleStruct t.m1 (e ^ 2)
  obtain ⟨C', C0, hC'⟩ := combinatorics_graph_le_lem_848 C₀ B
  obtain ⟨n, hn⟩ := choice Θ hΘ
  refine ⟨(2 * de + (n + 1) * (de + 1) : ℕ), 2 * (1 + A) + |R| + C', 1 / (de * e),
    by positivity, by positivity, by positivity, fun K _ _ f₀ ⟨T₀, hB, hT₀⟩ => ?_⟩
  obtain ⟨hs, f, T, e₁, e₂, e₃, e₄⟩ := t.abelian_heights_eq_lem_1660 abelian_heights_eq_lem_2914 val_fld_1812 de hde K f₀ T₀
  rw [← e₁] at hs hT₀ ⊢
  rw [← e₃, Nat.cast_lt] at hB
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast finrank_pos
  have s0 : 0 ≤ size f := (zero_le_one.trans d1).trans hs
  have s1 : size f ≤ 2 * C * size f := le_mul_of_one_le_left s0 (by linarith only [hC])
  refine abelian_heights_le_lem (by positivity) (abs_nonneg R) C0 (Nat.cast_nonneg _) (hC' K).1 (or_iff_not_imp_left.2 fun hb => ?_)
  have combinatoricsGraphDef_120 : 2 * C * size f / finrank ℚ K * finrank ℚ K = 2 * C * size f := div_mul_cancel₀ _ (by linarith only [d1])
  obtain ⟨g, hg, polynomial_rings_eq_lem_3886⟩ := polynomial_rings_eq_lem_4394 K f (2 * C * size f / finrank ℚ K) (by
    rw [combinatoricsGraphDef_120]; exact (mul_le_mul_of_nonneg_left e₂ (by linarith only [hC])).trans (le_of_eq (by ring)))
  rw [combinatoricsGraphDef_120] at polynomial_rings_eq_lem_3886
  have matrix_linear_le_lem_2338 := small abelian_heights_eq_lem_2914 hde f T (a := size f / e) fun x hx => by
    obtain ⟨y, hy, h⟩ := e₄ x hx
    have := hT₀ y hy
    rw [← h, one_div, ← div_eq_inv_mul, le_div_iff₀' (by positivity)] at this
    rw [le_div_iff₀ e0]
    linarith only [this]
  obtain ⟨y, y₁, y₂, y₃, lo⟩ := hn K (T ∪ T.image (IsAbsExistsPred156 f)).eraseNone (size f / (2 * κ)) fun a b c matrixLinearDef_184 ac complexAnalyticDef_134 => by
    have := high val_fld_1812 hde f matrixLinearDef_184 ac complexAnalyticDef_134 T (size f / (2 * κ)) (div_nonneg s0 (by linarith only [h_ne_zero_hyp_520])) (by
      rw [← hκ, ← hA, ← mul_div_assoc, mul_comm 2 κ, mul_div_mul_left _ _ h_ne_zero_hyp_520.ne']
      linarith only [not_le.1 hb])
    exact Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left (hB.trans_le this)))
  have up := hR K g y _ hg fun a => polynomial_rings_eq_lem_3886 _ (((le_div_iff₀' e0).1 (matrix_linear_le_lem_2338 _ (y₃ a))).trans s1)
  have main := (hT K y y₁ y₂).trans (add_le_add_right (hC' K).2 _)
  rw [Nat.cast_pow] at up main
  exact abelian_heights_le_of_abs_lem (by exact_mod_cast matrix_linear_eq_lem_662) (by exact_mod_cast matrix_linear_le_lem_1950) h_ne_zero_hyp_520 hC s0 d1 e1 lo up main

end MatrixLinearNs384

end MatrixLinearNs184.AbelianHeightsNs16

theorem MatrixLinearNs184.abelian_heights_eq_lem_262 (de : ℕ) : MatrixLinearNs184.IsAbelianHeightsLePred16 de := MatrixLinearNs184.AbelianHeightsNs16.MatrixLinearNs384.matrix_linear_mem_of_mvpoly_poly_lem_134 de
