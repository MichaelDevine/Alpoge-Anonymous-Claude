module
public import Proofs.ArtinGalois.CoreArithmeticNs2554MvpolyPolyEq
public import Proofs.CoreArithmetic.CoreArithmeticNs1116CoreArithmeticEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs1116SumStruct14
public import Proofs.SchemesCurves.CoreArithmeticNs1116SchemesCurves184

@[expose] public section

namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.CoreArithmeticNs1116
open SchemesCurvesPointsNs Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties Arithmetic2.CompleteVarieties.CoreArithmeticNs1116

section Norms
variable {F : Type} [Field F] [NumberField F]

private theorem coeff_deg_norm_le_lem (hL : WittSubspaceNs188) (w : Place F) : ∀ {n : ℕ} (x : Fin n → F) (c : ℝ), 0 ≤ c →
    (∀ a, w.norm (x a) ≤ c) → w.norm (∑ a, x a) ≤ w.bound 2 ^ n * c := by
  intro n
  induction n with
  | zero =>
    intro x c hc _
    have h0 : w.norm 0 = 0 := ((hL F).1 w 0 0).2.2.2.1.2 rfl
    simpa [h0] using hc
  | succ n ih =>
    intro x c hc hx
    have h2 : 1 ≤ w.bound 2 := ((hL F).2.1 w 2 1).1
    have deriv_coeff_nat_deg_le_lem_6 : 1 ≤ w.bound 2 ^ n := one_le_pow₀ h2
    rw [Fin.sum_univ_succ]
    refine (((hL F).1 w (x 0) (∑ a : Fin n, x a.succ)).2.2.2.2).trans ?_
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left (max_le ?_ (ih _ c hc fun a => hx a.succ)) (zero_le_one.trans h2)
    exact (hx 0).trans (le_mul_of_one_le_left hc deriv_coeff_nat_deg_le_lem_6)

private theorem prod_le_lem_86 (hL : WittSubspaceNs188) (w : Place F) {m n : ℕ} (N : Fin m → Fin n → ℕ+)
    (i : Fin m) (j : Fin n) : w.bound (N i j) ≤ w.bound (∏ i, ∏ j, N i j) :=
  (prod_le_lem_92 hL w (N i) j).trans (prod_le_lem_92 hL w (fun i => ∏ j, N i j) i)

private theorem core_arithmetic_le_of_sum_lem_14 (hL : WittSubspaceNs188) (w : Place F) {n m : ℕ} (u : Fin n → F) (v : Fin m → F)
    (c : Fin n → Fin m → F) (B : ℕ+) (hc : ∀ i j, w.norm (c i j) ≤ w.bound B) (huv : ∀ i, u i = ∑ j, c i j * v j) :
    ⨆ i, w.norm (u i) ≤ w.bound (2 ^ m * B) * ⨆ j, w.norm (v j) := by
  have hS : 0 ≤ ⨆ j, w.norm (v j) := Real.iSup_nonneg fun j => ((hL F).1 w (v j) 0).2.2.1
  have hB : 0 ≤ w.bound B := zero_le_one.trans ((hL F).2.1 w B 1).1
  refine Real.iSup_le (fun i => ?_) (mul_nonneg (zero_le_one.trans ((hL F).2.1 w _ 1).1) hS)
  rw [huv i, ((hL F).2.1 w (2 ^ m) B).2.1, abs_prod_le_lem_16 hL, mul_assoc]
  refine coeff_deg_norm_le_lem hL w _ _ (mul_nonneg hB hS) fun j => ?_
  rw [((hL F).1 w _ _).1]
  exact mul_le_mul (hc i j) (le_ciSup (Finite.bddAbove_range fun j => w.norm (v j)) j) ((hL F).1 w _ 0).2.2.1 hB

private theorem log_abs_le_lem_142 (hL : WittSubspaceNs188) (w : Place F) {l S S' : ℝ} (hS : 0 ≤ S) (hS' : 0 ≤ S')
    {A B B' : ℕ+} (hA : |l + Real.log S'| ≤ Real.log (w.bound A)) (h₁ : S ≤ w.bound B * S')
    (h₂ : S' ≤ w.bound B' * S) : |l + Real.log S| ≤ Real.log (w.bound (A * B * B')) := by
  have hb : ∀ N : ℕ+, 1 ≤ w.bound N := fun N => ((hL F).2.1 w N 1).1
  have coeff_ne_zero_of_val_lem : ∀ N : ℕ+, w.bound N ≠ 0 := fun N => (one_pos.trans_le (hb N)).ne'
  rw [((hL F).2.1 w (A * B) B').2.1, ((hL F).2.1 w A B).2.1, Real.log_mul (mul_ne_zero (coeff_ne_zero_of_val_lem A) (coeff_ne_zero_of_val_lem B)) (coeff_ne_zero_of_val_lem B'),
    Real.log_mul (coeff_ne_zero_of_val_lem A) (coeff_ne_zero_of_val_lem B)]
  have h_mem_hyp_1260 := Real.log_nonneg (hb B)
  have h_log_eq_hyp_22 := Real.log_nonneg (hb B')
  rcases hS.eq_or_lt with rfl | hpos
  · have h0 : S' = 0 := le_antisymm (by simpa using h₂) hS'
    subst h0
    rw [abs_le] at hA ⊢
    constructor <;> linarith [hA.1, hA.2]
  · have h_lt_hyp_1972 : 0 < S' := by
      refine lt_of_le_of_ne hS' fun h0 => ?_
      rw [← h0, mul_zero] at h₁
      linarith
    have l₁ : Real.log S ≤ Real.log (w.bound B) + Real.log S' := by
      rw [← Real.log_mul (coeff_ne_zero_of_val_lem B) h_lt_hyp_1972.ne']
      exact Real.log_le_log hpos h₁
    have l₂ : Real.log S' ≤ Real.log (w.bound B') + Real.log S := by
      rw [← Real.log_mul (coeff_ne_zero_of_val_lem B') hpos.ne']
      exact Real.log_le_log h_lt_hyp_1972 h₂
    rw [abs_le] at hA ⊢
    constructor <;> linarith [hA.1, hA.2]

end Norms

variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k}

private theorem schemes_curves_mem_of_ideal_lem_58 {Y : V.X.IdealSheafData} {U : V.X.affineOpens} {n : ℕ}
    {h : Fin n → V.K} (hh : IsSumIffPred4 Y U h) {x : V.X} (hx : x ∈ U.1) (i : Fin n) : h i ∈ IsAbsExistsPred368 Y x := by
  classical
  refine (hh x hx (h i)).2 ⟨Pi.single i 1, fun j => ?_, by simp [Pi.single_apply]⟩
  rw [Pi.single_apply]
  split_ifs
  exacts [(localRing x).one_mem, (localRing x).zero_mem]

private theorem schemes_curves_prop_of_ideal_lem_44 {Y : V.X.IdealSheafData} {x : V.X} {f : V.K} (hf : f ∈ IsAbsExistsPred368 Y x) :
    PolynomialRingsNs314 x f := by
  obtain ⟨U, hx, a, -, rfl⟩ := hf
  exact ⟨_, rfl⟩

private theorem abelian_heights_exists_of_prime_spectrum_lem_2 {Y : V.X.IdealSheafData} {U U' : V.X.affineOpens} {n m : ℕ} {h : Fin n → V.K}
    {h' : Fin m → V.K} (hh : IsSumIffPred4 Y U h) (hh' : IsSumIffPred4 Y U' h') {x : V.X} (hx : x ∈ U.1)
    (hx' : x ∈ U'.1) : ∃ C : Fin n → Fin m → V.K, (∀ i j, PolynomialRingsNs314 x (C i j)) ∧ ∀ i, h i = ∑ j, C i j * h' j := by
  choose C hC hsum using fun i => (hh' x hx' (h i)).1 (schemes_curves_mem_of_ideal_lem_58 hh hx i)
  exact ⟨C, hC, hsum⟩

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.CoreArithmeticNs1116

namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
open SchemesCurvesPointsNs Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties Arithmetic2.CompleteVarieties.CoreArithmeticNs1116 Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.CoreArithmeticNs1116

theorem core_arithmetic_exists_lem_432 : CoreArithmeticNs1116 := by
  intro hL hB _ k _ _ V Y l U n h s t hW hh ht N
  by_cases coeff_ne_zero_of_val_lem : ∃ x, x ∈ U.1
  swap
  · exact ⟨1, fun F _ _ _ P w hP => absurd ⟨P.pt, hP⟩ coeff_ne_zero_of_val_lem⟩
  choose IsMatrixExistsPred34 IsCombinatoricsGraphLePred60 hx matrixLinearDef_1608 core_arithmetic_eq_lem_9912 hxU hhx htx h_abs_le_hyp_118 using hW
  have h_step_hyp_40776 : ∀ x, ∃ (C : Fin n → Fin (IsCombinatoricsGraphLePred60 x) → V.K) (D : Fin (IsCombinatoricsGraphLePred60 x) → Fin n → V.K), x ∈ U.1 →
      ((∀ i j, PolynomialRingsNs314 x (C i j)) ∧ ∀ i, h i = ∑ j, C i j * hx x j) ∧
      ((∀ j i, PolynomialRingsNs314 x (D j i)) ∧ ∀ j, hx x j = ∑ i, D j i * h i) := by
    intro x
    by_cases h_eq_hyp_1782 : x ∈ U.1
    · obtain ⟨C, hC⟩ := abelian_heights_exists_of_prime_spectrum_lem_2 hh (hhx x) h_eq_hyp_1782 (hxU x)
      obtain ⟨D, hD⟩ := abelian_heights_exists_of_prime_spectrum_lem_2 (hhx x) hh (hxU x) h_eq_hyp_1782
      exact ⟨C, D, fun _ => ⟨hC, hD⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' h_eq_hyp_1782⟩
  choose C D hCD using h_step_hyp_40776
  have hO : ∀ x, ∃ O : V.X.Opens, x ∈ O ∧ O ≤ (IsMatrixExistsPred34 x).1 ∧ (x ∈ U.1 → ∀ y ∈ O,
      (∀ i j, PolynomialRingsNs314 y (C x i j)) ∧ ∀ j i, PolynomialRingsNs314 y (D x j i)) := by
    intro x
    by_cases h_eq_hyp_1782 : x ∈ U.1
    · obtain ⟨O₁, h₁, h_step_hyp_29690⟩ := schemes_curves_mem_lem_58 (fun p : Fin n × Fin (IsCombinatoricsGraphLePred60 x) => C x p.1 p.2)
        fun p => (hCD x h_eq_hyp_1782).1.1 p.1 p.2
      obtain ⟨O₂, h₂, h_step_hyp_32062⟩ := schemes_curves_mem_lem_58 (fun p : Fin (IsCombinatoricsGraphLePred60 x) × Fin n => D x p.1 p.2)
        fun p => (hCD x h_eq_hyp_1782).2.1 p.1 p.2
      exact ⟨O₁ ⊓ O₂ ⊓ (IsMatrixExistsPred34 x).1, ⟨⟨h₁, h₂⟩, hxU x⟩, inf_le_right,
        fun _ y hy => ⟨fun i j => h_step_hyp_29690 y hy.1.1 (i, j), fun j i => h_step_hyp_32062 y hy.1.2 (j, i)⟩⟩
    · exact ⟨(IsMatrixExistsPred34 x).1, hxU x, le_rfl, fun h' => absurd h' h_eq_hyp_1782⟩
  choose O h_eq_hyp_5250 h_eq_hyp_5208 h_step_hyp_15356 using hO
  obtain ⟨m, xa, g, c, hxa, hreg, hsum, deriv_coeff_nat_deg_le_lem_6⟩ := schemes_curves_mem_of_sum_lem_2 U O coeff_ne_zero_of_val_lem fun x _ => h_eq_hyp_5250 x
  obtain ⟨M, hM⟩ := SumStruct14 hL hB ht g c (fun a y hy => (hreg a y hy).1)
    (fun a y hy => (hreg a y hy).2.1) hsum N
  have abs_exists_lem_108 : ∀ (a : Fin m) (f : V.K), (∀ y ∈ U.1, y ∈ O (xa a) → PolynomialRingsNs314 y f) → ∃ N' : ℕ+,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F) (w : Place F), P.pt ∈ U.1 →
        PolynomialRingsNs314 P.pt f → (∀ j, w.norm (P.value_2 (t j)) ≤ w.bound N) → 1 ≤ w.bound M * w.norm (P.value_2 (g a)) →
          w.norm (P.value_2 f) ≤ w.bound N' := by
    intro a f hf
    obtain ⟨e, he⟩ := deriv_coeff_nat_deg_le_lem_6 a f hf
    exact CoreArithmeticStruct196 hL hB ht (fun y hy => (hreg a y hy).1) he N M
  have h_step_hyp_33672 : ∀ x (j : Fin (matrixLinearDef_1608 x)), ∀ y ∈ (IsMatrixExistsPred34 x).1, PolynomialRingsNs314 y (core_arithmetic_eq_lem_9912 x j) := fun x j =>
    (htx x (core_arithmetic_eq_lem_9912 x j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩)
  choose NT h_step_hyp_44056 using fun a (j : Fin (matrixLinearDef_1608 (xa a))) =>
    abs_exists_lem_108 a (core_arithmetic_eq_lem_9912 (xa a) j) fun y _ hy => h_step_hyp_33672 _ j y (h_eq_hyp_5208 _ hy)
  choose zmodDef_58 h_ne_zero_hyp_828 using fun a (i : Fin n) (j : Fin (IsCombinatoricsGraphLePred60 (xa a))) =>
    abs_exists_lem_108 a (C (xa a) i j) fun y _ hy => (h_step_hyp_15356 _ (hxa a) y hy).1 i j
  choose WittSubspaceNs386 h_eq_hyp_3928 using fun a (j : Fin (IsCombinatoricsGraphLePred60 (xa a))) (i : Fin n) =>
    abs_exists_lem_108 a (D (xa a) j i) fun y _ hy => (h_step_hyp_15356 _ (hxa a) y hy).2 j i
  choose IsZmodLePred2 h_eq_hyp_4796 using fun a => h_abs_le_hyp_118 (xa a) (∏ j, NT a j)
  refine ⟨∏ a, IsZmodLePred2 a * (2 ^ IsCombinatoricsGraphLePred60 (xa a) * ∏ i, ∏ j, zmodDef_58 a i j) * (2 ^ n * ∏ j, ∏ i, WittSubspaceNs386 a j i),
    fun F _ _ _ P w h_eq_hyp_6392 h_step_hyp_49020 h_step_hyp_29500 => ?_⟩
  obtain ⟨a, ha⟩ := hM F P w h_eq_hyp_6392 h_step_hyp_29500
  have hga : IsUnitAt P.pt (g a) := by
    refine P.schemes_curves_iff_lem_154.1 fun h0 => ?_
    rw [h0, (((hL F).1 w 0 0).2.2.2.1).2 rfl, mul_zero] at ha
    exact absurd ha (by norm_num)
  have h_eq_hyp_4406 : P.pt ∈ O (xa a) := (hreg a P.pt h_eq_hyp_6392).2.2 hga
  have hPx : P.pt ∈ (IsMatrixExistsPred34 (xa a)).1 := h_eq_hyp_5208 _ h_eq_hyp_4406
  have h_analytic_hyp_30 := h_eq_hyp_4796 a F P w hPx h_step_hyp_49020 fun j =>
    (h_step_hyp_44056 a j F P w h_eq_hyp_6392 (h_step_hyp_33672 _ j _ hPx) h_step_hyp_29500 ha).trans (prod_le_lem_92 hL w (NT a) j)
  have h_le_hyp_1434 := (h_step_hyp_15356 _ (hxa a) _ h_eq_hyp_4406).1
  have h_eq_hyp_7458 := (h_step_hyp_15356 _ (hxa a) _ h_eq_hyp_4406).2
  have h_mem_hyp_10 : ∀ i, PolynomialRingsNs314 P.pt (h i) := fun i =>
    schemes_curves_prop_of_ideal_lem_44 (schemes_curves_mem_of_ideal_lem_58 hh h_eq_hyp_6392 i)
  have h_step_hyp_4090 : ∀ j, PolynomialRingsNs314 P.pt (hx (xa a) j) := fun j =>
    schemes_curves_prop_of_ideal_lem_44 (schemes_curves_mem_of_ideal_lem_58 (hhx _) hPx j)
  have h₁ := core_arithmetic_le_of_sum_lem_14 hL w (fun i => P.value_2 (h i)) (fun j => P.value_2 (hx (xa a) j))
    (fun i j => P.value_2 (C (xa a) i j)) (∏ i, ∏ j, zmodDef_58 a i j)
    (fun i j => (h_ne_zero_hyp_828 a i j F P w h_eq_hyp_6392 (h_le_hyp_1434 i j) h_step_hyp_29500 ha).trans (prod_le_lem_86 hL w (zmodDef_58 a) i j))
    fun i => by
      rw [(hCD _ (hxa a)).1.2 i, sum_eq_lem_2572 P _ fun j => (localRing P.pt).mul_mem (h_le_hyp_1434 i j) (h_step_hyp_4090 j)]
      exact Finset.sum_congr rfl fun j _ => P.core_arithmetic_ne_zero_lem_250 (h_le_hyp_1434 i j) (h_step_hyp_4090 j)
  have h₂ := core_arithmetic_le_of_sum_lem_14 hL w (fun j => P.value_2 (hx (xa a) j)) (fun i => P.value_2 (h i))
    (fun j i => P.value_2 (D (xa a) j i)) (∏ j, ∏ i, WittSubspaceNs386 a j i)
    (fun j i => (h_eq_hyp_3928 a j i F P w h_eq_hyp_6392 (h_eq_hyp_7458 j i) h_step_hyp_29500 ha).trans (prod_le_lem_86 hL w (WittSubspaceNs386 a) j i))
    fun j => by
      rw [(hCD _ (hxa a)).2.2 j, sum_eq_lem_2572 P _ fun i => (localRing P.pt).mul_mem (h_eq_hyp_7458 j i) (h_mem_hyp_10 i)]
      exact Finset.sum_congr rfl fun i _ => P.core_arithmetic_ne_zero_lem_250 (h_eq_hyp_7458 j i) (h_mem_hyp_10 i)
  have matrix_linear_le_lem_796 : 1 ≤ w.bound (IsZmodLePred2 a * (2 ^ IsCombinatoricsGraphLePred60 (xa a) * ∏ i, ∏ j, zmodDef_58 a i j) * (2 ^ n * ∏ j, ∏ i, WittSubspaceNs386 a j i)) :=
    ((hL F).2.1 w _ 1).1
  exact (log_abs_le_lem_142 hL w (Real.iSup_nonneg fun i => ((hL F).1 w _ 0).2.2.1)
    (Real.iSup_nonneg fun j => ((hL F).1 w _ 0).2.2.1) h_analytic_hyp_30 h₁ h₂).trans
    (Real.log_le_log (one_pos.trans_le matrix_linear_le_lem_796) (prod_le_lem_92 hL w
      (fun a => IsZmodLePred2 a * (2 ^ IsCombinatoricsGraphLePred60 (xa a) * ∏ i, ∏ j, zmodDef_58 a i j) * (2 ^ n * ∏ j, ∏ i, WittSubspaceNs386 a j i)) a))

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
