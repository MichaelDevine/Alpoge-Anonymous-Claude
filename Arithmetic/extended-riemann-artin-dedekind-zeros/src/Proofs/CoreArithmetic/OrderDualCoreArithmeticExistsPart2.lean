module

public import Proofs.CoreArithmetic.PlacedTensorLiouvillePolynomialRingsEqPart2
public import Proofs.TensorLiouville.PlacedTensorLiouvilleExtPart2
import Proofs.CoreArithmetic.CoreArithmeticNs144CoreArithmeticNs1474Part2

@[expose] public section


open Finset

namespace PlacedTensorLiouville.OrderDual

open TensorSpectrum (Cone PlacedSiteTensor mkPlacedTensor IsSubadditiveTensorNorm IsMultiplicativeSpectrumPoint card_abs_eq_lem_2)

theorem core_arithmetic_exists_lem_1382 {M : Type*} [Mul M] [One M] {c : M → ℝ} {C : Set (M → ℝ)}
    (hC : Cone c C) (S T : M) {l : ℝ}
    (hl : 0 ≤ l) (p : ℕ → M → ℝ) (hp : ∀ m, p m ∈ C) (h1 : ∀ m, 1 ≤ p (m + 1) 1)
    (step : ∀ m W, l * p (m + 1) (T * W) ≤ p m (S * W)) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ W, l * f (T * W) ≤ f (S * W) := by
  obtain ⟨f, hf, f1, hR⟩ := hC.convexMeasureDef_2 (Set.range fun W => (l, T * W, 1, S * W))
    (fun r => r.1 * p 0 r.2.1) fun ε hε => by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hpos : ∀ m U, 0 ≤ p m U := fun m U => (hC.IsMvpolyPolyCardExistsPred10 _ (hp m) U).1
      have hf1 : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
        have := sum_le_sum fun i (_ : i ∈ range N) => h1 i
        simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
        rw [Finset.sum_apply, sum_range_succ']
        linarith [hpos 0 1]
      rw [div_lt_iff₀ hε] at hN
      have prop_fld_734 : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by nlinarith
      refine ⟨_, hC.core_arithmetic_prop_lem_8 p hp _, by nlinarith, ?_⟩
      rintro _ ⟨W, rfl⟩
      have hs := sum_le_sum fun m (_ : m ∈ range (N + 1)) => step m W
      rw [← mul_sum, sum_range_succ] at hs
      simp only [Finset.sum_apply, sum_range_succ' _ N] at *
      nlinarith [mul_le_mul_of_nonneg_left prop_fld_734 (mul_nonneg hl (hpos 0 (T * W))),
        mul_nonneg hl (hpos (N + 1) (T * W))]
  exact ⟨f, hf, f1, fun W => by simpa using hR _ ⟨W, rfl⟩⟩

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {O : TensorLiouvilleNs156}

noncomputable def ν (O : TensorLiouvilleNs156) (B : (∀ v, Y v) → ℚ) (U : PlacedSiteTensor ℚ V) : ℝ :=
  (sInf {J : ℕ | CoreArithmeticNs2010 O U.f (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin J) univ) B)} : ℕ)

variable [Inhabited V] {B : (∀ v, Y v) → ℚ}

omit [Inhabited V] in
theorem core_arithmetic_le_lem_3252 {U : PlacedSiteTensor ℚ V} {J : ℕ} (h : CoreArithmeticNs2010 O U.f (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin J) univ) B)) :
    ν O B U ≤ J :=
  Nat.cast_le.mpr (Nat.sInf_le h)

theorem core_arithmetic_eq_lem_17818 (hB : Integral B) (h0 : B ≠ 0) (U : PlacedSiteTensor ℚ V) :
    ∃ J : ℕ, ν O B U = J ∧ CoreArithmeticNs2010 O U.f (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin J) univ) B) :=
  ⟨_, rfl, Nat.sInf_mem (s := {J : ℕ | CoreArithmeticNs2010 O U.f (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin J) univ) B)})
    ⟨_, CoreArithmeticNs2010.core_arithmetic_eq_lem_18900 ((core_arithmetic_exists_lem_546 _).tensorKronecker hB) (CoreArithmeticNs144.CoreArithmeticNs1474.card U.f h0)⟩⟩

theorem core_arithmetic_prop_lem_200 (hB : Integral B) (h0 : B ≠ 0) : IsSubadditiveTensorNorm (ν O B) where
  mono S T h := by
    obtain ⟨J, matrix_eq_zero_lem_168, h'⟩ := core_arithmetic_eq_lem_17818 (O := O) hB h0 T
    rw [matrix_eq_zero_lem_168]
    exact core_arithmetic_le_lem_3252 (CoreArithmeticNs2010.core_arithmetic_eq_lem_11912 ((core_arithmetic_exists_lem_546 _).tensorKronecker hB) h h')
  add X _ F G := by
    obtain ⟨J, matrix_eq_zero_lem_168, h⟩ := core_arithmetic_eq_lem_17818 (O := O) hB h0 (mkPlacedTensor F)
    obtain ⟨J', hJ', h'⟩ := core_arithmetic_eq_lem_17818 (O := O) hB h0 (mkPlacedTensor G)
    have := core_arithmetic_le_lem_3252 (U := mkPlacedTensor (F + G)) (core_arithmetic_prop_lem_1092 hB h0 h h')
    push_cast at this
    linarith
  zero X _ := le_antisymm
    (by simpa using core_arithmetic_le_lem_3252 (U := mkPlacedTensor 0) (J := 0)
          (CoreArithmeticNs2010.core_arithmetic_eq_lem_18900 ((core_arithmetic_exists_lem_546 _).tensorKronecker hB) (core_arithmetic_eq_lem_5674 _).tensor_liouville_le_lem_2))
    (by unfold ν; positivity)

theorem core_arithmetic_prop_lem_3870 {X' : V → Type} [∀ v, Fintype (X' v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, X' v) → ℚ} {U : (∀ v, Z v) → ℚ} (hB : Integral B) (h : CoreArithmeticNs2010 O S T)
    (h' : CoreArithmeticNs2010 O (tensorKronecker T U) B) : CoreArithmeticNs2010 O (tensorKronecker S U) B := by
  obtain ⟨q, hq, h_mem_hyp_3974⟩ := core_arithmetic_lt_lem_66 U
  have hU := TensorRestricts.smul (q : ℚ)⁻¹ ((q : ℚ) • U)
  rw [inv_smul_smul₀ (Nat.cast_pos.mpr hq).ne'] at hU
  exact CoreArithmeticNs2010.core_arithmetic_eq_lem_11912 hB ((TensorRestricts.core_arithmetic_eq_lem_114 S).tensorKronecker hU)
    ((h.tensorKronecker _ h_mem_hyp_3974).trans hB (CoreArithmeticNs2010.core_arithmetic_eq_lem_11912 hB ((TensorRestricts.core_arithmetic_eq_lem_114 T).tensorKronecker (TensorRestricts.smul _ U)) h'))

def IsAbsExistsPred298 (O : TensorLiouvilleNs156) (V : Type) [Fintype V] [DecidableEq V] :
    Set (ℝ × PlacedSiteTensor ℚ V × ℝ × PlacedSiteTensor ℚ V) :=
  {r | ∃ S T : PlacedSiteTensor ℚ V, CoreArithmeticNs2010 O S.f T.f ∧ r = (1, S, 1, T)}

theorem core_arithmetic_le_lem_368 (hB : Integral B) (h0 : B ≠ 0) :
    ∀ r ∈ IsAbsExistsPred298 O V, ∀ U, r.1 * ν O B (r.2.1 * U) ≤ r.2.2.1 * ν O B (r.2.2.2 * U) := by
  rintro _ ⟨S, T, h, rfl⟩ U
  obtain ⟨J, matrix_eq_zero_lem_168, h'⟩ := core_arithmetic_eq_lem_17818 (O := O) hB h0 (T * U)
  rw [one_mul, one_mul, matrix_eq_zero_lem_168]
  exact core_arithmetic_le_lem_3252 (U := S * U) (core_arithmetic_prop_lem_3870 ((core_arithmetic_exists_lem_546 _).tensorKronecker hB) h h')

theorem core_arithmetic_le_lem_3242 {A A' : Type} [Fintype A] [Fintype A'] (S : (V → A) → ℚ) {T : (V → A') → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (m : ℕ) (W : PlacedSiteTensor ℚ V) :
    ν O (tensorPower (m + 1) T) (mkPlacedTensor (tensorPower (m + 1) S) * (mkPlacedTensor T * W)) ≤
      ν O (tensorPower m T) (mkPlacedTensor (tensorPower m S) * (mkPlacedTensor S * W)) := by
  obtain ⟨J, matrix_eq_zero_lem_168, h⟩ := core_arithmetic_eq_lem_17818 (O := O) (hT.tensorPower m) (core_arithmetic_ne_zero_lem_650 h0 m) (mkPlacedTensor (tensorPower m S) * (mkPlacedTensor S * W))
  rw [matrix_eq_zero_lem_168]
  refine core_arithmetic_le_lem_3252 (CoreArithmeticNs2010.core_arithmetic_eq_lem_11912 ((core_arithmetic_exists_lem_546 _).tensorKronecker (hT.tensorPower _))
    (TensorRestricts.sub' (S := tensorKronecker (tensorPower (m + 1) S) (tensorKronecker T W.f)) (T := tensorKronecker (tensorKronecker (tensorPower m S) (tensorKronecker S W.f)) T)
      (fun v x => ((Fin.tail x.1, x.1 0, x.2.2), x.2.1)) fun x => ?_)
    (CoreArithmeticNs2010.tensor_liouville_eq_lem_550 ((core_arithmetic_exists_lem_546 _).tensorKronecker (hT.tensorPower _)) (h.tensorKronecker T hT)
      (TensorRestricts.sub' (fun v x => (x.1.1, Fin.cons x.2 x.1.2)) fun x => ?_)))
  · simp only [tensorKronecker, tensorPower, Fin.prod_univ_succ, Fin.tail]
    ring
  · dsimp [tensorKronecker, tensorPower]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring

theorem core_arithmetic_eq_lem_21352 {A A' : Type} [Fintype A] [Fintype A'] {S : (V → A) → ℚ} {T : (V → A') → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (h : ¬CoreArithmeticNs2010 O S T) :
    ∃ φ : PlacedSiteTensor ℚ V → ℝ, IsMultiplicativeSpectrumPoint φ ∧ φ (mkPlacedTensor T) < φ (mkPlacedTensor S) ∧
      ∀ S' T' : PlacedSiteTensor ℚ V, CoreArithmeticNs2010 O S'.f T'.f → φ S' ≤ φ T' := by
  have := mt (CoreArithmeticNs2010.tensor_liouville_prop_of_exp_lem hT h0) h
  push_neg at this
  obtain ⟨η, hη, hno⟩ := this
  have hC := (card_abs_eq_lem_2 (K := ℚ) (V := V)).core_arithmetic_prop_lem_2 (IsAbsExistsPred298 O V)
  have hν := fun m => And.intro (core_arithmetic_prop_lem_200 (O := O) (hT.tensorPower m) (core_arithmetic_ne_zero_lem_650 h0 m))
    (core_arithmetic_le_lem_368 (O := O) (hT.tensorPower m) (core_arithmetic_ne_zero_lem_650 h0 m))
  obtain ⟨f, hf, f1, core_arithmetic_exists_lem_630⟩ := core_arithmetic_exists_lem_1382 hC (mkPlacedTensor S) (mkPlacedTensor T) (Real.exp_pos η).le
    (fun m => Real.exp (-(η * m)) • fun W => ν O (tensorPower m T) (mkPlacedTensor (tensorPower m S) * W))
    (fun m => hC.smul _ (hC.tr _ (hν m) _) _ (Real.exp_pos _).le) (fun m => by
      obtain ⟨J, matrix_eq_zero_lem_168, val_fld_6232⟩ := core_arithmetic_eq_lem_17818 (O := O) (hT.tensorPower (m + 1)) (core_arithmetic_ne_zero_lem_650 h0 (m + 1))
        (mkPlacedTensor (tensorPower (m + 1) S))
      have hlt := lt_of_not_ge fun hle => hno (m + 1) J m.succ_pos hle val_fld_6232
      simp only [Pi.smul_apply, smul_eq_mul, hC.one _ (hν (m + 1)), matrix_eq_zero_lem_168, Real.exp_neg]
      rw [inv_mul_eq_div, one_le_div (Real.exp_pos _)]
      exact hlt.le) fun m W => by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Real.exp_add]
      rw [show η + -(η * ↑(m + 1)) = -(η * m) by push_cast; ring]
      exact mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_3242 S hT h0 m W) (Real.exp_pos _).le
  obtain ⟨φ, hφ, hR⟩ := IsSubadditiveTensorNorm.coreArithmeticDef_62 hf.1 f1 (insert (Real.exp η, mkPlacedTensor T, 1, mkPlacedTensor S) (IsAbsExistsPred298 O V)) (by
    rintro r (rfl | hr) U
    · simpa using core_arithmetic_exists_lem_630 U
    · exact hf.2 r hr U)
  obtain ⟨t, ht⟩ := Function.ne_iff.mp h0
  have h1 := hR _ (Set.mem_insert _ _)
  have h2 := hφ.matrix_linear_le_lem_14 T t ht
  refine ⟨φ, hφ, ?_, fun S' T' h => by
    simpa using hR (1, S', 1, T') (Set.mem_insert_of_mem _ ⟨S', T', h, rfl⟩)⟩
  dsimp only at h1
  nlinarith [Real.add_one_lt_exp hη.ne']

theorem core_arithmetic_eq_lem_24816 {φ : PlacedSiteTensor ℚ V → ℝ} (hφ : IsMultiplicativeSpectrumPoint φ)
    (absDef_164 : ∀ S T : PlacedSiteTensor ℚ V, CoreArithmeticNs2010 O S.f T.f → φ S ≤ φ T) :
    ∃ F : LogPlacedTensorCost V, F.TensorLiouvilleNs16 O ∧ ∀ x : CoreArithmeticNs444 V, F.val x = Real.log (φ (mkPlacedTensor (push x.y x.T))) := by
  obtain ⟨F, hF⟩ := LogPlacedTensorCost.log_eq_lem_30 hφ
  refine ⟨F, fun {W} X' Y' _ _ _ _ S T y _ _ hS0 _ h => ?_, hF⟩
  rcases isEmpty_or_nonempty W with _ | _
  · exact (F.matrix_linear_prop_lem_2592 S y isEmptyElim).trans_le (F.matrix_linear_prop_lem_2592 T y isEmptyElim).ge
  rw [hF, hF]
  obtain ⟨t, ht⟩ := Function.ne_iff.mp (core_arithmetic_ne_zero_lem_100 hS0 y)
  exact Real.log_le_log (by linarith [hφ.matrix_linear_le_lem_14 _ t ht]) (absDef_164 _ _ (h.push y))

theorem core_arithmetic_prop_lem_1946 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : LogPlacedTensorCost V, F.TensorLiouvilleNs16 O → F.val (core_arithmetic_eq_lem_4396 S id) ≤ F.val (core_arithmetic_eq_lem_4396 T id)) : CoreArithmeticNs2010 O S T := by
  by_contra hST
  obtain ⟨φ, hφ, hlt, absDef_164⟩ := core_arithmetic_eq_lem_21352 (hT.push id) (core_arithmetic_ne_zero_lem_100 h0 id) fun h' =>
    hST (CoreArithmeticNs2010.core_arithmetic_eq_lem_11912 hT (CoreArithmeticNs144.abs_eq_lem_184 S) (CoreArithmeticNs2010.tensor_liouville_eq_lem_550 hT h' (CoreArithmeticNs144.core_arithmetic_ne_zero_lem_568 T)))
  obtain ⟨F, hF, zmodDef_48⟩ := core_arithmetic_eq_lem_24816 hφ absDef_164
  have := h F hF
  rw [zmodDef_48, zmodDef_48] at this
  obtain ⟨t, ht⟩ := Function.ne_iff.mp (core_arithmetic_ne_zero_lem_100 h0 id)
  exact absurd this (not_le.mpr (Real.log_lt_log (by linarith [hφ.matrix_linear_le_lem_14 _ t ht]) hlt))

end PlacedTensorLiouville.OrderDual
