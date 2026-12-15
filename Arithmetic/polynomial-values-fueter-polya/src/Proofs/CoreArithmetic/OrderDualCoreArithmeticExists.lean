module

public import Proofs.CoreArithmetic.PlacedTensorLiouvillePolynomialRingsEq
public import Proofs.TensorLiouville.PlacedTensorLiouvilleExt
import Proofs.CoreArithmetic.CoreArithmeticNs144CoreArithmeticNs1474

@[expose] public section

open Finset

namespace PlacedTensorLiouville.OrderDual

open TensorSpectrum (Cone PlacedSiteTensor mkPlacedTensor IsSubadditiveTensorNorm IsMultiplicativeSpectrumPoint card_abs_eq_lem_2)

theorem core_arithmetic_exists_lem_1382 {M : Type*} [Mul M] [One M] {c : M → ℝ} {C : Set (M → ℝ)} (hC : Cone c C) (S T : M) {l : ℝ}
    (hl : 0 ≤ l) (p : ℕ → M → ℝ) (hp : ∀ m, p m ∈ C) (h1 : ∀ m, 1 ≤ p (m + 1) 1)
    (step : ∀ m W, l * p (m + 1) (T * W) ≤ p m (S * W)) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ W, l * f (T * W) ≤ f (S * W) := by
  have nn : ∀ m W, 0 ≤ p m W := fun m W => (hC.IsMvpolyPolyCardExistsPred10 _ (hp m) W).1
  obtain ⟨f, hf, f1, hR⟩ := hC.convexMeasureDef_2 {r | ∃ W, r = (l, T * W, 1, S * W)} (fun r => l * p 0 r.2.1) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hB : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
      rw [sum_range_succ', Pi.add_apply, Finset.sum_apply]
      have := sum_le_sum fun m (_ : m ∈ range N) => h1 m
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
      linarith [nn 0 1]
    refine ⟨_, hC.core_arithmetic_prop_lem_8 p hp (N + 1), lt_of_lt_of_le (lt_trans (by positivity) hN) hB, ?_⟩
    rintro _ ⟨W, rfl⟩
    have h_eq_hyp_126 := sum_le_sum fun m (_ : m ∈ range N) => step m W
    have h_sum_hyp_258 : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    have h_eq_hyp_6100 := mul_le_mul_of_nonneg_left h_sum_hyp_258 (mul_nonneg hl (nn 0 (T * W)))
    generalize (∑ m ∈ range (N + 1), p m) 1 = B at *
    simp only [Finset.sum_apply]
    rw [sum_range_succ', sum_range_succ, mul_add, mul_sum]
    linarith [nn N (S * W)]
  exact ⟨f, hf, f1, fun W => by simpa using hR _ ⟨W, rfl⟩⟩

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {O : TensorLiouvilleNs156}

noncomputable def ν (O : TensorLiouvilleNs156) (B : (∀ v, Y v) → ℚ) (U : PlacedSiteTensor ℚ V) : ℝ :=
  (sInf {J : ℕ | CoreArithmeticNs2010 O U.f (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin J) univ) B)} : ℕ)

variable [Inhabited V] {B : (∀ v, Y v) → ℚ}

omit [Inhabited V] in
theorem core_arithmetic_le_lem_3252 {U : PlacedSiteTensor ℚ V} {J : ℕ} (h : CoreArithmeticNs2010 O U.f (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin J) univ) B)) : ν O B U ≤ J :=
  Nat.cast_le.2 (Nat.sInf_le h)

theorem core_arithmetic_eq_lem_17818 (hB : Integral B) (h0 : B ≠ 0) (U : PlacedSiteTensor ℚ V) :
    ∃ J : ℕ, ν O B U = J ∧ CoreArithmeticNs2010 O U.f (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin J) univ) B) :=
  ⟨_, rfl, Nat.sInf_mem (s := {J : ℕ | CoreArithmeticNs2010 O U.f (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin J) univ) B)})
    ⟨_, CoreArithmeticNs2010.core_arithmetic_eq_lem_18900 ((core_arithmetic_exists_lem_546 _).tensorKronecker hB) (CoreArithmeticNs144.CoreArithmeticNs1474.card U.f h0)⟩⟩

theorem core_arithmetic_prop_lem_200 (hB : Integral B) (h0 : B ≠ 0) : IsSubadditiveTensorNorm (ν O B) where
  mono S U h := by
    obtain ⟨J, e, hU⟩ := core_arithmetic_eq_lem_17818 (O := O) hB h0 U
    exact e ▸ core_arithmetic_le_lem_3252 (hU.core_arithmetic_eq_lem_11912 ((core_arithmetic_exists_lem_546 _).tensorKronecker hB) h)
  add A _ F G := by
    obtain ⟨J, e, hF⟩ := core_arithmetic_eq_lem_17818 (O := O) hB h0 (mkPlacedTensor F)
    obtain ⟨J', e', hG⟩ := core_arithmetic_eq_lem_17818 (O := O) hB h0 (mkPlacedTensor G)
    rw [e, e', ← Nat.cast_add]
    exact core_arithmetic_le_lem_3252 (core_arithmetic_prop_lem_1092 hB h0 hF hG)
  zero A _ := le_antisymm
    ((core_arithmetic_le_lem_3252 (J := 0) (CoreArithmeticNs2010.core_arithmetic_eq_lem_18900 ((core_arithmetic_exists_lem_546 _).tensorKronecker hB) (core_arithmetic_eq_lem_5674 _).tensor_liouville_le_lem_2)).trans_eq Nat.cast_zero)
    (Nat.cast_nonneg _)

theorem core_arithmetic_prop_lem_3870 {X' : V → Type} [∀ v, Fintype (X' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ}
    {U : (∀ v, Z v) → ℚ} (hB : Integral B) (h : CoreArithmeticNs2010 O S T) (h' : CoreArithmeticNs2010 O (tensorKronecker T U) B) : CoreArithmeticNs2010 O (tensorKronecker S U) B := by
  obtain ⟨q, hq, hU⟩ := core_arithmetic_lt_lem_66 U
  have back := TensorRestricts.smul (q : ℚ)⁻¹ ((q : ℚ) • U)
  rw [inv_smul_smul₀ (by positivity)] at back
  exact ((h.tensorKronecker _ hU).trans hB (h'.core_arithmetic_eq_lem_11912 hB ((TensorRestricts.core_arithmetic_eq_lem_114 T).tensorKronecker (TensorRestricts.smul _ U)))).core_arithmetic_eq_lem_11912 hB ((TensorRestricts.core_arithmetic_eq_lem_114 S).tensorKronecker back)

def IsAbsExistsPred298 (O : TensorLiouvilleNs156) (V : Type) [Fintype V] [DecidableEq V] : Set (ℝ × PlacedSiteTensor ℚ V × ℝ × PlacedSiteTensor ℚ V) :=
  {r | ∃ S T : PlacedSiteTensor ℚ V, CoreArithmeticNs2010 O S.f T.f ∧ r = (1, S, 1, T)}

theorem core_arithmetic_le_lem_368 (hB : Integral B) (h0 : B ≠ 0) :
    ∀ r ∈ IsAbsExistsPred298 O V, ∀ U, r.1 * ν O B (r.2.1 * U) ≤ r.2.2.1 * ν O B (r.2.2.2 * U) := by
  rintro _ ⟨S, T, h, rfl⟩ U
  obtain ⟨J, e, hU⟩ := core_arithmetic_eq_lem_17818 (O := O) hB h0 (T * U)
  rw [one_mul, one_mul, e]
  exact core_arithmetic_le_lem_3252 (core_arithmetic_prop_lem_3870 ((core_arithmetic_exists_lem_546 _).tensorKronecker hB) h hU)

theorem core_arithmetic_le_lem_3242 {A A' : Type} [Fintype A] [Fintype A'] (S : (V → A) → ℚ) {T : (V → A') → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (m : ℕ) (W : PlacedSiteTensor ℚ V) :
    ν O (tensorPower (m + 1) T) (mkPlacedTensor (tensorPower (m + 1) S) * (mkPlacedTensor T * W)) ≤ ν O (tensorPower m T) (mkPlacedTensor (tensorPower m S) * (mkPlacedTensor S * W)) := by
  obtain ⟨J, e, h⟩ := core_arithmetic_eq_lem_17818 (O := O) (hT.tensorPower m) (core_arithmetic_ne_zero_lem_650 h0 m) (mkPlacedTensor (tensorPower m S) * (mkPlacedTensor S * W))
  have hint := (core_arithmetic_exists_lem_546 (A := Fin J) univ).tensorKronecker (hT.tensorPower (m + 1))
  rw [e]
  refine core_arithmetic_le_lem_3252 (((h.tensorKronecker T hT).tensor_liouville_eq_lem_550 hint ?_).core_arithmetic_eq_lem_11912 hint ?_)
  · exact (core_arithmetic_prop_lem_972 ..).1.tensor_liouville_le_lem_2.trans ((TensorRestricts.core_arithmetic_eq_lem_114 _).tensorKronecker
      (((TensorRestricts.core_arithmetic_eq_lem_114 _).tensorKronecker (core_arithmetic_eq_lem_22838 T).2.tensor_liouville_le_lem_2).trans (core_arithmetic_eq_lem_15122 T m 1).2.tensor_liouville_le_lem_2))
  · refine TensorRestricts.sub' (S := tensorKronecker (tensorPower (m + 1) S) (tensorKronecker T W.f)) (T := tensorKronecker (tensorKronecker (tensorPower m S) (tensorKronecker S W.f)) T)
      (fun _ z => ((Fin.tail z.1, z.1 0, z.2.2), z.2.1)) fun x => ?_
    simp only [tensorKronecker, tensorPower, Fin.prod_univ_succ, Fin.tail]
    ring

theorem core_arithmetic_eq_lem_21352 {A A' : Type} [Fintype A] [Fintype A'] {S : (V → A) → ℚ} {T : (V → A') → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (h : ¬CoreArithmeticNs2010 O S T) :
    ∃ φ : PlacedSiteTensor ℚ V → ℝ, IsMultiplicativeSpectrumPoint φ ∧ φ (mkPlacedTensor T) < φ (mkPlacedTensor S) ∧ ∀ S' T' : PlacedSiteTensor ℚ V, CoreArithmeticNs2010 O S'.f T'.f → φ S' ≤ φ T' := by
  obtain ⟨η, hη, h_norm_le_hyp_172⟩ : ∃ η : ℝ, 0 < η ∧ ∀ m J : ℕ, 0 < m → (J : ℝ) ≤ Real.exp (η * m) →
      ¬CoreArithmeticNs2010 O (tensorPower m S) (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin J) univ) (tensorPower m T)) := by
    by_contra! hcon
    exact h (CoreArithmeticNs2010.tensor_liouville_prop_of_exp_lem hT h0 hcon)
  have hl : 1 < Real.exp η := Real.one_lt_exp_iff.2 hη
  have hG := fun m => core_arithmetic_prop_lem_200 (O := O) (hT.tensorPower m) (core_arithmetic_ne_zero_lem_650 h0 m)
  have hC := (card_abs_eq_lem_2 (K := ℚ) (V := V)).core_arithmetic_prop_lem_2 (IsAbsExistsPred298 O V)
  obtain ⟨f, hf, f1, hR⟩ := core_arithmetic_exists_lem_1382 hC (mkPlacedTensor S) (mkPlacedTensor T) (Real.exp_pos η).le
    (fun m => (Real.exp η ^ m)⁻¹ • fun W => ν O (tensorPower m T) (mkPlacedTensor (tensorPower m S) * W))
    (fun m => hC.smul _ (hC.tr _ ⟨hG m, core_arithmetic_le_lem_368 (hT.tensorPower m) (core_arithmetic_ne_zero_lem_650 h0 m)⟩ _) _ (by positivity))
    (fun m => by
      obtain ⟨J, e, matrix_eq_zero_lem_168⟩ := core_arithmetic_eq_lem_17818 (O := O) (hT.tensorPower (m + 1)) (core_arithmetic_ne_zero_lem_650 h0 _) (mkPlacedTensor (tensorPower (m + 1) S))
      rw [Pi.smul_apply, smul_eq_mul, card_abs_eq_lem_2.one _ (hG _), e, le_inv_mul_iff₀ (by positivity), mul_one,
        ← Real.exp_nat_mul, mul_comm]
      exact le_of_not_ge fun hc => h_norm_le_hyp_172 _ J m.succ_pos hc matrix_eq_zero_lem_168)
    fun m W => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, show Real.exp η * (Real.exp η ^ (m + 1))⁻¹ = (Real.exp η ^ m)⁻¹ by rw [pow_succ]; field_simp]
      exact mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_3242 S hT h0 m W) (by positivity)
  obtain ⟨φ, hφ, H⟩ := IsSubadditiveTensorNorm.coreArithmeticDef_62 hf.1 f1 (insert (Real.exp η, mkPlacedTensor T, 1, mkPlacedTensor S) (IsAbsExistsPred298 O V)) (by
    rintro r (rfl | hr) W
    exacts [by simpa using hR W, hf.2 r hr W])
  refine ⟨φ, hφ, ?_, fun S' T' h' => by simpa using H _ (.inr ⟨S', T', h', rfl⟩)⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 h0
  have h1 := hφ.matrix_linear_le_lem_14 T t ht
  have h2 : Real.exp η * φ (mkPlacedTensor T) ≤ 1 * φ (mkPlacedTensor S) := H _ (.inl rfl)
  nlinarith

theorem core_arithmetic_eq_lem_24816 {φ : PlacedSiteTensor ℚ V → ℝ} (hφ : IsMultiplicativeSpectrumPoint φ) (absDef_164 : ∀ S T : PlacedSiteTensor ℚ V, CoreArithmeticNs2010 O S.f T.f → φ S ≤ φ T) :
    ∃ F : LogPlacedTensorCost V, F.TensorLiouvilleNs16 O ∧ ∀ x : CoreArithmeticNs444 V, F.val x = Real.log (φ (mkPlacedTensor (push x.y x.T))) := by
  obtain ⟨F, hF⟩ := LogPlacedTensorCost.log_eq_lem_30 hφ
  refine ⟨F, fun {V'} _ _ _ _ _ _ S T y _ _ hS _ h => ?_, hF⟩
  rcases isEmpty_or_nonempty V' with hV | hV
  · rw [F.matrix_linear_prop_lem_2592 S y fun v => isEmptyElim v, F.matrix_linear_prop_lem_2592 T y fun v => isEmptyElim v]
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (core_arithmetic_ne_zero_lem_100 hS y)
  rw [hF, hF]
  exact Real.log_le_log (one_pos.trans_le (hφ.matrix_linear_le_lem_14 _ t ht)) (absDef_164 _ _ (h.push y))

theorem core_arithmetic_prop_lem_1946 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : LogPlacedTensorCost V, F.TensorLiouvilleNs16 O → F.val (core_arithmetic_eq_lem_4396 S id) ≤ F.val (core_arithmetic_eq_lem_4396 T id)) : CoreArithmeticNs2010 O S T := by
  by_contra hcon
  have h_deriv_hyp_28 := core_arithmetic_ne_zero_lem_100 h0 (id : V → V)
  obtain ⟨φ, hφ, hlt, absDef_164⟩ := core_arithmetic_eq_lem_21352 (O := O) (S := push id S) (hT.push id) h_deriv_hyp_28 fun H =>
    hcon ((H.tensor_liouville_eq_lem_550 hT (CoreArithmeticNs144.core_arithmetic_ne_zero_lem_568 T)).core_arithmetic_eq_lem_11912 hT (CoreArithmeticNs144.abs_eq_lem_184 S))
  obtain ⟨F, hF, zmodDef_48⟩ := core_arithmetic_eq_lem_24816 hφ absDef_164
  obtain ⟨t, ht⟩ := Function.ne_iff.1 h_deriv_hyp_28
  have hle := h F hF
  rw [zmodDef_48, zmodDef_48] at hle
  exact absurd hle (not_le.2 (Real.log_lt_log (one_pos.trans_le (hφ.matrix_linear_le_lem_14 _ t ht)) hlt))

end PlacedTensorLiouville.OrderDual
