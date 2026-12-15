import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart20
import Proofs.CombinatoricsGraph.CoreArithmeticNs3364CombinatoricsGraphEqPart3

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : CombinatoricsGraphNs514 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem zmod_prop_of_prime_lem_4 {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) :=
  (ZMod.isUnit_iff_coprime _ _).2 <|
    ((Nat.coprime_primes q.2 P.2).2 fun e => h (Subtype.ext e.symm)).pow_right k

theorem convex_measure_prop_of_prime_lem_40 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ)
    (R : CoreArithmeticLawsNs4 K dep τ) (q : Nat.Primes) (m : ℕ) (g : SchemesCurvesNs400)
    (hoff : IsConvexMeasureExistsPred96 (convexMeasureDef_894 g R.Z) (coreArithmeticDef_2882 (IsConvexMeasureLePred18 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z) (K.π
        / 4)) :
    CoreArithmeticNs60.IsCoreArithmeticPropPred20 K.level R.I R.matrixDef_10 g⁻¹ (10 * K.π) 1 := by
  set u : ℤ := ((q : ℕ) : ℤ) ^ m
  set L : MatrixLinearNs1586 dep → convexMeasureDef_228 :=
      fun β ω => coreArithmeticDef_2882 (IsConvexMeasureLePred18 K dep τ u) R.Z (absAbsDef_20 K dep τ β) ω
  have hπ : 0 < K.π := h.normDef_24.1
  obtain ⟨B, hB, core_arithmetic_eq_lem_7230⟩ := (CombinatoricsGraphNs514.core_arithmetic_prop_of_card_lem_42 h (g := 1) (Z' := R.Z ∘ Sum.inr)
    (convex_measure_eq_lem_3044 R.Z (absDef_426 K dep) 0 R.val_fld_160 Function.Embedding.inr)
    (fun α => (core_arithmetic_le_lem_182 h (.inr α)).2) (card_le_lem_654 h hs).2.2).1
  have h_step_hyp_7754 : IsConvexMeasureExistsPred96 L (convexMeasureDef_894 g R.matrixDef_10) (K.π / 4) :=
    convex_measure_eq_lem_7264 _ _ _ (convex_measure_eq_lem_3636 _ _ _ hoff fun β v => v (absAbsDef_20 K dep τ β))
  refine ⟨insert q B, ?_, fun P hP h_le_hyp_15198 => ?_⟩
  · have : ((insert q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le q B
    linarith
  have h_eq_hyp_1520 : P ≠ q := fun e => h_le_hyp_15198 (e ▸ Finset.mem_insert_self q B)
  obtain ⟨E₀, h_step_hyp_40588⟩ := core_arithmetic_eq_lem_7230 P hP fun h => h_le_hyp_15198 (Finset.mem_insert_of_mem h)
  obtain ⟨E, hE, hind⟩ := (CoreArithmeticNs60.core_arithmetic_prop_lem_3226 core_arithmetic_eq_lem_20226 core_arithmetic_eq_lem_12288
      CoreArithmeticNs3958.core_arithmetic_eq_lem_12862).2.2.2.2.2.2.1 _
    (R.Z ∘ Sum.inr) R.I R.I' E₀ K.π (fun α => R.prop_fld_2392 α) R.lin_indep_submodule_disjoint_exists_lem h_step_hyp_40588
  let U := (zmod_prop_of_prime_lem_4 h_eq_hyp_1520 n).unit ^ m
  let f : WittSubspaceNs122 dep → (CoreArithmeticStruct266 K dep → ℤ) → ℤ := fun β => (core_arithmetic_eq_lem_21902 hs u β).choose
  let Y : MatrixLinearNs370.CombinatoricsGraphNs104.ConvexMeasureStruct130 R.I → CoreArithmeticStruct266 K dep → ℤ :=
    fun c x => R.Z (.inl x) (extend_2 R.I c)
  let w : MatrixLinearNs1586 dep → (ZMod ((P : ℕ) ^ n))ˣ := fun α =>
    if α.2 then 1 else U ^ absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 α.1)
  let s : MatrixLinearNs370.CombinatoricsGraphNs104.ConvexMeasureStruct130 R.I → MatrixLinearNs1586 dep → ZMod ((P : ℕ) ^ n) := fun c α =>
    if α.2 then 0 else ((f α.1 (Y c) : ℤ) : ZMod ((P : ℕ) ^ n))
  let e : MatrixLinearNs370.CombinatoricsGraphNs104.ConvexMeasureStruct130 R.I →
      (MatrixLinearNs1586 dep → ZMod ((P : ℕ) ^ n)) ≃ (MatrixLinearNs1586 dep → ZMod ((P : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  obtain ⟨hU, hI⟩ := MatrixLinearNs370.Indep.wittSubspaceDef_454 hE.1 hind e
  let E₁ : MatrixLinearNs1586 dep → towerBound → ZMod ((P : ℕ) ^ n) := fun α ω =>
    e (MatrixLinearNs370.IsPrimeLePred116 R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (.inr α) ω : ℤ) : ZMod ((P : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    rintro ω hω ⟨β, _ | _⟩
    · have hY : Y (MatrixLinearNs370.IsPrimeLePred116 R.I ω) = (fun α => R.Z α ω) ∘ Sum.inl :=
        funext fun x => MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7540 (R.prop_fld_648 x) ω
      change s (MatrixLinearNs370.IsPrimeLePred116 R.I ω) (β, false) + (w (β, false) : ZMod ((P : ℕ) ^ n)) *
        E (β, false) ω = _
      simp only [s, w, L, U, coreArithmeticDef_2882, Bool.false_eq_true, ↓reduceIte, hY, hω,
        (core_arithmetic_eq_lem_21902 hs u β).choose_spec (fun α => R.Z α ω)]
      push_cast [Units.val_pow_eq_pow_val, IsUnit.unit_spec, u]
      ring
    · change s (MatrixLinearNs370.IsPrimeLePred116 R.I ω) (β, true) + (w (β, true) : ZMod ((P : ℕ) ^ n)) *
        E (β, true) ω = _
      simp [s, w, L, hω, coreArithmeticDef_2882, absAbsDef_20, IsConvexMeasureLePred18]
  have h_step_hyp_23638 : ConvexMeasureNs634 ((P : ℕ) ^ n) L E₁ K.π := by
    refine ⟨hU, le_trans (MeasureTheory.measureReal_mono fun ω hω => ?_) hE.2⟩
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have h_eq_hyp_5152 := zmod_exists_lem_62 _ (convexMeasureDef_894 g R.matrixDef_10) E₁ _ (convex_measure_eq_lem_6560 _ _ _ E₁ K.π (K.π /
      4) h_step_hyp_23638 h_step_hyp_7754)
    (fun β => (R.val_fld_160.1 (absAbsDef_20 K dep τ β)).convex_measure_eq_lem_1760 g) g⁻¹
  have h_step_hyp_16948 : convexMeasureDef_894 g⁻¹ (convexMeasureDef_894 g R.matrixDef_10) = R.matrixDef_10 := by
    funext β
    change convex_measure_eq_lem_1760 (g⁻¹ * g) (R.matrixDef_10 β) = R.matrixDef_10 β
    rw [inv_mul_cancel]
    rfl
  rw [h_step_hyp_16948] at h_eq_hyp_5152
  refine ⟨fun α => convex_measure_eq_lem_1760 g⁻¹ (E₁ α), convex_measure_eq_lem_4940 _ _ _ _ _ h_eq_hyp_5152 (by linarith), ?_⟩
  have hfix : (fun ω α => convex_measure_eq_lem_1760 g⁻¹⁻¹ (convex_measure_eq_lem_1760 g⁻¹ (E₁ α)) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change convex_measure_eq_lem_1760 (g⁻¹⁻¹ * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [inv_mul_cancel]
    rfl
  rwa [hfix]

namespace CoreArithmeticNs1506
variable {R : CoreArithmeticLawsNs4 K dep τ} {q : Nat.Primes} {m : ℕ}

private theorem log_le_lem_778 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ)
    (hg : CoreArithmeticNs1506 R q m) (l : ι) :
    τ l * K.J ≤ (m * absDef_128 K τ l : ℕ) * Real.log (q : ℕ) ∧
      (m * absDef_128 K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, hr, hlo, hhi⟩ := core_arithmetic_le_lem_4324 hs l
  have h_le_hyp_8702 : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
  have hr' : (absDef_128 K τ l : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hr
  have hQ := h.core_arithmetic_le_lem_3370 (i := 0) (j := 13) (by norm_num)
  have matrix_eq_zero_lem_168 : (K.Q : ℝ) ^ 13 * K.coreArithmeticDef_2540 = K.J := h.core_arithmetic_le_lem_3482
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
    h.core_arithmetic_eq_lem_23080 K.J (by norm_num)
  have hb' : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.coreArithmeticDef_2540 :=
    h.core_arithmetic_le_lem_2876 h.core_arithmetic_le_lem_4924.le (by norm_num)
  have hX := h.abelian_heights_le_lem_248.1
  have hL := h.core_arithmetic_lt_lem_26
  rw [Nat.cast_mul, mul_comm (m : ℝ), mul_assoc]
  have hx0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by nlinarith [hg.lo]
  constructor
  · nlinarith [mul_le_mul hlo hg.lo (by nlinarith) (by positivity), mul_le_mul_of_nonneg_left
      (h.core_arithmetic_le_lem_914 13).le h_le_hyp_8702]
  · nlinarith [mul_le_mul hr' (hg.hi.trans (by linarith : _ ≤ K.coreArithmeticDef_2540)) hx0 (by positivity)]

private theorem exp_abs_le_of_prime_lem (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ)
    (hg : CoreArithmeticNs1506 R q m) {z : ι → ℤ}
    (hz : IsExpAbsLePred10 K q (fun l => m * absDef_128 K τ l) z) (β : WittSubspaceNs122 dep) :
    |(z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℝ)| * Real.exp (absDef_426 K dep (.inr (β, true)) + K.val_fld_3760) ≤
      Real.exp (absDef_426 K dep (absAbsDef_20 K dep τ (β, false))) := by
  set r := absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)
  have hW : absDef_426 K dep (absAbsDef_20 K dep τ (β, false)) = K.val_fld_486 + r * K.coreArithmeticDef_2540 :=
    core_arithmetic_eq_lem_5420 β (core_arithmetic_le_lem_4324 hs _).2.1
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (core_arithmetic_le_lem_4324 hs _).1
  have hq : (0 : ℝ) < (q : ℕ) := Nat.cast_pos.2 q.2.pos
  have deriv_coeff_nat_deg_le_lem_6 : ((q : ℕ) : ℝ) ^ (m * r) ≤ Real.exp (r * K.coreArithmeticDef_2540) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp, Nat.cast_mul]
    have := mul_le_mul_of_nonneg_left (hg.hi.trans (sub_le_self _ h.abelian_heights_le_lem_248.1))
      (by positivity : (0 : ℝ) ≤ r)
    linarith
  rw [hW, show absDef_426 K dep (.inr (β, true)) = K.val_fld_3760 from rfl]
  calc |(z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℝ)| * Real.exp (K.val_fld_3760 + K.val_fld_3760)
      ≤ Real.exp (r * K.coreArithmeticDef_2540) * Real.exp (K.J / (K.Q : ℝ) ^ 12) *
          Real.exp (K.val_fld_3760 + K.val_fld_3760) := by gcongr; exact (hz _).trans (by gcongr)
    _ ≤ Real.exp (K.val_fld_486 + r * K.coreArithmeticDef_2540) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith [h.abelian_heights_le_lem_248.2.2.2.1]

theorem polynomial_rings_exists_lem_268 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) (hg : CoreArithmeticNs1506 R q m) :
    (∀ l, τ l * K.J ≤ (m * absDef_128 K τ l : ℕ) * Real.log (q : ℕ) ∧
        (m * absDef_128 K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧
      ∃ mv : (ι → ℤ) → SchemesCurvesNs400, mv 0 = 1 ∧
        ∀ z, IsExpAbsLePred10 K q (fun l => m * absDef_128 K τ l) z →
          IsConvexMeasureExistsPred96 (convexMeasureDef_894 (mv z) R.Z) (coreArithmeticDef_2882 (coreArithmeticDef_1618 K dep τ z) R.Z) K.π ∧
            IsConvexMeasureExistsPred96 (convexMeasureDef_894 (mv z) R.matrixDef_10) (G.matrix_linear_exists_lem dep z R.matrixDef_10) K.π := by
  refine ⟨hg.log_le_lem_778 h hs, ?_⟩
  have hsep : IsPrimeInjNePred (fun β : WittSubspaceNs122 dep => absAbsDef_20 K dep τ (β, false))
      fun β => (.inr (β, true) : CoreArithmeticStruct32 K dep) :=
    ⟨fun β β' e => (Prod.mk.inj (inj_eq_lem_442 hs e)).1,
      fun β β' e => Bool.false_ne_true (Prod.mk.inj (inj_eq_lem_442 hs e)).2⟩
  have hex : ∀ z, ∃ g : SchemesCurvesNs400, IsExpAbsLePred10 K q (fun l => m * absDef_128 K τ l) z →
      IsConvexMeasureExistsPred96 (convexMeasureDef_894 g R.Z) (coreArithmeticDef_2882 (coreArithmeticDef_1618 K dep τ z) R.Z) K.π := fun z => by
    by_cases hz : IsExpAbsLePred10 K q (fun l => m * absDef_128 K τ l) z
    · obtain ⟨g, hg'⟩ := h.combinatorics_graph_prop_of_exp_card_lem (fun β => z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) hsep hs.card_le_fld_12
        R.val_fld_160 (hg.exp_abs_le_of_prime_lem h hs hz)
      exact ⟨g, fun _ => hg'.trans (by linarith [h.normDef_24.1])⟩
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else (hex z).choose, by simp, fun z hz => ?_⟩
  have key : IsConvexMeasureExistsPred96 (convexMeasureDef_894 (if z = 0 then 1 else (hex z).choose) R.Z)
      (coreArithmeticDef_2882 (coreArithmeticDef_1618 K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      have e : coreArithmeticDef_2882 (coreArithmeticDef_1618 K dep τ 0) R.Z = R.Z := by
        funext x ω
        simp [coreArithmeticDef_2882, coreArithmeticDef_1618, coreArithmeticDef_1782]
      rw [e, show convexMeasureDef_894 1 R.Z = R.Z from rfl]
      simp [IsConvexMeasureExistsPred96, MatrixLinearNs370.card_abs_prod_le_lem, h.normDef_24.1.le]
    · exact (hex z).choose_spec hz
  refine ⟨key, ?_⟩
  have e : G.matrix_linear_exists_lem dep z R.matrixDef_10 =
      fun α ω => coreArithmeticDef_2882 (coreArithmeticDef_1618 K dep τ z) R.Z (absAbsDef_20 K dep τ α) ω := by
    funext α ω
    have e := congrFun (core_arithmetic_eq_lem_2782 hs z fun x => R.Z x ω) α
    rcases α with ⟨β, _ | _⟩ <;> simpa [G.matrix_linear_exists_lem, CoreArithmeticLawsNs4.matrixDef_10, coreArithmeticDef_2882] using e.symm
  rw [e]
  exact convex_measure_eq_lem_3636 _ _ _ key fun α v => v (absAbsDef_20 K dep τ α)

end CoreArithmeticNs1506

end ExplicitBounds.CoreArithmeticNs3364
