module
public import Proofs.Measure.MeasureGaloisNumberField307
public import Proofs.Measure.MeasureGaloisNumberField310
public import Proofs.Measure.MeasureGaloisNumberField320
public import Proofs.Measure.MeasurableMeasureGalois19
public import Proofs.Measure.MeasureGaloisNumberFieldLe353
public import Proofs.Measure.MeasureGaloisNumberFieldLe362
public import Proofs.Measure.MeasureIntegralGalois23
public import Proofs.Measure.MeasureGaloisNumberFieldLe371
public import Proofs.Measure.MeasurableMeasureIntegral106
public import Proofs.Measure.MeasureGaloisNumberField344
public import Proofs.Measure.MeasureGaloisNumberField376
public import Proofs.Measure.MeasurableMeasureGalois16
public import Proofs.Galois.GaloisNumberFieldFinrankLt3
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureIntegralExp8
public import Proofs.General.LogNnrealLe15
public import Proofs.Measure.MeasureContinuousExpLe2
public import Proofs.Measure.MeasurableMeasureIntegrable170
public import Proofs.Measure.MeasurableMeasureExp16
public import Proofs.Measure.MeasurableMeasureIntegrableLe86
public import Proofs.Measure.MeasurableMeasureIntegrableLe75

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.AuxNs38 aux_sym_9833.AuxNs4016

section complexDistDef_7
variable {κ : ℕ} {ω : AuxNs26} {g : aux_sym_6503} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA aux_sym_6470 : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
private theorem sum_le_lem_430 (h_step_51115 : AuxNs2226 κ ω g Lp m h k Y ℓ S G wd)
    (hT : ExpStruct4 g Lp m (2 ^ h) k wd r iA aux_sym_6470) (hE : integralExpFinsetDef g Lp m h ℓ wd iA aux_sym_6470)
    (h_step_5853 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (P : Nat.Primes) :
    ∑ x : σ, Cone.aux_sym_6029 (P : ℕ) (2 * m)
        (nnrealDef_15 m (2 ^ h) k wd (r (h_step_5853 x).1) (auxDef_11423 g Lp m ℓ wd)
          (auxDef_5223 hT (h_step_5853 x).1 (h_step_5853 x).2 (h_step_5853 x).1.isLt) (h_step_5853 x).1 (h_step_5853 x).2)
        ((auxDef_5223 hT (h_step_5853 x).1 (h_step_5853 x).2 (h_step_5853 x).1.isLt).nnrealFinsetIndicatorDef (iA (h_step_5853 x).1)) ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have key : ∀ x : σ, Cone.aux_sym_6029 (P : ℕ) (2 * m)
        (nnrealDef_15 m (2 ^ h) k wd (r (h_step_5853 x).1) (auxDef_11423 g Lp m ℓ wd)
          (auxDef_5223 hT (h_step_5853 x).1 (h_step_5853 x).2 (h_step_5853 x).1.isLt) (h_step_5853 x).1 (h_step_5853 x).2)
        ((auxDef_5223 hT (h_step_5853 x).1 (h_step_5853 x).2 (h_step_5853 x).1.isLt).nnrealFinsetIndicatorDef (iA (h_step_5853 x).1)) ≤
      ∑ d ∈ Finset.range (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
          ((nnrealDef_15 m (2 ^ h) k wd (r (h_step_5853 x).1) (auxDef_11423 g Lp m ℓ wd)
            (auxDef_5223 hT (h_step_5853 x).1 (h_step_5853 x).2 (h_step_5853 x).1.isLt) (h_step_5853 x).1 (h_step_5853 x).2 d μ : ℝ) -
            ((auxDef_5223 hT (h_step_5853 x).1 (h_step_5853 x).2 (h_step_5853 x).1.isLt).nnrealFinsetIndicatorDef (iA (h_step_5853 x).1) d μ : ℝ)) ^ 2 / μ := by
    intro x
    set α := (h_step_5853 x).1
    set a := (h_step_5853 x).2
    set t := auxDef_5223 hT α a α.isLt
    have hst := aux_lem_25404 (ℓ := ℓ) hT α a
    refine integral_finset_le_of_measurable_lem_2 (P : ℕ) (2 * m) (lo := g.β)
      (hi := max (2 * ((m : ℝ) ^ 2 * wd)) (g.β * Real.exp (iA α * g.η))) (C := (iA α : ℝ) + 1)
      g.fld_2271 hst.1 ?_ ?_ ?_
    · intro d
      unfold AuxStruct14.nnrealFinsetIndicatorDef
      refine Finset.measurable_sum _ fun i _ => ?_
      split_ifs
      · exact measurable_one.indicator measurableSet_Ioc
      · exact measurable_const
    · intro d μ
      constructor
      · have := aux_le_lem_421 m (2 ^ h) k wd (r α) (auxDef_11423 g Lp m ℓ wd) t α a d μ
        have h1 : ((nnrealDef_15 m (2 ^ h) k wd (r α) (auxDef_11423 g Lp m ℓ wd) t α a d μ : ℝ)) ≤ 1 := by
          exact_mod_cast this
        have : (0 : ℝ) ≤ iA α := Nat.cast_nonneg _
        linarith
      · unfold AuxStruct14.nnrealFinsetIndicatorDef
        push_cast
        calc (∑ i ∈ Finset.range (iA α), ((if d < t.aux_sym_8131 i then (g.aux_sym_2084 i).indicator 1 μ else 0 : ℝ≥0) : ℝ))
            ≤ ∑ i ∈ Finset.range (iA α), (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              split_ifs
              · by_cases hμ : μ ∈ g.aux_sym_2084 i
                · simp [Set.indicator_of_mem hμ]
                · simp [Set.indicator_of_notMem hμ]
              · simp
          _ = iA α := by simp
          _ ≤ iA α + 1 := by linarith
    · intro d μ aux_sym_8036
      rcases aux_sym_8036 with aux_sym_8036 | aux_sym_8036
      · have hb : ¬ (μ ≤ g.β ∨ 2 * ((m : ℝ) ^ 2 * wd) < μ) := fun hμ =>
          aux_sym_8036 (aux_eq_zero_lem_994 h_step_51115 hT hE α a d hμ)
        push Not at hb
        exact ⟨hb.1.le, le_max_of_le_left hb.2⟩
      · unfold AuxStruct14.nnrealFinsetIndicatorDef at aux_sym_8036
        obtain ⟨i, hi, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero aux_sym_8036
        have hi' : i < iA α := Finset.mem_range.mp hi
        split_ifs at hne' with hd
        · have hμ : μ ∈ g.aux_sym_2084 i := by
            by_contra hμ
            exact hne' (Set.indicator_of_notMem hμ _)
          obtain ⟨h1, h2⟩ := hμ
          have e1 : g.β ≤ g.β * Real.exp (i * g.η) := by
            have : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity [g.fld_2681.le])
            nlinarith [g.fld_2271]
          have e2 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (iA α * g.η) := by
            have : ((i : ℝ) + 1) ≤ iA α := by exact_mod_cast hi'
            gcongr
            · exact g.fld_2271.le
            · exact g.fld_2681.le
          exact ⟨(e1.trans h1.le), le_max_of_le_right (h2.trans e2)⟩
        · exact absurd rfl hne'
  calc _ ≤ ∑ x : σ, ∑ d ∈ Finset.range (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
          ((nnrealDef_15 m (2 ^ h) k wd (r (h_step_5853 x).1) (auxDef_11423 g Lp m ℓ wd)
            (auxDef_5223 hT (h_step_5853 x).1 (h_step_5853 x).2 (h_step_5853 x).1.isLt) (h_step_5853 x).1 (h_step_5853 x).2 d μ : ℝ) -
            ((auxDef_5223 hT (h_step_5853 x).1 (h_step_5853 x).2 (h_step_5853 x).1.isLt).nnrealFinsetIndicatorDef (iA (h_step_5853 x).1) d μ : ℝ)) ^ 2 / μ :=
        Finset.sum_le_sum fun x _ => key x
    _ = ∑ y : Fin (2 ^ h) × Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
          ((nnrealDef_15 m (2 ^ h) k wd (r y.1) (auxDef_11423 g Lp m ℓ wd)
            (auxDef_5223 hT y.1 y.2 y.1.isLt) y.1 y.2 d μ : ℝ) -
            ((auxDef_5223 hT y.1 y.2 y.1.isLt).nnrealFinsetIndicatorDef (iA y.1) d μ : ℝ)) ^ 2 / μ :=
        Fintype.sum_equiv h_step_5853 _ _ fun x => rfl
    _ = _ := Fintype.sum_prod_type _
    _ ≤ _ := integral_finset_le_lem_2 h_step_51115 hT hE

private theorem aux_le_lem_6453 (hT : ExpStruct4 g Lp m (2 ^ h) k wd r iA aux_sym_6470) (α a : Fin (2 ^ h)) :
    AuxNs5949 (2 * m) (fun i μ => (aux_decl_55 (2 ^ h) a (logFinsetSumDef_17 m k wd (r α) μ i / logDef_8 (aux_sym_6783 m))).toNNReal) ∧
      ∀ i μ, ((aux_decl_55 (2 ^ h) a (logFinsetSumDef_17 m k wd (r α) μ i / logDef_8 (aux_sym_6783 m))).toNNReal : ℝ) ≤ 1 := by
  exact ⟨aux_sym_9833.AuxNs4016.aux_lem_18960 hT α a, fun i μ => by exact_mod_cast aux_sym_9833.AuxNs4016.aux_le_lem_2188 _ _ _⟩

private theorem aux_le_lem_1086 (hm : 1 ≤ m) (α : ℕ) :
    AuxNs5949 (2 * m) (aux_sym_8013 fun ν => (aux_decl_55 (2 ^ h) α (auxDef_11423 g Lp m ℓ wd ν)).toNNReal) ∧
      ∀ i μ, (aux_sym_8013 (fun ν => (aux_decl_55 (2 ^ h) α (auxDef_11423 g Lp m ℓ wd ν)).toNNReal) i μ : ℝ) ≤ 1 := by
  exact ⟨aux_sym_9833.AuxNs4016.of_measurable_nnreal_lem_27 (by omega) (aux_sym_9833.AuxNs4016.measurable_lem_82 g Lp m (2 ^ h) α ℓ wd)
    (fun μ => aux_sym_9833.AuxNs4016.aux_le_lem_2188 _ _ _),
    fun i μ => aux_sym_9833.AuxNs4016.le_of_nnreal_lem_122 (fun μ => aux_sym_9833.AuxNs4016.aux_le_lem_2188 _ _ _) i μ⟩

private theorem nnreal_le_lem_50 (hT : ExpStruct4 g Lp m (2 ^ h) k wd r iA aux_sym_6470) (α a : Fin (2 ^ h)) :
    AuxNs5949 (2 * m) ((auxDef_5223 hT α a α.isLt).nnrealFinsetIndicatorDef Lp) ∧
      ∀ i μ, (((auxDef_5223 hT α a α.isLt).nnrealFinsetIndicatorDef Lp i μ : ℝ≥0) : ℝ) ≤ 1 := by
  exact ⟨aux_sym_9833.AuxNs4016.aux_lem_17506 hT α a, fun i μ => by exact_mod_cast aux_sym_9833.AuxNs4016.aux_le_lem_8718 _ _ _ _⟩

end complexDistDef_7

theorem card_le_lem_381 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hL : expLogDef_3 L) (hP : logDef_142 L) (hR : logSqrtDef_2 L) : ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : AuxNs1686 L) (ω : AuxNs26) (β : L ≃ₐ[ℚ] L) (g : aux_sym_6503) (Lp m h k Y : ℕ) (ℓ S G wd : ℝ) (sc : AuxStruct286)
      (iA aux_sym_6470 : ℕ → ℕ) (r : ℕ → ℝ) (hT : ExpStruct4 g Lp m (2 ^ h) k wd r iA aux_sym_6470)
      {σ : Type} [Fintype σ] [DecidableEq σ] (h_step_5853 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (q : ℕ) [NeZero q],
      w.AuxNs6346 κ ω g Lp m h k Y ℓ S G wd → integralExpFinsetDef g Lp m h ℓ wd iA aux_sym_6470 →
      sc.ω = ω → sc.n = 2 * m → sc.lo = Y → sc.Y ≤ 4 * Y → S ^ 3 ≤ sc.T → sc.τ ≤ aux_sym_358 S → sc.e ≤ ((m : ℝ) ^ 30)⁻¹ →
      AuxNs5372 κ ω m ℓ S wd (2 * m) q →
      ∀ J : ∀ x, w.AuxNs3805 sc β q
          ((auxDef_5223 hT (h_step_5853 x).1 (h_step_5853 x).2 (h_step_5853 x).1.isLt).nnrealFinsetIndicatorDef (iA (h_step_5853 x).1)),
        w.AuxNs5885 J (S ^ 3) (Fintype.card σ * m * (m * wd) * (200 * ℓ) ^ (κ + 3)) ((m : ℝ) ^ 2)⁻¹ := by
  obtain ⟨κ₁, hκ₁, H₁⟩ := aux_sym_9833.Field.AuxNs305.aux_le_lem_2135 L hR
  obtain ⟨κ₂, hκ₂, H₂⟩ := aux_sym_9833.Field.AuxNs305.aux_le_lem_7365 L hL
  obtain ⟨κ₃, h_step_27518, H₃⟩ := aux_sym_9833.Field.AuxNs305.integral_exp_le_lem_8 L hP
  refine ⟨max κ₁ (max κ₂ κ₃), le_trans hκ₁ (le_max_left _ _), ?_⟩
  intro w ω β g Lp m h k Y ℓ S G wd sc iA aux_sym_6470 r hT σ _ _ h_step_5853 q _ h_step_51115 hE hω hn hlo hY aux_sym_6639 hτ he hq J
  have h_step_9480 : κ₁ ≤ max κ₁ (max κ₂ κ₃) := le_max_left _ _
  have h_step_38926 : κ₂ ≤ max κ₁ (max κ₂ κ₃) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_step_28503 : κ₃ ≤ max κ₁ (max κ₂ κ₃) := le_trans (le_max_right _ _) (le_max_right _ _)
  set κ := max κ₁ (max κ₂ κ₃) with h_step_27772
  subst hω
  have h_step_32296 := h_step_51115.1
  have hS : (100 : ℝ) ≤ S := h_step_32296.aux_sym_2732.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_step_32296.m_ge
  have h_step_47870 : (1 : ℝ) ≤ 200 * ℓ := by linarith [h_step_32296.fld_1188]
  have h_step_45511 : 0 < wd := lt_of_lt_of_le (by positivity) (aux_sym_9833.AuxNs4016.aux_le_lem_10002 h_step_32296)
  have h_step_37854 : (0 : ℝ) < 2 ^ h := by positivity
  have h_step_51110 := aux_sym_9833.Field.AuxNs305.AuxNs4016.aux_lem_2409 (w := w) h_step_51115 hT h_step_5853 hq (fun α => aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs346.mono'
    (H₁ w sc.ω β g Lp m h k Y q ℓ S G wd (r α) (h_step_51115.mono hκ₁ h_step_9480)
      ⟨by linarith [(hT.aux_sym_1025 α α.isLt).1], (hT.aux_sym_1025 α α.isLt).2⟩ (aux_sym_9833.AuxNs4016.aux_lem_11320 h_step_32296 h_step_9480 hq))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_47870 h_step_9480) (by positivity)) le_rfl)
  have aux_sym_8976 := aux_sym_9833.Field.AuxNs305.AuxNs4016.card_lem_137 (w := w) h_step_51115 hT h_step_5853 hq (fun x => H₂ w sc.ω β g Lp m h k Y q ℓ S G wd
    (auxDef_5223 hT (h_step_5853 x).1 (h_step_5853 x).2 (h_step_5853 x).1.isLt) (h_step_51115.mono hκ₂ h_step_38926)
    (by rw [aux_eq_lem_11667 hT]; exact aux_le_lem_749 hT _ (h_step_5853 x).2.isLt) (aux_sym_9833.AuxNs4016.aux_lem_11320 h_step_32296 h_step_38926 hq))
  have hlo := aux_sym_9833.Field.AuxNs305.AuxNs4016.of_integral_exp_lem (w := w) h_step_51115 hE h_step_5853 hq h_step_27518 h_step_28503
    (fun j₁ j₂ h1 h2 h3 h4 h5 => H₃ w sc.ω β g Lp m h k Y q ℓ S G wd j₁ j₂ h1 h2 h3 h4 h5)
  have hcard : (Fintype.card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_congr h_step_5853, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_step_34073 := h_step_51115.aux_le_lem_10203 hq h_step_51115.aux_le_lem_85 σ
  have h_step_23319 : 2 * (Fintype.card σ : ℝ) ≤ S := by
    rw [hcard]
    have h1 := h_step_32296.aux_sym_4136
    have h2 : (2 : ℝ) ^ h * 2 ^ h ≤ (2 * (m : ℝ) ^ 6) * (2 * (m : ℝ) ^ 6) := mul_le_mul h1 h1 h_step_37854.le (by positivity)
    have h3 : (m : ℝ) ^ 13 ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm1 (by omega)
    have h4 : 8 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 13 := by
      have : (8 : ℝ) ≤ m := by linarith [h_step_32296.m_ge]
      calc 8 * (m : ℝ) ^ 12 ≤ m * (m : ℝ) ^ 12 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = (m : ℝ) ^ 13 := by ring
    nlinarith [h_step_32296.fld_1307]
  have h_step_16459 : 1 ≤ m := by exact_mod_cast hm1
  obtain ⟨h_step_16681, h_step_45557, h_step_29741⟩ := aux_sym_9833.AuxNs4016.aux_le_lem_163 h_step_32296
  obtain ⟨he₁, h_step_32022, h_step_35756, aux_sym_7719, hfin⟩ := aux_sym_9833.AuxNs4016.aux_le_lem_4461 h_step_32296 sc.aux_sym_1729.le he
  have h_step_49348 := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs346.of_nnreal_card_lem_2 h_step_51115.aux_sym_2732 h_step_34073.1 h_step_23319 (fun P hP _ => h_step_34073.2 P hP)
    (by
      intro i hi P _ x
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact (aux_le_lem_6453 hT (h_step_5853 x).1 (h_step_5853 x).2).1
      · exact (aux_le_lem_1086 h_step_16459 _).1
      · exact (nnreal_le_lem_50 hT (h_step_5853 x).1 (h_step_5853 x).2).1)
    (by
      intro P x i μ
      simp only [Pi.add_apply, NNReal.coe_add]
      linarith [(aux_le_lem_6453 hT (h_step_5853 x).1 (h_step_5853 x).2).2 i μ, (aux_le_lem_1086 (g := g) (Lp := Lp) (ℓ := ℓ) (wd := wd) (h := h) h_step_16459
        (2 ^ h - 1 - ((h_step_5853 x).1 : ℕ))).2 i μ, (nnreal_le_lem_50 hT (h_step_5853 x).1 (h_step_5853 x).2).2 i μ])
    (by rw [hcard] at *; linarith) (by positivity) (by positivity) (by positivity) he₁ he₁ (by rw [hcard]; exact h_step_32022)
    (by rw [hcard]; linarith) h_step_51110 hlo aux_sym_8976
  rw [hcard] at h_step_49348
  have h_step_54517 := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs346.mono' h_step_49348 h_step_45557 le_rfl
  have hA : 0 < 2 ^ h := Nat.two_pow_pos h
  have : Nonempty σ := ⟨h_step_5853.symm (⟨0, hA⟩, ⟨0, hA⟩)⟩
  intro X hX
  rw [← hn] at h_step_54517
  have hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T := by
    have h5 : 5 * S ≤ S ^ 3 := by
      have : (5 : ℝ) ≤ S ^ 2 := by nlinarith
      calc 5 * S ≤ S ^ 2 * S := mul_le_mul_of_nonneg_right this (by linarith)
        _ = S ^ 3 := by ring
    linarith
  have hST : S ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by norm_num)) aux_sym_6639
  have hap := aux_sym_9833.Field.AuxNs305.AuxNs1686.sqrt_card_of_log_lem_6 w (sc := sc) h_step_54517 J
    (fun P _ x => by rw [hn]; exact aux_lem_25404 hT (h_step_5853 x).1 (h_step_5853 x).2)
    (fun P x i μ => aux_le_lem_421 _ _ _ _ _ _ _ _ _ _ _)
    (Real.sqrt_nonneg (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2))
    (fun P _ => by
      rw [Real.sq_sqrt (by positivity), hn]
      exact sum_le_lem_430 h_step_32296 hT hE h_step_5853 P)
    (z := 2 * m * ℓ) (fun P hP => by
      rw [hn]; push_cast
      have := h_step_32296.log_fld_18 P hP
      have h_step_15217 : (0 : ℝ) ≤ 2 * m := by positivity
      calc 2 * (m : ℝ) * Real.log P ≤ 2 * m * ℓ := mul_le_mul_of_nonneg_left this h_step_15217)
    hτ (by linarith) (le_trans aux_sym_6639 sc.aux_sym_10381) h_step_29741 aux_sym_7719 hN (le_trans (aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs6363.aux_sym_5715 w h_step_51115.aux_sym_2732) hST) X hX
  rw [hcard]
  refine aux_sym_9833.Field.AuxNs305.AuxNs1686.aux_sym_49.mono w hap le_rfl le_rfl ?_
  rw [Real.sq_sqrt (by positivity), hcard]
  calc Real.sqrt _ ≤ Real.sqrt ((((m : ℝ) ^ 2)⁻¹) ^ 2 * ((2 : ℝ) ^ h) ^ 2) := Real.sqrt_le_sqrt (by linarith [hfin])
    _ = ((m : ℝ) ^ 2)⁻¹ * Real.sqrt (((2 : ℝ) ^ h) ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

end aux_sym_9833.Field.AuxNs305
