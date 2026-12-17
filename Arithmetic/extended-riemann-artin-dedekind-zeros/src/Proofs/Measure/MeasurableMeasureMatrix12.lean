module
public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasurableMeasureZmod20
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureZmodPrime122
public import Proofs.Measure.MeasurableMeasureZmod42
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.MeasurableMeasureNs121
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.aux_sym_142

variable {w : aux_sym_9833.AuxNs1686}

open Classical in
theorem of_measurable_lem_4 {r m k n : ℕ} {d : ℝ → ℕ} (hdm : Measurable d) (hdn : ∀ μ, d μ ≤ n) (i : Fin (m + 1)) :
    AuxNs5949 n (aux_sym_305.aux_sym_3755 r m k d i) := by
  refine ⟨fun j => ?_, ⟨((5 * r + m : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold aux_sym_305.aux_sym_3755
    exact (measurable_from_nat (f := fun e : ℕ => if (i : ℕ) + j < e then
      ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0)).comp hdm
  · unfold aux_sym_305.aux_sym_3755
    split_ifs
    · exact_mod_cast (by omega : 5 * r - k + (m - (i : ℕ) - j) ≤ 5 * r + m)
    · exact zero_le'
  · unfold aux_sym_305.aux_sym_3755
    split_ifs with h1 h2
    · exact_mod_cast (by omega : 5 * r - k + (m - (i : ℕ) - (j + 1)) ≤ 5 * r - k + (m - (i : ℕ) - j))
    · exact absurd (by omega) h2
    · exact zero_le'
    · exact le_rfl
  · funext μ
    unfold aux_sym_305.aux_sym_3755
    rw [if_neg (by have := hdn μ; omega)]
    rfl

theorem aux_lem_17467 {r m k n : ℕ} {d : ℝ → ℕ} (hdm : Measurable d) (hdn : ∀ μ, d μ ≤ n) :
    auxDef_3059 n (aux_sym_305.aux_sym_3755 r m k d) := fun i => of_measurable_lem_4 hdm hdn i

theorem of_nnreal_lem_268 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (c : ℝ≥0) :
    AuxNs5949 n (fun j μ => a j μ / c) := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ha
  refine ⟨fun j => ?_, ⟨B / c, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [div_eq_mul_inv]
    exact (h1 j).mul_const _
  · simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hB j μ) zero_le'
  · simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (h3 j μ) zero_le'
  · funext μ
    simp [h4 j hj]

theorem aux_lem_20687 {r n : ℕ} (k : ℕ) (g : aux_sym_6503) {f : ℕ → ℕ} (aux_sym_875 : ∀ i, f i ≤ n) :
    auxDef_3059 n (aux_sym_305.aux_decl_837 r k (aux_sym_305.aux_sym_3755 r (r - k) k (finsetSumDef_115 g f))) :=
  aux_sym_305.aux_lem_27094 (aux_lem_17467 (AuxNs4769.measurable_lem_94 g f) (AuxNs4769.aux_le_lem_2136 g aux_sym_875))

def nnrealDef_54 (r k : ℕ) (g : aux_sym_6503) (f : ℕ → ℕ) : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0 :=
  fun α j μ => aux_sym_305.aux_decl_837 r k (aux_sym_305.aux_sym_3755 r (r - k) k (finsetSumDef_115 g f)) α.2 j μ / (10 * r : ℝ≥0)

theorem aux_lem_28600 {r n : ℕ} (k : ℕ) (g : aux_sym_6503) {f : ℕ → ℕ} (aux_sym_875 : ∀ i, f i ≤ n) (α : Unit × Fin (r + 1)) :
    AuxNs5949 n (nnrealDef_54 r k g f α) := by
  exact of_nnreal_lem_268 (aux_lem_20687 k g aux_sym_875 α.2) (10 * r : ℝ≥0)

theorem aux_le_lem_3516 {r k : ℕ} (hr : 1 ≤ r) (hk : k ≤ r) (g : aux_sym_6503) (f : ℕ → ℕ) (α : Unit × Fin (r + 1)) (j : ℕ)
    (μ : ℝ) : nnrealDef_54 r k g f α j μ ≤ 1 := by
  have h_step_42554 : (0 : ℝ≥0) < 10 * r := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  have h_step_13890 : ∀ i j μ, aux_sym_305.aux_sym_3755 r (r - k) k (finsetSumDef_115 g f) i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
    intro i j μ
    unfold aux_sym_305.aux_sym_3755
    split_ifs
    · exact_mod_cast (by omega : 5 * r - k + (r - k - (i : ℕ) - j) ≤ 6 * r)
    · exact zero_le'
  have aux_sym_7039 : aux_sym_305.aux_decl_837 r k (aux_sym_305.aux_sym_3755 r (r - k) k (finsetSumDef_115 g f)) α.2 j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
    unfold aux_sym_305.aux_decl_837
    split_ifs
    · exact h_step_13890 _ _ _
    · exact zero_le'
  unfold nnrealDef_54
  rw [div_le_one h_step_42554]
  exact aux_sym_7039.trans (by exact_mod_cast (by omega : 6 * r ≤ 10 * r))

theorem aux_lem_13684 (r k : ℕ) (g : aux_sym_6503) (f : ℕ → ℕ) (α : Unit × Fin (r + 1)) : g.AuxNs4445 (nnrealDef_54 r k g f α) := by
  constructor
  · intro m i hi μ hμ μ' hμ'
    unfold nnrealDef_54 aux_sym_305.aux_decl_837 aux_sym_305.aux_sym_3755
    rw [aux_sym_10207.MeasureZmodNs45.aux_eq_lem_10246 g f hi hμ, aux_sym_10207.MeasureZmodNs45.aux_eq_lem_10246 g f hi hμ']
  · intro m μ hμ
    unfold nnrealDef_54 aux_sym_305.aux_decl_837 aux_sym_305.aux_sym_3755
    rw [aux_sym_10207.MeasureZmodNs45.aux_eq_zero_lem_1510 g f hμ]
    simp

theorem nnreal_of_zmod_lem_2 {r k n : ℕ} (hr : 1 ≤ r) (hk : k ≤ r) (g : aux_sym_6503) {f : ℕ → ℕ} (aux_sym_875 : ∀ i, f i ≤ n)
    (P : Nat.Primes) {E : aux_sym_1797 → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) :
    (10 * r : ℝ≥0) • aux_sym_86.aux_sym_8110 (w := w) P n (fun φ l => nnrealDef_54 r k g f (φ, l)) E (some 0) =
      zmodDef_54 (w := w) n (aux_sym_305.aux_decl_837 r k (aux_sym_305.aux_sym_3755 r (r - k) k (finsetSumDef_115 g f))) P E := by
  have h_step_42554 : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  unfold aux_sym_86.aux_sym_8110 zmodDef_54
  split_ifs with h7
  · have aux_sym_903 : ∀ u : Unit → (w.core P).W'.M.F, aux_sym_4518 Finset.univ u = u () := by
      intro u
      unfold aux_sym_4518
      rw [Finset.univ_unique, Finset.toList_singleton]
      simp [aux_sym_10020.aux_sym_4274]
    rw [aux_sym_903]
    show (10 * r : ℝ≥0) • zmodDef_34 (w.sys P h7) n (fun l : Fin (r + 1) => nnrealDef_54 r k g f ((), l))
      (fun o l => E o ((), l)) 0 = _
    unfold zmodDef_34
    have h_step_19844 : (fun ω => aux_sym_8814 (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) (fun l : Fin (r + 1) => E ω ((), l))) =
        fun ω l => E ω ((), l) := by
      funext ω
      rw [Int.cast_zero]
      unfold aux_sym_8814
      rw [aux_sym_10207.AuxNs829.aux_eq_lem_9915, Matrix.one_mulVec]
    rw [h_step_19844]
    let e : (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := fun z l => z ((), l), invFun := fun z x => z x.2,
        left_inv := fun z => funext fun x => by cases x; rfl, right_inv := fun z => rfl }
    have hF : AuxNs2909 fun ω l => E ω ((), l) := aux_sym_1069.aux_lem_17925 hE e
    rw [← aux_sym_9833.Cone.eq_of_nnreal_lem_142 (S := w.sys P h7) (hA := fun l => aux_lem_28600 k g aux_sym_875 ((), l))
      (t := (10 * r : ℝ≥0)) (hF := hF)]
    congr 1
    funext l j μ
    show (10 * r : ℝ≥0) * nnrealDef_54 r k g f ((), l) j μ = _
    unfold nnrealDef_54
    exact mul_div_cancel₀ _ h_step_42554
  · simp

theorem aux_lem_11806 {r k n : ℕ} (g : aux_sym_6503) {f : ℕ → ℕ} (aux_sym_875 : ∀ i, f i ≤ n) (P : Nat.Primes) :
    Eqv (zmodDef_54 (w := w) n (aux_sym_305.aux_decl_837 r k (aux_sym_305.aux_sym_3755 r (r - k) k (finsetSumDef_115 g f))) P) := by
  intro γ E hE
  by_cases h : 7 ≤ (P : ℕ)
  · simp only [zmodDef_54, dif_pos h]
    exact (aux_sym_9833.Cone.aux_lem_11819 (w.sys P h) (aux_lem_20687 k g aux_sym_875)).eqv γ _ (AuxNs4769.of_zmod_lem_126 hE)
  · simp only [zmodDef_54, dif_neg h]
    first
    | exact aux_sym_9332 γ
    | simp

theorem aux_lem_10314 (g : aux_sym_6503) {f : ℕ → ℕ} {n : ℕ} (aux_sym_875 : ∀ i, f i ≤ n) : AuxNs5949 n (nnrealFinsetIndicatorDef_6 g f) := by
  exact aux_sym_10207.MeasureZmodNs45.aux_lem_1722 g f aux_sym_875

theorem aux_le_lem_3636 (g : aux_sym_6503) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : nnrealFinsetIndicatorDef_6 g f j μ ≤ 1 := by
  rw [aux_sym_10207.MeasureZmodNs45.aux_eq_lem_14154]
  unfold aux_sym_305.aux_sym_294
  split_ifs <;> simp

end aux_sym_10207.aux_sym_142.MeasurableMeasureNs121
