module

public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

@[expose] public section

namespace AnalyticZeroFree

open NumberField NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K]

noncomputable def infPlaceDef_32 (s : ℝ) (α : K) : InfinitePlace K → ℤ × ℤ :=
  fun w => (⌊(w.embedding α).re / s⌋, ⌊(w.embedding α).im / s⌋)

open scoped Classical in
noncomputable def IsConvexMeasureIffPred2 (N : ℕ) : Finset (InfinitePlace K → ℤ × ℤ) :=
  Fintype.piFinset fun w => if w.IsReal then Finset.Icc (-(N : ℤ)) N ×ˢ {0}
    else Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N

theorem norm_le_lem_936 {α : K} {r : ℝ} (hr : 0 ≤ r) :
    house α ≤ r ↔ ∀ φ : K →+* ℂ, ‖φ α‖ ≤ r := by
  unfold house
  rw [pi_norm_le_iff_of_nonneg hr]
  rfl

theorem abs_lt_lem_190 {s a b : ℝ} (hs : 0 < s) (h : ⌊a / s⌋ = ⌊b / s⌋) :
    |a - b| < s := by
  have h1 := Int.floor_le (a / s)
  have h2 := Int.lt_floor_add_one (a / s)
  have h3 := Int.floor_le (b / s)
  have h4 := Int.lt_floor_add_one (b / s)
  rw [h] at h1 h2
  have h5 : |a / s - b / s| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  rwa [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at h5

theorem witt_subspace_le_lem_338 {s : ℝ} (hs : 0 < s) {α β : K}
    (h : infPlaceDef_32 s α = infPlaceDef_32 s β) : house (α - β) ≤ 2 * s := by
  rw [norm_le_lem_936 (by linarith)]
  intro φ
  have hw := congrFun h (InfinitePlace.mk φ)
  simp only [infPlaceDef_32, Prod.mk.injEq] at hw
  have core_arithmetic_eq_of_has_deriv_lem_2 := abs_lt_lem_190 hs hw.1
  have core_arithmetic_eq_of_has_deriv_lem := abs_lt_lem_190 hs hw.2
  have key : ‖φ (α - β)‖ = ‖(InfinitePlace.mk φ).embedding (α - β)‖ := by
    rcases InfinitePlace.embedding_mk_eq φ with h' | h'
    · rw [h']
    · rw [h', ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj]
  rw [key, map_sub]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im]
  linarith

theorem witt_subspace_mem_lem_624 {s R : ℝ} (hs : 0 < s) {α : K} (hα : house α ≤ R) :
    infPlaceDef_32 s α ∈ IsConvexMeasureIffPred2 ⌈R / s⌉₊ := by
  classical
  have hR : 0 ≤ R := (house_nonneg α).trans hα
  have hN : R / s ≤ (⌈R / s⌉₊ : ℝ) := Nat.le_ceil _
  have hbound : ∀ t : ℝ, |t| ≤ R →
      ⌊t / s⌋ ∈ Finset.Icc (-(⌈R / s⌉₊ : ℤ)) (⌈R / s⌉₊ : ℤ) := by
    intro t ht
    rw [abs_le] at ht
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.le_floor]
      push_cast
      rw [le_div_iff₀ hs]
      nlinarith [div_mul_cancel₀ R hs.ne']
    · have h1 : (⌊t / s⌋ : ℝ) ≤ t / s := Int.floor_le _
      have h2 : t / s ≤ R / s := div_le_div_of_nonneg_right ht.2 hs.le
      exact_mod_cast h1.trans (h2.trans hN)
  simp only [IsConvexMeasureIffPred2, Fintype.mem_piFinset]
  intro w
  have hb : ‖w.embedding α‖ ≤ R := (norm_le_lem_936 hR).1 hα _
  have core_arithmetic_eq_of_has_deriv_lem_2 : |(w.embedding α).re| ≤ R := (Complex.abs_re_le_norm _).trans hb
  have core_arithmetic_eq_of_has_deriv_lem : |(w.embedding α).im| ≤ R := (Complex.abs_im_le_norm _).trans hb
  split_ifs with hw
  · rw [Finset.mem_product]
    refine ⟨hbound _ core_arithmetic_eq_of_has_deriv_lem_2, ?_⟩
    have h0 : (w.embedding α).im = 0 := by
      rw [← (isReal_iff.1 hw).coe_embedding_apply]
      exact Complex.ofReal_im _
    simp [infPlaceDef_32, h0]
  · rw [Finset.mem_product]
    exact ⟨hbound _ core_arithmetic_eq_of_has_deriv_lem_2, hbound _ core_arithmetic_eq_of_has_deriv_lem⟩

theorem finrank_card_eq_lem_34 (N : ℕ) : (IsConvexMeasureIffPred2 (K := K) N).card = (2 * N + 1) ^ Module.finrank ℚ K := by
  classical
  rw [IsConvexMeasureIffPred2, Fintype.card_piFinset]
  have hI : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [apply_ite Finset.card, Finset.card_product, hI, Finset.card_singleton, mul_one]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, ← pow_two, ← pow_mul, ← pow_add,
    ← card_add_two_mul_card_eq_rank, mul_comm 2]
  congr 2
  · rw [nrRealPlaces, Fintype.card_subtype]
  · rw [nrComplexPlaces, Fintype.card_subtype]
    simp only [← not_isReal_iff_isComplex]

end AnalyticZeroFree
