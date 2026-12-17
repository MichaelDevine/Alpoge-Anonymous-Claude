module

public import Proofs.Measure.MeasureFilterDist26
public import Proofs.Measure.MeasurableMeasureIntegrableEq43
public import Proofs.Measure.MeasurableMeasureIntegrableEq41
public import Proofs.Measure.MeasureIntegralTendsto6

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256
open scoped NNReal

variable {𝔏 : Type*} [aux_sym_7861 𝔏] {X : Type*} [MetricSpace X]

def auxDef_1821 (z : aux_sym_6440 𝔏) : Prop := z.aux_sym_181 = 0

def auxDef_9217 (z : aux_sym_6440 𝔏) : Prop := ∃ a, aux_sym_740 z a

structure AuxNs6320 (𝔏 : Type*) [aux_sym_7861 𝔏] (X : Type*) [MetricSpace X] where
  Z : Set X
  AuxStruct50 : Set X
  R : X → aux_sym_6440 𝔏 → X
  b : aux_sym_6440 𝔏 → X → ℝ
  fld_853 : AuxStruct50 ⊆ Z
  fld_336 : ∀ n ∈ AuxStruct50, ∀ z, auxDef_1821 z → R n z ∈ Z
  fld_2907 : ∀ n ∈ AuxStruct50, ∀ z, auxDef_1821 z → ∀ a, aux_sym_740 z a → R n z ∈ AuxStruct50
  aux_sym_8734 : ∀ n ∈ AuxStruct50, R n 0 = n
  dist_fld_7 : ∀ n ∈ AuxStruct50, ∀ z z', auxDef_1821 z → auxDef_1821 z' → dist (R n z) (R n z') ≤ dist z z'
  dist_fld_10 : ∀ n ∈ AuxStruct50, ∀ n' ∈ AuxStruct50, ∀ z, auxDef_1821 z → dist (R n z) (R n' z) ≤ dist n n'
  dist_fld_6 : ∀ n ∈ AuxStruct50, ∀ z, auxDef_1821 z → dist (R n z) n = aux_sym_2804 z
  fld_824 : ∀ n ∈ AuxStruct50, ∀ y z, auxDef_1821 y → auxDef_1821 z → b y n + aux_sym_6129 y z ≤ b y (R n z)
  cmp : ∀ n ∈ AuxStruct50, ∀ m ∈ Z, ∀ y, auxDef_1821 y →
    dist m (R n y) ^ 2 ≤ dist m n ^ 2 + aux_sym_2804 y ^ 2 - 2 * (b y m - b y n)
  aux_sym_2541 : ∀ m ∈ Z, ∀ m' ∈ Z, ∀ y y', auxDef_1821 y → auxDef_1821 y' →
    |(b y m - b y' m) - (b y m' - b y' m')| ≤ dist y y' * dist m m'
  aux_sym_4556 : ∀ m ∈ Z, b 0 m = 0
  aux_sym_1544 : ∀ m ∈ Z, ∀ (ξ : ℝ≥0) y, auxDef_1821 y → b (ξ • y) m = ξ * b y m
  aux_sym_766 : ∀ n ∈ AuxStruct50, ∀ y z, auxDef_1821 y → auxDef_1821 z →
    ConcaveOn ℝ (Set.Ici 0) fun s : ℝ => b y (R n (s.toNNReal • z))

namespace AuxNs6320

variable (S : AuxNs6320 𝔏 X)

def aux_sym_5421 (n : X) (y : aux_sym_6440 𝔏) (m : X) : ℝ := S.b y m - S.b y n

def aux_sym_3781 (n : X) (y z : aux_sym_6440 𝔏) : ℝ := S.aux_sym_5421 n y (S.R n z) - aux_sym_6129 y z

theorem of_nnreal_lem_359 {z : aux_sym_6440 𝔏} (hz : auxDef_1821 z) (t : ℝ≥0) : auxDef_1821 (t • z) := by
  unfold auxDef_1821 at *
  rw [aux_sym_6440.aux_sym_1080, hz, mul_zero]

theorem aux_le_lem_10636 {n : X} (hn : n ∈ S.AuxStruct50) {y z : aux_sym_6440 𝔏} (hy : auxDef_1821 y) (hz : auxDef_1821 z) :
    0 ≤ S.aux_sym_3781 n y z := by
  have := S.fld_824 n hn y z hy hz
  unfold aux_sym_3781 aux_sym_5421
  linarith

theorem aux_le_lem_713 {n : X} (hn : n ∈ S.AuxStruct50) {y z : aux_sym_6440 𝔏} (hy : auxDef_1821 y) (hz : auxDef_1821 z)
    {s t : ℝ≥0} (hst : s ≤ t) : S.aux_sym_3781 n y (s • z) ≤ S.aux_sym_3781 n y (t • z) := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun u : ℝ => S.b y (S.R n (u.toNNReal • z)) := ⟨_, rfl⟩
  have h_step_48339 : ConcaveOn ℝ (Set.Ici 0) f := hf ▸ S.aux_sym_766 n hn y z hy hz
  have hD : ∀ u : ℝ≥0, S.aux_sym_3781 n y (u • z) = f u - S.b y n - u * aux_sym_6129 y z := by
    intro u
    rw [hf]
    simp only [aux_sym_3781, aux_sym_5421, eq_of_nnreal_lem_359, Real.toNNReal_coe]
  have hpos : ∀ u : ℝ≥0, 0 ≤ f u - S.b y n - u * aux_sym_6129 y z := fun u =>
    hD u ▸ S.aux_le_lem_10636 hn hy (of_nnreal_lem_359 hz u)
  rw [hD s, hD t]
  rcases eq_or_lt_of_le hst with h | h
  · rw [h]
  have hst' : (s : ℝ) < t := h
  by_contra hlt
  push_neg at hlt
  have he0 : 0 < (f s - S.b y n - s * aux_sym_6129 y z) - (f t - S.b y n - t * aux_sym_6129 y z) := by linarith
  have hDs := hpos s
  obtain ⟨T, aux_sym_4786, h_step_23726, h_step_39840⟩ : ∃ T : ℝ, 0 ≤ T ∧ (t : ℝ) < T ∧
      ((t : ℝ) - s) * (f s - S.b y n - s * aux_sym_6129 y z) <
        (T - s) * ((f s - S.b y n - s * aux_sym_6129 y z) - (f t - S.b y n - t * aux_sym_6129 y z)) := by
    set aux_sym_9779 := f s - S.b y n - s * aux_sym_6129 y z
    set e := (f s - S.b y n - s * aux_sym_6129 y z) - (f t - S.b y n - t * aux_sym_6129 y z)
    have hX : 0 ≤ ((t : ℝ) - s) * aux_sym_9779 / e := div_nonneg (mul_nonneg (by linarith) hDs) he0.le
    have hXe : ((t : ℝ) - s) * aux_sym_9779 / e * e = ((t : ℝ) - s) * aux_sym_9779 := div_mul_cancel₀ _ he0.ne'
    have hpe : 0 < ((t : ℝ) - s) * e := mul_pos (by linarith) he0
    refine ⟨t + ((t : ℝ) - s) * aux_sym_9779 / e + 1, by positivity, by linarith, ?_⟩
    nlinarith
  have hTs : 0 < T - s := by linarith
  have aux_sym_8036 : T - s ≠ 0 := hTs.ne'
  have key := h_step_48339.2 (Set.mem_Ici.mpr (NNReal.coe_nonneg s)) (Set.mem_Ici.mpr aux_sym_4786)
    (div_nonneg (by linarith : (0 : ℝ) ≤ T - t) hTs.le)
    (div_nonneg (by linarith : (0 : ℝ) ≤ t - s) hTs.le)
    (by rw [← add_div, div_eq_one_iff_eq aux_sym_8036]; ring :
      (T - t) / (T - s) + (t - s) / (T - s) = 1)
  have hmid : (T - t) / (T - s) * (s : ℝ) + (t - s) / (T - s) * T = t := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff aux_sym_8036]
    ring
  simp only [smul_eq_mul] at key
  replace key := key.trans_eq (congrArg f hmid)
  have aux_sym_4295 : (T - t) * f s + (t - s) * f T ≤ (T - s) * f t := by
    have h1 := mul_le_mul_of_nonneg_left key hTs.le
    have h2 : (T - s) * ((T - t) / (T - s) * f s + (t - s) / (T - s) * f T) =
        (T - t) * f s + (t - s) * f T := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, mul_div_assoc']
      rw [mul_div_cancel_left₀ _ aux_sym_8036]
    linarith
  have h_step_48527 : S.b y n + T * aux_sym_6129 y z ≤ f T := by
    have := hpos T.toNNReal
    rw [Real.coe_toNNReal _ aux_sym_4786] at this
    linarith
  have h_step_16102 := mul_le_mul_of_nonneg_left h_step_48527 (by linarith : (0 : ℝ) ≤ t - s)
  nlinarith

def aux_sym_427 (aux_sym_7570 : Set (aux_sym_6440 𝔏)) (n : X) : ℕ → Set X
  | 0 => {n}
  | k + 1 => aux_sym_427 aux_sym_7570 n k ∪ {m | ∃ n' ∈ aux_sym_427 aux_sym_7570 n k, ∃ z ∈ aux_sym_7570, m = S.R n' z}

theorem aux_subset_lem_29 {aux_sym_7570 : Set (aux_sym_6440 𝔏)} (h_step_12497 : ∀ z ∈ aux_sym_7570, auxDef_1821 z ∧ auxDef_9217 z)
    {n : X} (hn : n ∈ S.AuxStruct50) (k : ℕ) : S.aux_sym_427 aux_sym_7570 n k ⊆ S.AuxStruct50 := by
  induction k with
  | zero => simpa [aux_sym_427] using hn
  | succ k ih =>
    rintro m (hm | ⟨n', hn', z, hz, rfl⟩)
    · exact ih hm
    · obtain ⟨hc, a, ha⟩ := h_step_12497 z hz
      exact S.fld_2907 n' (ih hn') z hc a ha

end AuxNs6320

end aux_sym_10207.AuxNs1824
