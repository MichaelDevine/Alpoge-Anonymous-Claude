module
public import Proofs.WittVector.WittNumberFieldPlace2
public import Proofs.NumberField.NumberFieldFinsetSumLe
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe8
public import Proofs.NumberField.NumberFieldPolyMatrixEq3
public import Proofs.NumberField.NumberFieldMatrixDetLe4
public import Proofs.NumberField.NumberFieldPolyLinIndepLe

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_309.AuxNs6666
open NumberField Module
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)

theorem aux_lem_18985 : numberFieldPolyFinrankDef_28 :=
  aux_lem_3084 aux_lem_5838 aux_lem_14314 aux_lem_21336 aux_lem_31892

theorem aux_le_lem_8631 (n : ℤ) : 0 ≤ aux_sym_17 n := Real.log_nonneg (le_max_left _ _)

theorem exp_le_lem_201 (n : ℤ) : |(n : ℝ)| ≤ Real.exp (aux_sym_17 n) := by
  unfold aux_sym_17
  rw [Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _

theorem aux_le_lem_1073 {m n : ℤ} (h : |(m : ℝ)| ≤ |(n : ℝ)|) : aux_sym_17 m ≤ aux_sym_17 n := by
  unfold aux_sym_17
  exact Real.log_le_log (lt_max_of_lt_left one_pos) (max_le_max le_rfl h)

theorem log_le_lem_758 {n : ℤ} {B : ℝ} (hB : 1 ≤ B) (h : |(n : ℝ)| ≤ B) : aux_sym_17 n ≤ Real.log B := by
  unfold aux_sym_17
  exact Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem aux_le_lem_3195 (m n : ℤ) : aux_sym_17 (m * n) ≤ aux_sym_17 m + aux_sym_17 n := by
  unfold aux_sym_17
  rw [← Real.log_mul (lt_max_of_lt_left one_pos).ne' (lt_max_of_lt_left one_pos).ne']
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (zero_le_one.trans (le_max_left _ _)))

theorem log_eq_lem_24 {w : ℕ} (hw : 1 ≤ w) : aux_sym_17 (w : ℤ) = Real.log w := by
  unfold aux_sym_17
  have : (1 : ℝ) ≤ w := by exact_mod_cast hw
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right this]

section Laws
variable (aux_sym_8186 : numberFieldPlaceDef_4) {F : Type} [Field F] [NumberField F]
include aux_sym_8186

theorem aux_le_lem_4573 : 1 ≤ aux_sym_7133 F := (aux_sym_8186 F).1

theorem aux_le_lem_1580 (x y : 𝓞 F) : aux_sym_2211 (x * y) ≤ aux_sym_2211 x + aux_sym_2211 y := ((aux_sym_8186 F).2 x y).1

theorem aux_le_lem_6634 (x y : 𝓞 F) : aux_sym_2211 (x + y) ≤ max (aux_sym_2211 x) (aux_sym_2211 y) + 1 := ((aux_sym_8186 F).2 x y).2.1

theorem aux_eq_lem_4033 (x : 𝓞 F) : aux_sym_2211 (-x) = aux_sym_2211 x := ((aux_sym_8186 F).2 x x).2.2.1

theorem aux_le_lem_8466 (x : 𝓞 F) : 0 ≤ aux_sym_2211 x := ((aux_sym_8186 F).2 x x).2.2.2.1

theorem finrank_le_lem_24 (x : 𝓞 F) {y : 𝓞 F} (hy : y ≠ 0) :
    aux_sym_2211 x ≤ aux_sym_2211 (x * y) + ((finrank ℚ F : ℝ) - 1) * aux_sym_2211 y :=
  ((aux_sym_8186 F).2 x y).2.2.2.2.1 hy

theorem place_exp_iff_lem (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) :
    aux_sym_2211 x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((aux_sym_8186 F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem aux_sym_3995 (n : ℤ) : aux_sym_2211 (n : 𝓞 F) = aux_sym_17 n := ((aux_sym_8186 F).2 0 0).2.2.2.2.2.2.2.2.2 n

theorem aux_eq_zero_lem_513 : aux_sym_2211 (0 : 𝓞 F) = 0 := by
  have h := aux_sym_3995 aux_sym_8186 (F := F) 0
  rw [Int.cast_zero] at h
  rw [h]
  simp [aux_sym_17]

theorem aux_lem_30658 : aux_sym_2211 (1 : 𝓞 F) = 0 := by
  have h := aux_sym_3995 aux_sym_8186 (F := F) 1
  rw [Int.cast_one] at h
  rw [h]
  simp [aux_sym_17]

theorem aux_le_lem_2234 (x : 𝓞 F) (n : ℕ) : aux_sym_2211 (x ^ n) ≤ n * aux_sym_2211 x := by
  induction n with
  | zero => simp [aux_lem_30658 aux_sym_8186]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [aux_le_lem_1580 aux_sym_8186 (x ^ n) x]

theorem aux_le_lem_1212 (n : ℤ) (x : 𝓞 F) : aux_sym_2211 (n • x) ≤ aux_sym_17 n + aux_sym_2211 x := by
  rw [zsmul_eq_mul, ← aux_sym_3995 aux_sym_8186 (F := F)]
  exact aux_le_lem_1580 aux_sym_8186 _ _

theorem card_sum_le_lem_12 {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, aux_sym_2211 (g i) ≤ B) : aux_sym_2211 (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_zero_lem_513 aux_sym_8186 (F := F), hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 := aux_le_lem_6634 aux_sym_8186 (g a) (∑ i ∈ s, g i)
    have h4 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have h5 : max (aux_sym_2211 (g a)) (aux_sym_2211 (∑ i ∈ s, g i)) ≤ B + s.card := max_le (by linarith) h2
    push_cast
    linarith

end Laws

theorem aux_lem_23337 (aux_sym_8186 : numberFieldPlaceDef_4) : numberFieldFinrankDef_29 := by
  intro d
  refine ⟨2 * (d : ℝ) * (aux_sym_1105 d : ℝ) + d, ?_⟩
  intro F _ _ hd x m hm
  obtain ⟨θ, f, Δ, co, hT⟩ := aux_lem_18985 F d hd
  have hD : 1 ≤ aux_sym_7133 F := aux_le_lem_4573 aux_sym_8186
  have hK : aux_sym_2211 θ ≤ (aux_sym_1105 d : ℝ) * aux_sym_7133 F := hT.hθ
  have hΔ : aux_sym_17 Δ ≤ (aux_sym_1105 d : ℝ) * aux_sym_7133 F := hT.fld_2610
  have h_step_50283 : Δ * m ≠ 0 := mul_ne_zero hT.ne hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) - ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.coord x, e2, hy]
    ring
  have h_step_36501 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne
  have h1 := finrank_le_lem_24 aux_sym_8186 y h_step_36501
  rw [hd, aux_sym_3995 aux_sym_8186] at h1
  have h_step_12338 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      aux_sym_2211 ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ aux_sym_17 Δ + aux_sym_17 m + d * aux_sym_2211 θ := by
    intro a _
    have r1 := aux_le_lem_1212 aux_sym_8186 (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : aux_sym_17 (co x a % (Δ * m)) ≤ aux_sym_17 (Δ * m) := by
      apply aux_le_lem_1073
      have hn := Int.emod_nonneg (co x a) h_step_50283
      have hl := Int.emod_lt (co x a) h_step_50283
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have aux_sym_1252 := aux_le_lem_3195 Δ m
    have aux_sym_8663 := aux_le_lem_2234 aux_sym_8186 θ a
    have aux_sym_1726 : (a : ℝ) * aux_sym_2211 θ ≤ d * aux_sym_2211 θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (aux_le_lem_8466 aux_sym_8186 θ)
    linarith
  have hB : 0 ≤ aux_sym_17 Δ + aux_sym_17 m + d * aux_sym_2211 θ := by
    have := aux_le_lem_8631 Δ; have := aux_le_lem_8631 m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (aux_le_lem_8466 aux_sym_8186 θ)
    linarith
  have h2 := card_sum_le_lem_12 aux_sym_8186 Finset.univ _ hB h_step_12338
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have aux_sym_1538 : ((d : ℝ) - 1) * aux_sym_17 Δ ≤ d * aux_sym_17 Δ := by nlinarith [aux_le_lem_8631 Δ]
  have h_step_2288 : (d : ℝ) * aux_sym_17 Δ ≤ d * ((aux_sym_1105 d : ℝ) * aux_sym_7133 F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have h_step_36284 : (d : ℝ) * aux_sym_2211 θ ≤ d * ((aux_sym_1105 d : ℝ) * aux_sym_7133 F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have h_step_45764 : (d : ℝ) ≤ d * aux_sym_7133 F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

end aux_sym_5167.V.aux_sym_309.AuxNs6666
