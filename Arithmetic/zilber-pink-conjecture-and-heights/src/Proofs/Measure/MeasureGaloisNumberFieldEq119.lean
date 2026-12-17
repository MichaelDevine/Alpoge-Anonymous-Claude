module
public import Proofs.Measure.MeasureGaloisNumberField347
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Metric.ZmodDistNnrealEq5
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Measure.MeasurableMeasureIntegrableEq50

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field

theorem eq_of_finset_lem_85 {K : Type} [Field K] {W : AuxStruct53 K} (c : Core W) {σ : Type} (s : Finset σ)
    (u : σ → c.W'.M.F) : c.aux_decl_62 (aux_sym_4518 s u) = aux_sym_4518 s fun i => c.aux_decl_62 (u i) := by
  unfold aux_sym_4518
  generalize s.toList = l
  induction l with
  | nil => simpa using c.aux_eq_zero_lem_633
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, c.aux_eq_lem_1073, ih]

theorem aux_lem_26629 {K : Type} [Field K] {W : AuxStruct53 K} (c : Core W) {x : c.W'.M.F}
    (h : AuxNs3858 x) : AuxNs3858 (c.aux_decl_62 x) := by
  intro k
  rw [(c.aux_eq_lem_13823 x).1, (c.aux_eq_lem_14581 x x).2]
  exact h k

theorem aux_le_lem_6952 {A T : ℝ} (hA : 0 < A) (hT : 100 ≤ T) :
    (A * T ^ 4) ^ 2 * (2 * ((100 : ℕ) : ℝ) * (A * T) ^ 2 / (A * T ^ 4) ^ 2) ^ 100 ≤ (A / T ^ 200) ^ 2 := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_7472 : 2 * ((100 : ℕ) : ℝ) * (A * T) ^ 2 / (A * T ^ 4) ^ 2 = 200 / T ^ 6 := by
    field_simp
    ring
  rw [aux_sym_7472]
  have h2 : 200 / T ^ 6 ≤ 2 / T ^ 5 := by
    have e : 200 / T ^ 6 = (200 / T) / T ^ 5 := by field_simp
    rw [e]
    gcongr
    rw [div_le_iff₀ aux_sym_4786]
    linarith
  have h3 : (200 / T ^ 6) ^ 100 ≤ (2 / T ^ 5) ^ 100 := by gcongr
  have h4 : (2 : ℝ) ^ 100 ≤ T ^ 92 := by
    calc (2 : ℝ) ^ 100 ≤ 100 ^ 92 := by norm_num
      _ ≤ T ^ 92 := by gcongr
  calc (A * T ^ 4) ^ 2 * (200 / T ^ 6) ^ 100 ≤ (A * T ^ 4) ^ 2 * (2 / T ^ 5) ^ 100 := by gcongr
    _ = A ^ 2 * 2 ^ 100 / T ^ 492 := by field_simp
    _ ≤ A ^ 2 * T ^ 92 / T ^ 492 := by gcongr
    _ = (A / T ^ 200) ^ 2 := by field_simp

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem aux_eq_lem_9019 {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (y : w.W.M.F) : (w.aux_sym_27 P y).aux_decl_3 = y.aux_decl_3 := by
  rw [w.aux_sym_4429 hP]
  unfold aux_sym_9833.Field.AuxStruct6.auxDef_6224 aux_sym_9833.Field.aux_sym_5890.auxDef_6224
  exact aux_sym_6440.aux_eq_lem_5424 _ _ _ _

open Classical in
theorem dist_le_of_zmod_nnreal_lem_17 {ν : Type} [Fintype ν] {ω : AuxNs26} {n : ℕ}
    {b : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hb : ∀ i, AuxNs5949 n (b i)) {V : ν → aux_sym_1797 → 𝓞 L}
    {ε e τ R B A T ζ : ℝ} {y : w.W.M.F} (hy : w.IsRat y R B) (aux_sym_6778 : w.aux_sym_1065 ω n ε e τ b V y)
    (hω : w.AuxStruct101 ω) (hε : ε < 1)
    (hE : ∀ P ∈ ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.algHomZmodDef_5 P n τ E V)
    (h_step_14260 : ∀ P ∈ ω.S, ∀ E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs2909 (fun o i => E i o) →
      aux_sym_2804 (w.aux_sym_345.aux_decl_413 P n b E) ≤ A * ζ)
    (hA : 1 ≤ A) (hT : 100 ≤ T) (hζ : 0 ≤ ζ) (h_step_27910 : ζ ≤ T) (he : 0 ≤ e) (h_step_39651 : e ≤ A) :
    ∃ z : w.W.M.F, w.AuxNs1526 z ∧ AuxNs2652 z (⌈2 * A * T ^ 4⌉₊ + 4) ∧ w.aux_decl_136 z ≤ w.aux_decl_136 y ∧ |z.aux_sym_181| ≤ 2 ∧
      dist z y ≤ 4 * e + 2 * A / T ^ 200 + 4 := by
  classical
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_37854 : 0 < A := by linarith
  have hm1 : aux_sym_127 (w.W.M.Sub Unit) = 1 := w.W.mass
  obtain ⟨P, hP, hQ⟩ := AuxNs26.AuxNs6603.exists ω aux_sym_6778 hε
  have hSp : P ∈ w.aux_sym_5458 := hω hP
  obtain ⟨E, h_step_15213⟩ := hE P hP
  have h_step_50981 : AuxNs2909 (fun o i => E i o) := h_step_15213.1
  have hm : dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P n b E) ≤ e := hQ E h_step_15213
  have hnm : aux_sym_2804 (w.aux_sym_345.aux_decl_413 P n b E) ≤ A * T :=
    (h_step_14260 P hP E h_step_50981).trans (mul_le_mul_of_nonneg_left h_step_27910 h_step_37854.le)
  have h7 : 7 ≤ (P : ℕ) := ω.aux_sym_9979 P hP
  have h_step_14909 : w.aux_sym_345.aux_decl_413 P n b E =
      (w.aux_sym_345.core P).aux_decl_62 (Cone.aux_decl_413 (w.aux_sym_345.sys P h7) n b fun o i => E i o) := by
    unfold aux_sym_9833.AuxNs1686.aux_decl_413 Cone.aux_decl_413
    rw [eq_of_finset_lem_85]
    congr 1
    funext i
    simp [aux_sym_9833.AuxNs1686.aux_decl_194, h7]
  have hsub : AuxNs3858 (w.aux_sym_345.aux_decl_413 P n b E) := by
    rw [h_step_14909]
    exact aux_lem_26629 _ fun k => Cone.aux_lem_18253 (w.aux_sym_345.sys P h7) hb h_step_50981 k
  set a : ℝ≥0 := ⟨A * T ^ 4, by positivity⟩ with h_step_6211
  have ha : (a : ℝ) = A * T ^ 4 := rfl
  have ha0 : (0 : ℝ≥0) < a := by
    rw [← NNReal.coe_lt_coe, ha, NNReal.coe_zero]
    positivity
  have htail : dist (w.aux_sym_345.aux_decl_413 P n b E) ((w.aux_sym_345.aux_decl_413 P n b E).aux_decl_133 a) ≤ A / T ^ 200 := by
    have h1 := hsub.dist_of_nnreal_lem_2 hnm ha0 (k := 100) (by norm_num)
    rw [ha] at h1
    have h2 := aux_le_lem_6952 h_step_37854 hT
    have hd := dist_nonneg (x := w.aux_sym_345.aux_decl_413 P n b E) (y := (w.aux_sym_345.aux_decl_413 P n b E).aux_decl_133 a)
    have hc : 0 ≤ A / T ^ 200 := by positivity
    nlinarith [h1.trans h2]
  have h_step_25479 : dist y (y.aux_decl_133 a) = dist (w.aux_sym_27 P y) ((w.aux_sym_27 P y).aux_decl_133 a) := by
    have h1 := aux_sym_6440.integral_dist_eq_of_nnreal_lem a y
    have h2 := aux_sym_6440.integral_dist_eq_of_nnreal_lem a (w.aux_sym_27 P y)
    rw [w.aux_eq_lem_9019 hSp] at h2
    have hsq : dist y (y.aux_decl_133 a) ^ 2 = dist (w.aux_sym_27 P y) ((w.aux_sym_27 P y).aux_decl_133 a) ^ 2 := by rw [h1, h2]
    have d1 := dist_nonneg (x := y) (y := y.aux_decl_133 a)
    have d2 := dist_nonneg (x := w.aux_sym_27 P y) (y := (w.aux_sym_27 P y).aux_decl_133 a)
    apply le_antisymm <;> nlinarith
  have h_step_23054 : dist y (y.aux_decl_133 a) ≤ 2 * e + A / T ^ 200 := by
    rw [h_step_25479]
    have hl : dist ((w.aux_sym_345.aux_decl_413 P n b E).aux_decl_133 a) ((w.aux_sym_27 P y).aux_decl_133 a) ≤ e := by
      have := (aux_sym_6440.of_nnreal_lem_366 a).dist_le_mul (w.aux_sym_345.aux_decl_413 P n b E) (w.aux_sym_27 P y)
      rw [NNReal.coe_one, one_mul] at this
      exact this.trans ((dist_comm (w.aux_sym_345.aux_decl_413 P n b E) (w.aux_sym_27 P y)).trans_le hm)
    calc dist (w.aux_sym_27 P y) ((w.aux_sym_27 P y).aux_decl_133 a)
        ≤ dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P n b E) + dist (w.aux_sym_345.aux_decl_413 P n b E) ((w.aux_sym_345.aux_decl_413 P n b E).aux_decl_133 a) +
            dist ((w.aux_sym_345.aux_decl_413 P n b E).aux_decl_133 a) ((w.aux_sym_27 P y).aux_decl_133 a) := dist_triangle4 _ _ _ _
      _ ≤ e + A / T ^ 200 + e := by gcongr
      _ = 2 * e + A / T ^ 200 := by ring
  have h_step_47938 : |(y.aux_decl_133 a).aux_sym_181| ≤ dist y (y.aux_decl_133 a) := by
    have hpy := aux_sym_6440.dist_eq_lem_100 hm1 (y.aux_decl_133 a) y
    rw [hy.mean, sub_zero] at hpy
    have hsq : (y.aux_decl_133 a).aux_sym_181 ^ 2 ≤ dist y (y.aux_decl_133 a) ^ 2 := by
      rw [dist_comm, hpy]
      nlinarith [sq_nonneg (dist (y.aux_decl_133 a).aux_sym_2728 y.aux_sym_2728)]
    have d1 := dist_nonneg (x := y) (y := y.aux_decl_133 a)
    rw [abs_le]
    constructor <;> nlinarith
  have h_step_46732 : dist (y.aux_decl_133 a).aux_sym_2728 (y.aux_decl_133 a) ≤ |(y.aux_decl_133 a).aux_sym_181| := by
    have h := aux_sym_6440.dist_eq_lem_100 hm1 (y.aux_decl_133 a).aux_sym_2728 (y.aux_decl_133 a)
    rw [aux_sym_6440.aux_eq_lem_9342 hm1, dist_self, aux_sym_6440.aux_eq_zero_lem_991 hm1] at h
    have hsq : dist (y.aux_decl_133 a).aux_sym_2728 (y.aux_decl_133 a) ^ 2 = |(y.aux_decl_133 a).aux_sym_181| ^ 2 := by
      rw [h, sq_abs]
      ring
    have d1 := dist_nonneg (x := (y.aux_decl_133 a).aux_sym_2728) (y := y.aux_decl_133 a)
    have d2 := abs_nonneg (y.aux_decl_133 a).aux_sym_181
    nlinarith
  have hy' : w.IsRat y R (w.aux_decl_136 y) := ⟨hy.fin, hy.mean, hy.range, le_rfl⟩
  have hc := Ext.IsRat.aux_decl_133 hy' a
  have h_step_41736 : A / T ^ 200 ≤ A := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ T ^ 200 := one_le_pow₀ (by linarith)
    nlinarith
  have aux_sym_2708 : 3 ≤ T ^ 4 := by
    have : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hR' : (a : ℝ) + |(y.aux_decl_133 a).aux_sym_181| + 2 * 1 ≤ ((⌈2 * A * T ^ 4⌉₊ + 4 : ℕ) : ℝ) := by
    have hceil := Nat.le_ceil (2 * A * T ^ 4)
    push_cast
    rw [ha]
    nlinarith [h_step_47938, h_step_23054]
  obtain ⟨z, hzf, h_step_55564, h_step_11302, h_step_43703, h_step_17109⟩ := Ext.IsRat.aux_decl_82 hc one_pos hR'
  refine ⟨z, hzf, ⟨fun x => by simpa using h_step_55564.1 x, by simpa using h_step_55564.2.1,
    h_step_55564.2.2 _ (by push_cast; linarith)⟩, h_step_11302, by simpa using h_step_17109, ?_⟩
  calc dist z y ≤ dist z (y.aux_decl_133 a).aux_sym_2728 + dist (y.aux_decl_133 a).aux_sym_2728 (y.aux_decl_133 a) + dist (y.aux_decl_133 a) y :=
        dist_triangle4 _ _ _ _
    _ ≤ 2 * 1 + |(y.aux_decl_133 a).aux_sym_181| + dist y (y.aux_decl_133 a) := by
        rw [dist_comm (y.aux_decl_133 a) y]
        gcongr
    _ ≤ 4 * e + 2 * A / T ^ 200 + 4 := by
        have : 2 * A / T ^ 200 = 2 * (A / T ^ 200) := by ring
        rw [this]
        linarith [h_step_47938, h_step_23054]

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
