module
public import Proofs.Measure.MeasureGaloisNumberField263
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero55
public import Proofs.Galois.GaloisNumberFieldFinrankLt3
public import Proofs.Measure.MeasureGaloisNumberField292

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs6649
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

private theorem dist_le_lem_190 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type}
    (a b : ι → X) (f : ι → ℝ) (c : ℝ) :
    ∀ l : List ι, (∀ i ∈ l, dist (a i) (b i) ≤ f i + c) →
      dist ((l.map a).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ≤ (l.map f).sum + l.length * c := by
  intro l
  induction l with
  | nil =>
    intro _
    simp
  | cons i l ih =>
    intro hl
    rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, List.map_cons, List.sum_cons,
      List.length_cons]
    have h1 := hl i List.mem_cons_self
    have h2 := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
    refine (aux_sym_4249.aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
    push_cast
    linarith

theorem dist_log_le_of_card_lem_2 {ι : Type} (l : List ι) {N : ℕ} (hl : l.length ≤ N) (hN : 1 ≤ N)
    (x : ι → w.W.M.F) (f : ι → ℝ) (ω : AuxNs26) (hω : w.AuxStruct101 ω) {R₀ B₀ e₀ e₁ S : ℝ}
    (hx0 : ∀ i ∈ l, (x i).aux_sym_181 = 0) (hx : ∀ i ∈ l, w.aux_sym_49 (x i) R₀ B₀ (f i))
    (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀) (h_step_14258 : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B₀ + w.aux_sym_9065 * N * S * Real.log (2 * S / e₀))) /
      e₁ ^ 3 ≤ ω.Λ) :
    w.aux_sym_49 ((l.map x).foldr (· ⊞₂ ·) 0) (2 * S) (N * B₀ + w.aux_sym_9065 * N * S * Real.log (2 * S / e₀))
        ((l.map f).sum + 20 * N * e₀) ∧
      ω.AuxNs6603 e₁ fun P => dist (w.aux_sym_27 P ((l.map x).foldr (· ⊞₂ ·) 0))
        ((l.map fun i => w.aux_sym_27 P (x i)).foldr (· ⊞₂ ·) 0) ≤ 2 * (l.map f).sum + 20 * N * e₀ + e₁ := by
  classical
  obtain ⟨K, h_step_23840⟩ : ∃ K : ℝ, K = e₁ ^ 2 / (8 * S * N ^ 2) := ⟨_, rfl⟩
  set H := (N : ℝ) * B₀ + w.aux_sym_9065 * N * S * Real.log (2 * S / e₀) with h_step_41540
  set m := w.aux_sym_9065 * S * Real.log (2 * S / e₀) with h_step_20199
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have h_step_18879 : (1 : ℝ) ≤ w.aux_sym_9065 := aux_sym_1538.trans w.card_le_lem_138
  have aux_sym_6804 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_step_7190 : (0 : ℝ) < N := by linarith
  have aux_sym_6639 : 3 * (N : ℝ) ≤ S := by rw [hS]; nlinarith
  have hS0 : 0 < S := by linarith
  have h_step_55781 : e₀ ≤ S := by linarith
  have hR₁ : 0 ≤ R₀ + 2 * e₀ := by linarith
  have h_step_42370 : (N : ℝ) * (R₀ + 2 * e₀) ≤ S := by
    rw [hS]; exact mul_le_mul_of_nonneg_left (by linarith) h_step_7190.le
  have h_step_21241 : 0 < 8 * S * (N : ℝ) ^ 2 := mul_pos (mul_pos (by norm_num) hS0) (pow_pos h_step_7190 2)
  have hK : 0 < K := by rw [h_step_23840]; exact div_pos (pow_pos he₁ 2) h_step_21241
  have hm0 : 0 ≤ m := mul_nonneg (mul_nonneg (by linarith) hS0.le)
    (Real.log_nonneg ((le_div_iff₀ he₀).2 (by linarith)))
  have h_step_8519 : 0 ≤ H := by
    have : (N : ℝ) * m = w.aux_sym_9065 * N * S * Real.log (2 * S / e₀) := by rw [h_step_20199]; ring
    rw [h_step_41540]; nlinarith
  have hex : ∀ i, ∃ y : w.W.M.F, i ∈ l → (w.AuxNs1526 y ∧ AuxNs3783 y e₀ (R₀ + 2 * e₀) ∧ w.aux_decl_136 y ≤ B₀ ∧
      |y.aux_sym_181| ≤ 2 * e₀ ∧ dist y (x i) ≤ f i + 2 * e₀) := by
    intro i
    by_cases hi : i ∈ l
    · obtain ⟨y, h1, h2, h3, h4, h5⟩ := w.dist_le_lem_214 (hx i hi) he₀
      exact ⟨y, fun _ => ⟨h1, h2, h3, h5, h4⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose z hz using hex
  have hcard : (l.length : ℝ) ≤ N := by exact_mod_cast hl
  have hlen0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have hle : (l.length : ℝ) * e₀ ≤ N * e₀ := mul_le_mul_of_nonneg_right hcard he₀.le
  have hNe : (0 : ℝ) ≤ N * e₀ := mul_nonneg h_step_7190.le he₀.le
  obtain ⟨aux_sym_4598, aux_sym_1612, aux_sym_10601, h_step_35544, -, h_step_32034⟩ := w.dist_le_of_log_list_lem ω hω z z (H := H) (K := K)
    (m := m) (B₀ := B₀) (e₀ := e₀) he₀ h_step_55781 hR₁ h_step_42370 hK rfl (le_of_eq (by rw [h_step_41540, h_step_20199]; ring)) l hl
    fun i hi => ⟨(hz i hi).1, (hz i hi).2.1, (hz i hi).2.2.1, (hz i hi).2.2.2.1, by
      rw [dist_self]; linarith⟩
  have h_step_24688 : dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map x).foldr (· ⊞₂ ·) 0) ≤
      (l.map f).sum + l.length * (2 * e₀) :=
    dist_le_lem_190 z x f (2 * e₀) l fun i hi => (hz i hi).2.2.2.2
  refine ⟨⟨((l.map z).foldr (· ⊞₂ ·) 0).aux_sym_2728, ?_, ?_⟩, ?_⟩
  · have hr : aux_sym_740 ((l.map z).foldr (· ⊞₂ ·) 0) (l.length * (R₀ + 2 * e₀)) := by
      unfold AuxNs3783 at aux_sym_1612
      unfold aux_sym_740
      exact ⟨aux_sym_1612.2.1, aux_sym_1612.2.2⟩
    refine (Ext.IsRat.aux_sym_2728 aux_sym_4598 hr).mono ?_ ?_
    · have h1 : (l.length : ℝ) * (R₀ + 2 * e₀) ≤ S :=
        le_trans (mul_le_mul_of_nonneg_right hcard hR₁) h_step_42370
      have h2 : (l.length : ℝ) * (2 * e₀) ≤ S := by nlinarith
      linarith
    · calc _ ≤ (l.length : ℝ) * (B₀ + m) := aux_sym_10601
        _ ≤ N * (B₀ + m) := mul_le_mul_of_nonneg_right hcard (by linarith)
        _ = H := by rw [h_step_41540, h_step_20199]; ring
  · calc _ ≤ dist ((l.map z).foldr (· ⊞₂ ·) 0).aux_sym_2728 ((l.map z).foldr (· ⊞₂ ·) 0) +
          dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map x).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
      _ ≤ l.length * (2 * e₀) + ((l.map f).sum + l.length * (2 * e₀)) := by
          refine add_le_add ?_ h_step_24688
          have h_step_42243 : aux_sym_4249.aux_sym_127 (w.W.M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact w.W.mass
          rw [AuxNs284.dist_eq_lem_154 h_step_42243]
          exact h_step_35544
      _ ≤ (l.map f).sum + 20 * N * e₀ := by nlinarith
  · have h_step_54948 : √(8 * S * K) = e₁ / N := by
      rw [h_step_23840, show 8 * S * (e₁ ^ 2 / (8 * S * N ^ 2)) = (e₁ / N) ^ 2 by
        field_simp [hS0.ne', h_step_7190.ne']]
      exact Real.sqrt_sq (div_pos he₁ h_step_7190).le
    have key := (div_le_iff₀ (pow_pos he₁ 3)).1 hΛ
    have h_step_29987 : (l.length : ℝ) * ((Fintype.card w.D : ℝ) * H / (K * ω.Λ)) ≤ e₁ := by
      have h_step_416 : 0 < K * ω.Λ := mul_pos hK ω.fld_258
      refine le_trans (mul_le_mul_of_nonneg_right hcard
        (div_nonneg (mul_nonneg (by linarith) h_step_8519) h_step_416.le)) ?_
      rw [← mul_div_assoc, div_le_iff₀ h_step_416, h_step_23840,
        show e₁ * (e₁ ^ 2 / (8 * S * N ^ 2) * ω.Λ) = e₁ ^ 3 * ω.Λ / (8 * S * N ^ 2) by ring, le_div_iff₀ h_step_21241]
      have : (N : ℝ) * ((Fintype.card w.D : ℝ) * H) * (8 * S * N ^ 2) =
          (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * H) := by ring
      rw [this]
      linarith
    refine AuxNs26.AuxNs6603.mono ω h_step_32034 h_step_29987 fun P _ hP => ?_
    have h1 : dist (w.aux_sym_27 P ((l.map x).foldr (· ⊞₂ ·) 0)) (w.aux_sym_27 P ((l.map z).foldr (· ⊞₂ ·) 0)) ≤
        (l.map f).sum + l.length * (2 * e₀) := by
      refine (w.dist_le_lem_156 P _ _).trans ?_
      rw [dist_comm]
      exact h_step_24688
    have h3 : dist ((l.map fun i => w.aux_sym_27 P (z i)).foldr (· ⊞₂ ·) 0)
        ((l.map fun i => w.aux_sym_27 P (x i)).foldr (· ⊞₂ ·) 0) ≤ (l.map f).sum + l.length * (2 * e₀) :=
      dist_le_lem_190 (fun i => w.aux_sym_27 P (z i)) (fun i => w.aux_sym_27 P (x i)) f (2 * e₀) l
        fun i hi => (w.dist_le_lem_156 P _ _).trans (hz i hi).2.2.2.2
    have h4 : (l.length : ℝ) * (e₁ / N) ≤ e₁ := by
      calc (l.length : ℝ) * (e₁ / N) ≤ N * (e₁ / N) :=
            mul_le_mul_of_nonneg_right hcard (div_pos he₁ h_step_7190).le
        _ = e₁ := by field_simp
    rw [h_step_54948] at hP
    calc _ ≤ _ := dist_triangle4 _ (w.aux_sym_27 P ((l.map z).foldr (· ⊞₂ ·) 0))
          ((l.map fun i => w.aux_sym_27 P (z i)).foldr (· ⊞₂ ·) 0) _
      _ ≤ ((l.map f).sum + l.length * (2 * e₀)) + l.length * (e₁ / N) +
          ((l.map f).sum + l.length * (2 * e₀)) := add_le_add (add_le_add h1 hP) h3
      _ ≤ 2 * (l.map f).sum + 20 * N * e₀ + e₁ := by nlinarith

end aux_sym_9833.Field.AuxNs305.AuxNs6649
