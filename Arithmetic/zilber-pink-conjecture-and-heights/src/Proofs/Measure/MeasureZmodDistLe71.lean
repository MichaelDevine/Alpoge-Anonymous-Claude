module
public import Proofs.Measure.MeasureZmodDistDefs4
public import Proofs.Metric.DistSqrtNnrealLe2
public import Proofs.Measure.MeasureDistLogEqZero2
public import Proofs.Measure.MeasureZmodPrime158
public import Proofs.Matrix.MatrixLinIndepLinearMap4
public import Proofs.Metric.ZmodDistNnreal13
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureZmodPrimeLe82

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

variable (w : AuxNs1686) {sc : AuxStruct286}

theorem AuxNs1686.dist_log_le_of_nnreal_lem_2 {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (x : ι → w.A.M.F) (c : ι → ℝ≥0) (ω : AuxNs26) {R₀ B₀ e₀ e₁ S : ℝ} (hx0 : ∀ i ∈ s, (x i).aux_sym_181 = 0)
    (hx : ∀ i ∈ s, w.aux_sym_49 (x i) R₀ B₀ e₀) (hc : ∀ i ∈ s, c i ≤ 1) (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀)
    (h_step_14258 : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : 8 * S * N ^ 3 * (N * B₀ + 2000 * N * S * Real.log (2 * S / e₀)) / e₁ ^ 3 ≤ ω.Λ) :
    w.aux_sym_49 (aux_sym_4518 s fun i => c i • x i) (2 * S) (N * B₀ + 2000 * N * S * Real.log (2 * S / e₀)) (20 * N * e₀) ∧
      ω.AuxNs6603 e₁ fun P => dist (w.A.auxDef_6224 P (aux_sym_4518 s fun i => c i • x i)) (aux_sym_4518 s fun i => c i • w.A.auxDef_6224 P (x i)) ≤
        20 * N * e₀ + e₁ := by
  classical
  obtain ⟨K, h_step_23840⟩ : ∃ K : ℝ, K = e₁ ^ 2 / (8 * S * N ^ 2) := ⟨_, rfl⟩
  set H := (N : ℝ) * B₀ + 2000 * N * S * Real.log (2 * S / e₀) with h_step_41540
  set m := 2000 * S * Real.log (2 * S / e₀) with h_step_20199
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
  have hm0 : 0 ≤ m := mul_nonneg (by linarith) (Real.log_nonneg ((le_div_iff₀ he₀).2 (by linarith)))
  have h_step_8519 : 0 ≤ H := by rw [h_step_41540]; nlinarith
  have hex : ∀ i, ∃ y : w.A.M.F, i ∈ s → (w.A.AuxNs1526 y ∧ AuxNs3783 y e₀ (R₀ + 2 * e₀) ∧ w.d.D y ≤ B₀ ∧
      |y.aux_sym_181| ≤ 2 * e₀ ∧ dist y (c i • x i) ≤ e₀ + 2 * e₀) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨y, h1, h2, h3, h4, h5⟩ := w.dist_le_lem_214 (w.of_nnreal_lem_461 (hx i hi) (hc i hi) (by linarith)) he₀
      exact ⟨y, fun _ => ⟨h1, h2, h3, h5, h4⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose z hz using hex
  have hlen : s.toList.length = s.card := Finset.length_toList s
  have hcard : (s.toList.length : ℝ) ≤ N := by rw [hlen]; exact_mod_cast hs
  have hlen0 : (0 : ℝ) ≤ s.toList.length := Nat.cast_nonneg _
  obtain ⟨aux_sym_4598, aux_sym_1612, aux_sym_10601, h_step_35544, aux_sym_5730, h_step_32034⟩ := w.dist_le_of_log_list_lem ω z (fun i => c i • x i) (H := H) (K := K) (m := m)
    (B₀ := B₀) (e₀ := e₀) he₀ h_step_55781 hR₁ h_step_42370 hK rfl (le_of_eq (by rw [h_step_41540]; ring)) s.toList
    (by rw [hlen]; exact hs) fun i hi => hz i (Finset.mem_toList.1 hi)
  refine ⟨⟨((s.toList.map z).foldr (· ⊞₂ ·) 0).aux_sym_2728, ?_, ?_⟩, ?_⟩
  · have hr : aux_sym_740 ((s.toList.map z).foldr (· ⊞₂ ·) 0) (s.toList.length * (R₀ + 2 * e₀)) := by
      unfold AuxNs3783 at aux_sym_1612
      unfold aux_sym_740
      exact ⟨aux_sym_1612.2.1, aux_sym_1612.2.2⟩
    refine (IsRat.aux_sym_2728 w.aux_sym_8186 aux_sym_4598 hr).mono ?_ ?_
    · have h1 : (s.toList.length : ℝ) * (R₀ + 2 * e₀) ≤ S :=
        le_trans (mul_le_mul_of_nonneg_right hcard hR₁) h_step_42370
      have h2 : (s.toList.length : ℝ) * (2 * e₀) ≤ S := by nlinarith
      linarith
    · calc _ ≤ (s.toList.length : ℝ) * (B₀ + m) := aux_sym_10601
        _ ≤ N * (B₀ + m) := mul_le_mul_of_nonneg_right hcard (by linarith)
        _ = H := by rw [h_step_41540, h_step_20199]; ring
  · calc _ ≤ dist ((s.toList.map z).foldr (· ⊞₂ ·) 0).aux_sym_2728 ((s.toList.map z).foldr (· ⊞₂ ·) 0) +
          dist ((s.toList.map z).foldr (· ⊞₂ ·) 0) (aux_sym_4518 s fun i => c i • x i) := dist_triangle _ _ _
      _ ≤ s.toList.length * (2 * e₀) + s.toList.length * (e₀ + 2 * e₀) := by
          refine add_le_add ?_ aux_sym_5730
          rw [AuxNs284.dist_eq_lem_154 (aux_eq_lem_4943 w.A)]
          exact h_step_35544
      _ ≤ 20 * N * e₀ := by nlinarith [mul_le_mul_of_nonneg_right hcard he₀.le]
  · have h_step_54948 : √(8 * S * K) = e₁ / N := by
      rw [h_step_23840, show 8 * S * (e₁ ^ 2 / (8 * S * N ^ 2)) = (e₁ / N) ^ 2 by
        field_simp [hS0.ne', h_step_7190.ne']]
      exact Real.sqrt_sq (div_pos he₁ h_step_7190).le
    have key := (div_le_iff₀ (pow_pos he₁ 3)).1 hΛ
    have h_step_29987 : (s.toList.length : ℝ) * (H / (K * ω.Λ)) ≤ e₁ := by
      have h_step_416 : 0 < K * ω.Λ := mul_pos hK ω.fld_258
      refine le_trans (mul_le_mul_of_nonneg_right hcard (div_nonneg h_step_8519 h_step_416.le)) ?_
      rw [← mul_div_assoc, div_le_iff₀ h_step_416, h_step_23840,
        show e₁ * (e₁ ^ 2 / (8 * S * N ^ 2) * ω.Λ) = e₁ ^ 3 * ω.Λ / (8 * S * N ^ 2) by ring, le_div_iff₀ h_step_21241]
      have : (N : ℝ) * H * (8 * S * N ^ 2) = 8 * S * N ^ 3 * H := by ring
      rw [this]
      linarith
    refine AuxNs26.AuxNs6603.mono ω h_step_32034 h_step_29987 fun P _ hP => ?_
    have h1 : dist (w.A.auxDef_6224 P (aux_sym_4518 s fun i => c i • x i)) (w.A.auxDef_6224 P ((s.toList.map z).foldr (· ⊞₂ ·) 0)) ≤
        s.toList.length * (e₀ + 2 * e₀) := by
      refine (w.dist_le_lem_162 P _ _).trans ?_
      rw [dist_comm]
      exact aux_sym_5730
    have h3 : dist ((s.toList.map fun i => w.A.auxDef_6224 P (z i)).foldr (· ⊞₂ ·) 0)
        (aux_sym_4518 s fun i => c i • w.A.auxDef_6224 P (x i)) ≤ s.toList.length * (e₀ + 2 * e₀) := by
      show dist (aux_sym_4518 s fun i => w.A.auxDef_6224 P (z i)) _ ≤ _
      refine (dist_sum_le_of_finset_lem_2 s _ _).trans ?_
      calc ∑ i ∈ s, dist (w.A.auxDef_6224 P (z i)) (c i • w.A.auxDef_6224 P (x i)) ≤ ∑ _i ∈ s, (e₀ + 2 * e₀) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [← aux_sym_279.eq_of_nnreal_lem_449]
            exact (w.dist_le_lem_162 P _ _).trans (hz i hi).2.2.2.2
        _ = s.toList.length * (e₀ + 2 * e₀) := by rw [Finset.sum_const, nsmul_eq_mul, hlen]
    have h4 : (s.toList.length : ℝ) * (e₁ / N) ≤ e₁ := by
      calc (s.toList.length : ℝ) * (e₁ / N) ≤ N * (e₁ / N) :=
            mul_le_mul_of_nonneg_right hcard (div_pos he₁ h_step_7190).le
        _ = e₁ := by field_simp
    rw [h_step_54948] at hP
    calc _ ≤ _ := dist_triangle4 _ (w.A.auxDef_6224 P ((s.toList.map z).foldr (· ⊞₂ ·) 0))
          ((s.toList.map fun i => w.A.auxDef_6224 P (z i)).foldr (· ⊞₂ ·) 0) _
      _ ≤ s.toList.length * (e₀ + 2 * e₀) + s.toList.length * (e₁ / N) + s.toList.length * (e₀ + 2 * e₀) :=
          add_le_add (add_le_add h1 hP) h3
      _ ≤ 20 * N * e₀ + e₁ := by nlinarith [mul_le_mul_of_nonneg_right hcard he₀.le]

theorem AuxNs1686.log_sum_eq_of_nnreal_lem {ω : AuxNs26} {q n : ℕ} [NeZero q] {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N)
    (hN : 1 ≤ N) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0) {R₀ B₀ e₀ τ ε₀ e₁ S : ℝ}
    (J : ∀ i, w.AuxStruct96 ω q n (a i) R₀ B₀ e₀ τ ε₀) (hε₀ : 0 ≤ ε₀) (ha : ∀ i ∈ s, AuxNs5949 n (a i)) (hc : ∀ i ∈ s, c i ≤ 1)
    (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀) (h_step_14258 : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : 8 * S * N ^ 3 * (N * B₀ + 2000 * N * S * Real.log (2 * S / e₀)) / e₁ ^ 3 ≤ ω.Λ) :
    ∃ J' : w.AuxStruct96 ω q n (fun m μ => ∑ i ∈ s, c i * a i m μ) (2 * S)
        (N * B₀ + 2000 * N * S * Real.log (2 * S / e₀)) (30 * N * e₀ + e₁) τ (N * ε₀ + e₁),
      ∀ X, J'.Y X = aux_sym_4518 s fun i => c i • (J i).Y X := by
  classical
  have hcard : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have aux_sym_6804 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsum := fun X (hX : AuxNs2909 X) => w.dist_log_le_of_nnreal_lem_2 s hs hN (fun i => (J i).Y X) c ω
    (fun i _ => (J i).mean X hX) (fun i _ => (J i).approx X hX) hc hR₀ hB₀ he₀ h_step_14258 he₁ hS hΛ
  refine ⟨{ Y := fun X => aux_sym_4518 s fun i => c i • (J i).Y X
            eqv := ?_
            mean := fun X hX => w.of_finset_lem_230 s c _ fun i _ => (J i).mean X hX
            fix := ?_
            approx := fun X hX => (hsum X hX).1.mono (w := w) le_rfl le_rfl (by nlinarith)
            names := ?_ }, fun X => rfl⟩
  · intro g E hE
    show g • aux_sym_4518 s (fun i => c i • (J i).Y E) = aux_sym_4518 s fun i => c i • (J i).Y (aux_decl_574 g E)
    rw [eq_of_finset_lem_52]
    exact congrArg (aux_sym_4518 s) (funext fun i => by rw [smul_comm, (J i).eqv g E hE])
  · intro X hX g hg
    show g • aux_sym_4518 s (fun i => c i • (J i).Y X) = aux_sym_4518 s fun i => c i • (J i).Y X
    rw [eq_of_finset_lem_52]
    exact congrArg (aux_sym_4518 s) (funext fun i => by rw [smul_comm, (J i).fix X hX g hg])
  · intro X hX
    have aux_sym_3246 := AuxNs26.mem_of_finset_lem_74 ω s (fun _ => ε₀)
      (fun i P => ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs2068 τ E (aux_sym_1850 X) → dist (w.A.auxDef_6224 P ((J i).Y X)) (w.aux_decl_194 P n (a i) E) ≤ e₀)
      fun i _ => (J i).names X hX
    refine AuxNs26.AuxNs6603.mono ω (AuxNs26.AuxNs6603.aux_decl_400 ω aux_sym_3246 (hsum X hX).2) ?_ fun P _ hP E hE => ?_
    · rw [Finset.sum_const, nsmul_eq_mul]
      nlinarith
    · obtain ⟨h1, h2⟩ := hP
      show dist (w.A.auxDef_6224 P (aux_sym_4518 s fun i => c i • (J i).Y X)) (w.aux_decl_194 P n (fun m μ => ∑ i ∈ s, c i * a i m μ) E) ≤ _
      rw [w.sum_of_finset_lem_3 P s a c ha hE.1]
      have h3 : dist (aux_sym_4518 s fun i => c i • w.A.auxDef_6224 P ((J i).Y X)) (aux_sym_4518 s fun i => c i • w.aux_decl_194 P n (a i) E) ≤
          s.card * e₀ := by
        refine (dist_sum_le_of_finset_lem_2 s _ _).trans ?_
        calc ∑ i ∈ s, dist (c i • w.A.auxDef_6224 P ((J i).Y X)) (c i • w.aux_decl_194 P n (a i) E) ≤ ∑ _i ∈ s, e₀ := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem]
              have hci : (c i : ℝ) ≤ 1 := by exact_mod_cast hc i hi
              exact (mul_le_of_le_one_left dist_nonneg hci).trans (h1 i hi E hE)
          _ = s.card * e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ _ := dist_triangle _ (aux_sym_4518 s fun i => c i • w.A.auxDef_6224 P ((J i).Y X)) _
        _ ≤ (20 * N * e₀ + e₁) + s.card * e₀ := add_le_add h2 h3
        _ ≤ 30 * N * e₀ + e₁ := by nlinarith

theorem AuxNs1686.sum_eq_of_exp_log_lem {q : ℕ} [NeZero q] {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0) {G₀ e₀ ε₀ : ℝ}
    (J : ∀ i, w.AuxStruct96 sc.ω q sc.n (a i) G₀ G₀ e₀ sc.τ ε₀) (hε₀ : 0 ≤ ε₀) (ha : ∀ i ∈ s, AuxNs5949 sc.n (a i))
    (hsupp : ∀ i ∈ s, ∀ m μ, a i m μ ≠ 0 → 1 < μ ∧ μ < sc.lo) (hc : ∀ i ∈ s, c i ≤ 1)
    (hle : ∀ m μ, ∑ i ∈ s, c i * a i m μ ≤ 1) (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ sc.e)
    (he : 60 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀) (h_step_13977 : Real.log (G₀ / e₀) ≤ sc.T)
    (hN' : (N : ℝ) ≤ Real.exp sc.T) (hG : 10 ^ 5 * N ^ 2 * sc.T * G₀ ≤ sc.G)
    (aux_sym_903 : 10 * sc.Y ^ sc.n ≤ sc.τ * q) (hq : Real.log q ≤ sc.T) :
    ∃ J' : w.AuxNs3805 sc q (fun m μ => ∑ i ∈ s, c i * a i m μ), ∀ X, J'.Y X = aux_sym_4518 s fun i => c i • (J i).Y X := by
  classical
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have h_step_1284 := sc.aux_sym_1729
  have h_step_14050 := sc.aux_sym_2272
  have h_step_6872 := sc.fld_1990
  have aux_sym_6804 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have aux_sym_4786 : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := h_step_14050.trans (by rw [div_le_one aux_sym_4786]; linarith)
  have h_step_14258 : e₀ ≤ 1 := by nlinarith
  have h_step_41509 : 0 < sc.G := by linarith
  have h_step_38920 : (1 : ℝ) ≤ N * sc.T := by nlinarith
  have h_step_41074 : (N : ℝ) * G₀ ≤ N ^ 2 * sc.T * G₀ := by
    have : (N : ℝ) * G₀ * 1 ≤ N * G₀ * (N * sc.T) := mul_le_mul_of_nonneg_left h_step_38920 (by nlinarith)
    nlinarith
  set S := (N : ℝ) * (G₀ + 2) with h_step_38171
  have hS0 : 0 < S := by rw [h_step_38171]; nlinarith
  have aux_sym_6639 : S ≤ 3 * N * G₀ := by rw [h_step_38171]; nlinarith
  have h_step_46413 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg ((le_div_iff₀ he₀).2 (by linarith))
  have h_step_33088 : Real.log N ≤ sc.T := (Real.log_le_iff_le_exp (by linarith)).2 hN'
  have aux_sym_5417 : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have aux_sym_10106 : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
      rw [div_le_iff₀ he₀, mul_assoc, div_mul_cancel₀ _ he₀.ne']
      linarith
    have hpos : 0 < 2 * S / e₀ := div_pos (by linarith) he₀
    have h_step_37820 : 0 < G₀ / e₀ := div_pos (by linarith) he₀
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos aux_sym_10106
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (by positivity) h_step_37820.ne', Real.log_mul (by norm_num) (by positivity)]
      _ ≤ 5 + sc.T + sc.T := by
          have : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
          linarith
      _ ≤ 3 * sc.T := by linarith
  have hmid : 2000 * N * S * Real.log (2 * S / e₀) ≤ 2000 * N * (3 * N * G₀) * (3 * sc.T) :=
    mul_le_mul (mul_le_mul_of_nonneg_left aux_sym_6639 (by positivity)) aux_sym_5417 h_step_46413 (by nlinarith)
  have hH : (N : ℝ) * G₀ + 2000 * N * S * Real.log (2 * S / e₀) ≤ sc.G := by nlinarith
  have h_step_6083 : 2 * S ≤ sc.G := by nlinarith
  have hΛ : 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ h_step_6872
    have hN2 : (N : ℝ) ^ 2 ≤ sc.G := by nlinarith
    have aux_sym_4271 : (N : ℝ) ^ 3 ≤ sc.G ^ 2 := by
      calc (N : ℝ) ^ 3 ≤ N ^ 4 := pow_le_pow_right₀ aux_sym_6804 (by norm_num)
        _ = (N ^ 2) ^ 2 := by ring
        _ ≤ sc.G ^ 2 := pow_le_pow_left₀ (by positivity) hN2 2
    have h_step_50900 : S ≤ sc.G := by linarith
    have h_step_41758 : 0 ≤ (N : ℝ) * G₀ + 2000 * N * S * Real.log (2 * S / e₀) := by positivity
    have hnum : 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) ≤ 8 * sc.G ^ 4 := by
      calc 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) ≤ 8 * sc.G * sc.G ^ 2 * sc.G := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h_step_50900 (by norm_num)) aux_sym_4271 (by positivity)
              (by positivity)) hH h_step_41758 (by positivity)
        _ = 8 * sc.G ^ 4 := by ring
    have h_step_9279 : 0 < (sc.e / 2) ^ 3 := by positivity
    calc 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) / (sc.e / 2) ^ 3 ≤
          8 * sc.G ^ 4 / (sc.e / 2) ^ 3 := div_le_div_of_nonneg_right hnum h_step_9279.le
      _ = 64 * (sc.G / sc.e) ^ 3 * sc.G := by field_simp; ring
      _ ≤ 64 * (sc.G / sc.e) ^ 3 * (sc.G / sc.e) :=
          mul_le_mul_of_nonneg_left (le_div_self h_step_41509.le h_step_1284 he1)
            (mul_nonneg (by norm_num) (pow_nonneg (div_pos h_step_41509 h_step_1284).le 3))
      _ = 64 * (sc.G / sc.e) ^ 4 := by ring
      _ ≤ (sc.G / sc.e) ^ 16 * (sc.G / sc.e) ^ 4 := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (div_pos h_step_41509 h_step_1284).le 4)
          have hr : (100 : ℝ) ≤ sc.G / sc.e := by linarith [le_div_self h_step_41509.le h_step_1284 he1]
          calc (64 : ℝ) ≤ sc.G / sc.e := by linarith
            _ ≤ (sc.G / sc.e) ^ 16 := le_self_pow₀ (by linarith) (by norm_num)
      _ = (sc.G / sc.e) ^ 20 := by ring
  obtain ⟨J', hJ'⟩ := w.log_sum_eq_of_nnreal_lem s hs hN a c J hε₀ ha hc hG₀ (by linarith) he₀ h_step_14258 (half_pos h_step_1284) h_step_38171 hΛ
  obtain ⟨aux_sym_2506, h_step_36052⟩ := J'.mono (w := w) (R' := sc.G) (B' := sc.G) (e' := sc.e) (τ' := sc.τ) (ε' := sc.e)
    h_step_6083 hH (by linarith) le_rfl (by linarith)
  have h_step_55675 : (fun m μ => ∑ i ∈ s, c i * a i m μ) = (s.toList.map fun i => c i • a i).sum := by
    rw [Finset.sum_map_toList]
    funext m μ
    simp [Finset.sum_apply, smul_eq_mul]
  refine ⟨{ toAuxStruct96 := aux_sym_2506, aux_sym_3831 := ?_, le_one := hle, supp := ?_, hat := aux_sym_903, log_fld_15 := hq }, fun X => ?_⟩
  · rw [h_step_55675]
    exact sum_of_nnreal_list_lem _ _ fun i hi => (ha i (Finset.mem_toList.1 hi)).smul (c i)
  · intro m μ h
    obtain ⟨i, hi, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hsupp i hi m μ (right_ne_zero_of_mul aux_sym_8036)
  · show aux_sym_2506.Y X = _
    rw [h_step_36052]
    exact hJ' X

theorem AuxNs1686.AuxStruct96.aux_decl_132 {ω : AuxNs26} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 1 a)
    {R B e τ ε : ℝ} (J : w.AuxStruct96 ω q 1 a R B e τ ε) {n : ℕ} (hn : 1 ≤ n) :
    ∃ J' : w.AuxStruct96 ω q n a R B e τ ε, J'.Y = J.Y := by
  refine ⟨{ Y := J.Y, eqv := J.eqv, mean := J.mean, fix := J.fix, approx := J.approx, names := ?_ }, rfl⟩
  intro X hX
  refine AuxNs26.AuxNs6603.mono ω (J.names X hX) le_rfl fun P _ hP E hE => ?_
  have aux_sym_4735 : AuxNs2909 (aux_sym_27 (P : ℕ) 1 ∘ E) := hE.1.comp (zmod_lem_146 (p := (P : ℕ)) hn)
  have h_step_23599 : ∀ ω', E ω' = aux_sym_4713 ((P : ℕ) ^ n) (aux_sym_1850 X) ω' → (aux_sym_27 (P : ℕ) 1 ∘ E) ω' = aux_sym_4713 ((P : ℕ) ^ 1) (aux_sym_1850 X) ω' := by
    intro ω' h
    simp only [Function.comp_apply, h, aux_sym_4713, aux_sym_27]
    rw [ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow (P : ℕ) hn)]
  have hpr : aux_sym_297 (fun ω' => (aux_sym_27 (P : ℕ) 1 ∘ E) ω' ≠ aux_sym_4713 ((P : ℕ) ^ 1) (aux_sym_1850 X) ω') ≤
      aux_sym_297 (fun ω' => E ω' ≠ aux_sym_4713 ((P : ℕ) ^ n) (aux_sym_1850 X) ω') :=
    MeasureTheory.measureReal_mono (fun ω' h h' => h (h_step_23599 ω' h')) (MeasureTheory.measure_ne_top _ _)
  have hcone : w.aux_decl_194 P n a E = w.aux_decl_194 P 1 a (aux_sym_27 (P : ℕ) 1 ∘ E) := by
    unfold AuxNs1686.aux_decl_194
    by_cases h7 : 7 ≤ (P : ℕ)
    · simp only [dif_pos h7]
      rw [(Cone.aux_eq_lem_12799 (w.sys P h7) ha hn hE.1).2]
    · simp only [dif_neg h7]
  rw [hcone]
  exact hP _ ⟨aux_sym_4735, hpr.trans hE.2⟩

end aux_sym_9833
