import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation6
import Proofs.Derivation.DerivationMvpolyMatrixLe3

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open NumberField Module Height aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 AuxNs4790
open MvPolynomial
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270)
open Fintype (card)

namespace AuxNs745

section Norms
variable (hL : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F)
include hL

private theorem aux_le_lem_7521 (N : ℕ+) : 1 ≤ w.bound N := ((hL F).2.1 w N 1).1

private theorem log_le_lem_638 (N : ℕ+) : 0 ≤ Real.log (w.bound N) :=
  Real.log_nonneg (aux_le_lem_7521 hL w N)

private theorem log_eq_lem_76 (N M : ℕ+) :
    Real.log (w.bound (N * M)) = Real.log (w.bound N) + Real.log (w.bound M) := by
  rw [((hL F).2.1 w N M).2.1, Real.log_mul (zero_lt_one.trans_le (aux_le_lem_7521 hL w N)).ne'
    (zero_lt_one.trans_le (aux_le_lem_7521 hL w M)).ne']

private theorem log_eq_lem_103 (N : ℕ+) (k : ℕ) :
    Real.log (w.bound (N ^ k)) = k * Real.log (w.bound N) := by
  induction k with
  | zero =>
    have h := log_eq_lem_76 hL w 1 1
    rw [mul_one] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ k ih =>
    rw [pow_succ, log_eq_lem_76 hL w, ih]
    push_cast
    ring

private theorem aux_le_lem_6726 {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨m, hm⟩ := h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have he : N' = N * ⟨m, hm0⟩ := PNat.eq hm
  rw [he, ((hL F).2.1 w N ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (aux_le_lem_7521 hL w N)) (aux_le_lem_7521 hL w _)

private theorem log_le_lem_148 (N : ℕ+) {S S' : ℕ} (h : S ≤ S') :
    Real.log (w.bound (aux_sym_7170 N S)) ≤ Real.log (w.bound (aux_sym_7170 N S')) := by
  refine Real.log_le_log (zero_lt_one.trans_le (aux_le_lem_7521 hL w _)) (aux_le_lem_6726 hL w ?_)
  simp only [aux_sym_7170, PNat.pow_coe, PNat.mul_coe]
  refine (pow_dvd_pow_of_dvd (mul_dvd_mul_left _ ?_) S).trans (pow_dvd_pow _ h)
  simp only [aux_decl_18, PNat.mk_coe]
  exact Nat.factorial_dvd_factorial (Nat.pow_le_pow_right (by norm_num) h)

private theorem norm_prod_eq_lem {ι : Type} [Fintype ι] (f : ι → F) :
    w.norm (∏ i, f i) = ∏ i, w.norm (f i) := by
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hL F).1 w 1 1).2.2.2.1).1 h)
  have h1 : w.norm 1 = 1 := by
    have h := ((hL F).1 w 1 1).1
    rw [one_mul] at h
    exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)
  let φ : F →* ℝ := { toFun := w.norm, map_one' := h1, map_mul' := fun x y => ((hL F).1 w x y).1 }
  exact map_prod φ f Finset.univ

private theorem norm_lt_lem_29 {x : F} (hx : x ≠ 0) : 0 < w.norm x :=
  lt_of_le_of_ne ((hL F).1 w x 1).2.2.1 fun h => hx ((((hL F).1 w x 1).2.2.2.1).1 h.symm)

private theorem aux_le_lem_3638 {ι : Type} (x : ι → F) : normDef_23 w x ≤ w.aux_sym_4393 := by
  unfold normDef_23
  split_ifs
  · exact le_rfl
  · exact ((hL F).2.1 w 1 1).2.2.1

end Norms

private theorem eq_of_number_field_place_lem_5 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) {y : F}
    (hy : v y < 1) : v (1 + y) = 1 := by
  have h1 : v 1 = 1 := by rw [FinitePlace.coe_apply]; exact map_one _
  have hn : v (-y) = v y := by
    rw [FinitePlace.coe_apply, FinitePlace.coe_apply]
    exact AbsoluteValue.map_neg _ y
  have hle : v (1 + y) ≤ 1 :=
    (FinitePlace.add_le v 1 y).trans (by rw [h1]; exact max_le le_rfl hy.le)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have h2 := FinitePlace.add_le v (1 + y) (-y)
  rw [add_neg_cancel_right, h1, hn] at h2
  exact absurd (h2.trans_lt (max_lt hlt hy)) (lt_irrefl 1)

private theorem aux_lem_3381 (hL : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F)
    (N : ℕ+) {n : ℕ} (y : Fin n → F) (hy : ∀ i, w.norm (y i) ≤ w.bound N) (hy0 : ∀ i, y i ≠ 0) :
    ∃ S : Finset (Fin n), (∀ i, (if i ∈ S then 1 + y i else y i) ≠ 0) ∧
      ∑ i, Real.log (w.norm (if i ∈ S then 1 + y i else y i)) +
        normDef_23 w (fun i => if i ∈ S then 1 + y i else y i) ≤ (n + 1) * Real.log (w.bound N) := by
  have hB := log_le_lem_638 hL w N
  by_cases hc : ∃ v : FinitePlace F, w = Sum.inr v ∧ w.bound N = 1
  · obtain ⟨v, rfl, hb1⟩ := hc
    set S : Finset (Fin n) := Finset.univ.filter fun i => v (y i) < 1 with hS
    have aux_sym_3753 : ∀ i, v (if i ∈ S then 1 + y i else y i) = 1 := by
      intro i
      by_cases hi : v (y i) < 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa [hS] using hi))]
        exact eq_of_number_field_place_lem_5 v hi
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa [hS] using hi))]
        have h := hy i
        rw [hb1] at h
        exact le_antisymm h (not_lt.1 hi)
    refine ⟨S, fun i => FinitePlace.pos_iff.1 (by rw [aux_sym_3753 i]; exact one_pos), ?_⟩
    have hch : normDef_23 (Sum.inr v : aux_sym_9762 F) (fun i => if i ∈ S then 1 + y i else y i) = 0 := by
      unfold normDef_23
      rw [ite_eq_right_of_eq_false _ _ (eq_false (not_exists.2 fun i h => h (aux_sym_3753 i)))]
    have hsum :
        ∑ i, Real.log (aux_sym_9762.norm (Sum.inr v : aux_sym_9762 F) (if i ∈ S then 1 + y i else y i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [show aux_sym_9762.norm (Sum.inr v : aux_sym_9762 F) _ = v _ from rfl, aux_sym_3753 i, Real.log_one]
    rw [hsum, hch]
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1) hB
    linarith
  · refine ⟨∅, fun i => by simpa using hy0 i, ?_⟩
    simp only [Finset.notMem_empty, ↓reduceIte]
    have hsum : ∑ i, Real.log (w.norm (y i)) ≤ n * Real.log (w.bound N) := by
      calc ∑ i, Real.log (w.norm (y i)) ≤ ∑ _i : Fin n, Real.log (w.bound N) :=
            Finset.sum_le_sum fun i _ => Real.log_le_log (norm_lt_lem_29 hL w (hy0 i)) (hy i)
        _ = n * Real.log (w.bound N) := by simp
    have hch : normDef_23 w (fun i => y i) ≤ Real.log (w.bound N) := by
      by_cases hb1 : w.bound N = 1
      · rcases w with v | v
        · unfold normDef_23
          split_ifs
          · exact hB
          · exact hB
        · exact absurd ⟨v, rfl, hb1⟩ hc
      · exact (aux_le_lem_3638 hL w _).trans (((hL F).2.1 w N 1).2.2.2 hb1)
    linarith

private theorem prod_eq_of_derivation_lem_10 {K : Type} [Field K] [CharZero K] {n : ℕ}
    (D : Fin n → Derivation ℚ K K) (u : Fin n → K) (hu : ∀ i, u i ≠ 0) :
    aux_sym_7846 D u * ∏ i, u i = aux_sym_211 D u := by
  have hj : aux_sym_211 D u = (Matrix.of fun a i => D a (u i)).det := by
    rw [aux_sym_211, ← Matrix.det_transpose]
    rfl
  have h : (Matrix.of fun a i => D a (u i)) = Matrix.of fun a i => u i * (D a (u i) / u i) := by
    ext a i
    simp [mul_div_cancel₀ _ (hu i)]
  have h' := Matrix.det_mul_row u (Matrix.of fun a i => D a (u i) / u i)
  simp only [Matrix.of_apply] at h'
  rw [hj, h, h', aux_sym_7846, mul_comm]

private theorem aux_le_lem_3237 (a k : ℕ) : 1000 * aux_sym_4185 a k ≤ aux_sym_4185 a (k + 1) := by
  rw [aux_eq_lem_7540]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem aux_lem_18285 {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ}
    (h : 𝒢.AuxNs1374 a X L k) (h_step_4123 : a ≤ L') (hle : L' + aux_sym_4185 a k' ≤ L + aux_sym_4185 a k) :
    𝒢.AuxNs1374 a X L' k' :=
  ⟨h.1, h_step_4123, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (aux_lem_30828 (by have := h.2.2.1; omega) le_rfl (aux_sym_7553 hle) hs)⟩

section AuxNs6858
variable (hR : derivationMvpolyLogDef) {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) {a L : ℕ}
include hR

private theorem aux_lem_16422 {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) {f : 𝒢.K} (hf : 𝒢.aux_sym_8954 2 L₁ f) :
    𝒢.aux_sym_8954 2 L₂ f :=
  (hR F 𝒢 0 2 L₁).1 2 L₂ f (by norm_num) le_rfl h hf

private theorem aux_lem_25744 (h_step_14730 : 𝒢.AuxNs1374 a 2 L 3) {f : 𝒢.K} (hf : 𝒢.aux_sym_8954 2 L f)
    (k : Fin 𝒢.s) : 𝒢.aux_sym_8954 2 (L + aux_sym_4185 a 2) (𝒢.D k f) :=
  (hR F 𝒢 a 2 L).2.2.2.2.2.1 f (𝒢.D k) (𝒢.aux_lem_20275 (by norm_num) h_step_14730) hf
    fun i => ((hR F 𝒢 a 2 L).2.1 le_rfl).1.2 k i

private theorem aux_lem_24624 (hsa : 𝒢.s ≤ a) (ha : 0 < a) (h_step_4123 : a ≤ L) {f g : 𝒢.K}
    (hf : 𝒢.aux_sym_8954 2 L f) (hg : 𝒢.aux_sym_8954 2 L g) : 𝒢.aux_sym_8954 2 (L + aux_sym_4185 a 1) (f * g) :=
  aux_lem_30819 𝒢 (hR F 𝒢 a 2 L).2.2.2.1 hsa ha h_step_4123 le_rfl hf hg

omit hR in
private theorem det_lem_30 (h_step_8352 : sumDef_148) (h_step_14730 : 𝒢.AuxNs1374 a 2 L 3)
    (M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K) (hM : ∀ i j, 𝒢.aux_sym_8954 2 (L + aux_sym_4185 a 2 + aux_sym_4185 a 1) (M i j)) :
    𝒢.aux_sym_8954 2 (L + aux_sym_4185 a 2 + aux_sym_4185 a 1 + aux_sym_4185 a 2) M.det := by
  have c2 : 1000 * aux_sym_4185 a 2 ≤ aux_sym_4185 a 3 := aux_le_lem_3237 a 2
  have c1 : 1000 * aux_sym_4185 a 1 ≤ aux_sym_4185 a 2 := aux_le_lem_3237 a 1
  have h_step_4123 := h_step_14730.2.1
  have h := h_step_8352 F 𝒢 a 2 (L + aux_sym_4185 a 2 + aux_sym_4185 a 1) (aux_lem_18285 h_step_14730 (by omega) (by omega))
  exact (h.2.1 (Fin 𝒢.s) M (by simpa using h_step_14730.1) hM).1

private theorem aux_lem_15735 (h_step_8352 : sumDef_148) (h_step_14730 : 𝒢.AuxNs1374 a 2 L 3) (ha : 0 < a)
    {u : Fin 𝒢.s → 𝒢.K} (hu : ∀ i, 𝒢.aux_sym_8954 2 L (u i)) :
    𝒢.aux_sym_8954 2 (L + aux_sym_4185 a 2 + aux_sym_4185 a 1 + aux_sym_4185 a 2) (aux_sym_7846 𝒢.D u) := by
  have hc := aux_lt_lem_312 a 2
  have h_step_4123 := h_step_14730.2.1
  have h := det_lem_30 𝒢 h_step_8352 h_step_14730 (Matrix.of fun k i => 𝒢.D k (u i) / u i) fun k i => by
    have hinv := ((hR F 𝒢 a 2 L).2.2.2.2.1 (u i) (𝒢.aux_lem_20275 (by norm_num) h_step_14730) (hu i)).2
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact aux_lem_24624 hR 𝒢 h_step_14730.1 ha (by omega) (aux_lem_25744 hR 𝒢 h_step_14730 (hu i) k)
      (aux_lem_16422 hR 𝒢 (by omega) hinv)
  exact h

private theorem aux_lem_9402 (h_step_8352 : sumDef_148) (h_step_14730 : 𝒢.AuxNs1374 a 2 L 3)
    {u : Fin 𝒢.s → 𝒢.K} (hu : ∀ i, 𝒢.aux_sym_8954 2 L (u i)) :
    𝒢.aux_sym_8954 2 (L + aux_sym_4185 a 2 + aux_sym_4185 a 1 + aux_sym_4185 a 2) (aux_sym_211 𝒢.D u) := by
  have h := det_lem_30 𝒢 h_step_8352 h_step_14730 (Matrix.of fun i k => 𝒢.D k (u i)) fun i k =>
    aux_lem_16422 hR 𝒢 (by omega) (aux_lem_25744 hR 𝒢 h_step_14730 (hu i) k)
  exact h

end AuxNs6858

end AuxNs745

open AuxNs745 in
theorem aux_sym_10404 : AuxNs745 := by
  intro hPL hR h_step_8352 h_step_44540 F _ _ 𝒢 a L s t b w N h_step_14730 ht hb h_step_50472
  dsimp only
  unfold Germ.numberFieldNormLogDef_9
  have hsa : 𝒢.s ≤ a := h_step_14730.1
  have h_step_4123 : a ≤ L := h_step_14730.2.1
  have c1 : 1000 * aux_sym_4185 a 1 ≤ aux_sym_4185 a 2 := aux_le_lem_3237 a 1
  have c2 : 1000 * aux_sym_4185 a 2 ≤ aux_sym_4185 a 3 := aux_le_lem_3237 a 2
  have aux_sym_10146 : 1000 * aux_sym_4185 a 3 ≤ aux_sym_4185 a 4 := aux_le_lem_3237 a 3
  have aux_sym_10046 : 1000 * aux_sym_4185 a 4 ≤ aux_sym_4185 a 5 := aux_le_lem_3237 a 4
  have c0 := aux_lt_lem_312 a 1
  have hc0 : aux_sym_4185 a 0 = 1 := by simp [aux_sym_4185]
  have h_step_37234 : 𝒢.AuxNs1374 a 2 (L + aux_sym_4185 a 2 + aux_sym_4185 a 1 + aux_sym_4185 a 2 + aux_sym_4185 a 1) 0 :=
    aux_lem_18285 h_step_14730 (by omega) (by omega)
  have h_step_19785 := log_le_lem_148 hPL w N (aux_sym_7553
    (show L + aux_sym_4185 a 2 + aux_sym_4185 a 1 + aux_sym_4185 a 2 + aux_sym_4185 a 1 + aux_sym_4185 a 4 ≤ L + aux_sym_4185 a 5 by omega))
  have hN' : Real.log (w.bound (N ^ (𝒢.s + 1) * aux_sym_7170 N (size (L + aux_sym_4185 a 5)))) =
      (𝒢.s + 1) * Real.log (w.bound N) + Real.log (w.bound (aux_sym_7170 N (size (L + aux_sym_4185 a 5)))) := by
    rw [log_eq_lem_76 hPL w, log_eq_lem_103 hPL w]
    push_cast
    ring
  have hB := log_le_lem_638 hPL w N
  have hB' := mul_nonneg (by positivity : (0 : ℝ) ≤ 𝒢.s + 1) hB
  have hΛ := aux_le_lem_7521 hPL w
    (aux_sym_7170 N (size (L + aux_sym_4185 a 2 + aux_sym_4185 a 1 + aux_sym_4185 a 2 + aux_sym_4185 a 1 + aux_sym_4185 a 4)))
  have htT : ∀ j, 𝒢.aux_sym_8954 2 (L + aux_sym_4185 a 2 + aux_sym_4185 a 1 + aux_sym_4185 a 2 + aux_sym_4185 a 1) (t j) :=
    fun j => aux_lem_16422 hR 𝒢 (by omega) (ht j)
  have h_step_11398 : b ∈ 𝒢.z.A := hb.1
  have htA : ∀ j, t j ∈ 𝒢.z.A := fun j => (ht j).1
  have aux_sym_2961 := (hPL F).1 w
  have h_step_28807 : w.norm 0 = 0 := ((aux_sym_2961 0 0).2.2.2.1).2 rfl
  refine ⟨fun Φ hΦ h_step_40890 h_step_53094 h_step_37330 => ?_, fun h_step_40890 hO => ?_⟩
  · have ha : 0 < a := by
      by_contra h0
      have h1 : 𝒢.s = 0 := by omega
      rw [h1, pow_zero] at h_step_40890
      omega
    have : Fintype Φ := hΦ.fintype
    have hcard : card (Fin s) + card (Fin 𝒢.s → Φ) ≤ a := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Set.toFinset_card,
        ← Set.ncard_eq_toFinset_card']
      exact h_step_40890
    have hsize : ∀ j : Fin 𝒢.s → Φ, 𝒢.aux_sym_8954 2 (L + aux_sym_4185 a 2 + aux_sym_4185 a 1 + aux_sym_4185 a 2 + aux_sym_4185 a 1)
        (b * aux_sym_7846 𝒢.D fun i => (j i : 𝒢.K)) := fun j =>
      aux_lem_24624 hR 𝒢 hsa ha (by omega) (aux_lem_16422 hR 𝒢 (by omega) hb)
        (aux_lem_15735 hR 𝒢 h_step_8352 h_step_14730 ha fun i => h_step_53094 _ (j i).2)
    obtain ⟨j, hj0, hj⟩ := h_step_44540 F (Fin s) (Fin 𝒢.s → Φ) 𝒢 a _ t
      (fun j => b * aux_sym_7846 𝒢.D fun i => (j i : 𝒢.K)) h_step_37234 hcard htT hsize
      (fun O hO => by
        obtain ⟨u, hu, h1⟩ := h_step_37330 O hO
        exact ⟨fun i => ⟨u i, hu i⟩, h1⟩) w N h_step_50472
    set u : Fin 𝒢.s → 𝒢.K := fun i => (j i : 𝒢.K) with hu
    have h_step_46070 : aux_sym_7846 𝒢.D u ∈ 𝒢.z.A := (aux_lem_15735 hR 𝒢 h_step_8352 h_step_14730 ha fun i => h_step_53094 _ (j i).2).1
    have h_step_35628 : aux_sym_7846 𝒢.D u ≠ 0 := right_ne_zero_of_mul hj0
    rw [aux_lem_585 𝒢.z h_step_11398 h_step_46070, (aux_sym_2961 _ _).1] at hj
    have hpos : 0 < w.norm (𝒢.z.val b) * w.norm (𝒢.z.val (aux_sym_7846 𝒢.D u)) := by
      by_contra h
      push Not at h
      exact absurd (hj.trans (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hΛ) h))
        (by norm_num)
    have aux_sym_989 : 0 < w.norm (𝒢.z.val b) := lt_of_le_of_ne (aux_sym_2961 _ 1).2.2.1 fun h => by
      rw [← h, zero_mul] at hpos
      exact lt_irrefl _ hpos
    have h_step_33176 : 0 < w.norm (𝒢.z.val (aux_sym_7846 𝒢.D u)) := lt_of_le_of_ne (aux_sym_2961 _ 1).2.2.1 fun h => by
      rw [← h, mul_zero] at hpos
      exact lt_irrefl _ hpos
    have aux_sym_5417 := Real.log_le_log one_pos hj
    rw [Real.log_one, Real.log_mul (by linarith) (by positivity), Real.log_mul aux_sym_989.ne' h_step_33176.ne']
      at aux_sym_5417
    refine ⟨u, fun i => (j i).2, h_step_35628, ?_⟩
    have hch := aux_le_lem_3638 hPL w (𝒢.z.val ∘ u)
    rw [hN']
    linarith
  · have ha : 0 < a := by
      by_contra h0
      have h1 : 𝒢.s = 0 := by omega
      rw [h1, pow_zero] at h_step_40890
      omega
    have hcard : card (Fin s) + card (Fin 𝒢.s → Fin s) ≤ a := by
      simpa [Fintype.card_fun, Fintype.card_fin] using h_step_40890
    obtain ⟨I, hI0, hI⟩ := h_step_44540 F (Fin s) (Fin 𝒢.s → Fin s) 𝒢 a _ t
      (fun I => b * aux_sym_211 𝒢.D (t ∘ I)) h_step_37234 hcard htT
      (fun I => aux_lem_24624 hR 𝒢 hsa ha (by omega) (aux_lem_16422 hR 𝒢 (by omega) hb)
        (aux_lem_9402 hR 𝒢 h_step_8352 h_step_14730 fun i => ht (I i))) hO w N h_step_50472
    set J := aux_sym_211 𝒢.D (t ∘ I) with aux_sym_5952
    have h_step_46070 : J ∈ 𝒢.z.A := (aux_lem_9402 hR 𝒢 h_step_8352 h_step_14730 fun i => ht (I i)).1
    have h_step_35628 : J ≠ 0 := right_ne_zero_of_mul hI0
    have aux_sym_9449 : ∀ i, t (I i) ≠ 0 := fun i h0 => h_step_35628 (by
      rw [aux_sym_5952, aux_sym_211]
      exact Matrix.det_eq_zero_of_row_eq_zero i fun k => by simp [h0])
    rw [aux_lem_585 𝒢.z h_step_11398 h_step_46070, (aux_sym_2961 _ _).1] at hI
    have hpos : 0 < w.norm (𝒢.z.val b) * w.norm (𝒢.z.val J) := by
      by_contra h
      push Not at h
      exact absurd (hI.trans (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hΛ) h))
        (by norm_num)
    have aux_sym_989 : 0 < w.norm (𝒢.z.val b) := lt_of_le_of_ne (aux_sym_2961 _ 1).2.2.1 fun h => by
      rw [← h, zero_mul] at hpos
      exact lt_irrefl _ hpos
    have h_step_33176 : 0 < w.norm (𝒢.z.val J) := lt_of_le_of_ne (aux_sym_2961 _ 1).2.2.1 fun h => by
      rw [← h, mul_zero] at hpos
      exact lt_irrefl _ hpos
    have aux_sym_5417 := Real.log_le_log one_pos hI
    rw [Real.log_one, Real.log_mul (by linarith) (by positivity), Real.log_mul aux_sym_989.ne' h_step_33176.ne']
      at aux_sym_5417
    have hzJ : 𝒢.z.val J ≠ 0 := fun h => by rw [h, h_step_28807] at h_step_33176; exact lt_irrefl _ h_step_33176
    have h_step_45245 : aux_sym_7846 𝒢.D (t ∘ I) ∈ 𝒢.z.A :=
      (aux_lem_15735 hR 𝒢 h_step_8352 h_step_14730 ha fun i => ht (I i)).1
    have hy0 : ∀ i, 𝒢.z.val (t (I i)) ≠ 0 := by
      have aux_sym_8200 : 𝒢.z.val J = 𝒢.z.val (aux_sym_7846 𝒢.D (t ∘ I)) * ∏ i, 𝒢.z.val (t (I i)) := by
        rw [aux_sym_5952, ← prod_eq_of_derivation_lem_10 𝒢.D (t ∘ I) aux_sym_9449,
          aux_lem_585 𝒢.z h_step_45245 (aux_lem_14696 𝒢.z Finset.univ (t ∘ I) fun i _ => htA _).1,
          (aux_lem_14696 𝒢.z Finset.univ (t ∘ I) fun i _ => htA _).2]
        rfl
      rw [aux_sym_8200] at hzJ
      exact fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hzJ) i (Finset.mem_univ i)
    obtain ⟨S, hS0, h_step_5812⟩ := aux_lem_3381 hPL w N (fun i => 𝒢.z.val (t (I i)))
      (fun i => h_step_50472 (I i)) hy0
    set u : Fin 𝒢.s → 𝒢.K := fun i => if i ∈ S then 1 + t (I i) else t (I i) with hu
    have h_step_33724 : ∀ i, u i ∈ 𝒢.z.A := fun i => by
      simp only [hu]
      split_ifs
      · exact 𝒢.z.A.add_mem 𝒢.z.A.one_mem (htA _)
      · exact htA _
    have aux_sym_1515 : 𝒢.z.val ∘ u =
        fun i => if i ∈ S then 1 + 𝒢.z.val (t (I i)) else 𝒢.z.val (t (I i)) := by
      funext i
      simp only [Function.comp_apply, hu]
      split_ifs
      · rw [aux_lem_530 𝒢.z 𝒢.z.A.one_mem (htA _), aux_lem_319]
      · rfl
    have h_step_7558 : ∀ i, 𝒢.z.val (u i) ≠ 0 := fun i => by
      have h := congrFun aux_sym_1515 i
      simp only [Function.comp_apply] at h
      rw [h]
      exact hS0 i
    have hu0 : ∀ i, u i ≠ 0 := fun i h0 => h_step_7558 i (by rw [h0, aux_sym_290])
    have h_step_4656 : aux_sym_211 𝒢.D u = J := by
      rw [aux_sym_5952, aux_sym_211, aux_sym_211]
      congr 1
      ext i k
      simp only [Matrix.of_apply, hu, Function.comp_apply]
      split_ifs <;> simp
    have h_step_2030 : aux_sym_7846 𝒢.D u * ∏ i, u i = J := (prod_eq_of_derivation_lem_10 𝒢.D u hu0).trans h_step_4656
    have h_step_1915 : ∏ i, u i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hu0 i
    have h_step_46586 : aux_sym_7846 𝒢.D u ∈ 𝒢.z.A := by
      rw [eq_div_of_mul_eq h_step_1915 h_step_2030, div_eq_mul_inv, ← Finset.prod_inv_distrib]
      exact 𝒢.z.A.mul_mem h_step_46070 (𝒢.z.A.prod_mem fun i _ => 𝒢.isLocal _ (h_step_33724 i) (h_step_7558 i))
    have h_step_46413 : aux_sym_7846 𝒢.D u ≠ 0 := fun h0 => h_step_35628 (by rw [← h_step_2030, h0, zero_mul])
    have h_step_4865 : 𝒢.z.val J = 𝒢.z.val (aux_sym_7846 𝒢.D u) * ∏ i, 𝒢.z.val (u i) := by
      rw [← h_step_2030, aux_lem_585 𝒢.z h_step_46586 (aux_lem_14696 𝒢.z Finset.univ _ fun i _ => h_step_33724 i).1,
        (aux_lem_14696 𝒢.z Finset.univ _ fun i _ => h_step_33724 i).2]
    have h_step_8231 : 𝒢.z.val (aux_sym_7846 𝒢.D u) ≠ 0 := fun h => hzJ (by rw [h_step_4865, h, zero_mul])
    have h_step_15334 : Real.log (w.norm (𝒢.z.val J)) = Real.log (w.norm (𝒢.z.val (aux_sym_7846 𝒢.D u))) +
        ∑ i, Real.log (w.norm (𝒢.z.val (u i))) := by
      rw [h_step_4865, (aux_sym_2961 _ _).1, norm_prod_eq_lem hPL w, Real.log_mul (norm_lt_lem_29 hPL w h_step_8231).ne'
        (Finset.prod_ne_zero_iff.2 fun i _ => (norm_lt_lem_29 hPL w (h_step_7558 i)).ne'),
        Real.log_prod fun i _ => (norm_lt_lem_29 hPL w (h_step_7558 i)).ne']
    have hsum : ∑ i, Real.log (w.norm (𝒢.z.val (u i))) =
        ∑ i, Real.log (w.norm (if i ∈ S then 1 + 𝒢.z.val (t (I i)) else 𝒢.z.val (t (I i)))) :=
      Finset.sum_congr rfl fun i _ => by rw [← Function.comp_apply (f := 𝒢.z.val), aux_sym_1515]
    refine ⟨u, fun i => ?_, h_step_46413, ?_⟩
    · simp only [hu]
      split_ifs
      · exact Or.inr ⟨I i, rfl⟩
      · exact Or.inl ⟨I i, rfl⟩
    · rw [aux_sym_1515, hN']
      linarith

end aux_sym_5167.V.AuxNs1303
