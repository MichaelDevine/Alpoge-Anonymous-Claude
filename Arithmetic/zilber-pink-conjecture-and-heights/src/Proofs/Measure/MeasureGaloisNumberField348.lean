module
public import Proofs.Measure.MeasureGaloisNumberField375
public import Proofs.Measure.MeasureGaloisNumberFieldLe356
public import Proofs.Measure.MeasureGaloisNumberFieldLe312
public import Proofs.Measure.MeasureGaloisNumberFieldLe409
public import Proofs.Ideal.IdealRingHomNnrealEq
public import Proofs.Measure.MeasureZmodDist68

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace AuxNs3684

private theorem aux_lem_26925 {n : ℕ} : AuxNs5949 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem of_nnreal_lem_191 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hb : AuxNs5949 n b) : AuxNs5949 n (a + b) := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ha
  obtain ⟨aux_sym_5336, ⟨C, hC⟩, aux_sym_3657, aux_sym_9236⟩ := hb
  refine ⟨fun m => (h1 m).add (aux_sym_5336 m), ⟨B + C, fun m μ => add_le_add (hB m μ) (hC m μ)⟩,
    fun m μ => add_le_add (h3 m μ) (aux_sym_3657 m μ), fun m hm => ?_⟩
  funext μ
  simp [h4 m hm, aux_sym_9236 m hm]

private theorem sum_of_nnreal_list_lem {n : ℕ} (l : List (σ → ℕ → ℝ → ℝ≥0)) (hl : ∀ a ∈ l, ∀ α, AuxNs5949 n (a α)) (α : σ) :
    AuxNs5949 n (l.sum α) := by
  induction l with
  | nil => exact aux_lem_26925
  | cons a l ih =>
    rw [List.sum_cons, Pi.add_apply]
    exact of_nnreal_lem_191 (hl a (by simp) α) (ih fun b hb => hl b (by simp [hb]))

private theorem sum_eq_of_zmod_nnreal_lem_7 (w : aux_sym_9833.AuxNs1686) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} (l : List (σ → ℕ → ℝ → ℝ≥0))
    (hl : ∀ a ∈ l, ∀ α, AuxNs5949 n (a α)) {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun o α => E α o) :
    w.aux_decl_413 P n l.sum E = (l.map fun a => w.aux_decl_413 P n a E).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => rw [List.sum_nil, List.map_nil, List.foldr_nil]; exact w.nnreal_eq_zero_of_zmod_lem P hP hE
  | cons a l ih =>
    have hl' : ∀ b ∈ l, ∀ α, AuxNs5949 n (b α) := fun b hb => hl b (by simp [hb])
    rw [List.sum_cons, w.aux_eq_lem_7198 P hP (hl a (by simp)) (sum_of_nnreal_list_lem l hl') hE, ih hl', List.map_cons,
      List.foldr_cons]

private theorem sum_eq_of_zmod_nnreal_lem_17 (w : aux_sym_9833.AuxNs1686) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} {ι : Type} (s : Finset ι)
    (a : ι → σ → ℕ → ℝ → ℝ≥0) (ha : ∀ i ∈ s, ∀ α, AuxNs5949 n (a i α)) {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)}
    (hE : AuxNs2909 fun o α => E α o) : w.aux_decl_413 P n (∑ i ∈ s, a i) E = aux_sym_4518 s fun i => w.aux_decl_413 P n (a i) E := by
  have hl : ∀ b ∈ s.toList.map a, ∀ α, AuxNs5949 n (b α) := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    exact ha i (Finset.mem_toList.1 hi)
  rw [← Finset.sum_map_toList, sum_eq_of_zmod_nnreal_lem_7 w P hP _ hl hE, List.map_map]
  rfl

private theorem aux_le_lem_5976 {S C : ℝ} (hS : 100 ≤ S) {k m : ℕ} (aux_sym_9143 : k ≤ m) (hC : C ≤ 100 ^ (m - k)) :
    C * S ^ k ≤ S ^ m := by
  have hS0 : 0 ≤ S := by linarith
  calc C * S ^ k ≤ 100 ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right hC (pow_nonneg hS0 k)
    _ ≤ S ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hS _) (pow_nonneg hS0 k)
    _ = S ^ m := by rw [← pow_add, Nat.sub_add_cancel aux_sym_9143]

private theorem log_le_lem_49 {ω : AuxNs26} {S G : ℝ} (hreg : aux_sym_9833.AuxNs6363 ω S G) :
    100 ≤ G ∧ 1 / G ≤ S⁻¹ ^ 9 ∧ S⁻¹ ^ 9 ≤ 1 ∧ S ^ 3 ≤ G ∧ S⁻¹ ^ 9 ≤ S⁻¹ ^ 2 ∧ G ^ 10 ≤ ω.Λ ∧
      G ^ 70 ≤ ω.Λ ∧ 0 ≤ Real.log G ∧ Real.log G ≤ S := by
  obtain ⟨hS, h_step_50900, aux_sym_5417, hΛ⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_step_49122 : (0 : ℝ) < S := by linarith
  have aux_sym_5406 : ∀ k : ℕ, k ≤ 50 → S ^ k ≤ G := fun k hk => (pow_le_pow_right₀ hS1 hk).trans h_step_50900
  have hG : 100 ≤ G := by
    have := aux_sym_5406 1 (by norm_num)
    rw [pow_one] at this
    linarith
  have aux_sym_4939 : (1 : ℝ) ≤ G := by linarith
  have hinv : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
  have h_step_6343 : 0 ≤ S⁻¹ := inv_nonneg.2 h_step_49122.le
  refine ⟨hG, ?_, pow_le_one₀ h_step_6343 hinv, aux_sym_5406 3 (by norm_num), pow_le_pow_of_le_one h_step_6343 hinv (by norm_num),
    (pow_le_pow_right₀ aux_sym_4939 (by norm_num)).trans hΛ, (pow_le_pow_right₀ aux_sym_4939 (by norm_num)).trans hΛ,
    Real.log_nonneg aux_sym_4939, aux_sym_5417⟩
  rw [inv_pow, ← one_div]
  exact one_div_le_one_div_of_le (pow_pos h_step_49122 9) (aux_sym_5406 9 (by norm_num))


theorem of_zmod_lem_36 {w : AuxNs1686 L} {P : Nat.Primes} {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)}
    {V : σ → aux_sym_1797 → 𝓞 L} (h : w.AuxNs1163 P n τ E V) : w.AuxNs1163 P n (4 * τ) E V :=
  ⟨h.1, fun α => (h.2 α).trans (by linarith)⟩

private theorem aux_le_lem_8962 {S : ℝ} (hS : 0 ≤ S) : 0 ≤ aux_sym_358 S := pow_nonneg (inv_nonneg.2 hS) _

private theorem aux_le_lem_7997 {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) : w.aux_sym_9065 ≤ S :=
  (le_self_pow₀ (by linarith [w.fld_2853.hundred]) (by norm_num)).trans hreg.2.2

private theorem eq_of_nnreal_lem_264 {w : AuxNs1686 L} {P : Nat.Primes} (c : ℝ≥0) (y : w.W.M.F) :
    w.aux_sym_27 P (c • y) = c • w.aux_sym_27 P y := by
  unfold AuxNs1686.aux_sym_27
  split_ifs
  · exact aux_sym_5890.eq_of_nnreal_lem_449 _ c y
  · simp

end AuxNs3684

open AuxNs3684

theorem AuxNs1686.AuxNs3528.add {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → aux_sym_1797 → 𝓞 L} (ha : w.AuxNs5212 ω S n a V) (hb : w.AuxNs5212 ω S n b V)
    (hab : w.AuxNs5212 ω S n (a + b) V) {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (he : e ≤ 1) (aux_sym_7719 : e' ≤ 1)
    (h : w.AuxNs3528 ω S n a V B e) (h' : w.AuxNs3528 ω S n b V B' e') :
    w.AuxNs3528 ω S n (a + b) V (B + B' + S ^ 30) (e + e' + 1 / S) := by
  obtain ⟨hG, h_step_2080, hδ1, h_step_46178, hδ2, h_step_7955, -, h_step_46413, h_step_39578⟩ := log_le_lem_49 hreg.1
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have h_step_13127 : w.aux_sym_9065 ≤ S := aux_le_lem_7997 hreg
  have hc0 : (0 : ℝ) ≤ w.aux_sym_9065 := by linarith [w.fld_2853.hundred]
  have h_step_50900 : S ≤ G := (le_self_pow₀ (by linarith) (by norm_num)).trans h_step_46178
  obtain ⟨y, f, hy, aux_sym_706, hfe, hf⟩ := h
  obtain ⟨y', f', hy', h_step_14599, h_step_17430, hf'⟩ := h'
  obtain ⟨z, hz, -, h_step_9658⟩ := dist_log_le_lem_26 w ω hreg.2.1 hG (h_step_13127.trans h_step_50900) h_step_2080 hδ1 h_step_46178 h_step_46178 hB hB' h_step_7955 hy hy'
  classical
  have h_step_9502 : ∀ P ∈ ω.S, ∃ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.AuxNs1163 P n (aux_sym_358 S) E V :=
    fun P hP => (hab.2.2 P hP).2.2.2
  let E : (P : Nat.Primes) → σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then (h_step_9502 P hP).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w.AuxNs1163 P n (aux_sym_358 S) (E P) V := fun P hP => by
    simp only [E, dif_pos hP]
    exact (h_step_9502 P hP).choose_spec
  have aux_sym_6639 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ (by linarith)
  have hR : S ^ 3 + S ^ 3 + S⁻¹ ^ 9 ≤ S ^ 7 := by
    have := aux_le_lem_5976 (C := 3) hS (k := 3) (m := 7) (by norm_num) (by norm_num)
    linarith
  have h_step_18966 : ω.AuxNs6603 (S⁻¹ ^ 9) fun P =>
      dist (w.aux_sym_27 P z) (w.aux_sym_345.aux_decl_413 P n ((a + b) P) (E P)) ≤ (f P + f' P) + S⁻¹ ^ 2 := by
    refine AuxNs26.AuxNs6603.mono ω h_step_9658 le_rfl fun P hP hQ => ?_
    have h7 : 7 ≤ (P : ℕ) := ω.aux_sym_9979 P hP
    have hsum : w.aux_sym_345.aux_decl_413 P n ((a + b) P) (E P) = w.aux_sym_345.aux_decl_413 P n (a P) (E P) ⊞₂ w.aux_sym_345.aux_decl_413 P n (b P) (E P) :=
      w.aux_sym_345.aux_eq_lem_7198 P h7 (ha.2.2 P hP).1 (hb.2.2 P hP).1 (hE P hP).1
    rw [hsum]
    calc dist (w.aux_sym_27 P z) (w.aux_sym_345.aux_decl_413 P n (a P) (E P) ⊞₂ w.aux_sym_345.aux_decl_413 P n (b P) (E P))
        ≤ dist (w.aux_sym_27 P z) (w.aux_sym_27 P y ⊞₂ w.aux_sym_27 P y') +
            dist (w.aux_sym_27 P y ⊞₂ w.aux_sym_27 P y') (w.aux_sym_345.aux_decl_413 P n (a P) (E P) ⊞₂ w.aux_sym_345.aux_decl_413 P n (b P) (E P)) :=
          dist_triangle _ _ _
      _ ≤ S⁻¹ ^ 9 + (f P + f' P) :=
          add_le_add hQ.1 ((aux_sym_10020.dist_lem_19 _ _ _ _).trans
            (add_le_add (hf P hP _ (hE P hP)) (hf' P hP _ (hE P hP))))
      _ ≤ (f P + f' P) + S⁻¹ ^ 2 := by linarith
  have aux_sym_1561 : ∑ P ∈ ω.S, ω.w P * (f P + f' P) ≤ e + e' := by
    simp only [mul_add, Finset.sum_add_distrib]
    linarith
  obtain ⟨u, g, hu, hg0, h_step_40500, hg⟩ := w.of_zmod_dist_lem_12 hreg hab hz hR E
    (fun P hP => of_zmod_lem_36 (aux_le_lem_8962 hS0) (hE P hP)) (fun P => add_nonneg (aux_sym_706 P) (h_step_14599 P))
    (by linarith) aux_sym_1561 h_step_18966
  refine ⟨u, g, hu.mono le_rfl ?_, hg0, h_step_40500, hg⟩
  have h_step_38790 := aux_le_lem_5976 (C := 30) hS (k := 5) (m := 30) (by norm_num) (by norm_num)
  have h1 : 10 * w.aux_sym_9065 * (S ^ 3 + S ^ 3 + 1) ≤ 10 * S * (3 * S ^ 3) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hmul : 10 * w.aux_sym_9065 * (S ^ 3 + S ^ 3 + 1) * Real.log G ≤ 10 * S * (3 * S ^ 3) * S :=
    mul_le_mul h1 h_step_39578 h_step_46413 (by rw [show 10 * S * (3 * S ^ 3) = 30 * S ^ 4 by ring]; positivity)
  have h_step_35653 : 10 * S * (3 * S ^ 3) * S = 30 * S ^ 5 := by ring
  linarith

theorem AuxNs1686.AuxNs3528.smul {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → aux_sym_1797 → 𝓞 L} (ha : w.AuxNs5212 ω S n a V) {c : ℝ≥0} (hc : (c : ℝ) ≤ S)
    (hca : w.AuxNs5212 ω S n (c • a) V) {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (hce : c * e ≤ 1)
    (h : w.AuxNs3528 ω S n a V B e) :
    w.AuxNs3528 ω S n (c • a) V (c * B) (c * e + 1 / S) := by
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  obtain ⟨y, f, hy, aux_sym_706, hfe, hf⟩ := h
  classical
  have h_step_9502 : ∀ P ∈ ω.S, ∃ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.AuxNs1163 P n (aux_sym_358 S) E V :=
    fun P hP => (hca.2.2 P hP).2.2.2
  let E : (P : Nat.Primes) → σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then (h_step_9502 P hP).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w.AuxNs1163 P n (aux_sym_358 S) (E P) V := fun P hP => by
    simp only [E, dif_pos hP]
    exact (h_step_9502 P hP).choose_spec
  have hR : (c : ℝ) * S ^ 3 ≤ S ^ 7 := by
    have h4 := aux_le_lem_5976 (C := 1) hS (k := 4) (m := 7) (by norm_num) (by norm_num)
    have : (c : ℝ) * S ^ 3 ≤ S * S ^ 3 := mul_le_mul_of_nonneg_right hc (pow_nonneg hS0 3)
    have h_step_35653 : S * S ^ 3 = 1 * S ^ 4 := by ring
    linarith
  have h_step_18966 : ω.AuxNs6603 (S⁻¹ ^ 9) fun P =>
      dist (w.aux_sym_27 P (c • y)) (w.aux_sym_345.aux_decl_413 P n ((c • a) P) (E P)) ≤ c * f P + S⁻¹ ^ 2 := by
    refine AuxNs26.AuxNs6603.mono ω (AuxNs26.aux_lem_2689 ω fun P hP => ?_) (by positivity) fun _ _ hQ => hQ
    have h7 : 7 ≤ (P : ℕ) := ω.aux_sym_9979 P hP
    rw [eq_of_nnreal_lem_264, show (c • a) P = c • a P from rfl,
      w.aux_sym_345.eq_of_nnreal_lem_142 P h7 (ha.2.2 P hP).1 c (hE P hP).1]
    erw [aux_sym_10020.dist_eq_of_nnreal_lem]
    have := mul_le_mul_of_nonneg_left (hf P hP _ (hE P hP)) (NNReal.coe_nonneg c)
    have : (0 : ℝ) ≤ S⁻¹ ^ 2 := by positivity
    linarith
  have aux_sym_1561 : ∑ P ∈ ω.S, ω.w P * (c * f P) ≤ c * e := by
    have : ∑ P ∈ ω.S, ω.w P * (c * f P) = c * ∑ P ∈ ω.S, ω.w P * f P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hfe (NNReal.coe_nonneg c)
  exact w.of_zmod_dist_lem_12 hreg hca (hy.smul c) hR E (fun P hP => of_zmod_lem_36 (aux_le_lem_8962 hS0) (hE P hP))
    (fun P => mul_nonneg (NNReal.coe_nonneg c) (aux_sym_706 P)) (by linarith) aux_sym_1561 h_step_18966

theorem AuxNs1686.AuxNs3528.of_nnreal_lem_322 {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} (hS : 0 ≤ S) (hω : w.AuxStruct101 ω) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : ∀ P ∈ ω.S, ∀ α, AuxNs5949 n (a P α)) {V : σ → aux_sym_1797 → 𝓞 L} {c : ℝ≥0}
    (hc : c ≤ 1) {B e : ℝ} (h : w.AuxNs3528 ω S n a V B e) :
    w.AuxNs3528 ω S n (c • a) V (c * B) (c * e) := by
  obtain ⟨y, f, hy, aux_sym_706, hfe, hf⟩ := h
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  refine ⟨c • y, fun P => c * f P, (hy.smul c).mono ?_ le_rfl, fun P => mul_nonneg (NNReal.coe_nonneg c) (aux_sym_706 P),
    ?_, fun P hP E hE => ?_⟩
  · have := mul_le_mul_of_nonneg_right hc1 (pow_nonneg hS 3)
    linarith
  · have : ∑ P ∈ ω.S, ω.w P * (c * f P) = c * ∑ P ∈ ω.S, ω.w P * f P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hfe (NNReal.coe_nonneg c)
  · rw [eq_of_nnreal_lem_264, show (c • a) P = c • a P from rfl, w.aux_sym_345.eq_of_nnreal_lem_142 P (ω.aux_sym_9979 P hP) (ha P hP) c hE.1]
    erw [aux_sym_10020.dist_eq_of_nnreal_lem]
    exact mul_le_mul_of_nonneg_left (hf P hP E hE) (NNReal.coe_nonneg c)

theorem AuxNs1686.AuxNs3528.aux_sym_39 {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n : ℕ} {ι : Type}
    (s : Finset ι) (hs : (s.card : ℝ) ≤ S) {a : ι → Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → aux_sym_1797 → 𝓞 L}
    (ha : ∀ i ∈ s, w.AuxNs5212 ω S n (a i) V) (hsum : w.AuxNs5212 ω S n (∑ i ∈ s, a i) V) {B e : ι → ℝ}
    (hB : ∀ i ∈ s, B i ≤ G) (hBs : ∑ i ∈ s, B i ≤ G) (he : ∀ i ∈ s, e i ≤ 1)
    (h : ∀ i ∈ s, w.AuxNs3528 ω S n (a i) V (B i) (e i)) :
    w.AuxNs3528 ω S n (∑ i ∈ s, a i) V (∑ i ∈ s, B i + S ^ 30) (∑ i ∈ s, e i + 1 / S) := by
  obtain ⟨hG, h_step_2080, hδ1, h_step_46178, hδ2, -, h_step_52305, h_step_46413, h_step_39578⟩ := log_le_lem_49 hreg.1
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have h_step_13127 : w.aux_sym_9065 ≤ S := aux_le_lem_7997 hreg
  have hc0 : (0 : ℝ) ≤ w.aux_sym_9065 := by linarith [w.fld_2853.hundred]
  have h_step_50900 : S ≤ G := (le_self_pow₀ (by linarith) (by norm_num)).trans h_step_46178
  classical
  simp only [AuxNs1686.AuxNs3528, AuxNs1686.AuxNs524] at h
  choose! y f hy aux_sym_706 hfe hf using h
  obtain ⟨z, hz, -, h_step_9658⟩ := dist_log_le_of_finset_lem w ω hreg.2.1 hG (h_step_13127.trans h_step_50900) h_step_2080 hδ1 s (hs.trans h_step_50900)
    (R := fun _ => S ^ 3) hy (fun _ _ => h_step_46178) hB h_step_52305
  have h_step_9502 : ∀ P ∈ ω.S, ∃ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.AuxNs1163 P n (aux_sym_358 S) E V :=
    fun P hP => (hsum.2.2 P hP).2.2.2
  let E : (P : Nat.Primes) → σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then (h_step_9502 P hP).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w.AuxNs1163 P n (aux_sym_358 S) (E P) V := fun P hP => by
    simp only [E, dif_pos hP]
    exact (h_step_9502 P hP).choose_spec
  have hcard0 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  have h_step_5128 : ∑ _i ∈ s, S ^ 3 = s.card * S ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
  have aux_sym_2784 : s.card * S ^ 3 ≤ S ^ 4 := by
    have := mul_le_mul_of_nonneg_right hs (pow_nonneg hS0 3)
    have h_step_35653 : S * S ^ 3 = S ^ 4 := by ring
    linarith
  have h_step_38871 : (1 : ℝ) ≤ S ^ 4 := one_le_pow₀ (by linarith)
  have hR : ∑ _i ∈ s, S ^ 3 + S⁻¹ ^ 9 ≤ S ^ 7 := by
    have := aux_le_lem_5976 (C := 2) hS (k := 4) (m := 7) (by norm_num) (by norm_num)
    rw [h_step_5128]
    linarith
  have h_step_18966 : ω.AuxNs6603 (S⁻¹ ^ 9) fun P =>
      dist (w.aux_sym_27 P z) (w.aux_sym_345.aux_decl_413 P n ((∑ i ∈ s, a i) P) (E P)) ≤ (∑ i ∈ s, f i P) + S⁻¹ ^ 2 := by
    refine AuxNs26.AuxNs6603.mono ω h_step_9658 le_rfl fun P hP hQ => ?_
    have h7 : 7 ≤ (P : ℕ) := ω.aux_sym_9979 P hP
    rw [Finset.sum_apply, sum_eq_of_zmod_nnreal_lem_17 w.aux_sym_345 P h7 s (fun i => a i P)
      (fun i hi => ((ha i hi).2.2 P hP).1) (hE P hP).1]
    calc dist (w.aux_sym_27 P z) (aux_sym_4518 s fun i => w.aux_sym_345.aux_decl_413 P n (a i P) (E P))
        ≤ dist (w.aux_sym_27 P z) (aux_sym_4518 s fun i => w.aux_sym_27 P (y i)) +
            dist (aux_sym_4518 s fun i => w.aux_sym_27 P (y i)) (aux_sym_4518 s fun i => w.aux_sym_345.aux_decl_413 P n (a i P) (E P)) :=
          dist_triangle _ _ _
      _ ≤ S⁻¹ ^ 9 + ∑ i ∈ s, f i P :=
          add_le_add hQ ((dist_sum_le_of_finset_lem_2 s _ _).trans (Finset.sum_le_sum fun i hi => hf i hi P hP _ (hE P hP)))
      _ ≤ (∑ i ∈ s, f i P) + S⁻¹ ^ 2 := by linarith
  have aux_sym_1561 : ∑ P ∈ ω.S, ω.w P * ∑ i ∈ s, f i P ≤ ∑ i ∈ s, e i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i hi => hfe i hi
  have aux_sym_2136 : ∑ i ∈ s, e i ≤ S + 1 := by
    have : ∑ i ∈ s, e i ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum he
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    linarith
  obtain ⟨u, g, hu, hg0, h_step_40500, hg⟩ := w.of_zmod_dist_lem_12 hreg hsum hz hR E
    (fun P hP => of_zmod_lem_36 (aux_le_lem_8962 hS0) (hE P hP)) (fun P => Finset.sum_nonneg fun i hi => aux_sym_706 i hi P)
    aux_sym_2136 aux_sym_1561 h_step_18966
  refine ⟨u, g, hu.mono le_rfl ?_, hg0, h_step_40500, hg⟩
  have h_step_38790 := aux_le_lem_5976 (C := 400) hS (k := 7) (m := 30) (by norm_num) (by norm_num)
  have h_step_54353 : (0 : ℝ) ≤ ∑ _i ∈ s, S ^ 3 + 1 := by
    rw [h_step_5128]
    nlinarith [pow_nonneg hS0 3]
  have hA : (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) ≤ S * (2 * S ^ 4) := by
    rw [h_step_5128]
    exact mul_le_mul hs (by linarith) (by positivity) hS0
  have h_step_31711 : 200 * w.aux_sym_9065 * (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) ≤ 200 * S * (S * (2 * S ^ 4)) := by
    have : 200 * w.aux_sym_9065 * (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) =
        (200 * w.aux_sym_9065) * ((s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1)) := by ring
    rw [this]
    exact mul_le_mul (by linarith) hA (mul_nonneg hcard0 h_step_54353) (by linarith)
  have hmul : 200 * w.aux_sym_9065 * (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) * Real.log G ≤
      200 * S * (S * (2 * S ^ 4)) * S :=
    mul_le_mul h_step_31711 h_step_39578 h_step_46413 (by rw [show 200 * S * (S * (2 * S ^ 4)) = 400 * S ^ 6 by ring]; positivity)
  have h_step_35653 : 200 * S * (S * (2 * S ^ 4)) * S = 400 * S ^ 7 := by ring
  linarith

end aux_sym_9833.Field.AuxNs305
