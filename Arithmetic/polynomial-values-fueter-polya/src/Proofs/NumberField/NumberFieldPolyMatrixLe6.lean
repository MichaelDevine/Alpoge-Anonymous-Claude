module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation65
public import Proofs.NumberField.NumberFieldPlaceFinrankLt5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157

section auxDef_11839
variable {F : Type} [Field F] [NumberField F]

private theorem log_le_lem_824 : Real.log 2 ≤ 1 := by
  have := Real.log_two_lt_d9
  norm_num at this
  linarith

private theorem sum_le_of_finset_lem_67 {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (ht (f i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [aux_le_lem_992 (f a) (∑ i ∈ s, f i)]

private theorem aux_le_lem_4581 (n : ℕ) : ht (n : F) ≤ n := by
  have h := log_lem_44 (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  have h1 : (0 : ℝ) < max |((n : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  refine (Real.log_le_sub_one_of_pos h1).trans ?_
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg n)]
  rcases le_total (n : ℝ) 1 with h2 | h2
  · rw [max_eq_right h2]; simp
  · rw [max_eq_left h2]; linarith

private def AuxNs5898 (H : ℝ) (p : F[X]) (s : ℕ) : Prop :=
  p.natDegree ≤ s ∧ ∀ j, ht (p.coeff j) ≤ s * (1 + H)

private theorem AuxNs5898.mono {H : ℝ} (hH : 0 ≤ H) {p : F[X]} {s s' : ℕ} (h : AuxNs5898 H p s)
    (hs : s ≤ s') : AuxNs5898 H p s' :=
  ⟨h.1.trans hs, fun j => (h.2 j).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by linarith))⟩

private theorem AuxNs5898.C {H : ℝ} {x : F} {s : ℕ} (hx : ht x ≤ s * (1 + H)) :
    AuxNs5898 H (Polynomial.C x) s := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_C]
  split_ifs
  · exact hx
  · rw [aux_sym_2091]; exact (aux_sym_6339 x).trans hx

private theorem AuxNs5898.aux_sym_191 {H : ℝ} {p : F[X]} {s : ℕ} (h : AuxNs5898 H p s) : AuxNs5898 H (-p) s :=
  ⟨by rw [natDegree_neg]; exact h.1, fun j => by rw [coeff_neg, aux_sym_1665]; exact h.2 j⟩

private theorem AuxNs5898.add {H : ℝ} (hH : 0 ≤ H) {p q : F[X]} {a b : ℕ} (hp : AuxNs5898 H p a)
    (hq : AuxNs5898 H q b) : AuxNs5898 H (p + q) (a + b + 1) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le (by have := hp.1; omega) (by have := hq.1; omega)),
    fun j => ?_⟩
  rw [coeff_add]
  have h1 := aux_le_lem_992 (p.coeff j) (q.coeff j)
  have h2 := log_le_lem_824
  have h3 := hp.2 j
  have h4 := hq.2 j
  push_cast
  nlinarith

private theorem AuxNs5898.aux_sym_60 {H : ℝ} (hH : 0 ≤ H) {p q : F[X]} {a b : ℕ} (hp : AuxNs5898 H p a)
    (hq : AuxNs5898 H q b) : AuxNs5898 H (p - q) (a + b + 1) := by
  rw [sub_eq_add_neg]
  exact hp.add hH hq.aux_sym_191

private theorem AuxNs5898.mul {H : ℝ} (hH : 0 ≤ H) {p q : F[X]} {a b : ℕ} (hp : AuxNs5898 H p a)
    (hq : AuxNs5898 H q b) : AuxNs5898 H (p * q) ((a + b + 1) ^ 2) := by
  have hpd := hp.1
  have h_step_8192 := hq.1
  refine ⟨?_, fun j => ?_⟩
  · calc (p * q).natDegree ≤ p.natDegree + q.natDegree := natDegree_mul_le
      _ ≤ a + b := by omega
      _ ≤ (a + b + 1) ^ 2 := by nlinarith
  · rcases le_or_gt j (a + b) with hj | hj
    · rw [coeff_mul]
      refine (sum_le_of_finset_lem_67 _ _).trans ?_
      have hcard : ((Finset.HasAntidiagonal.antidiagonal j).card : ℝ) ≤ a + b + 1 := by
        rw [Finset.Nat.card_antidiagonal]
        exact_mod_cast (by omega : j + 1 ≤ a + b + 1)
      have h_step_12338 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal j,
          ht (p.coeff x.1 * q.coeff x.2) + Real.log 2 ≤ (a + b + 1 : ℝ) * (1 + H) := by
        intro x _
        have h1 := aux_sym_8418 (p.coeff x.1) (q.coeff x.2)
        have h2 := hp.2 x.1
        have h3 := hq.2 x.2
        have h4 := log_le_lem_824
        nlinarith
      have hpos : (0 : ℝ) ≤ (a + b + 1 : ℝ) * (1 + H) := by positivity
      calc _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, ((a + b + 1 : ℝ) * (1 + H)) :=
            Finset.sum_le_sum h_step_12338
        _ = (Finset.HasAntidiagonal.antidiagonal j).card * ((a + b + 1 : ℝ) * (1 + H)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (a + b + 1 : ℝ) * ((a + b + 1 : ℝ) * (1 + H)) :=
          mul_le_mul_of_nonneg_right hcard hpos
        _ = (((a + b + 1) ^ 2 : ℕ) : ℝ) * (1 + H) := by push_cast; ring
    · rw [coeff_eq_zero_of_natDegree_lt (by
        calc (p * q).natDegree ≤ p.natDegree + q.natDegree := natDegree_mul_le
          _ < j := by omega), aux_sym_2091]
      positivity

private theorem AuxNs5898.aux_lem_224 {H : ℝ} (hH : 0 ≤ H) {p : F[X]} {a : ℕ} (hp : AuxNs5898 H p a) :
    AuxNs5898 H (Polynomial.derivative p) (2 * a) := by
  have hpd := hp.1
  refine ⟨(natDegree_derivative_le p).trans (by omega), fun j => ?_⟩
  rw [coeff_derivative]
  rcases le_or_gt (j + 1) a with hj | hj
  · have h1 := aux_sym_8418 (p.coeff (j + 1)) ((j : F) + 1)
    have h2 : ht ((j : F) + 1) ≤ a := by
      have := aux_le_lem_4581 (F := F) (j + 1)
      push_cast at this
      exact this.trans (by exact_mod_cast hj)
    have h3 := hp.2 (j + 1)
    have h4 : (a : ℝ) ≤ a * (1 + H) := by nlinarith
    push_cast
    linarith
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, aux_sym_2091]
    positivity

private theorem AuxNs5898.aux_sym_39 {H : ℝ} (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (f : ι → F[X]) {a : ℕ}
    (hf : ∀ i ∈ s, AuxNs5898 H (f i) a) : AuxNs5898 H (∑ i ∈ s, f i) (s.card * (a + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun j => by simp⟩
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
    have h1 := hf x (Finset.mem_insert_self _ _)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (h1.add hH h2).mono hH (by nlinarith)

private theorem AuxNs5898.aux_decl_100 {H : ℝ} (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (f : ι → F[X]) {a : ℕ}
    (hf : ∀ i ∈ s, AuxNs5898 H (f i) a) : AuxNs5898 H (∏ i ∈ s, f i) ((a + 4) ^ (3 ^ s.card)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, pow_one]
    rw [← Polynomial.C_1]
    exact AuxNs5898.C (by rw [aux_sym_7452]; positivity)
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have h1 := hf x (Finset.mem_insert_self _ _)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine (h1.mul hH h2).mono hH ?_
    set X := (a + 4) ^ (3 ^ s.card) with h_step_47152
    have hX : a + 4 ≤ X := Nat.le_self_pow (by positivity) _
    have h_step_31342 : (a + 4) ^ (3 ^ (s.card + 1)) = X ^ 3 := by
      rw [h_step_47152, ← pow_mul, pow_succ]
    rw [h_step_31342]
    have h5 : a + X + 1 ≤ 2 * X := by omega
    calc (a + X + 1) ^ 2 ≤ (2 * X) ^ 2 := Nat.pow_le_pow_left h5 2
      _ = 4 * X ^ 2 := by ring
      _ ≤ X * X ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = X ^ 3 := by ring

private theorem AuxNs5898.det {H : ℝ} (hH : 0 ≤ H) {n : ℕ} (M : Matrix (Fin n) (Fin n) F[X]) {a : ℕ}
    (hM : ∀ i j, AuxNs5898 H (M i j) a) :
    AuxNs5898 H M.det (n.factorial * ((a + 4) ^ (3 ^ n) + 1)) := by
  rw [Matrix.det_apply]
  have h := AuxNs5898.aux_sym_39 hH Finset.univ
    (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ • ∏ i, M (σ i) i) (a := (a + 4) ^ (3 ^ n))
    (fun σ _ => by
      have hp := AuxNs5898.aux_decl_100 hH Finset.univ (fun i => M (σ i) i) (fun i _ => hM _ _)
      rw [Finset.card_univ, Fintype.card_fin] at hp
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · rw [h, one_smul]; exact hp
      · rw [h, Units.neg_smul, one_smul]; exact hp.aux_sym_191)
  rwa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h

private theorem AuxNs5898.aux_decl_64 {H : ℝ} (hH : 0 ≤ H) {n : ℕ} (M : Matrix (Fin n) (Fin n) F[X])
    {a : ℕ} (hM : ∀ i j, AuxNs5898 H (M i j) a) (i j : Fin n) :
    AuxNs5898 H (M.adjugate i j) (n.factorial * ((a + 4) ^ (3 ^ n) + 1)) := by
  classical
  rw [Matrix.adjugate_apply]
  refine AuxNs5898.det hH _ (fun i' j' => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · rw [← Polynomial.C_1]; exact AuxNs5898.C (by rw [aux_sym_7452]; positivity)
    · rw [← Polynomial.C_0]; exact AuxNs5898.C (by rw [aux_sym_2091]; positivity)
  · exact hM i' j'

private theorem AuxNs5898.eval_le_of_poly_lem_13 {H : ℝ} (hH : 0 ≤ H) {p : F[X]} {s : ℕ} (hp : AuxNs5898 H p s) {c : F}
    (hc : ht c ≤ H) : ht (p.eval c) ≤ (((s + 1) * (2 * s + 1) : ℕ) : ℝ) * (1 + H) := by
  rw [eval_eq_sum_range' (n := s + 1) (by have := hp.1; omega)]
  refine (sum_le_of_finset_lem_67 _ _).trans ?_
  have h_step_12338 : ∀ i ∈ Finset.range (s + 1),
      ht (p.coeff i * c ^ i) + Real.log 2 ≤ (2 * s + 1 : ℝ) * (1 + H) := by
    intro i hi
    have hi' : (i : ℝ) ≤ s := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := aux_sym_8418 (p.coeff i) (c ^ i)
    rw [aux_eq_lem_12976] at h1
    have h2 := hp.2 i
    have h0 := aux_sym_6339 c
    have h3 : (i : ℝ) * ht c ≤ s * (1 + H) := by nlinarith
    have := log_le_lem_824
    nlinarith
  calc _ ≤ ∑ i ∈ Finset.range (s + 1), ((2 * s + 1 : ℝ) * (1 + H)) := Finset.sum_le_sum h_step_12338
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end auxDef_11839

section h_step_48602
variable {F : Type} [Field F] [NumberField F]

private def aux_sym_9263 (A n s₀ : ℕ) : ℕ → ℕ
  | 0 => s₀
  | k + 1 => ((2 * aux_sym_9263 A n s₀ k + A + 1) ^ 2 +
      ((k + 1 + aux_sym_9263 A n s₀ k + 1) ^ 2 + 2 * A + 1) ^ 2 + 1) +
      n * ((aux_sym_9263 A n s₀ k + A + 1) ^ 2 + 1) + 1

private theorem of_poly_lem_127 {H : ℝ} (hH : 0 ≤ H) (m : ℕ)
    (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F[X]) (A s₀ : ℕ) (l : Fin (m + 1))
    (hΔ : AuxNs5898 H (polyDetDef_2 m T) A) (hQ : ∀ b a, AuxNs5898 H (polyMatrixSumDef m T b a) A)
    (h0 : ∀ a, AuxNs5898 H (polyMatrixDef_3 m T l a) s₀) (k : ℕ) :
    ∀ a, AuxNs5898 H (aux_sym_8512 m T l k a) (aux_sym_9263 A (m + 1) s₀ k) := by
  induction k with
  | zero => intro a; simpa [aux_sym_8512, aux_sym_9263] using h0 a
  | succ k ih =>
    intro a
    simp only [aux_sym_8512, aux_sym_9263]
    have hcast : ((k + 1 : ℕ) : F[X]) = Polynomial.C ((k + 1 : ℕ) : F) :=
      (map_natCast Polynomial.C (k + 1)).symm
    have hk : AuxNs5898 H (((k + 1 : ℕ) : F[X])) (k + 1) := by
      rw [hcast]
      refine AuxNs5898.C ((aux_le_lem_4581 _).trans ?_)
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    have t1 := ((ih a).aux_lem_224 hH).mul hH hΔ
    have t2 := (hk.mul hH (ih a)).mul hH (hΔ.aux_lem_224 hH)
    have aux_sym_9222 := AuxNs5898.aux_sym_39 hH Finset.univ
      (fun b => aux_sym_8512 m T l k b * polyMatrixSumDef m T b a)
      (fun b _ => (ih b).mul hH (hQ b a))
    rw [Finset.card_univ, Fintype.card_fin] at aux_sym_9222
    exact (t1.aux_sym_60 hH t2).add hH aux_sym_9222

private theorem aux_le_lem_5912 (A n s₀ K W : ℕ) (hn : n ≤ A) (hA : A + K + 2 ≤ W) (hs : s₀ ≤ W)
    (hW : 32768 ≤ W) : ∀ k ≤ K, aux_sym_9263 A n s₀ k ≤ W ^ (6 ^ k) := by
  intro k
  induction k with
  | zero => intro _; simpa [aux_sym_9263] using hs
  | succ k ih =>
    intro hk
    have hs' := ih (by omega)
    have hX : W ≤ W ^ (6 ^ k) := Nat.le_self_pow (by positivity) _
    have h_step_40211 : W ^ (6 ^ (k + 1)) = (W ^ (6 ^ k)) ^ 6 := by rw [← pow_mul, pow_succ]
    rw [aux_sym_9263, h_step_40211]
    generalize W ^ (6 ^ k) = X at hs' hX
    generalize aux_sym_9263 A n s₀ k = s at hs'
    have e1 : 2 * s + A + 1 ≤ 8 * X := by omega
    have e2 : k + 1 + s + 1 ≤ 8 * X := by omega
    have aux_sym_7858 : 2 * A ≤ 8 * X := by omega
    have aux_sym_755 : n ≤ 8 * X := by omega
    have aux_sym_6595 : s + A + 1 ≤ 8 * X := by omega
    have aux_sym_8197 : 1 ≤ 8 * X := by omega
    have hU : 32768 ≤ 8 * X := by omega
    generalize aux_sym_6465 : 8 * X = U at e1 e2 aux_sym_7858 aux_sym_755 aux_sym_6595 aux_sym_8197 hU
    have step : ((2 * s + A + 1) ^ 2 + ((k + 1 + s + 1) ^ 2 + 2 * A + 1) ^ 2 + 1) +
        n * ((s + A + 1) ^ 2 + 1) + 1 ≤
          (U ^ 2 + (U ^ 2 + U + U) ^ 2 + 1) + U * (U ^ 2 + 1) + 1 := by
      gcongr
    have a1 : U ≤ U ^ 2 := Nat.le_self_pow (by norm_num) U
    have a2 : U ^ 2 ≤ U ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have a3 : U ^ 3 ≤ U ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have aux_sym_6438 : 32 * U ^ 4 ≤ U ^ 5 := by
      calc 32 * U ^ 4 ≤ U * U ^ 4 := Nat.mul_le_mul_right _ (by omega)
        _ = U ^ 5 := by ring
    have p1 : (U ^ 2 + U + U) ^ 2 ≤ 4 * U ^ 4 := by
      have h : U ^ 2 + U + U ≤ 2 * U ^ 2 := by
        have : 2 * U ≤ U ^ 2 := by
          calc 2 * U ≤ U * U := Nat.mul_le_mul_right _ (by omega)
            _ = U ^ 2 := by ring
        omega
      calc (U ^ 2 + U + U) ^ 2 ≤ (2 * U ^ 2) ^ 2 := Nat.pow_le_pow_left h 2
        _ = 4 * U ^ 4 := by ring
    have p2 : U * (U ^ 2 + 1) = U ^ 3 + U := by ring
    have aux_sym_8159 : (U ^ 2 + (U ^ 2 + U + U) ^ 2 + 1) + U * (U ^ 2 + 1) + 1 ≤ U ^ 5 := by
      rw [p2]
      have : 1 ≤ U ^ 4 := le_trans (by omega) (a1.trans (a2.trans a3))
      linarith
    have hfin : U ^ 5 ≤ X ^ 6 := by
      rw [← aux_sym_6465]
      have : 8 ^ 5 * X ^ 5 ≤ X * X ^ 5 := Nat.mul_le_mul_right _ (by norm_num; omega)
      calc (8 * X) ^ 5 = 8 ^ 5 * X ^ 5 := by ring
        _ ≤ X * X ^ 5 := this
        _ = X ^ 6 := by ring
    exact le_trans step (le_trans aux_sym_8159 hfin)

private theorem aux_le_lem_7746 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (i b : ℕ) : G^[i] b ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  set Y := G^[i] b
  calc Y ≤ Y + 2 := by omega
    _ = (Y + 2) ^ 1 := (pow_one _).symm
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem aux_le_lem_2724 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact (ih (by omega)).trans (aux_le_lem_7746 hG j b)
    · rw [le_antisymm h h']

private theorem aux_le_lem_10405 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {x i j b : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (aux_le_lem_2724 hG h b)

private theorem aux_le_lem_6548 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := aux_le_lem_10405 hG hx (le_max_left i j)
  have hy' := aux_le_lem_10405 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x ^ y ≤ (Y + 2) ^ y := Nat.pow_le_pow_left (by omega) _
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem aux_le_lem_7741 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := aux_le_lem_10405 hG hx (le_max_left i j)
  have hy' := aux_le_lem_10405 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x * y ≤ (Y + 2) * (Y + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (Y + 2) ^ 2 := by ring
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem aux_le_lem_1199 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := aux_le_lem_10405 hG hx (le_max_left i j)
  have hy' := aux_le_lem_10405 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x + y ≤ (Y + 2) * (Y + 2) := by nlinarith
    _ = (Y + 2) ^ 2 := by ring
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem aux_le_lem_10517 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {c : ℕ} (hc : c ≤ 46656) (b : ℕ) :
    c ≤ G^[2] b := by
  have h1 : 4 ≤ G^[1] b := by
    rw [Function.iterate_one]
    refine le_trans ?_ (hG.2 b)
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  calc c ≤ 6 ^ 6 := hc.trans (by norm_num)
    _ ≤ (G^[1] b + 2) ^ 6 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (G^[1] b + 2) ^ (G^[1] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

end h_step_48602

section AuxNs6858
variable {F : Type} [Field F] [NumberField F]

theorem eval_sum_le_of_poly_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) (m : ℕ)
    (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F[X]) (g : ℕ) (H : ℝ) (c : F)
    (w : Fin (m + 1) → F) (hm : m + 1 ≤ g) (hd : ∀ l l' a, (T l l' a).natDegree ≤ 2 * g)
    (hT : ∀ l l' a j, ht ((T l l' a).coeff j) ≤ H) (hc : ht c ≤ H) (hw : ∀ a, ht (w a) ≤ H)
    (l : Fin (m + 1)) (k : ℕ) :
    ht ((∑ a, (aux_sym_8512 m T l k a).eval c * w a) / (polyDetDef_2 m T).eval c ^ (k + 1) /
      k.factorial) ≤ (G^[99] (g + k) : ℝ) * (1 + H) := by
  classical
  have hH : 0 ≤ H := (aux_sym_6339 c).trans hc
  have hg1 : 1 ≤ g := by omega
  have h_step_52882 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hTs : ∀ l l' a, AuxNs5898 H (T l l' a) (2 * g) := fun l l' a =>
    ⟨(hd l l' a), fun j => (hT l l' a j).trans (by push_cast; nlinarith)⟩
  have h_step_9608 : ∀ i j, AuxNs5898 H (polyMatrixDef_8 m T i j) (2 * g) := fun i j => hTs i j 0
  have hΔ : AuxNs5898 H (polyDetDef_2 m T) ((m + 1).factorial * ((2 * g + 4) ^ (3 ^ (m + 1)) + 1)) :=
    AuxNs5898.det hH _ h_step_9608
  have hadj : ∀ i j, AuxNs5898 H ((polyMatrixDef_8 m T).adjugate i j)
      ((m + 1).factorial * ((2 * g + 4) ^ (3 ^ (m + 1)) + 1)) := AuxNs5898.aux_decl_64 hH _ h_step_9608
  generalize h_step_21322 : (m + 1).factorial * ((2 * g + 4) ^ (3 ^ (m + 1)) + 1) = AuxStruct54 at hΔ hadj
  have hc0 : AuxNs5898 H (Polynomial.C ((m + 1 : F)⁻¹)) g := AuxNs5898.C (by
    rw [aux_lem_7544]
    have h1 := aux_le_lem_4581 (F := F) (m + 1)
    push_cast at h1
    have h2 : ((m : ℝ) + 1) ≤ g := by exact_mod_cast hm
    nlinarith)
  have h_step_35907 : ∀ a, AuxNs5898 H (polyMatrixDef_3 m T l a) ((g + AuxStruct54 + 1) ^ 2) := fun a => by
    simp only [polyMatrixDef_3, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    exact hc0.mul hH (hadj a l)
  have hN : ∀ l j, AuxNs5898 H (∑ a, ∑ b, Polynomial.derivative (T l a b) * T j b a)
      ((m + 1) * ((m + 1) * ((2 * (2 * g) + 2 * g + 1) ^ 2 + 1) + 1)) := fun l j => by
    have h := AuxNs5898.aux_sym_39 hH Finset.univ (fun a => ∑ b, Polynomial.derivative (T l a b) * T j b a)
      (a := (m + 1) * ((2 * (2 * g) + 2 * g + 1) ^ 2 + 1)) (fun a _ => by
        have h' := AuxNs5898.aux_sym_39 hH Finset.univ (fun b => Polynomial.derivative (T l a b) * T j b a)
          (fun b _ => ((hTs l a b).aux_lem_224 hH).mul hH (hTs j b a))
        rwa [Finset.card_univ, Fintype.card_fin] at h')
    rwa [Finset.card_univ, Fintype.card_fin] at h
  generalize hSn : (m + 1) * ((m + 1) * ((2 * (2 * g) + 2 * g + 1) ^ 2 + 1) + 1) = aux_sym_1595 at hN
  have hQ : ∀ b a, AuxNs5898 H (polyMatrixSumDef m T b a)
      ((g + (m + 1) * ((aux_sym_1595 + AuxStruct54 + 1) ^ 2 + 1) + 1) ^ 2) :=
    fun b a => by
      simp only [polyMatrixSumDef, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply]
      refine hc0.mul hH ?_
      have h := AuxNs5898.aux_sym_39 hH Finset.univ (fun j => (∑ a', ∑ b',
        Polynomial.derivative (T b a' b') * T j b' a') * (polyMatrixDef_8 m T).adjugate j a)
        (fun j _ => (hN b j).mul hH (hadj j a))
      rwa [Finset.card_univ, Fintype.card_fin] at h
  generalize h_step_36126 : (g + (m + 1) * ((aux_sym_1595 + AuxStruct54 + 1) ^ 2 + 1) + 1) ^ 2 = AuxNs4330 at hQ
  have h_step_25556 := of_poly_lem_127 hH m T (AuxStruct54 + AuxNs4330 + (m + 1) + 16) ((g + AuxStruct54 + 1) ^ 2) l
    (hΔ.mono hH (by omega)) (fun b a => (hQ b a).mono hH (by omega)) h_step_35907 k
  have h_step_12165 := aux_le_lem_5912 (AuxStruct54 + AuxNs4330 + (m + 1) + 16) (m + 1) ((g + AuxStruct54 + 1) ^ 2) k
    ((AuxStruct54 + AuxNs4330 + (m + 1) + 16) + (g + AuxStruct54 + 1) ^ 2 + k + 32768) (by omega) (by omega) (by omega)
    (by omega) k le_rfl
  generalize aux_sym_9263 (AuxStruct54 + AuxNs4330 + (m + 1) + 16) (m + 1) ((g + AuxStruct54 + 1) ^ 2) k = s at h_step_25556 h_step_12165
  have hnum : ht (∑ a, (aux_sym_8512 m T l k a).eval c * w a) ≤
      (((m + 1) * ((s + 1) * (2 * s + 1) + 2) : ℕ) : ℝ) * (1 + H) := by
    refine (sum_le_of_finset_lem_67 _ _).trans ?_
    calc _ ≤ ∑ _a : Fin (m + 1), ((((s + 1) * (2 * s + 1) + 2 : ℕ) : ℝ) * (1 + H)) :=
          Finset.sum_le_sum fun a _ => by
            have h1 := aux_sym_8418 ((aux_sym_8512 m T l k a).eval c) (w a)
            have h2 := (h_step_25556 a).eval_le_of_poly_lem_13 hH hc
            have h3 := hw a
            have h4 := log_le_lem_824
            push_cast at h2 ⊢
            nlinarith
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
  have hden : ht ((polyDetDef_2 m T).eval c ^ (k + 1)) ≤
      (((k + 1) * ((AuxStruct54 + 1) * (2 * AuxStruct54 + 1)) : ℕ) : ℝ) * (1 + H) := by
    rw [aux_eq_lem_12976]
    have h1 := hΔ.eval_le_of_poly_lem_13 hH hc
    have h2 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    calc _ ≤ _ := h3
      _ = _ := by push_cast; ring
  have hfac : ht ((k.factorial : ℕ) : F) ≤ ((k.factorial : ℕ) : ℝ) * (1 + H) :=
    (aux_le_lem_4581 _).trans (by
      have : (0 : ℝ) ≤ ((k.factorial : ℕ) : ℝ) := by positivity
      nlinarith)
  have hsum : ht ((∑ a, (aux_sym_8512 m T l k a).eval c * w a) /
      (polyDetDef_2 m T).eval c ^ (k + 1) /
      k.factorial) ≤ (((m + 1) * ((s + 1) * (2 * s + 1) + 2) + (k + 1) * ((AuxStruct54 + 1) * (2 * AuxStruct54 + 1)) +
        k.factorial : ℕ) : ℝ) * (1 + H) := by
    have h1 := aux_le_lem_9477 ((∑ a, (aux_sym_8512 m T l k a).eval c * w a) /
      (polyDetDef_2 m T).eval c ^ (k + 1)) (k.factorial : F)
    have h2 := aux_le_lem_9477 (∑ a, (aux_sym_8512 m T l k a).eval c * w a)
      ((polyDetDef_2 m T).eval c ^ (k + 1))
    push_cast at hnum hden hfac ⊢
    nlinarith
  refine hsum.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have hb : ∀ x, x ≤ g + k → x ≤ G^[0] (g + k) := fun x hx => by
    rw [Function.iterate_zero_apply]; exact hx
  have aux_sym_1930 := hb (m + 1) (by omega)
  have hg0 := hb g (by omega)
  have aux_sym_6142 := hb k (by omega)
  have c1 := aux_le_lem_10517 hG (c := 1) (by norm_num) (g + k)
  have c2 := aux_le_lem_10517 hG (c := 2) (by norm_num) (g + k)
  have aux_sym_10146 := aux_le_lem_10517 hG (c := 3) (by norm_num) (g + k)
  have aux_sym_10046 := aux_le_lem_10517 hG (c := 4) (by norm_num) (g + k)
  have aux_sym_6327 := aux_le_lem_10517 hG (c := 6) (by norm_num) (g + k)
  have h_step_19698 := aux_le_lem_10517 hG (c := 16) (by norm_num) (g + k)
  have h_step_29280 := aux_le_lem_10517 hG (c := 32768) (by norm_num) (g + k)
  have h_step_34820 := (Nat.factorial_le_pow (m + 1)).trans (aux_le_lem_6548 hG aux_sym_1930 aux_sym_1930)
  have h_step_48635 : AuxStruct54 ≤ _ := h_step_21322 ▸ aux_le_lem_7741 hG h_step_34820
    (aux_le_lem_1199 hG (aux_le_lem_6548 hG (aux_le_lem_1199 hG (aux_le_lem_7741 hG c2 hg0) aux_sym_10046) (aux_le_lem_6548 hG aux_sym_10146 aux_sym_1930)) c1)
  have h_step_21013 : aux_sym_1595 ≤ _ := hSn ▸ aux_le_lem_7741 hG aux_sym_1930 (aux_le_lem_1199 hG (aux_le_lem_7741 hG aux_sym_1930 (aux_le_lem_1199 hG
    (aux_le_lem_6548 hG (aux_le_lem_1199 hG (aux_le_lem_1199 hG (aux_le_lem_7741 hG c2 (aux_le_lem_7741 hG c2 hg0)) (aux_le_lem_7741 hG c2 hg0)) c1)
      c2) c1)) c1)
  have h_step_924 : AuxNs4330 ≤ _ := h_step_36126 ▸ aux_le_lem_6548 hG (aux_le_lem_1199 hG (aux_le_lem_1199 hG hg0 (aux_le_lem_7741 hG aux_sym_1930 (aux_le_lem_1199 hG
    (aux_le_lem_6548 hG (aux_le_lem_1199 hG (aux_le_lem_1199 hG h_step_21013 h_step_48635) c1) c2) c1))) c1) c2
  have h_step_7740 := aux_le_lem_1199 hG (aux_le_lem_1199 hG (aux_le_lem_1199 hG h_step_48635 h_step_924) aux_sym_1930) h_step_19698
  have h_step_27498 := aux_le_lem_6548 hG (aux_le_lem_1199 hG (aux_le_lem_1199 hG hg0 h_step_48635) c1) c2
  have hWl := aux_le_lem_1199 hG (aux_le_lem_1199 hG (aux_le_lem_1199 hG h_step_7740 h_step_27498) aux_sym_6142) h_step_29280
  have aux_sym_8119 := h_step_12165.trans (aux_le_lem_6548 hG hWl (aux_le_lem_6548 hG aux_sym_6327 aux_sym_6142))
  have h_step_4305 := aux_le_lem_1199 hG (aux_le_lem_1199 hG (aux_le_lem_7741 hG aux_sym_1930 (aux_le_lem_1199 hG (aux_le_lem_7741 hG (aux_le_lem_1199 hG aux_sym_8119 c1)
    (aux_le_lem_1199 hG (aux_le_lem_7741 hG c2 aux_sym_8119) c1)) c2)) (aux_le_lem_7741 hG (aux_le_lem_1199 hG aux_sym_6142 c1)
      (aux_le_lem_7741 hG (aux_le_lem_1199 hG h_step_48635 c1) (aux_le_lem_1199 hG (aux_le_lem_7741 hG c2 h_step_48635) c1))))
    ((Nat.factorial_le_pow k).trans (aux_le_lem_6548 hG aux_sym_6142 aux_sym_6142))
  exact_mod_cast aux_le_lem_10405 hG h_step_4305 (by norm_num)

end AuxNs6858

end AuxNs3019.AuxNs6255
