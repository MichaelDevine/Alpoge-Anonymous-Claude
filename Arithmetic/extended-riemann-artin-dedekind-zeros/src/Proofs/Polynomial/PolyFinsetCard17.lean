module
public import Proofs.Polynomial.PolyMatrixFinset11
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs6776.PolyFinsetNs6

open aux_sym_10207.aux_sym_4778.AuxNs6776 Polynomial

def coeffSumDef_14 (W : ℤ) (f : ℤ[X]) : ℤ := ∑ s ∈ Finset.range (f.natDegree + 1), |f.coeff s| * W ^ s

theorem finset_coeff_eq_of_poly_lem_6 (W : ℤ) {f : ℤ[X]} {N : ℕ} (hN : f.natDegree < N) :
    coeffSumDef_14 W f = ∑ s ∈ Finset.range N, |f.coeff s| * W ^ s := by
  unfold coeffSumDef_14
  apply Finset.sum_subset (fun s hs => by simp only [Finset.mem_range] at hs ⊢; omega)
  intro s _ hs
  rw [Finset.mem_range, not_lt] at hs
  rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero, zero_mul]

theorem le_of_poly_lem_94 {W : ℤ} (hW : 0 ≤ W) (f : ℤ[X]) : 0 ≤ coeffSumDef_14 W f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hW _)

theorem aux_eq_lem_12037 (W : ℤ) : coeffSumDef_14 W 1 = 1 := by
  simp [coeffSumDef_14]

theorem le_of_poly_lem_109 {W : ℤ} (hW : 0 ≤ W) (f g : ℤ[X]) :
    coeffSumDef_14 W (f + g) ≤ coeffSumDef_14 W f + coeffSumDef_14 W g := by
  have hN : (f + g).natDegree < f.natDegree + g.natDegree + 1 :=
    lt_of_le_of_lt (natDegree_add_le f g) (max_lt (by omega) (by omega))
  rw [finset_coeff_eq_of_poly_lem_6 W hN, finset_coeff_eq_of_poly_lem_6 W (f := f) (N := f.natDegree + g.natDegree + 1) (by omega),
    finset_coeff_eq_of_poly_lem_6 W (f := g) (N := f.natDegree + g.natDegree + 1) (by omega), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [coeff_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hW _)

theorem aux_eq_lem_7086 (W : ℤ) (f : ℤ[X]) : coeffSumDef_14 W (-f) = coeffSumDef_14 W f := by
  simp [coeffSumDef_14]

theorem le_of_poly_lem_66 (W a : ℤ) (f : ℤ[X]) : coeffSumDef_14 W (C a * f) ≤ |a| * coeffSumDef_14 W f := by
  rw [finset_coeff_eq_of_poly_lem_6 W (f := C a * f) (N := f.natDegree + 1)
    (lt_of_le_of_lt (natDegree_C_mul_le a f) (by omega)), coeffSumDef_14, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun s _ => ?_)
  rw [coeff_C_mul, abs_mul, mul_assoc]

theorem le_of_poly_lem_69 (W : ℤ) (f : ℤ[X]) : coeffSumDef_14 W (X * f) ≤ W * coeffSumDef_14 W f := by
  have hN : (X * f).natDegree < f.natDegree + 1 + 1 := by
    have h1 := natDegree_mul_le (p := (X : ℤ[X])) (q := f)
    have h2 : (X : ℤ[X]).natDegree ≤ 1 := natDegree_X_le
    omega
  rw [finset_coeff_eq_of_poly_lem_6 W hN, Finset.sum_range_succ', coeff_X_mul_zero, abs_zero, zero_mul, add_zero,
    coeffSumDef_14, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun s _ => ?_)
  rw [coeff_X_mul, pow_succ]
  ring

theorem le_of_poly_lem_99 {H c : ℤ} (hH : 0 ≤ H) (hc : |c| ≤ H) (g : ℤ[X]) :
    coeffSumDef_14 (2 * H) ((X - C c) * g) ≤ 3 * H * coeffSumDef_14 (2 * H) g := by
  have h0 := le_of_poly_lem_94 (by linarith : (0 : ℤ) ≤ 2 * H) g
  have e : (X - C c) * g = X * g + C (-c) * g := by rw [C_neg]; ring
  rw [e]
  have h1 := le_of_poly_lem_109 (by linarith : (0 : ℤ) ≤ 2 * H) (X * g) (C (-c) * g)
  have h2 := le_of_poly_lem_69 (2 * H) g
  have h3 := le_of_poly_lem_66 (2 * H) (-c) g
  rw [abs_neg] at h3
  nlinarith [mul_le_mul_of_nonneg_right hc h0]

theorem card_prod_le_of_poly_lem_2 {ι : Type*} [DecidableEq ι] {H : ℤ} (hH : 0 ≤ H) (c : ι → ℤ)
    (s : Finset ι) (hc : ∀ i ∈ s, |c i| ≤ H) (g : ℤ[X]) :
    coeffSumDef_14 (2 * H) ((∏ i ∈ s, (X - C (c i))) * g) ≤ (3 * H) ^ s.card * coeffSumDef_14 (2 * H) g := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, mul_assoc, pow_succ]
    have hs : ∀ i ∈ s, |c i| ≤ H := fun i hi => hc i (Finset.mem_insert_of_mem hi)
    calc coeffSumDef_14 (2 * H) ((X - C (c a)) * ((∏ i ∈ s, (X - C (c i))) * g))
        ≤ 3 * H * coeffSumDef_14 (2 * H) ((∏ i ∈ s, (X - C (c i))) * g) :=
          le_of_poly_lem_99 hH (hc a (Finset.mem_insert_self a s)) _
      _ ≤ 3 * H * ((3 * H) ^ s.card * coeffSumDef_14 (2 * H) g) :=
          mul_le_mul_of_nonneg_left (ih hs) (by linarith)
      _ = (3 * H) ^ s.card * (3 * H) * coeffSumDef_14 (2 * H) g := by ring

theorem le_of_poly_lem_43 {W M : ℤ} {p : ℤ[X]} (hM : 0 ≤ M)
    (hp : ∀ g, coeffSumDef_14 W (p * g) ≤ M * coeffSumDef_14 W g) (n : ℕ) (g : ℤ[X]) :
    coeffSumDef_14 W (p ^ n * g) ≤ M ^ n * coeffSumDef_14 W g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (hp _).trans (mul_le_mul_of_nonneg_left ih hM)

theorem finset_sum_le_lem {H : ℤ} (hH : 1 ≤ H) (i : ℕ) :
    ∑ n ∈ Finset.range i, (2 * H) ^ n * H ^ (i - 1 - n) ≤ (2 * H) ^ i := by
  have e := geom_sum₂_mul (2 * H) H i
  have hS : 0 ≤ ∑ n ∈ Finset.range i, (2 * H) ^ n * H ^ (i - 1 - n) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have h_step_51623 : 0 ≤ H ^ i := pow_nonneg (by linarith) _
  have e2 : 2 * H - H = H := by ring
  rw [e2] at e
  nlinarith [mul_le_mul_of_nonneg_left hH hS]

theorem le_of_poly_lem_29 {H c : ℤ} (hH : 1 ≤ H) (hc : |c| ≤ H) (f : ℤ[X]) :
    coeffSumDef_14 (2 * H) (f /ₘ (X - C c)) ≤ coeffSumDef_14 (2 * H) f := by
  have hq : (f /ₘ (X - C c)).natDegree < f.natDegree + 1 := by
    rw [natDegree_divByMonic f (monic_X_sub_C c)]; omega
  rw [finset_coeff_eq_of_poly_lem_6 _ hq, coeffSumDef_14]
  have step : ∀ n ∈ Finset.range (f.natDegree + 1), |(f /ₘ (X - C c)).coeff n| * (2 * H) ^ n ≤
      ∑ i ∈ Finset.range (f.natDegree + 1),
        (if n < i then |f.coeff i| * ((2 * H) ^ n * H ^ (i - 1 - n)) else 0) := by
    intro n _
    rw [coeff_divByMonic_X_sub_C]
    have e : ∑ i ∈ Finset.Icc (n + 1) f.natDegree, c ^ (i - (n + 1)) * f.coeff i =
        ∑ i ∈ (Finset.range (f.natDegree + 1)).filter (fun i => n < i), c ^ (i - (n + 1)) * f.coeff i := by
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
      omega
    rw [e, Finset.sum_filter]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
      (pow_nonneg (by linarith) _)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · rw [abs_mul, abs_pow]
      have h1 : |c| ^ (i - (n + 1)) ≤ H ^ (i - 1 - n) := by
        rw [show i - (n + 1) = i - 1 - n by omega]
        exact pow_le_pow_left₀ (abs_nonneg c) hc _
      have h2 : 0 ≤ |f.coeff i| := abs_nonneg _
      have h3 : 0 ≤ (2 * H) ^ n := pow_nonneg (by linarith) _
      calc |c| ^ (i - (n + 1)) * |f.coeff i| * (2 * H) ^ n
          ≤ H ^ (i - 1 - n) * |f.coeff i| * (2 * H) ^ n := by gcongr
        _ = |f.coeff i| * ((2 * H) ^ n * H ^ (i - 1 - n)) := by ring
    · simp
  calc ∑ n ∈ Finset.range (f.natDegree + 1), |(f /ₘ (X - C c)).coeff n| * (2 * H) ^ n
      ≤ ∑ n ∈ Finset.range (f.natDegree + 1), ∑ i ∈ Finset.range (f.natDegree + 1),
          (if n < i then |f.coeff i| * ((2 * H) ^ n * H ^ (i - 1 - n)) else 0) :=
        Finset.sum_le_sum step
    _ = ∑ i ∈ Finset.range (f.natDegree + 1),
          |f.coeff i| * ∑ n ∈ Finset.range i, (2 * H) ^ n * H ^ (i - 1 - n) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext n
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        omega
    _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i| * (2 * H) ^ i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (finset_sum_le_lem hH i) (abs_nonneg _)

theorem eq_of_poly_lem_243 {p q : ℤ[X]} (hp : p.Monic) (hq : q.Monic) (f : ℤ[X]) :
    f /ₘ (p * q) = (f /ₘ p) /ₘ q := by
  refine (div_modByMonic_unique ((f /ₘ p) /ₘ q) (p * ((f /ₘ p) %ₘ q) + f %ₘ p) (hp.mul hq)
    ⟨?_, ?_⟩).1
  · calc p * ((f /ₘ p) %ₘ q) + f %ₘ p + p * q * ((f /ₘ p) /ₘ q)
        = f %ₘ p + p * ((f /ₘ p) %ₘ q + q * ((f /ₘ p) /ₘ q)) := by ring
      _ = f := by rw [modByMonic_add_div (f /ₘ p) q, modByMonic_add_div f p]
  · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · by_cases h0 : (f /ₘ p) %ₘ q = 0
      · rw [h0, mul_zero, degree_zero]
        exact bot_lt_iff_ne_bot.mpr (by rw [Ne, degree_eq_bot]; exact (hp.mul hq).ne_zero)
      · apply degree_lt_degree
        rw [natDegree_mul hp.ne_zero h0, hp.natDegree_mul hq]
        have := natDegree_lt_natDegree h0 (degree_modByMonic_lt _ hq)
        omega
    · exact lt_of_lt_of_le (degree_modByMonic_lt _ hp) (degree_le_mul_left p hq.ne_zero)

theorem poly_prod_le_of_finset_lem {ι : Type*} [DecidableEq ι] {H : ℤ} (hH : 1 ≤ H) (c : ι → ℤ)
    (s : Finset ι) (hc : ∀ i ∈ s, |c i| ≤ H) :
    ∀ f : ℤ[X], coeffSumDef_14 (2 * H) (f /ₘ ∏ i ∈ s, (X - C (c i))) ≤ coeffSumDef_14 (2 * H) f := by
  induction s using Finset.induction_on with
  | empty => intro f; simp
  | @insert a s ha ih =>
    intro f
    rw [Finset.prod_insert ha, eq_of_poly_lem_243 (monic_X_sub_C _)
      (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (c i))]
    exact (ih (fun i hi => hc i (Finset.mem_insert_of_mem hi)) _).trans
      (le_of_poly_lem_29 hH (hc a (Finset.mem_insert_self a s)) f)

theorem poly_le_lem_99 {W : ℤ} {P : ℤ[X]} (hP : P.Monic)
    (h : ∀ f, coeffSumDef_14 W (f /ₘ P) ≤ coeffSumDef_14 W f) (j : ℕ) :
    ∀ f : ℤ[X], coeffSumDef_14 W (f /ₘ P ^ j) ≤ coeffSumDef_14 W f := by
  induction j with
  | zero => intro f; simp
  | succ j ih =>
    intro f
    rw [pow_succ', eq_of_poly_lem_243 hP (hP.pow j)]
    exact (ih _).trans (h f)

theorem coeff_le_of_poly_lem_39 {W : ℤ} (hW : 1 ≤ W) (f : ℤ[X]) (i : ℕ) : |f.coeff i| ≤ coeffSumDef_14 W f := by
  rw [finset_coeff_eq_of_poly_lem_6 W (f := f) (N := f.natDegree + i + 1) (by omega)]
  calc |f.coeff i| ≤ |f.coeff i| * W ^ i := le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hW)
    _ ≤ _ := Finset.single_le_sum (f := fun s => |f.coeff s| * W ^ s)
        (fun s _ => mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) _))
        (Finset.mem_range.mpr (by omega))

variable {k : ℕ} (node : Fin k → ℤ)

theorem aux_le_lem_8557 {H : ℕ} (hH : 1 ≤ H) (hn : ∀ v, |node v| ≤ H) (b : ℕ)
    (x y : Fin (2 * b) × Fin k) : |aux_sym_5800 node b x y| ≤ (4 * H : ℤ) ^ (20 * k * b) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := x.2.pos; omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by have := x.1.pos; omega⟩
  have hE : aux_sym_5800 node (b' + 1) x y = (aux_sym_102 node ((X - C (node y.2)) ^ (y.1 : ℕ) *
      auxDef_5833 node y.2 ^ (2 * (b' + 1))) x.1).coeff x.2 := rfl
  rw [hE]
  set f : ℤ[X] := (X - C (node y.2)) ^ (y.1 : ℕ) * auxDef_5833 node y.2 ^ (2 * (b' + 1)) with hf
  have h1 : (1 : ℤ) ≤ H := by exact_mod_cast hH
  have h0 : (0 : ℤ) ≤ H := by linarith
  have hM : (0 : ℤ) ≤ 3 * H := by linarith
  have aux_sym_8385 : ∀ v, ∀ g : ℤ[X], coeffSumDef_14 (2 * (H : ℤ)) ((X - C (node v)) * g) ≤
      3 * H * coeffSumDef_14 (2 * (H : ℤ)) g := fun v g => le_of_poly_lem_99 h0 (hn v) g
  have h_step_32943 : ∀ v, ∀ g : ℤ[X], coeffSumDef_14 (2 * (H : ℤ)) (auxDef_5833 node v * g) ≤
      (3 * H) ^ k' * coeffSumDef_14 (2 * (H : ℤ)) g := by
    intro v g
    have := card_prod_le_of_poly_lem_2 h0 node (Finset.univ.erase v) (fun i _ => hn i) g
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel] at this
    unfold auxDef_5833
    exact this
  have aux_sym_875 : coeffSumDef_14 (2 * (H : ℤ)) f ≤ (3 * (H : ℤ)) ^ (2 * (b' + 1) * (k' + 1)) := by
    have e : f = (X - C (node y.2)) ^ (y.1 : ℕ) * (auxDef_5833 node y.2 ^ (2 * (b' + 1)) * 1) := by
      rw [mul_one]
    rw [e]
    calc _ ≤ (3 * (H : ℤ)) ^ (y.1 : ℕ) * coeffSumDef_14 (2 * (H : ℤ)) (auxDef_5833 node y.2 ^ (2 * (b' + 1)) * 1) :=
          le_of_poly_lem_43 hM (aux_sym_8385 y.2) _ _
      _ ≤ (3 * (H : ℤ)) ^ (y.1 : ℕ) * (((3 * H) ^ k') ^ (2 * (b' + 1)) * coeffSumDef_14 (2 * (H : ℤ)) 1) :=
          mul_le_mul_of_nonneg_left (le_of_poly_lem_43 (pow_nonneg hM _) (h_step_32943 y.2) _ _)
            (pow_nonneg hM _)
      _ = (3 * (H : ℤ)) ^ ((y.1 : ℕ) + k' * (2 * (b' + 1))) := by
          rw [aux_eq_lem_12037, mul_one, ← pow_mul, pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by have := y.1.isLt; nlinarith)
  have hPi : ∀ g : ℤ[X], coeffSumDef_14 (2 * (H : ℤ)) (polyProdDef_9 node * g) ≤
      (3 * H) ^ (k' + 1) * coeffSumDef_14 (2 * (H : ℤ)) g := by
    intro g
    have := card_prod_le_of_poly_lem_2 h0 node Finset.univ (fun i _ => hn i) g
    rw [Finset.card_univ, Fintype.card_fin] at this
    unfold polyProdDef_9
    exact this
  have h_step_45998 : (polyProdDef_9 node).Monic := by
    unfold polyProdDef_9
    exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have h_step_22101 : ∀ g : ℤ[X], coeffSumDef_14 (2 * (H : ℤ)) (g /ₘ polyProdDef_9 node) ≤ coeffSumDef_14 (2 * (H : ℤ)) g := by
    intro g
    unfold polyProdDef_9
    exact poly_prod_le_of_finset_lem h1 node Finset.univ (fun i _ => hn i) g
  have hg := poly_le_lem_99 h_step_45998 h_step_22101 (x.1 : ℕ) f
  have hd : coeffSumDef_14 (2 * (H : ℤ)) (aux_sym_102 node f x.1) ≤
      (1 + (3 * (H : ℤ)) ^ (k' + 1)) * coeffSumDef_14 (2 * (H : ℤ)) f := by
    have e : aux_sym_102 node f x.1 = f /ₘ polyProdDef_9 node ^ (x.1 : ℕ) +
        -(polyProdDef_9 node * ((f /ₘ polyProdDef_9 node ^ (x.1 : ℕ)) /ₘ polyProdDef_9 node)) := by
      rw [aux_sym_102, modByMonic_eq_sub_mul_div, sub_eq_add_neg]
    rw [e]
    have a1 := le_of_poly_lem_109 (by linarith : (0 : ℤ) ≤ 2 * H) (f /ₘ polyProdDef_9 node ^ (x.1 : ℕ))
      (-(polyProdDef_9 node * ((f /ₘ polyProdDef_9 node ^ (x.1 : ℕ)) /ₘ polyProdDef_9 node)))
    rw [aux_eq_lem_7086] at a1
    have a2 := hPi ((f /ₘ polyProdDef_9 node ^ (x.1 : ℕ)) /ₘ polyProdDef_9 node)
    have a3 := h_step_22101 (f /ₘ polyProdDef_9 node ^ (x.1 : ℕ))
    have aux_sym_6438 : (0 : ℤ) ≤ (3 * H) ^ (k' + 1) := pow_nonneg hM _
    nlinarith [mul_le_mul_of_nonneg_left (a3.trans hg) aux_sym_6438]
  refine (coeff_le_of_poly_lem_39 (by linarith : (1 : ℤ) ≤ 2 * H) _ _).trans (hd.trans ?_)
  have aux_sym_706 : 0 ≤ coeffSumDef_14 (2 * (H : ℤ)) f := le_of_poly_lem_94 (by linarith) f
  have c1 : 1 + (3 * (H : ℤ)) ^ (k' + 1) ≤ (4 * H) ^ (k' + 1) := by
    have h5 := pow_add_pow_le hM h0 (by omega : k' + 1 ≠ 0)
    have aux_sym_10106 : (1 : ℤ) ≤ (H : ℤ) ^ (k' + 1) := one_le_pow₀ h1
    have aux_sym_755 : 3 * (H : ℤ) + H = 4 * H := by ring
    rw [aux_sym_755] at h5
    linarith
  have c2 : (3 * (H : ℤ)) ^ (2 * (b' + 1) * (k' + 1)) ≤ (4 * H) ^ (2 * (b' + 1) * (k' + 1)) :=
    pow_le_pow_left₀ hM (by linarith) _
  calc (1 + (3 * (H : ℤ)) ^ (k' + 1)) * coeffSumDef_14 (2 * (H : ℤ)) f
      ≤ (4 * (H : ℤ)) ^ (k' + 1) * (4 * H) ^ (2 * (b' + 1) * (k' + 1)) :=
        mul_le_mul c1 (aux_sym_875.trans c2) aux_sym_706 (pow_nonneg (by linarith) _)
    _ = (4 * (H : ℤ)) ^ ((k' + 1) + 2 * (b' + 1) * (k' + 1)) := (pow_add _ _ _).symm
    _ ≤ (4 * (H : ℤ)) ^ (20 * (k' + 1) * (b' + 1)) :=
        pow_le_pow_right₀ (by linarith) (by nlinarith [Nat.zero_le (k' * b')])

end aux_sym_10207.aux_sym_4778.AuxNs6776.PolyFinsetNs6
