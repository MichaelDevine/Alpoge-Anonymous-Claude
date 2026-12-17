import Proofs.Measure.MeasurableMeasureIntegrable23

noncomputable section

open Polynomial Complex

namespace aux_sym_7646.aux_sym_8701.aux_sym_6404

section alg
variable {A : Type} [Ring A] [Algebra ℂ A]

theorem aeval_eq_of_poly_complex_lem_3 {T T' X : A} (h : T' * X = X * T) (p : ℂ[X]) : aeval T' p * X = X * aeval T p := by
  induction p using Polynomial.induction_on with
  | C a => simp only [aeval_C]; exact Algebra.commutes a X
  | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]
  | monomial m a hm =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval T), aeval_X, aeval_X, mul_assoc, h, ← mul_assoc, hm, mul_assoc]

theorem aux_sym_8482 {x y : A} (h : x + x = y + y) : x = y := by
  have h2 : (2 : ℂ) • x = (2 : ℂ) • y := by rw [two_smul, two_smul, h]
  have := congrArg (fun z => (2 : ℂ)⁻¹ • z) h2
  simpa only [inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)] using this

theorem aux_lem_16463 {m : ℕ} {T t : A} (hT : finsetAevalDef_2 m T) (ht : t * t = 1) (hc : Commute T t) : finsetAevalDef_2 (m + 1) (T + t) := by
  unfold finsetAevalDef_2 at hT ⊢
  have e1 : (Lagrange.nodal (Finset.range (m + 1 + 1)) (aux_sym_118 (m + 1))).comp (X + 1) =
      Lagrange.nodal (Finset.range (m + 1)) (aux_sym_118 m) * (X - C (aux_sym_118 m (m + 1))) := by
    rw [Lagrange.nodal_eq, Lagrange.nodal_eq, ← Finset.prod_range_succ (fun i => X - C (aux_sym_118 m i)), Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    have : aux_sym_118 (m + 1) j = aux_sym_118 m j + 1 := by simp only [aux_sym_118]; push_cast; ring
    rw [this, sub_comp, X_comp, C_comp, map_add, map_one]
    ring
  have e2 : (Lagrange.nodal (Finset.range (m + 1 + 1)) (aux_sym_118 (m + 1))).comp (X - 1) =
      Lagrange.nodal (Finset.range (m + 1)) (aux_sym_118 m) * (X - C (aux_sym_118 (m + 1) 0)).comp (X - 1) := by
    rw [Lagrange.nodal_eq, Lagrange.nodal_eq, Finset.prod_range_succ', mul_comp, Polynomial.prod_comp]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have : aux_sym_118 (m + 1) (j + 1) = aux_sym_118 m j - 1 := by simp only [aux_sym_118]; push_cast; ring
    rw [this, sub_comp, X_comp, C_comp, map_sub, map_one]
    ring
  have f1 := congrArg (aeval T) e1
  have f2 := congrArg (aeval T) e2
  rw [aeval_comp, map_mul, hT, zero_mul] at f1 f2
  simp only [map_add, map_sub, aeval_X, map_one] at f1 f2
  have g1 : (T + t) * (1 + t) = (1 + t) * (T + 1) := by
    linear_combination (norm := noncomm_ring) ht + hc.eq
  have g2 : (T + t) * (1 - t) = (1 - t) * (T - 1) := by
    linear_combination (norm := noncomm_ring) - ht - hc.eq
  have aux_sym_5336 := aeval_eq_of_poly_complex_lem_3 g1 (Lagrange.nodal (Finset.range (m + 1 + 1)) (aux_sym_118 (m + 1)))
  have aux_sym_5555 := aeval_eq_of_poly_complex_lem_3 g2 (Lagrange.nodal (Finset.range (m + 1 + 1)) (aux_sym_118 (m + 1)))
  rw [f1, mul_zero] at aux_sym_5336
  rw [f2, mul_zero] at aux_sym_5555
  apply aux_sym_8482
  linear_combination (norm := noncomm_ring) aux_sym_5336 + aux_sym_5555

theorem sum_mem_of_finset_lem_66 {ι : Type} (t : ι → A) (ht : ∀ j, t j * t j = 1) (hc : ∀ j k, j ≠ k → Commute (t j) (t k)) (s : Finset ι) :
    finsetAevalDef_2 s.card (∑ j ∈ s, t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finsetAevalDef_2, Lagrange.nodal_eq, aux_sym_118]
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi, add_comm (t i)]
    exact aux_lem_16463 ih (ht i) (Commute.sum_left _ _ _ fun j hj => hc j i fun e => hi (e ▸ hj))

theorem eq_of_complex_lem_602 (p q y : A) (α β : ℂ) (h1 : y * p + p * y = α • 1) (h2 : y * q + q * y = β • 1) :
    (p * q - 1) * y - y * (p * q - 1) = β • p - α • q := by
  have e1 : (y * p + p * y) * q = α • q := by rw [h1, smul_mul_assoc, one_mul]
  have e2 : p * (y * q + q * y) = β • p := by rw [h2, mul_smul_comm, mul_one]
  rw [← e1, ← e2]
  noncomm_ring

theorem eq_zero_of_complex_lem_145 {x₁ x₂ y₁ y₂ : A} (h_step_11541 : x₁ * y₁ + y₁ * x₁ = 0) (h12 : x₁ * y₂ + y₂ * x₁ = 0) (h21 : x₂ * y₁ + y₁ * x₂ = 0)
    (h_step_11716 : x₂ * y₂ + y₂ * x₂ = 0) (r s s' : ℂ) :
    (r • (x₁ + s • x₂)) * (r • (y₁ + s' • y₂)) + (r • (y₁ + s' • y₂)) * (r • (x₁ + s • x₂)) = 0 := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul]
  linear_combination (norm := module) (r * r) • h_step_11541 + (r * r * s') • h12 + (r * r * s) • h21 + (r * r * s * s') • h_step_11716

def aux_decl_102 {n : ℕ} (j k : Fin n) : ℂ := if j = k then 1 else 0

theorem aux_eq_lem_3162 {n : ℕ} (j k : Fin n) : aux_decl_102 j k = aux_decl_102 k j := by simp only [aux_decl_102, eq_comm]

structure aux_sym_7490 {n : ℕ} (a b a' b' : Fin n → A) : Prop where
  aux_sym_1895 : ∀ j k, a j * a k + a k * a j = 0
  aux_sym_1303 : ∀ j k, a j * b k + b k * a j = 0
  aux_sym_1749 : ∀ j k, b j * b k + b k * b j = 0
  fld_2308 : ∀ j k, a' j * a' k + a' k * a' j = 0
  fld_2368 : ∀ j k, a' j * b' k + b' k * a' j = 0
  fld_1770 : ∀ j k, b' j * b' k + b' k * b' j = 0
  aa' : ∀ j k, a j * a' k + a' k * a j = aux_decl_102 j k • 1
  aux_sym_2863 : ∀ j k, a j * b' k + b' k * a j = 0
  aux_sym_1006 : ∀ j k, b j * a' k + a' k * b j = 0
  aux_sym_6002 : ∀ j k, b j * b' k + b' k * b j = aux_decl_102 j k • 1

variable {n : ℕ} {a b a' b' : Fin n → A}

theorem aux_sym_7490.aux_lem_429 (h : aux_sym_7490 a b a' b') (s : ℂ) (j k : Fin n) :
    (a j + s • b' j) * (a k - b' k) + (a k - b' k) * (a j + s • b' j) = (0 : ℂ) • 1 := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) h.aux_sym_1895 j k - h.aux_sym_2863 j k + s • h.aux_sym_2863 k j - s • h.fld_1770 j k

theorem aux_sym_7490.aux_sym_9368 (h : aux_sym_7490 a b a' b') (s : ℂ) (j k : Fin n) :
    (a j + s • b' j) * (a' k - b k) + (a' k - b k) * (a j + s • b' j) = ((1 - s) * aux_decl_102 j k) • 1 := by
  have e := h.aux_sym_6002 k j
  rw [aux_eq_lem_3162] at e
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) h.aa' j k - h.aux_sym_1303 j k + s • h.fld_2368 k j - s • e

theorem aux_sym_7490.aux_sym_2778 (h : aux_sym_7490 a b a' b') (s : ℂ) (j k : Fin n) :
    (a' j + s • b j) * (a k - b' k) + (a k - b' k) * (a' j + s • b j) = ((1 - s) * aux_decl_102 j k) • 1 := by
  have e := h.aa' k j
  rw [aux_eq_lem_3162] at e
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) e - h.fld_2368 j k + s • h.aux_sym_1303 k j - s • h.aux_sym_6002 j k

theorem aux_sym_7490.aux_lem_605 (h : aux_sym_7490 a b a' b') (s : ℂ) (j k : Fin n) :
    (a' j + s • b j) * (a' k - b k) + (a' k - b k) * (a' j + s • b j) = (0 : ℂ) • 1 := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) h.fld_2308 j k - h.aux_sym_1006 k j + s • h.aux_sym_1006 j k - s • h.aux_sym_1749 j k

def aux_decl_268 (a b a' b' : Fin n → A) (k : Fin n) : A := (a k - b' k) * (a' k - b k) - 1

theorem aux_sym_7490.aux_sym_4382 (h : aux_sym_7490 a b a' b') (s : ℂ) (j k : Fin n) :
    aux_decl_268 a b a' b' k * (a j + s • b' j) - (a j + s • b' j) * aux_decl_268 a b a' b' k = ((1 - s) * aux_decl_102 j k) • (a k - b' k) := by
  rw [aux_decl_268, eq_of_complex_lem_602 _ _ _ _ _ (h.aux_lem_429 s j k) (h.aux_sym_9368 s j k), zero_smul, sub_zero]

theorem aux_sym_7490.aux_decl_309 (h : aux_sym_7490 a b a' b') (s : ℂ) (j k : Fin n) :
    aux_decl_268 a b a' b' k * (a' j + s • b j) - (a' j + s • b j) * aux_decl_268 a b a' b' k = -(((1 - s) * aux_decl_102 j k) • (a' k - b k)) := by
  rw [aux_decl_268, eq_of_complex_lem_602 _ _ _ _ _ (h.aux_sym_2778 s j k) (h.aux_lem_605 s j k), zero_smul, zero_sub]

theorem aux_sym_7490.aux_sym_1862 (h : aux_sym_7490 a b a' b') (s : ℂ) (j : Fin n) :
    (∑ k, aux_decl_268 a b a' b' k) * (a j + s • b' j) - (a j + s • b' j) * ∑ k, aux_decl_268 a b a' b' k = (1 - s) • (a j - b' j) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ => h.aux_sym_4382 s j k]
  simp [aux_decl_102]

theorem aux_sym_7490.aux_sym_6522 (h : aux_sym_7490 a b a' b') (s : ℂ) (j : Fin n) :
    (∑ k, aux_decl_268 a b a' b' k) * (a' j + s • b j) - (a' j + s • b j) * ∑ k, aux_decl_268 a b a' b' k = -((1 - s) • (a' j - b j)) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ => h.aux_decl_309 s j k]
  simp [aux_decl_102]

theorem aux_sym_7490.aux_sym_8744 (h : aux_sym_7490 a b a' b') : finsetAevalDef_2 n (∑ k, aux_decl_268 a b a' b' k) := by
  have := sum_mem_of_finset_lem_66 (aux_decl_268 a b a' b') (fun j => ?_) (fun j k hjk => ?_) Finset.univ
  · simpa only [Finset.card_univ, Fintype.card_fin] using this
  · have e1 := h.aux_lem_429 (-1) j j
    have e2 := h.aux_sym_9368 (-1) j j
    have aux_sym_7858 : ((1 - -1) * aux_decl_102 j j : ℂ) • (1 : A) = 1 + 1 := by
      rw [aux_decl_102, if_pos rfl, mul_one, sub_neg_eq_add, add_smul, one_smul]
    rw [neg_smul, one_smul, ← sub_eq_add_neg] at e1 e2
    rw [aux_sym_7858] at e2
    rw [zero_smul] at e1
    have aux_sym_755 : (a j - b' j) * (a j - b' j) = 0 := aux_sym_8482 (by rw [e1, add_zero])
    unfold aux_decl_268
    generalize a j - b' j = p at *
    generalize a' j - b j = q at *
    linear_combination (norm := noncomm_ring) p * e2 * q - aux_sym_755 * q * q
  · have e1 := h.aux_sym_4382 (-1) k j
    have e2 := h.aux_decl_309 (-1) k j
    rw [neg_smul, one_smul, ← sub_eq_add_neg, aux_decl_102, if_neg hjk.symm, mul_zero, zero_smul] at e1 e2
    rw [neg_zero] at e2
    have c1 : Commute (aux_decl_268 a b a' b' j) (a k - b' k) := sub_eq_zero.1 e1
    have c2 : Commute (aux_decl_268 a b a' b' j) (a' k - b k) := sub_eq_zero.1 e2
    exact (c1.mul_right c2).sub_right (Commute.one_right _)

theorem aux_sym_7490.aux_sym_6061 (hP : algHomComplexListDef) (h : aux_sym_7490 a b a' b') (j : Fin n) (σ : A) (hσ : σ = aux_sym_178 n (∑ k, aux_decl_268 a b a' b' k)) :
    σ * a j = b' j * σ ∧ σ * b' j = a j * σ ∧ σ * a' j = b j * σ ∧ σ * b j = a' j * σ := by
  obtain ⟨p1, -, aux_sym_838, -⟩ := hP A n (∑ k, aux_decl_268 a b a' b' k)
  obtain ⟨-, -, -, -, -, -, aux_sym_1323, aux_sym_1492, -⟩ := aux_sym_838 h.aux_sym_8744
  have e1 := h.aux_sym_1862 1 j
  have e2 := h.aux_sym_6522 1 j
  have aux_sym_7858 := h.aux_sym_1862 (-1) j
  have aux_sym_755 := h.aux_sym_6522 (-1) j
  rw [one_smul, sub_self, zero_smul] at e1 e2
  rw [neg_zero] at e2
  rw [neg_smul, one_smul, ← sub_eq_add_neg, sub_neg_eq_add, one_add_one_eq_two] at aux_sym_7858 aux_sym_755
  rw [← neg_smul] at aux_sym_755
  have f1 := (p1 _ _ (sub_eq_zero.1 e1)).2
  have f2 := (p1 _ _ (sub_eq_zero.1 e2)).2
  have aux_sym_2616 := (aux_sym_1492 _ aux_sym_7858).2.2
  have aux_sym_9157 := (aux_sym_1323 _ aux_sym_755).2.2
  rw [← hσ] at f1 f2 aux_sym_2616 aux_sym_9157
  refine ⟨aux_sym_8482 ?_, aux_sym_8482 ?_, aux_sym_8482 ?_, aux_sym_8482 ?_⟩
  · linear_combination (norm := noncomm_ring) f1 + aux_sym_2616
  · linear_combination (norm := noncomm_ring) f1 - aux_sym_2616
  · linear_combination (norm := noncomm_ring) f2 + aux_sym_9157
  · linear_combination (norm := noncomm_ring) f2 - aux_sym_9157

theorem aux_eq_lem_6014 (hP : algHomComplexListDef) {L Λ h N : A} (hs : AuxStruct301 L Λ h) (c1 : Commute N L) (c2 : Commute N Λ)
    (hg : finsetAevalDef_2 n (N + I • (L - Λ))) : aux_sym_178 n (N + I • (L - Λ)) * Λ = -(L * aux_sym_178 n (N + I • (L - Λ))) := by
  obtain ⟨p1, -, aux_sym_838, -⟩ := hP A n (N + I • (L - Λ))
  obtain ⟨-, -, -, -, -, -, aux_sym_1323, aux_sym_1492, -⟩ := aux_sym_838 hg
  have aux_sym_10146 : Commute N h := hs.aux_sym_10223 ▸ (c1.mul_right c2).sub_right (c2.mul_right c1)
  have r1 := hs.aux_sym_10223
  have r2 : h * L - L * h = (2 : ℂ) • L := hs.hL
  have aux_sym_1252 : h * Λ - Λ * h = (-2 : ℂ) • Λ := hs.hΛ
  have hI : (I * I) • (L + Λ) = -(L + Λ) := by rw [I_mul_I, neg_smul, one_smul]
  have e0 : (N + I • (L - Λ)) * (L - Λ) = (L - Λ) * (N + I • (L - Λ)) :=
    ((c1.sub_right c2).add_left ((Commute.refl _).smul_left I)).eq
  have e1 : aux_sym_7418 (N + I • (L - Λ)) (L + Λ + I • h) 2 := by
    unfold aux_sym_7418
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
    linear_combination (norm := module) c1.eq + c2.eq + I • aux_sym_10146.eq + (2 * I) • r1 - (I * I) • r2 + (I * I) • aux_sym_1252 - (2 : ℂ) • hI
  have e2 : aux_sym_7418 (N + I • (L - Λ)) (L + Λ - I • h) (-2) := by
    unfold aux_sym_7418
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
    linear_combination (norm := module) c1.eq + c2.eq - I • aux_sym_10146.eq + (2 * I) • r1 + (I * I) • r2 - (I * I) • aux_sym_1252 + (2 : ℂ) • hI
  have aux_sym_1305 := (p1 _ _ e0).2
  have f1 := (aux_sym_1492 _ e1).2.2
  have f2 := (aux_sym_1323 _ e2).2.2
  generalize aux_sym_178 n (N + I • (L - Λ)) = σ at *
  generalize I • h = h' at *
  refine aux_sym_8482 (aux_sym_8482 ?_)
  linear_combination (norm := noncomm_ring) f1 + f2 - aux_sym_1305 - aux_sym_1305

end alg

theorem lt_of_complex_norm_lem_4 {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [Fintype ι] (x x' : ι → V →L[ℂ] V)
    (H : V → V →L[ℂ] ℂ) (hxx : ∀ i k, x i * x k + x k * x i = 0) (hd : ∀ i, x i * x' i + x' i * x i = 1)
    (ho : ∀ i k, i ≠ k → x i * x' k + x' k * x i = 0)
    (h1 : ∀ i u v, H (x i u) v = H u (x' i v)) (h2 : ∀ i u v, H (x' i u) v = H u (x i v))
    (h0 : ∀ u, u ≠ 0 → (∀ i, x i u = 0) → 0 < (H u u).re) (u : V) (hu : u ≠ 0) : 0 < (H u u).re := by
  classical
  suffices key : ∀ s : Finset ι, ∀ u, u ≠ 0 → (∀ i, i ∉ s → x i u = 0) → 0 < (H u u).re from
    key Finset.univ u hu fun i hi => absurd (Finset.mem_univ i) hi
  have sq : ∀ i v, x i (x i v) = 0 := fun i v => by
    have : x i * x i = 0 := aux_sym_8482 (by rw [hxx, add_zero])
    exact congrArg (fun f : V →L[ℂ] V => f v) this
  have dec : ∀ i v, x i (x' i v) + x' i (x i v) = v := fun i v => congrArg (fun f : V →L[ℂ] V => f v) (hd i)
  have aux_sym_5336 : ∀ i k v, x k v = 0 → x k (x i v) = 0 := fun i k v aux_sym_6589 => by
    have : x k (x i v) + x i (x k v) = 0 := congrArg (fun f : V →L[ℂ] V => f v) (hxx k i)
    rwa [aux_sym_6589, map_zero, add_zero] at this
  have aux_sym_5555 : ∀ i k v, k ≠ i → x k v = 0 → x k (x' i v) = 0 := fun i k v hk aux_sym_6589 => by
    have : x k (x' i v) + x' i (x k v) = 0 := congrArg (fun f : V →L[ℂ] V => f v) (ho k i hk)
    rwa [aux_sym_6589, map_zero, add_zero] at this
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun u hu h => h0 u hu fun i => h i (Finset.notMem_empty i)
  | insert i s hi ih =>
    intro u hu h
    have ih' : ∀ u, (∀ i, i ∉ s → x i u = 0) → 0 ≤ (H u u).re := fun u h => by
      by_cases e : u = 0
      · rw [e, map_zero, zero_re]
      · exact (ih u e h).le
    have m1 : ∀ k, k ∉ s → x k (x i u) = 0 := fun k hk => by
      by_cases e : k = i
      · rw [e, sq]
      · exact aux_sym_5336 _ _ _ (h k (by simp [e, hk]))
    have aux_sym_1112 : ∀ k, k ∉ s → x k (x i (x' i u)) = 0 := fun k hk => by
      by_cases e : k = i
      · rw [e, sq]
      · exact aux_sym_5336 _ _ _ (aux_sym_5555 _ _ _ e (h k (by simp [e, hk])))
    have e : H u u = H (x i (x' i u)) (x i (x' i u)) + H (x i u) (x i u) := by
      have : x i (x' i (x i (x' i u))) = x i (x' i u) := by
        have := dec i (x i (x' i u))
        rwa [sq, map_zero, add_zero] at this
      rw [h1, h2, this, h1, ← map_add, dec]
    rw [e, add_re]
    by_cases z : x i u = 0
    · have : x i (x' i u) ≠ 0 := by
        have := dec i u
        rw [z, map_zero, add_zero] at this
        rwa [this]
      exact add_pos_of_pos_of_nonneg (ih _ this aux_sym_1112) (ih' _ m1)
    · exact add_pos_of_nonneg_of_pos (ih' _ aux_sym_1112) (ih _ z m1)

end aux_sym_7646.aux_sym_8701.aux_sym_6404
