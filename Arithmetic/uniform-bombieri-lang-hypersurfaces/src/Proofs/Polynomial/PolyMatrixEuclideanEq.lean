module

public import Proofs.Metric.DistNormExpLe

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65
open Flat (aux_sym_9435)
variable {A B M ι ι' κ κ' : Type} [Fintype A] [Fintype B] [Fintype M] [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  (F : Flat) {s G R : ℝ}

theorem aux_sym_10314.sum_eq_lem_448 (a : aux_sym_10314) (g : ∀ v, a.X v → ℕ) (e : ℕ) (h : ∀ x, a.T x ≠ 0 → e ≤ ∑ v, g v (x v)) :
    (a.auxDef_7188 fun x => if ∑ v, g v (x v) = e then a.T x else 0).AuxNs6552 a := by
  classical
  let A (v : a.V) (x x' : ∀ v, a.X v) : Polynomial ℚ := if x v = x' v then Polynomial.X ^ g v (x v) else 0
  have hA (x x') : ∏ v, A v x x' = if x = x' then Polynomial.X ^ ∑ v, g v (x v) else 0 := by
    simp only [A, prod_ite_zero, prod_pow_eq_pow_sum, mem_univ, forall_true_left, funext_iff]
  refine ⟨{ Z := a.V, place := a.y, p := id, p' := id, hp := fun _ => rfl, hp' := fun _ => rfl, A := A
            loc := fun v _ _ _ _ h h' => by simp only [A, h v rfl, h' v rfl] }, e, fun x i hi => ?_,
    fun x x' _ hx => ?_⟩
  · change ∀ v, a.X v at x
    change (∑ x', (∏ v, A v x x') * Polynomial.C (a.T x')).coeff i =
      if i = e then if ∑ v, g v (x v) = e then a.T x else 0 else 0
    simp only [hA, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
      one_mul]
    by_cases h0 : a.T x = 0
    · simp [h0]
    · have := h x h0
      split_ifs <;> first | rfl | omega
  · obtain rfl : x = x' := funext fun v => not_not.1 fun aux_sym_6589 => hx v (ite_eq_right aux_sym_6589)
    exact le_rfl

theorem le_of_norm_lem_7 (hs : 0 ≤ s) (t : aux_sym_340 B) (u : aux_sym_340 A) (k : B → A → ℚ) (hR : 0 ≤ R) (ht : ∀ l, ‖t.d l‖ ≤ R)
    (hu : ∀ l, ‖u.d l‖ ≤ R) : aux_sym_9435 (aux_sym_307 s t u k).y ≤ s + 4 * R := by
  have h₀ (p q : AuxNs119) : dist (p + q) q = ‖p‖ := by simp
  have h₁ := le_of_dist_lem (aux_sym_307 s t u k).y (Sum.elim (fun _ => !₂[0, s]) fun _ => 0) hR (by
    rintro (l | l)
    · exact (h₀ (t.d l) _).trans_le (ht l)
    · exact (dist_zero_right _).trans_le (hu l))
  have h₂ := le_of_convex_lem_2 (Sum.elim (fun _ : t.L => (!₂[0, s] : AuxNs119)) fun _ : u.L => 0) ![!₂[0, s], 0] (by
    rintro (l | l)
    exacts [subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩])
  have h₃ : dist (!₂[0, s] : AuxNs119) 0 = s := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  rw [dist_eq_lem_102, h₃] at h₂
  exact h₁.trans (add_le_add h₂ (mul_le_mul_of_nonneg_right Real.pi_le_four hR))

omit [Fintype A] in
theorem aux_sym_340.norm_le_lem_81 {a : ι → aux_sym_340 A} (hR : 0 ≤ R) (h : ∀ i l, ‖(a i).d l‖ ≤ R) (o) : ‖(aux_sym_7739 a).d o‖ ≤ R := by
  rcases o with _ | ⟨i, l⟩
  exacts [norm_zero.trans_le hR, h i l]

variable (b : κ → aux_sym_340 A) (a : ι → aux_sym_340 A)

theorem aux_lem_18814 (s : ℝ) (m : Matrix κ ι ℚ) (z) : (aux_sym_5631 s b a m).T z =
    m (z (.inl none)) (z (.inr none)) * (aux_sym_5631 s b a fun _ _ => 1).T z := by
  refine Eq.symm ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans (sum_congr rfl fun α _ => ?_)))
  by_cases hβ : z (.inl none) = β.1
  · by_cases hα : z (.inr none) = α.1
    · rw [hβ, hα, ← mul_assoc, ← mul_assoc, mul_ite, mul_one, mul_zero]
    · have h := aux_sym_340.aux_eq_zero_lem_1158 (a := a) (z := fun l => z (.inr l)) hα
      exact (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ h)).trans (mul_eq_zero_of_right _ h).symm
  · have h (c : ℚ) : c * _ * (aux_sym_340.aux_sym_7739 a).T α (fun l => z (.inr l)) = 0 := mul_eq_zero_of_left
      (mul_eq_zero_of_right _ (aux_sym_340.aux_eq_zero_lem_1158 (a := b) (z := fun l => z (.inl l)) hβ)) _
    exact (mul_eq_zero_of_right _ (h _)).trans (h _).symm

theorem eq_of_matrix_lem_895 (s : ℝ) (m m' : Matrix κ ι ℚ) (T : (∀ v, (aux_sym_5631 s b a m).X v) → ℚ)
    (h : ∀ z, m' (z (.inl none)) (z (.inr none)) * (aux_sym_5631 s b a fun _ _ => 1).T z = T z) :
    aux_sym_5631 s b a m' = (aux_sym_5631 s b a m).auxDef_7188 T :=
  congrArg (aux_sym_5631 s b a m).auxDef_7188 (funext fun z => (aux_lem_18814 b a s m' z).trans (h z))

theorem log_card_lem_17 (s : ℝ) (m : Matrix κ ι ℚ) (z) : (aux_sym_5631 s b a m).aux_decl_350 z =
    (aux_sym_340.aux_sym_7739 b).aux_decl_350 (fun l => z (.inl l)) + (aux_sym_340.aux_sym_7739 a).aux_decl_350 (fun l => z (.inr l)) - s * Real.log (Fintype.card A) :=
  (aux_sym_10314.aux_eq_lem_4311 ..).trans ((congrArg (· + _) (aux_eq_lem_432 ..)).trans (sub_eq_add_neg ..).symm)

theorem aux_eq_zero_lem_2110 : (aux_sym_5631 s b a 0).ex F G = 0 :=
  aux_sym_10314.aux_eq_zero_lem_130 F G (funext fun z => (aux_lem_18814 b a s 0 z).trans (zero_mul _))

theorem sum_le_of_matrix_norm_lem (hs : 0 ≤ s) (m : M → Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (aux_sym_5631 s b a (∑ j, m j)).ex F G ≤ ∑ j, (aux_sym_5631 s b a (m j)).ex F G := by
  have hV : aux_sym_9435 (aux_sym_5631 s b a 0).y ≤ G :=
    (le_of_norm_lem_7 hs _ _ (fun _ _ => 0) hR (aux_sym_340.norm_le_lem_81 hR hb) (aux_sym_340.norm_le_lem_81 hR ha)).trans hG
  refine le_trans (le_of_eq (congrArg (aux_sym_10314.ex F G) (eq_of_matrix_lem_895 b a s 0 _ _ fun z => ?_)))
    (aux_sym_10314.aux_lem_12981 F (aux_sym_5631 s b a 0) (fun j => (aux_sym_5631 s b a (m j)).T) h0 hV)
  refine (congrArg (· * _) (Matrix.sum_apply ..)).trans ((sum_mul ..).trans (Eq.symm ?_))
  exact (Finset.sum_apply ..).trans (sum_congr rfl fun j _ => aux_lem_18814 b a s (m j) z)

theorem sum_le_of_matrix_lem_32 [Inhabited M] [dec : DecidableEq M] (m : Matrix κ ι ℚ) (ρ : κ → M) (γ : ι → M)
    (h : ∀ k i, m k i ≠ 0 → ρ k = γ i) (hs : 0 < s) :
    ∑ μ, (aux_sym_5631 s b a fun k i => if ρ k = μ then m k i else 0).ex F s ≤ (aux_sym_5631 s b a m).ex F s := by
  obtain rfl : dec = fun μ μ' => Classical.propDecidable (μ = μ') := Subsingleton.elim ..
  classical
  let c : ∀ v, (aux_sym_5631 s b a m).X v → M :=
    Sum.rec (Option.rec ρ fun _ _ => default) (Option.rec γ fun _ _ => default)
  let S : Finset (aux_sym_5631 s b a m).V := {.inl none, .inr none}
  have hc : (aux_sym_5631 s b a m).finsetDef_282 S c := fun z hz => by
    have e := h _ _ (left_ne_zero_of_mul ((aux_lem_18814 b a s m z).symm.trans_ne hz))
    have aux_sym_6589 : ∀ v ∈ S, c v (z v) = ρ (z (.inl none)) := fun v aux_sym_6589 => by
      rcases mem_insert.1 aux_sym_6589 with rfl | aux_sym_6589
      · rfl
      · obtain rfl := mem_singleton.1 aux_sym_6589
        exact e.symm
    exact fun u hu v hv' => (aux_sym_6589 u hu).trans (aux_sym_6589 v hv').symm
  have hV : s ≤ aux_sym_9435 fun v : S => (aux_sym_5631 s b a m).y v := by
    have h₁ := le_of_convex_lem_2 ![(0 : AuxNs119) + !₂[0, s], 0] (fun v : S => (aux_sym_5631 s b a m).y v) fun j => by
      refine subset_convexHull ℝ _ ?_
      fin_cases j
      exacts [⟨⟨.inl none, mem_insert_self ..⟩, rfl⟩, ⟨⟨.inr none, mem_insert_of_mem (mem_singleton_self _)⟩, rfl⟩]
    rw [dist_eq_lem_102] at h₁
    refine le_trans (le_of_eq ?_) h₁
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs.le]
  refine le_trans (le_of_eq (sum_congr rfl fun μ _ => congrArg (aux_sym_10314.ex F s) ?_))
    (aux_sym_10314.sum_le_of_finset_lem_109 F (aux_sym_5631 s b a m) S c hc (mem_insert_self ..) hs hV)
  refine eq_of_matrix_lem_895 b a s m _ _ fun z => ?_
  exact (ite_mul ..).trans (if_congr Iff.rfl (aux_lem_18814 b a s m z).symm (zero_mul _))

theorem le_of_matrix_lem_166 (m : Matrix κ ι ℚ) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ) (h : ∀ k i, m k i ≠ 0 → e ≤ ρ k + γ i)
    (hG : 0 < G) : (aux_sym_5631 s b a fun k i => if ρ k + γ i = e then m k i else 0).ex F G ≤ (aux_sym_5631 s b a m).ex F G := by
  let g : ∀ v, (aux_sym_5631 s b a m).X v → ℕ := Sum.rec (Option.rec ρ fun _ _ => 0) (Option.rec γ fun _ _ => 0)
  have hg (z : ∀ v, (aux_sym_5631 s b a m).X v) : ∑ v, g v (z v) = ρ (z (.inl none)) + γ (z (.inr none)) :=
    (Fintype.sum_sum_type fun v => g v (z v)).trans (congrArg₂ (· + ·)
      ((Fintype.sum_option fun v => g (.inl v) (z (.inl v))).trans ((congrArg _ sum_const_zero).trans (add_zero _)))
      ((Fintype.sum_option fun v => g (.inr v) (z (.inr v))).trans ((congrArg _ sum_const_zero).trans (add_zero _))))
  refine le_trans (le_of_eq (congrArg (aux_sym_10314.ex F G) ?_)) ((aux_sym_10314.sum_eq_lem_448 (aux_sym_5631 s b a m) g e fun z hz =>
    (h _ _ (left_ne_zero_of_mul ((aux_lem_18814 b a s m z).symm.trans_ne hz))).trans (hg z).ge).aux_lem_7908 F hG)
  refine eq_of_matrix_lem_895 b a s m _ _ fun z => ?_
  exact (ite_mul ..).trans (if_congr (iff_of_eq (congrArg (· = e) (hg z).symm)) (aux_lem_18814 b a s m z).symm (zero_mul _))

omit [Fintype A] in
theorem aux_sym_340.aux_eq_lem_7458 (c : ℝ) (z) : (aux_sym_7739 fun i => (a i).up c).aux_decl_350 z = (aux_sym_7739 a).aux_decl_350 z + c := by
  refine (add_zero _).trans ((Fintype.sum_option fun o => (aux_sym_7739 fun i => (a i).up c).wt o (z o)).trans (Eq.symm ?_))
  refine (congrArg (· + c) ((add_zero _).trans (Fintype.sum_option fun o => (aux_sym_7739 a).wt o (z o)))).trans ?_
  exact add_right_comm ..

theorem exp_of_matrix_lem (m : Matrix κ ι ℚ) (c c' : ℝ) :
    (aux_sym_5631 s (fun k => (b k).up c) (fun i => (a i).up c') m).ex F G =
      Real.exp ((c + c') / G) * (aux_sym_5631 s b a m).ex F G := by
  refine Eq.trans (aux_sym_10314.aux_eq_lem_5345 F G ((aux_sym_5631 s b a m).up (c + c'))
    (aux_sym_5631 s (fun k => (b k).up c) (fun i => (a i).up c') m).wt (aux_sym_5631 s b a m).aux_sym_6643 fun z => ?_) (aux_sym_10314.aux_eq_lem_1656 F _ _)
  have key {x y x' y' w : ℝ} (h : x' = x + c) (h' : y' = y + c') : x' + y' - w = x + y - w + (c + c') := by linarith
  exact (log_card_lem_17 (fun k => (b k).up c) (fun i => (a i).up c') s m z).trans
    ((key (aux_sym_340.aux_eq_lem_7458 b c _) (aux_sym_340.aux_eq_lem_7458 a c' _)).trans
      ((aux_sym_10314.aux_eq_lem_4311 ..).trans (congrArg (· + (c + c')) (log_card_lem_17 b a s m z))).symm)

theorem of_matrix_lem_65 (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (aux_sym_5631 s b a m).aux_sym_7606 (aux_sym_5631 s (b ∘ f) (a ∘ e) (m.submatrix f e)) := by
  refine aux_sym_10314.aux_sym_7606.up (aux_sym_10314.aux_sym_7606.trans ?_ (aux_lem_33094 (aux_sym_340.aux_lem_4077 b f) (aux_sym_340.aux_lem_4077 a e) _).aux_sym_4418) _
  rw [eq_of_sum_lem_22 s _ _ _ _ fun g => ?_]
  · exact aux_sym_10314.aux_sym_7606.aux_sym_169 _
  · exact Fintype.sum_equiv (f.prodCongr (Equiv.refl A)) _ _ fun β =>
      Fintype.sum_equiv (e.prodCongr (Equiv.refl A)) _ _ fun α => rfl

theorem eq_of_matrix_lem_113 (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (aux_sym_5631 s (b ∘ f) (a ∘ e) (m.submatrix f e)).ex F G = (aux_sym_5631 s b a m).ex F G := by
  refine aux_sym_10314.aux_eq_lem_6537 F G ?_ (of_matrix_lem_65 b a m e f)
  simpa [Function.comp_assoc] using of_matrix_lem_65 (s := s) (b ∘ f) (a ∘ e) (m.submatrix f e) e.symm f.symm

theorem exp_log_le_of_matrix_lem_2 (a' : ι' → aux_sym_340 A) (m : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').aux_sym_7606 (a i)) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (aux_sym_5631 s b a' (m * q)).ex F G ≤
      (aux_sym_5631 s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  rw [aux_sym_5631, aux_sym_5631, aux_sym_10314.aux_eq_lem_1656, aux_sym_10314.aux_eq_lem_1656, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (exp_log_le_of_norm_lem_2 F s _ a a' q h _ hR ha hG))
    (Real.exp_pos _).le
  refine congrArg (fun k => (aux_sym_307 s (aux_sym_340.aux_sym_7739 b) (aux_sym_340.aux_sym_7739 a') k).ex F G) (funext₂ fun β α => ?_)
  split_ifs <;> simp [Matrix.mul_apply]

theorem exp_log_le_of_matrix_lem_8 (b' : κ' → aux_sym_340 A) (m : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ)
    (h : ∀ k' k, p k' k ≠ 0 → (b' k').aux_sym_7606 (b k)) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R) (hG : 0 < G) :
    (aux_sym_5631 s b' a (p * m)).ex F G ≤
      (aux_sym_5631 s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (κ × κ')) / G) := by
  rw [aux_sym_5631, aux_sym_5631, aux_sym_10314.aux_eq_lem_1656, aux_sym_10314.aux_eq_lem_1656, mul_assoc, aux_eq_lem_13785, aux_eq_lem_13785 F G s (aux_sym_340.aux_sym_7739 b)]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    (exp_log_le_of_norm_lem_2 F (-s) _ b b' (fun k k' => p k' k) (fun k k' => h k' k) _ hR hb hG)) (Real.exp_pos _).le
  refine congrArg (fun k => (aux_sym_307 (-s) (aux_sym_340.aux_sym_7739 a) (aux_sym_340.aux_sym_7739 b') k).ex F G) (funext₂ fun α β => ?_)
  split_ifs <;> simp [Matrix.mul_apply, mul_comm]

open Classical in
private theorem matrix_log_eq_lem_3 (k : κ) (i : ι) (c : ℚ) : aux_sym_5631 s b a (Matrix.single k i c) =
    (aux_sym_307 s ((aux_sym_340.aux_sym_7739 b).aux_sym_254 (Prod.mk k)) ((aux_sym_340.aux_sym_7739 a).aux_sym_254 (Prod.mk i)) fun β α =>
      c * if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A))) := by
  refine congrArg (aux_sym_10314.up · _) (eq_of_sum_lem_22 s _ _ _ _ fun f => ?_).symm
  simp [Fintype.sum_prod_type, Matrix.single_apply, ite_and, eq_comm]

open Classical in
theorem matrix_lem_76 (k : κ) (i : ι) (c : ℚ) : (aux_sym_5631 s b a (Matrix.single k i c)).aux_sym_7606 (aux_sym_352 s (b k) (a i)) :=
  matrix_log_eq_lem_3 b a k i c ▸ ((aux_lem_1863 ..).trans
    (aux_lem_33094 (aux_sym_340.aux_lem_2517 b k) (aux_sym_340.aux_lem_2517 a i) _).aux_sym_4418).up _

open Classical in
theorem matrix_lem_73 (k : κ) (i : ι) : (aux_sym_352 s (b k) (a i)).aux_sym_7606 (aux_sym_5631 s b a (Matrix.single k i 1)) := by
  rw [matrix_log_eq_lem_3]
  simp only [one_mul]
  exact (aux_lem_33094 (aux_sym_340.aux_lem_20897 b k) (aux_sym_340.aux_lem_20897 a i) _).aux_sym_4418.up _

theorem sum_le_of_matrix_norm_lem_2 (hs : 0 ≤ s) (m : Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (aux_sym_5631 s b a m).ex F G ≤ ∑ k, ∑ i, (aux_sym_352 s (b k) (a i)).ex F G := by
  classical
  have h := sum_le_of_matrix_norm_lem F b a hs (fun p : κ × ι => Matrix.single p.1 p.2 (m p.1 p.2)) hR hb ha hG h0
  simp only [Fintype.sum_prod_type, ← Matrix.matrix_eq_sum_single] at h
  refine h.trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)
  convert (matrix_lem_76 b a k i (m k i)).aux_lem_7908 F h0

theorem exp_eq_lem_113 (t u : aux_sym_340 A) (c c' : ℝ) :
    (aux_sym_352 s (t.up c) (u.up c')).ex F G = Real.exp ((c + c') / G) * (aux_sym_352 s t u).ex F G := by
  rw [aux_sym_352, aux_sym_352, aux_eq_lem_6483, aux_sym_10314.aux_eq_lem_1656, aux_sym_10314.aux_eq_lem_1656, aux_sym_10314.aux_eq_lem_1656, mul_left_comm]

end aux_sym_4249.AuxNs65
