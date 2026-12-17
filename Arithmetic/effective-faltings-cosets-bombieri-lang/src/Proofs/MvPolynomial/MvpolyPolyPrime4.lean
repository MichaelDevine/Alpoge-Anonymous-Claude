module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly121

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs5030

open Finset

private theorem mvpoly_lem_42 {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℤ) :
    MvPolynomial.finSuccEquiv ℚ n (f.map (Int.castRingHom ℚ)) =
      (MvPolynomial.finSuccEquiv ℤ n f).map (MvPolynomial.map (Int.castRingHom ℚ)) := by
  ext i m
  simp only [MvPolynomial.finSuccEquiv_coeff_coeff, Polynomial.coeff_map,
    MvPolynomial.coeff_map]

private theorem poly_eq_of_mvpoly_lem_27 {n : ℕ} (q : MvPolynomial (Fin n) ℚ) :
    MvPolynomial.finSuccEquiv ℚ n (MvPolynomial.rename Fin.succ q) = Polynomial.C q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, MvPolynomial.finSuccEquiv_X_succ]

private theorem of_mvpoly_lem_412 {n : ℕ} (q : MvPolynomial (Fin n) ℚ)
    (h : IsUnit (MvPolynomial.rename Fin.succ q)) : IsUnit q := by
  simpa [MvPolynomial.killCompl_rename_app] using
    h.map (MvPolynomial.killCompl (R := ℚ) (Fin.succ_injective n))

private theorem aux_eq_lem_2612 {n : ℕ} (a b : Fin (n + 1) → ℤ) :
    #(Icc a b) = #(Icc (a 0) (b 0)) * #(Icc (Fin.tail a) (Fin.tail b)) := by
  rw [Pi.card_Icc, Pi.card_Icc, Fin.prod_univ_succ]
  rfl

private theorem aux_le_lem_5891 {n : ℕ} (a b : Fin (n + 1) → ℤ)
    (P : (Fin n → ℤ) → Prop) [DecidablePred P] :
    #{x ∈ Icc a b | P (Fin.tail x)} ≤
      #(Icc (a 0) (b 0)) * #{y ∈ Icc (Fin.tail a) (Fin.tail b) | P y} := by
  rw [← card_product]
  refine le_trans (card_le_card ?_)
    (card_image_le (f := fun q : ℤ × (Fin n → ℤ) => (Fin.cons q.1 q.2 : Fin (n + 1) → ℤ)))
  intro x hx
  rw [mem_filter, mem_Icc] at hx
  rw [mem_image]
  refine ⟨(x 0, Fin.tail x), ?_, Fin.cons_self_tail x⟩
  simp only [mem_product, mem_Icc, mem_filter]
  exact ⟨⟨hx.1.1 0, hx.1.2 0⟩, ⟨fun i => hx.1.1 i.succ, fun i => hx.1.2 i.succ⟩, hx.2⟩

private theorem mvpoly_coeff_of_poly_lem {n s d : ℕ} (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ)
    (hG : mvpolyDef_160 G)
    (hd : ∀ i, (MvPolynomial.finSuccEquiv ℤ n (G i)).natDegree ≤ d) :
    mvpolyDef_160 (fun k : Fin (s * (d + 1)) =>
      (MvPolynomial.finSuccEquiv ℤ n (G (finProdFinEquiv.symm k).1)).coeff
        (finProdFinEquiv.symm k).2) := by
  intro q hq
  refine of_mvpoly_lem_412 q (hG _ fun i => ?_)
  have hC : Polynomial.C q ∣
      (MvPolynomial.finSuccEquiv ℤ n (G i)).map (MvPolynomial.map (Int.castRingHom ℚ)) := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro j
    rw [Polynomial.coeff_map]
    by_cases hj : j ≤ d
    · simpa using hq (finProdFinEquiv (i, ⟨j, Nat.lt_succ_of_le hj⟩))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hd i) (not_le.1 hj)),
        map_zero]
      exact dvd_zero _
  rw [← mvpoly_lem_42, ← poly_eq_of_mvpoly_lem_27] at hC
  exact (map_dvd_iff (MvPolynomial.finSuccEquiv ℚ n)).1 hC

private theorem mvpoly_coeff_lem_4 {n e H : ℕ} (f : MvPolynomial (Fin (n + 1)) ℤ)
    (hf : AuxNs5898 e H f) (j : ℕ) : AuxNs5898 e H ((MvPolynomial.finSuccEquiv ℤ n f).coeff j) := by
  refine ⟨?_, fun m => ?_⟩
  · by_cases h : (MvPolynomial.finSuccEquiv ℤ n f).coeff j = 0
    · rw [h, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
    · exact (Nat.le_add_right _ _).trans
        ((MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le f j h).trans hf.1)
  · rw [MvPolynomial.finSuccEquiv_coeff_coeff]
    exact hf.2 _

private theorem mvpoly_poly_le_lem_45 {n e H : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℤ) (hf : AuxNs5898 e H f) :
    (MvPolynomial.finSuccEquiv ℤ n f).natDegree ≤ e := by
  rw [MvPolynomial.natDegree_finSuccEquiv]
  exact (MvPolynomial.degreeOf_le_totalDegree f 0).trans hf.1

open scoped Classical in
theorem aux_lem_2787 : auxDef_4716 := by
  intro h_step_36959 h_step_29718 n h_step_11902 s G e H hG hsize a z hz X hX lo up h_step_32421
  obtain ⟨_, R, hR, hsum, h_step_32972⟩ := h_step_36959 n s G e H hG hsize
  have hd : ∀ i, (MvPolynomial.finSuccEquiv ℤ n (G i)).natDegree ≤ e := fun i =>
    mvpoly_poly_le_lem_45 (G i) (hsize i)
  set c : Fin (s * (e + 1)) → MvPolynomial (Fin n) ℤ := fun k =>
    (MvPolynomial.finSuccEquiv ℤ n (G (finProdFinEquiv.symm k).1)).coeff
      (finProdFinEquiv.symm k).2
  have h_step_32676 : ∀ k, AuxNs5898 e H (c k) := fun k => mvpoly_coeff_lem_4 _ (hsize _) _
  have h_step_16030 : (auxDef_13697 (n + 1) s e H a z : ℝ) =
      (auxDef_13697 n (s * (e + 1)) e H a z : ℝ) +
        (auxDef_6288 n (auxDef_14080 s e) (auxDef_8718 s n e H) a z : ℝ) := by
    rw [← Nat.cast_add]
    rfl
  have hX1 : (auxDef_13697 n (s * (e + 1)) e H a z : ℝ) ≤ X := by
    rw [h_step_16030] at hX
    linarith [(Nat.cast_nonneg (auxDef_6288 n (auxDef_14080 s e) (auxDef_8718 s n e H) a z) :
      (0 : ℝ) ≤ _)]
  have hX2 : (auxDef_6288 n (auxDef_14080 s e) (auxDef_8718 s n e H) a z : ℝ) ≤ X := by
    rw [h_step_16030] at hX
    linarith [(Nat.cast_nonneg (auxDef_13697 n (s * (e + 1)) e H a z) : (0 : ℝ) ≤ _)]
  have h_step_54051 : auxDef_13122 X (1 / ((a : ℝ) + 1)) (Fin.tail lo) (Fin.tail up) := fun i => h_step_32421 i.succ
  set A := {x ∈ Icc lo up | (fun y : Fin n → ℤ => ∃ p : ℕ, p.Prime ∧ z < p ∧
    ∀ k, (p : ℤ) ∣ MvPolynomial.eval y (c k)) (Fin.tail x)}
  set B : Fin s → Finset (Fin (n + 1) → ℤ) := fun i => {x ∈ Icc lo up | ∃ p : ℕ, p.Prime ∧
    z < p ∧ (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) R ∧
    (∃ j, ¬ (p : ℤ) ∣
      MvPolynomial.eval (Fin.tail x) ((MvPolynomial.finSuccEquiv ℤ n (G i)).coeff j)) ∧
    (p : ℤ) ∣ MvPolynomial.eval x (G i)}
  have hcover : {x ∈ Icc lo up | ∃ p : ℕ, p.Prime ∧ z < p ∧
      ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (G i)} ⊆ A ∪ univ.biUnion B := by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨hxB, p, hp, h_step_2415, aux_sym_2075⟩ := hx
    by_cases aux_sym_3246 : ∀ k, (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) (c k)
    · exact mem_union_left _ (mem_filter.2 ⟨hxB, p, hp, h_step_2415, aux_sym_3246⟩)
    · obtain ⟨k, hk⟩ := not_forall.1 aux_sym_3246
      have h_step_33415 : MvPolynomial.eval x (MvPolynomial.rename Fin.succ R) =
          MvPolynomial.eval (Fin.tail x) R := by
        rw [MvPolynomial.eval_rename]
        rfl
      have h_step_22303 : (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) R := by
        rw [← h_step_33415, ← hsum, map_sum]
        exact dvd_sum fun i _ => by
          rw [map_mul]
          exact dvd_mul_of_dvd_right (aux_sym_2075 i) _
      refine mem_union_right _ (mem_biUnion.2 ⟨(finProdFinEquiv.symm k).1, mem_univ _, ?_⟩)
      exact mem_filter.2 ⟨hxB, p, hp, h_step_2415, h_step_22303, ⟨_, hk⟩, aux_sym_2075 _⟩
  have hA : (#A : ℝ) ≤ #(Icc (lo 0) (up 0)) *
      ((auxDef_10225 n (s * (e + 1)) e H a : ℝ) / z * #(Icc (Fin.tail lo) (Fin.tail up))) := by
    have h1 := aux_le_lem_5891 lo up (fun y : Fin n → ℤ => ∃ p : ℕ, p.Prime ∧ z < p ∧
      ∀ k, (p : ℤ) ∣ MvPolynomial.eval y (c k))
    have h2 := h_step_11902 (s * (e + 1)) c e H (mvpoly_coeff_of_poly_lem G hG hd) h_step_32676 a z hz X hX1
      _ _ h_step_54051
    unfold aux_sym_5866 at h2
    calc (#A : ℝ) ≤ (#(Icc (lo 0) (up 0)) : ℝ) *
          (#{y ∈ Icc (Fin.tail lo) (Fin.tail up) | ∃ p : ℕ, p.Prime ∧ z < p ∧
            ∀ k, (p : ℤ) ∣ MvPolynomial.eval y (c k)} : ℕ) := by exact_mod_cast h1
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hB : ∀ i, (#(B i) : ℝ) ≤
      (auxDef_8162 n (auxDef_14080 s e) (auxDef_8718 s n e H) e a : ℝ) / z * #(Icc lo up) :=
    fun i => h_step_29718 n R (G i) (auxDef_14080 s e) (auxDef_8718 s n e H) e hR h_step_32972 (hsize i).1
      a z hz X hX2 lo up h_step_32421
  unfold aux_sym_5866
  have hcard : (#{x ∈ Icc lo up | ∃ p : ℕ, p.Prime ∧ z < p ∧
      ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (G i)} : ℝ) ≤ #A + ∑ i, (#(B i) : ℝ) := by
    have := (card_le_card hcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
    exact_mod_cast this
  have aux_sym_903 : (#(Icc lo up) : ℝ) =
      #(Icc (lo 0) (up 0)) * #(Icc (Fin.tail lo) (Fin.tail up)) := by
    rw [aux_eq_lem_2612]
    push_cast
    ring
  have hconst : (auxDef_10225 (n + 1) s e H a : ℝ) =
      (auxDef_10225 n (s * (e + 1)) e H a : ℝ) +
        s * (auxDef_8162 n (auxDef_14080 s e) (auxDef_8718 s n e H) e a : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    rfl
  calc _ ≤ (#A : ℝ) + ∑ i, (#(B i) : ℝ) := hcard
    _ ≤ (auxDef_10225 n (s * (e + 1)) e H a : ℝ) / z * #(Icc lo up) +
        ∑ _i : Fin s,
          (auxDef_8162 n (auxDef_14080 s e) (auxDef_8718 s n e H) e a : ℝ) / z * #(Icc lo up) := by
        refine add_le_add (hA.trans (le_of_eq ?_)) (sum_le_sum fun i _ => hB i)
        rw [aux_sym_903]
        ring
    _ = (auxDef_10225 (n + 1) s e H a : ℝ) / z * #(Icc lo up) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hconst]
        ring

end AuxNs3019.AuxNs5030
