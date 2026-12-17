import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace12

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V
open aux_sym_5167.V.aux_sym_7037 (aux_sym_8606 Lift aux_sym_388 aux_sym_6190 AuxNs332 matrixDetDef_2 numberFieldSumDef_3)
open Fintype (card)

private def coeffSumDef_11 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_eq_of_finset_lem_12 {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : coeffSumDef_11 P = ∑ a ∈ S, (P.coeff a).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem aux_le_lem_4107 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    coeffSumDef_11 (P + Q) ≤ coeffSumDef_11 P + coeffSumDef_11 Q := by
  classical
  rw [coeff_sum_eq_of_finset_lem_12 (support_add (p := P) (q := Q)),
    coeff_sum_eq_of_finset_lem_12 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_sum_eq_of_finset_lem_12 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by
    simp only [AddMonoidAlgebra.coeff_add]; exact Int.natAbs_add_le _ _

private theorem eq_of_mvpoly_lem_291 {σ : Type} (P : MvPolynomial σ ℤ) : coeffSumDef_11 (-P) = coeffSumDef_11 P := by
  simp [coeffSumDef_11, support_neg, Int.natAbs_neg]

private theorem eq_of_mvpoly_lem_155 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) : coeffSumDef_11 (P * X i) = coeffSumDef_11 P := by
  unfold coeffSumDef_11
  rw [support_mul_X, Finset.sum_map]
  simp only [addRightEmbedding_apply, coeff_mul_X]

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem aux_lem_7501 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, aux_sym_6714 h hb, hz⟩

private theorem aux_sym_10023 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) : aux_sym_388 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  have h : coeffSumDef_11 (rename f P) = coeffSumDef_11 P := by
    unfold coeffSumDef_11
    rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
    simp only [coeff_rename_mapDomain f hf]
  exact (le_of_eq h).trans hP.2

private theorem of_mvpoly_lem_369 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (i : σ) (hP : aux_sym_388 g P)
    (hQ : aux_sym_388 g Q) : aux_sym_388 (g + 1) (Q * X i - P) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) (hP.1.trans (Nat.le_succ g))), ?_⟩
  · rw [totalDegree_X]
    exact Nat.add_le_add_right hQ.1 1
  · calc coeffSumDef_11 (Q * X i - P) ≤ coeffSumDef_11 (Q * X i) + coeffSumDef_11 (-P) := by
          rw [sub_eq_add_neg]; exact aux_le_lem_4107 _ _
      _ = coeffSumDef_11 Q + coeffSumDef_11 P := by rw [eq_of_mvpoly_lem_155, eq_of_mvpoly_lem_291]
      _ ≤ 2 ^ g + 2 ^ g := Nat.add_le_add hQ.2 hP.2
      _ = 2 ^ (g + 1) := by ring

private theorem aux_le_lem_2123 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b + 2 ≤ G b :=
  ((Nat.pow_one (b + 2)).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 b)

private theorem aux_le_lem_449 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : 2 * b ≤ G b := by
  have h : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith

private theorem aux_sym_3857 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (by have := aux_le_lem_2123 hG b; omega) h

private theorem aux_lem_23 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g N : ℕ} (h : g ≤ N) :
    (g + 1) * (1 + g * G g) + N ≤ G (G N) := by
  have h_step_56129 : G g ≤ G N := hG.1 h
  have hNM : N + 2 ≤ G N := aux_le_lem_2123 hG N
  have h3 : (G N + 2) ^ 3 ≤ G (G N) :=
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ G N + 2)).trans (hG.2 (G N))
  have aux_sym_4200 : (G N + 2) ^ 3 = (G N + 1) * (1 + G N * G N) + G N + (5 * G N * G N + 10 * G N + 7) := by ring
  have hm : (g + 1) * (1 + g * G g) ≤ (G N + 1) * (1 + G N * G N) :=
    Nat.mul_le_mul (by omega) (Nat.add_le_add_left (Nat.mul_le_mul (by omega) h_step_56129) 1)
  omega

private theorem aux_le_lem_8556 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    2 * G ((g + 1) * (1 + g * G g)) ≤ G' g := by
  have h1 : G ((g + 1) * (1 + g * G g)) ≤ G^[3] g := hL.1.1 (by have := aux_lem_23 hL.1 (le_refl g); omega)
  have h2 : 2 * G^[3] g ≤ G^[4] g := aux_le_lem_449 hL.1 _ |>.trans_eq (Function.iterate_succ_apply' _ _ _).symm
  have h3 := aux_sym_3857 hL.1 (by norm_num : 4 ≤ 99) g
  have h4 := hL.2 g
  omega

private theorem le_of_number_field_lem_105 (hT : numberFieldFinrankLogDef_28) {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ)
    (F : Type) [Field F] [NumberField F] :
    1 + auxDef_26 (G ((g + 1) * (1 + g * G g))) F ≤ auxDef_26 (G' g) F := by
  obtain ⟨-, hmono, aux_sym_1561, -, hmul⟩ := hT F
  set B := G ((g + 1) * (1 + g * G g))
  have hB : 1 ≤ B := by have := aux_le_lem_2123 hL.1 ((g + 1) * (1 + g * G g)); omega
  have h1 : (1 : ℝ) ≤ auxDef_26 B F := (by exact_mod_cast hB : (1 : ℝ) ≤ B).trans (aux_sym_1561 B)
  have h2 : ((2 : ℕ) : ℝ) * auxDef_26 B F ≤ auxDef_26 (2 * B) F := hmul B 2
  have h3 : auxDef_26 (2 * B) F ≤ auxDef_26 (G' g) F := hmono _ _ (aux_le_lem_8556 hL g)
  push_cast at h2
  linarith

section h_step_6726
variable {σ ν κ : Type}

private def auxDef_10438 (σ ν κ : Type) : σ ⊕ ν → σ ⊕ (ν ⊕ κ) := Sum.map id Sum.inl

private theorem aux_injective_lem_154 : Function.Injective (auxDef_10438 σ ν κ) :=
  Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩

private theorem sum_eq_lem_181 [Fintype σ] [Fintype ν] [Fintype κ] {R : Type} [AddCommMonoid R] (f : σ ⊕ (ν ⊕ κ) → R) :
    ∑ l, f l = ∑ l, f (auxDef_10438 σ ν κ l) + ∑ k, f (.inr (.inr k)) := by
  simp [Fintype.sum_sum_type, auxDef_10438, add_assoc]

private def aux_sym_10072 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ) :
    ν ⊕ κ → MvPolynomial (σ ⊕ (ν ⊕ κ)) ℤ :=
  Sum.elim (fun i => rename (auxDef_10438 σ ν κ) (ρ i))
    fun k => rename (auxDef_10438 σ ν κ) (q k) * X (.inr (.inr k)) - rename (auxDef_10438 σ ν κ) (p k)

private theorem mvpoly_eq_zero_lem_12 (k : κ) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (.inr k)) (rename (auxDef_10438 σ ν κ) P) = 0 := by
  refine pderiv_eq_zero_of_notMem_vars fun hm => ?_
  obtain ⟨i, -, hi⟩ := mem_vars_rename _ _ hm
  cases i <;> simp [auxDef_10438] at hi

private theorem aux_sym_7650 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    [DecidableEq κ] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {p q : κ → MvPolynomial (σ ⊕ ν) ℤ}
    {F : Type} [Field F] {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {u : κ → F} {v' : σ → κ → F}
    (hT : AuxNs332 ρ x v) (hu : ∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k))
    (aux_sym_6589 : ∀ s k, aeval x (q k) * v' s k =
      ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) :
    AuxNs332 (aux_sym_10072 ρ p q) (Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u))
      (fun s => Sum.elim (v s ∘ .inl) (Sum.elim (v s ∘ .inr) (v' s))) := by
  set y : σ ⊕ (ν ⊕ κ) → F := Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u)
  have hyx : y ∘ auxDef_10438 σ ν κ = x := by
    funext l; cases l <;> rfl
  have h_step_241 : ∀ k, y (.inr (.inr k)) = u k := fun k => rfl
  have heval : ∀ P : MvPolynomial (σ ⊕ ν) ℤ, aeval y (rename (auxDef_10438 σ ν κ) P) = aeval x P := fun P => by
    rw [aeval_rename, hyx]
  have aux_sym_6193 : ∀ l (P : MvPolynomial (σ ⊕ ν) ℤ),
      pderiv (auxDef_10438 σ ν κ l) (rename (auxDef_10438 σ ν κ) P) = rename (auxDef_10438 σ ν κ) (pderiv l P) :=
    fun l P => pderiv_rename aux_injective_lem_154 l P
  have h_step_10921 : ∀ (l : σ ⊕ ν) (k : κ),
      pderiv (auxDef_10438 σ ν κ l) (X (.inr (.inr k)) : MvPolynomial (σ ⊕ (ν ⊕ κ)) ℤ) = 0 := fun l k =>
    pderiv_X_of_ne (by cases l <;> simp [auxDef_10438])
  have hnew : ∀ k k', aeval y (pderiv (.inr (.inr k)) (aux_sym_10072 ρ p q (.inr k'))) =
      if k' = k then aeval x (q k) else 0 := fun k k' => by
    by_cases h : k' = k
    · subst h; simp [aux_sym_10072, mvpoly_eq_zero_lem_12, heval]
    · simp [aux_sym_10072, mvpoly_eq_zero_lem_12, h, pderiv_X_of_ne (fun e => h (Sum.inr_injective (Sum.inr_injective e)))]
  refine ⟨fun i => ?_, ?_, fun s t => hT.2.2.1 s t, fun s i => ?_⟩
  · cases i with
    | inl i => simp [aux_sym_10072, heval, hT.1 i]
    | inr k => simp [aux_sym_10072, heval, h_step_241, (hu k).2]
  · let C : Matrix κ ν F := Matrix.of fun k j => aeval y (pderiv (.inr (.inl j)) (aux_sym_10072 ρ p q (.inr k)))
    have aux_sym_5952 : (Matrix.of fun i j => aeval y (pderiv (.inr j) (aux_sym_10072 ρ p q i))) =
        Matrix.fromBlocks (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))) 0 C
          (Matrix.diagonal fun k => aeval x (q k)) := by
      ext i j
      rcases i with i | k <;> rcases j with j | j
      · exact (congrArg (aeval y) (aux_sym_6193 (.inr j) (ρ i))).trans (heval _)
      · simp [aux_sym_10072, mvpoly_eq_zero_lem_12]
      · rfl
      · rw [Matrix.of_apply, hnew, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]
        by_cases h : k = j
        · subst h; simp
        · simp [h]
    rw [aux_sym_5952, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal]
    exact mul_ne_zero hT.2.1 (Finset.prod_ne_zero_iff.mpr fun k _ => (hu k).1)
  · rw [sum_eq_lem_181]
    cases i with
    | inl i =>
      have h := hT.2.2.2 s i
      simp only [aux_sym_10072, Sum.elim_inl, mvpoly_eq_zero_lem_12, map_zero, mul_zero, Finset.sum_const_zero,
        add_zero, aux_sym_6193, heval]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      cases l <;> rfl
    | inr k =>
      have hk := aux_sym_6589 s k
      have hsum : ∑ k', (Sum.elim (v s ∘ .inl) (Sum.elim (v s ∘ .inr) (v' s))) (.inr (.inr k')) *
          aeval y (pderiv (.inr (.inr k')) (aux_sym_10072 ρ p q (.inr k))) = v' s k * aeval x (q k) := by
        simp only [hnew]
        simp
      rw [hsum]
      have hold' : ∀ l, aeval y (pderiv (auxDef_10438 σ ν κ l) (aux_sym_10072 ρ p q (.inr k))) =
          aeval x (pderiv l (q k)) * u k - aeval x (pderiv l (p k)) := fun l => by
        simp [aux_sym_10072, aux_sym_6193, heval, h_step_10921, h_step_241]
        ring
      simp only [hold']
      have aux_sym_3543 : ∀ l, (Sum.elim (v s ∘ .inl) (Sum.elim (v s ∘ .inr) (v' s))) (auxDef_10438 σ ν κ l) = v s l := by
        intro l; cases l <;> rfl
      simp only [aux_sym_3543]
      have : ∑ l, v s l * (aeval x (pderiv l (q k)) * u k - aeval x (pderiv l (p k))) =
          -∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [this, ← hk]
      ring

end h_step_6726

theorem aux_lem_27007 : auxDef_10179 := by
  intro aux_sym_4786 G G' hL hQ hF g σ ν κ _ _ _ _ _ ρ p q hcard hρ hpq F _ _ x v u v' hT hu aux_sym_6589
  classical
  have h_step_20290 : card κ ≤ g := by omega
  have hgg' : g + 1 ≤ (g + 1) * (1 + g * G g) := Nat.le_mul_of_pos_right _ (by omega)
  have hc : card (σ ⊕ (ν ⊕ κ)) ≤ (g + 1) * (1 + g * G g) := by
    simp only [Fintype.card_sum] at hcard ⊢; omega
  have hb : ∀ i, aux_sym_388 ((g + 1) * (1 + g * G g)) (aux_sym_10072 ρ p q i) := by
    rintro (i | k)
    · exact aux_sym_6714 (by omega) (aux_sym_10023 aux_injective_lem_154 (hρ i))
    · exact aux_sym_6714 hgg' (of_mvpoly_lem_369 _ (aux_sym_10023 aux_injective_lem_154 (hpq k).1)
        (aux_sym_10023 aux_injective_lem_154 (hpq k).2))
  rcases hF _ σ (ν ⊕ κ) (aux_sym_10072 ρ p q) hc hb F _ _ (aux_sym_7650 hT hu aux_sym_6589) with hE | hF'
  · exact Or.inl (aux_lem_7501 ((Nat.le_mul_of_pos_left _ (by norm_num)).trans (aux_le_lem_8556 hL g)) hE)
  refine Or.inr fun a b ha hb' => (hF' (fun w t => .inr (.inr (a w t))) (fun w t => .inr (.inr (b w t))) ha hb').trans ?_
  set d := finrank ℚ F with hd
  set S := ∑ l, logHeight₁ (x l) with hS
  have h_step_21006 : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
  have hu1 : ∀ k, logHeight₁ (u k) ≤ G g * (d + S) := fun k => by
    have h := hQ g F (σ ⊕ ν) x (u k) ⟨p k, q k, (hpq k).1, (hpq k).2, (hu k).1, (hu k).2⟩
    simp only [aux_sym_4157.ht, ← Finset.sum_div] at h
    rw [← hd, ← hS] at h
    have h2 : logHeight₁ (u k) / d * d ≤ G g * (1 + S / d) * d := mul_le_mul_of_nonneg_right h h_step_21006.le
    rw [div_mul_cancel₀ _ h_step_21006.ne'] at h2
    calc logHeight₁ (u k) ≤ G g * (1 + S / d) * d := h2
      _ = G g * (d + S) := by field_simp
  have hU : ∑ l, logHeight₁ ((Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u)) l) ≤
      S + card κ * (G g * (d + S)) := by
    rw [sum_eq_lem_181]
    refine add_le_add (le_of_eq ?_) ?_
    · exact Finset.sum_congr rfl fun l _ => by cases l <;> rfl
    · calc ∑ k, logHeight₁ (u k) ≤ ∑ _k : κ, (G g * (d + S) : ℝ) := Finset.sum_le_sum fun k _ => hu1 k
        _ = card κ * (G g * (d + S)) := by simp
  have hm1 : ((1 + card κ * G g : ℕ) : ℝ) * (g + 1) ≤ ((g + 1) * (1 + g * G g) : ℕ) + 1 := by
    have : (1 + card κ * G g) * (g + 1) ≤ (g + 1) * (1 + g * G g) + 1 := by
      have := Nat.mul_le_mul_right (G g) h_step_20290
      nlinarith
    exact_mod_cast this
  have aux_sym_3668 : ((card κ * G g : ℕ) : ℝ) ≤ ((g + 1) * (1 + g * G g) : ℕ) + 1 := by
    have : card κ * G g ≤ (g + 1) * (1 + g * G g) + 1 := by
      have := Nat.mul_le_mul_right (G g) h_step_20290
      nlinarith
    exact_mod_cast this
  have hθ := mul_le_mul_of_nonneg_left (le_of_number_field_lem_105 aux_sym_4786 hL g F) h_step_21006.le
  set g' := (g + 1) * (1 + g * G g)
  have hpos : (0 : ℝ) < g' + 1 := by positivity
  have h_step_35130 : 1 / ((g' : ℝ) + 1) * ∑ l, logHeight₁ ((Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u)) l) ≤
      1 / ((g : ℝ) + 1) * S + d := by
    push_cast at hm1 aux_sym_3668
    have h1 : (1 + (card κ : ℝ) * G g) / ((g' : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := by
      rw [div_le_div_iff₀ hpos (by positivity)]
      linarith
    have h2 : ((card κ : ℝ) * G g) / ((g' : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hpos]
      exact aux_sym_3668
    calc 1 / ((g' : ℝ) + 1) * ∑ l, logHeight₁ ((Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u)) l)
        ≤ 1 / ((g' : ℝ) + 1) * ((1 + (card κ : ℝ) * G g) * S + (card κ : ℝ) * G g * d) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1 + (card κ : ℝ) * G g) / ((g' : ℝ) + 1) * S + ((card κ : ℝ) * G g) / ((g' : ℝ) + 1) * d := by
          ring
      _ ≤ 1 / ((g : ℝ) + 1) * S + 1 * d :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hS0) (mul_le_mul_of_nonneg_right h2 h_step_21006.le)
      _ = 1 / ((g : ℝ) + 1) * S + d := by ring
  linarith

end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
