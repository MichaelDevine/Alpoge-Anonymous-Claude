import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly36
set_option autoImplicit false

noncomputable section
open Matrix

namespace aux_sym_3085.P.MatrixLogNs3

theorem aux_le_lem_7213 (t : ℕ) (h : 10 ≤ t) : 10 * t ≤ (t ^ t ^ t ^ t ^ t).factorial := by
  have h0 : 0 < t := by omega
  have h1 : 2 ≤ t ^ t ^ t ^ t := le_trans (by omega) (Nat.le_self_pow (pow_pos h0 _).ne' t)
  calc 10 * t ≤ t * t := Nat.mul_le_mul_right t h
    _ = t ^ 2 := (pow_two t).symm
    _ ≤ t ^ t ^ t ^ t ^ t := Nat.pow_le_pow_right h0 h1
    _ ≤ _ := Nat.self_le_factorial _

variable {ι κ : Type}

theorem aux_lem_6059 {x : ι → Q} (h : x ≠ 0) (e : ℕ) : aux_sym_176 e x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  intro h0
  have h1 : ∏ _s : Fin e, x i = 0 := congrFun h0 fun _ => i
  exact Finset.prod_ne_zero_iff.2 (fun _ _ => hi) h1

theorem aux_ne_zero_lem_478 {x : ι → Q} {y : κ → Q} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_4751 x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  intro h0
  have h1 : x i * y j = 0 := congrFun h0 (i, j)
  exact mul_ne_zero hi hj h1

theorem aux_lem_28682 {x y : ι → Q} (h : aux_sym_5591 x y) (hy : y ≠ 0) : x ≠ 0 := by
  obtain ⟨c, hc, rfl⟩ := h
  exact smul_ne_zero hc hy

theorem aux_eq_lem_2920 (e : ℕ) (c : Q) (x : ι → Q) : aux_sym_176 e (c • x) = c ^ e • aux_sym_176 e x := by
  funext w
  simp [aux_sym_176, Finset.prod_mul_distrib]

def aux_sym_3228 (L : aux_sym_4778 ι) : Matrix (ι × ι) (Fin 4 → ι) Q :=
  Matrix.of fun p w => L p ((Fin.appendEquiv (α := ι) 2 2).symm w)

theorem aux_eq_lem_2600 (y : ι → Q) (u : (Fin 2 → ι) × (Fin 2 → ι)) :
    aux_sym_176 4 y (Fin.appendEquiv (α := ι) 2 2 u) = aux_sym_4751 (aux_sym_176 2 y) (aux_sym_176 2 y) u := by
  have h := Fin.prod_univ_add (a := 2) (b := 2) fun s => y (Fin.append u.1 u.2 s)
  simp only [Fin.append_left, Fin.append_right] at h
  exact h

theorem aux_lem_11835 [Fintype ι] (L : aux_sym_4778 ι) (y : ι → Q) : aux_sym_3228 L *ᵥ aux_sym_176 4 y = aux_decl_3 L y y := by
  funext p
  show ∑ w : Fin (2 + 2) → ι, L p ((Fin.appendEquiv (α := ι) 2 2).symm w) * aux_sym_176 4 y w =
    ∑ u, L p u * aux_sym_4751 (aux_sym_176 2 y) (aux_sym_176 2 y) u
  symm
  refine Fintype.sum_equiv (Fin.appendEquiv (α := ι) 2 2) _ _ fun u => ?_
  rw [Equiv.symm_apply_apply, aux_eq_lem_2600]

theorem aux_sym_216 (aux_sym_7488 : auxDef_8356) (hk : aux_sym_7685) (aux_sym_6360 : auxDef_1208) (aux_sym_9136 : auxDef_6409) (aux_sym_10135 : auxDef_9635) {T : Type} [Fintype ι] [AddCommGroup T]
    {R β : ℕ} (x : T → ι → Q) (L : aux_sym_4778 ι) (G : Matrix (Fin β → ι) (Fin β → ι) Q)
    (hR : Fintype.card ι + β + 5 ≤ R) (aux_sym_1945 : aux_decl_75 x L) (cut : ∀ y ≠ 0, G *ᵥ aux_sym_176 β y = 0 ↔ ∃ a, aux_sym_5591 y (x a)) :
    aux_sym_5642 (ht ∘ x) ∧ ∀ a, ht (x a) ≤ aux_sym_7115 (ht ∘ x) a + aux_sym_8248 3 R * (ht (co L G) + 1) := by
  have h_step_27666 : ∀ a b, aux_decl_3 L (x a) (x b) ≠ 0 := fun a b => aux_lem_28682 (aux_sym_1945.add a b) (aux_ne_zero_lem_478 (aux_sym_1945.ne _) (aux_sym_1945.ne _))
  have h_step_25479 : ∀ a b, ht (aux_decl_3 L (x a) (x b)) = ht (x (a + b)) + ht (x (a - b)) := fun a b =>
    ((hk (ι × ι) ι (aux_decl_3 L (x a) (x b)) (x a)).2.1 _ (aux_sym_1945.add a b)).trans
      ((hk ι ι (x (a + b)) (x (a - b))).2.2.2.1 (aux_sym_1945.ne _) (aux_sym_1945.ne _))
  have hH : 0 ≤ ht (co L G) := (hk _ ι (co L G) 0).1
  have hL : ht (fun p : (ι × ι) × ((Fin 2 → ι) × (Fin 2 → ι)) => L p.1 p.2) ≤ ht (co L G) :=
    (hk _ _ (co L G) (fun p : (ι × ι) × ((Fin 2 → ι) × (Fin 2 → ι)) => L p.1 p.2)).2.2.2.2.2.1 fun p =>
      Or.inr ⟨some (Sum.inl p), 1, IsOfFinOrder.one, (one_mul _).symm⟩
  have hF : ht (co (aux_sym_3228 L) G) ≤ ht (co L G) :=
    (hk _ _ (co L G) (co (aux_sym_3228 L) G)).2.2.2.2.2.1 fun p => Or.inr (by
      rcases p with _ | p | p
      · exact ⟨none, 1, IsOfFinOrder.one, (one_mul _).symm⟩
      · exact ⟨some (Sum.inl (p.1, (Fin.appendEquiv (α := ι) 2 2).symm p.2)), 1, IsOfFinOrder.one, (one_mul _).symm⟩
      · exact ⟨some (Sum.inr p), 1, IsOfFinOrder.one, (one_mul _).symm⟩)
  have aux_sym_4050 : R + 65536 ≤ aux_sym_8248 2 R := aux_sym_7488.2.1 2 R
  have aux_sym_393 : 10 * aux_sym_8248 2 R ≤ aux_sym_8248 3 R :=
    (aux_le_lem_7213 (aux_sym_8248 2 R) (le_trans (by omega) aux_sym_4050)).trans (aux_sym_7488.2.2.1 2 R (aux_sym_8248 2 R) le_rfl)
  obtain ⟨Δ, hΔ, -, aux_sym_6589⟩ := aux_sym_9136 ι (ι × ι) (Fin β → ι) R 4 β (aux_sym_3228 L) G (by omega) (by
    intro y h1 h2
    by_contra hy
    obtain ⟨a, c, hc, rfl⟩ := (cut y hy).1 h1
    rw [aux_eq_lem_2920, Matrix.mulVec_smul, aux_lem_11835] at h2
    exact smul_ne_zero (pow_ne_zero 4 hc) (h_step_27666 a a) h2)
  have aux_sym_8282 : co (aux_sym_3228 L) G ≠ 0 := fun h => one_ne_zero (congrFun h none)
  have aux_sym_8976 : ∀ a, (4 : ℕ) * ht (x a) ≤ Real.log (aux_sym_8248 2 R : ℕ) + (aux_sym_8248 2 R : ℕ) * ht (co (aux_sym_3228 L) G) +
      ht (aux_sym_3228 L *ᵥ aux_sym_176 4 (x a)) := fun a =>
    aux_sym_6360 _ _ _ (x a) (co (aux_sym_3228 L) G) (aux_sym_3228 L *ᵥ aux_sym_176 4 (x a)) Δ 4 (aux_sym_8248 2 R) (aux_sym_8248 2 R) hΔ aux_sym_8282
      (by rw [aux_lem_11835]; exact h_step_27666 a a) (lt_of_lt_of_le (by omega) aux_sym_4050) fun v =>
        (aux_sym_6589 v).2 (x a) (aux_sym_1945.ne a) ((cut (x a) (aux_sym_1945.ne a)).2 ⟨a, 1, one_ne_zero, (one_smul _ _).symm⟩)
  have aux_sym_10764 : ∀ a b, ht (aux_decl_3 L (x a) (x b)) ≤ ht (co L G) + (2 * ht (x a) + 2 * ht (x b)) + 4 * (R : ℝ) := by
    intro a b
    have h1 := (hk _ (ι × ι) (aux_sym_4751 (aux_sym_176 2 (x a)) (aux_sym_176 2 (x b))) 0).2.2.2.2.2.2.2 L
    have h2 := (hk _ _ (aux_sym_176 2 (x a)) (aux_sym_176 2 (x b))).2.2.2.1 (aux_lem_6059 (aux_sym_1945.ne a) 2) (aux_lem_6059 (aux_sym_1945.ne b) 2)
    have h3 := (hk ι ι (x a) 0).2.2.2.2.1 2
    have h4 := (hk ι ι (x b) 0).2.2.2.2.1 2
    have h5 : Real.log (Fintype.card ((Fin 2 → ι) × (Fin 2 → ι)) : ℕ) ≤ 4 * (R : ℝ) := by
      have aux_sym_10106 : Fintype.card ((Fin 2 → ι) × (Fin 2 → ι)) = Fintype.card ι ^ 4 := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        ring
      have h7 : (Fintype.card ι : ℝ) ≤ R := by exact_mod_cast (by omega : Fintype.card ι ≤ R)
      have h_step_21241 := Real.log_le_self (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
      rw [aux_sym_10106, Nat.cast_pow, Real.log_pow]
      push_cast
      linarith
    rw [h2, h3, h4] at h1
    push_cast at h1
    have h_step_256 : ht (aux_decl_3 L (x a) (x b)) = ht (L *ᵥ aux_sym_4751 (aux_sym_176 2 (x a)) (aux_sym_176 2 (x b))) := rfl
    linarith
  generalize aux_sym_8248 3 R = aux_sym_9222 at aux_sym_393 ⊢
  generalize aux_sym_8248 2 R = t at aux_sym_4050 aux_sym_393 aux_sym_8976
  have h_step_32630 : (R : ℝ) + 65536 ≤ t := by exact_mod_cast aux_sym_4050
  have h_step_33898 : 10 * (t : ℝ) ≤ aux_sym_9222 := by exact_mod_cast aux_sym_393
  have h_step_12408 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have aux_sym_5417 := Real.log_le_self (Nat.cast_nonneg (α := ℝ) t)
  have htF : (t : ℝ) * ht (co (aux_sym_3228 L) G) ≤ t * ht (co L G) := mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg t)
  have h_step_9845 : ht (co L G) ≤ (t : ℝ) * ht (co L G) := le_mul_of_one_le_left hH (by linarith)
  have h_step_31621 : 10 * (t : ℝ) * (ht (co L G) + 1) ≤ aux_sym_9222 * (ht (co L G) + 1) :=
    mul_le_mul_of_nonneg_right h_step_33898 (by linarith)
  generalize ht (co L G) = H at hH aux_sym_10764 htF h_step_9845 h_step_31621 ⊢
  have hA : ∀ a b, ht (x (a + b)) + ht (x (a - b)) ≤ 2 * ht (x a) + 2 * ht (x b) + 4 * (t * H + t) := by
    intro a b
    have h1 := aux_sym_10764 a b
    rw [h_step_25479] at h1
    linarith
  have hB0 : ∀ a, 4 * ht (x a) ≤ (t * H + t) + ht (x (a + a)) + ht (x 0) := by
    intro a
    have h1 := aux_sym_8976 a
    rw [aux_lem_11835, h_step_25479, sub_self] at h1
    push_cast at h1
    linarith
  have h_step_44196 : 2 * ht (x 0) ≤ t * H + t := by
    have h1 := hB0 0
    rw [add_zero] at h1
    linarith
  have hB : ∀ a b, 2 * ht (x a) + 2 * ht (x b) ≤ ht (x (a + b)) + ht (x (a - b)) + 4 * (t * H + t) := by
    intro a b
    have h1 := hA (a + b) (a - b)
    have e1 : a + b + (a - b) = a + a := by abel
    have e2 : a + b - (a - b) = b + b := by abel
    rw [e1, e2] at h1
    have h2 := hB0 a
    have h3 := hB0 b
    linarith
  have hneg : ∀ a b : T, a + -b = a - b ∧ a - -b = a + b := fun a b => ⟨by abel, by abel⟩
  obtain ⟨aux_sym_1323, aux_sym_1492⟩ := aux_sym_10135 T (ht ∘ x) (4 * (t * H + t)) (fun a => (hk ι ι (x a) 0).1) (by
    intro a b
    have h1 := hA a b
    have h2 := hB a b
    have h3 := hA a (-b)
    have h4 := hB a (-b)
    rw [(hneg a b).1, (hneg a b).2] at h3 h4
    simp only [Function.comp_apply]
    rw [abs_le]
    constructor <;> linarith)
  refine ⟨aux_sym_1323, fun a => ?_⟩
  have h1 := (abs_le.1 (aux_sym_1492 a)).2
  simp only [Function.comp_apply] at h1
  have h2 := hB 0 a
  have h3 := hA 0 (-a)
  rw [(hneg 0 a).1, (hneg 0 a).2] at h3
  linarith

end aux_sym_3085.P.MatrixLogNs3

theorem aux_sym_3085.P.aux_sym_3716 (aux_sym_7488 : aux_sym_3085.auxDef_8356) (hk : aux_sym_3085.aux_sym_7685) (aux_sym_6360 : aux_sym_3085.auxDef_1208) (aux_sym_9136 : aux_sym_3085.auxDef_6409) (aux_sym_10135 : aux_sym_3085.auxDef_9635) : aux_sym_3085.auxDef_10684 := by
  intro ι T D _ _ _ k R β x ξ τ m L G e
  exact aux_sym_3085.P.MatrixLogNs3.aux_sym_216 aux_sym_7488 hk aux_sym_6360 aux_sym_9136 aux_sym_10135 x L G m.le.1 e.aux_sym_8728 e.cut
