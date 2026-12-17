module

public import Proofs.Topology.FilterFinsetCard4

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {H θ acc J : ℝ}

private def aux_sym_102 (z : ℤ) (k : ℕ) : SignType := if z / 2 ^ k % 2 = 1 then 1 else 0

private theorem aux_eq_lem_8710 (z : ℤ) (k : ℕ) : (aux_sym_102 z k : ℤ) = z / 2 ^ k % 2 := by
  unfold aux_sym_102
  split_ifs with h
  · simp [h]
  · simp only [SignType.coe_zero]
    omega

private theorem sum_eq_lem_140 (z : ℤ) (a : ℕ) : ∑ k : Fin a, 2 ^ (k : ℕ) * (aux_sym_102 z k : ℤ) + 2 ^ a * (z / 2 ^ a) = z := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := Int.emod_add_mul_ediv (z / 2 ^ a) 2
    rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_succ] at h
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [aux_eq_lem_8710 z a]
    linear_combination ih + 2 ^ a * h

private theorem sum_exists_lem (hT : Integral T) (A : ∀ v, X v → Y v → ℤ) (a : ℕ) (x : ∀ v, X v) :
    ∃ w : ℤ, aux_decl_727 (fun v x y => (A v x y : ℚ)) T x =
      ∑ k : V → Fin a, 2 ^ (∑ v, (k v : ℕ)) * aux_decl_897 (fun v x y => aux_sym_102 (A v x y) (k v)) T x + 2 ^ a * w := by
  choose t ht using hT
  set A' : ∀ v, X v → Y v → ℤ := fun v x y => ∑ k : Fin a, 2 ^ (k : ℕ) * (aux_sym_102 (A v x y) k : ℤ) with hA'
  have h1 : ∀ v x y, A' v x y ≡ A v x y [ZMOD 2 ^ a] := fun v x y =>
    (Int.modEq_iff_dvd.2 ⟨_, sub_eq_iff_eq_add'.2 (sum_eq_lem_140 _ a).symm⟩)
  have h2 : ∑ y : ∀ v, Y v, (∏ v, A' v (x v) (y v)) * t y ≡ ∑ y : ∀ v, Y v, (∏ v, A v (x v) (y v)) * t y
      [ZMOD 2 ^ a] := Int.ModEq.sum fun y _ => (Int.ModEq.prod fun v _ => h1 v _ _).mul_right _
  obtain ⟨w, hw⟩ := h2.dvd
  refine ⟨w, ?_⟩
  have h3 : aux_decl_727 (fun v x y => (A v x y : ℚ)) T x = aux_decl_727 (fun v x y => (A' v x y : ℚ)) T x + 2 ^ a * w := by
    simp only [aux_decl_727, ht]
    exact_mod_cast sub_eq_iff_eq_add'.1 hw
  have h4 := congrFun (sum_eq_lem_854 (ι := fun _ => Fin a)
    (fun v k x y => (2 : ℚ) ^ (k : ℕ) * (aux_sym_102 (A v x y) k : ℚ)) T) x
  rw [h3]
  congr 1
  simp only [hA']
  push_cast
  rw [h4, Finset.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  simp only [aux_decl_897, aux_decl_727, prod_mul_distrib, prod_pow_eq_pow_sum, mul_sum, mul_assoc]

private theorem sum_eq_lem_607 (z : ℤ) (a : ℕ) :
    (z : ℝ) / 2 ^ a = ∑ j : Fin a with aux_sym_102 z j.val = 1, (1 : ℝ) / 2 ^ (a - j.val) + (z / 2 ^ a : ℤ) := by
  have h : (z : ℝ) = ∑ k : Fin a, 2 ^ (k : ℕ) * (aux_sym_102 z k : ℝ) + 2 ^ a * (z / 2 ^ a : ℤ) := by
    have := congrArg (Int.cast : ℤ → ℝ) (sum_eq_lem_140 z a).symm
    simpa only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, SignType.intCast_cast]
      using this
  rw [div_eq_iff (by positivity), add_mul, sum_mul, sum_filter, mul_comm _ ((2 : ℝ) ^ a)]
  refine h.trans (congrArg (· + _) (sum_congr rfl fun j _ => ?_))
  have : (2 : ℝ) ^ a = 2 ^ (a - j) * 2 ^ (j : ℕ) := by rw [← pow_add, Nat.sub_add_cancel j.2.le]
  unfold aux_sym_102
  split_ifs <;> simp_all

private theorem sum_eq_lem_512 (hT : Integral T) (A : ∀ v, X v → Y v → ℤ) (z : ℤ) (a : ℕ) (x : ∀ v, X v) :
    ∃ w : ℤ, (z : ℝ) / 2 ^ a * aux_decl_727 (fun v x y => (A v x y : ℚ)) T x =
      ∑ p : (V → Fin a) × Fin a with aux_sym_102 (z * 2 ^ ∑ v, (p.1 v : ℕ)) p.2 = 1,
        (aux_decl_897 (fun v x y => aux_sym_102 (A v x y) (p.1 v)) T x : ℝ) / 2 ^ (a - p.2) + w := by
  obtain ⟨w, hw⟩ := sum_exists_lem hT A a x
  choose s hs using fun k : V → Fin a => (aux_lem_31724 (fun v x y => aux_sym_102 (A v x y) (k v)) T).aux_decl_440 hT x
  refine ⟨∑ k : V → Fin a, (z * 2 ^ ∑ v, (k v : ℕ)) / 2 ^ a * s k + z * w, ?_⟩
  rw [hw, sum_filter, Fintype.sum_prod_type, Int.cast_add, Int.cast_sum, ← add_assoc, ← sum_add_distrib]
  simp only [hs, Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_intCast]
  rw [mul_add, mul_sum]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    have h := sum_eq_lem_607 (z * 2 ^ ∑ v, (k v : ℕ)) a
    rw [← sum_filter, Int.cast_mul (_ / _), ← mul_assoc, div_mul_eq_mul_div]
    push_cast at h
    rw [h, add_mul, sum_mul]
    simp only [div_eq_inv_mul, mul_one]
  · push_cast
    field_simp

private theorem of_finset_sum_lem_10 {κ : Type} (s : Finset κ) (A : κ → ∀ v, X v → Y v → SignType) (e : κ → ℕ)
    (W : (∀ v, X v) → ℤ) (h : ∀ x, |θ * S x - ∑ j ∈ s, (aux_decl_897 (A j) T x : ℝ) / 2 ^ e j - W x| ≤ acc) :
    AuxNs1756 θ acc #s S T := by
  refine ⟨fun j => A (s.equivFin.symm j), fun j => e (s.equivFin.symm j), W, fun x => ?_⟩
  have := h x
  rwa [← sum_coe_sort, ← s.equivFin.symm.sum_comp] at this

theorem AuxNs1291.card_le_lem_94 (hT : Integral T) (h : AuxNs1291 θ acc J H S T) (a : ℕ) :
    ∃ J₁ : ℕ, (J₁ : ℝ) ≤ J * a ^ (Fintype.card V + 1) ∧ AuxNs1756 θ (acc + J * H ^ 2 / 2 ^ a) J₁ S T := by
  classical
  obtain ⟨ι, _, R, c, W, aux_sym_5952, hR, h⟩ := h
  choose q hq h_step_370 A hA using fun i => (hR i).1
  set z : ι → ℤ := fun i => ⌊c i / q i * 2 ^ a⌋ with hz
  choose w hw using fun i x => sum_eq_lem_512 hT (A i) (z i) a x
  have h_step_1806 : ∀ i x, |c i * R i x - z i / 2 ^ a * aux_decl_727 (fun v x y => (A i v x y : ℚ)) T x| ≤ H ^ 2 / 2 ^ a := by
    intro i x
    have hq' : (0 : ℝ) < q i := Nat.cast_pos.2 (hq i)
    have e : c i * R i x - z i / 2 ^ a * aux_decl_727 (fun v x y => (A i v x y : ℚ)) T x =
        Int.fract (c i / q i * 2 ^ a) * (q i * R i x) / 2 ^ a := by
      rw [← hA, Int.fract]
      simp only [hz, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
    rw [e, abs_div, abs_mul, abs_mul, abs_of_pos hq', abs_of_nonneg (Int.fract_nonneg _),
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ a), sq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact (mul_le_of_le_one_left (by positivity) (Int.fract_lt_one _).le).trans
      (mul_le_mul (h_step_370 i) ((hR i).2 x) (abs_nonneg _) (hq'.le.trans (h_step_370 i)))
  refine ⟨_, ?_, of_finset_sum_lem_10
    ({p | aux_sym_102 (z p.1 * 2 ^ ∑ v, (p.2.1 v : ℕ)) p.2.2 = 1} : Finset (ι × (V → Fin a) × Fin a))
    (fun p v x y => aux_sym_102 (A p.1 v x y) (p.2.1 v)) (fun p => a - p.2.2) (fun x => W x + ∑ i, w i x) fun x => ?_⟩
  · refine (Nat.cast_le.2 (card_le_univ _)).trans ?_
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, ← pow_succ]
    exact mul_le_mul_of_nonneg_right aux_sym_5952 (by positivity)
  · have e : ∑ p : ι × (V → Fin a) × Fin a with aux_sym_102 (z p.1 * 2 ^ ∑ v, (p.2.1 v : ℕ)) p.2.2 = 1,
        (aux_sym_4249.aux_decl_897 (fun v x y => aux_sym_102 (A p.1 v x y) (p.2.1 v)) T x : ℝ) / 2 ^ (a - p.2.2) =
        ∑ i, ((z i : ℝ) / 2 ^ a * aux_decl_727 (fun v x y => (A i v x y : ℚ)) T x - w i x) := by
      rw [sum_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      rw [hw, add_sub_cancel_right, sum_filter]
    rw [e]
    have e' : θ * S x - ∑ i, ((z i : ℝ) / 2 ^ a * aux_decl_727 (fun v x y => (A i v x y : ℚ)) T x - w i x) -
        ((W x + ∑ i, w i x : ℤ) : ℝ) = (θ * S x - ∑ i, c i * R i x - W x) +
        ∑ i, (c i * R i x - z i / 2 ^ a * aux_decl_727 (fun v x y => (A i v x y : ℚ)) T x) := by
      rw [sum_sub_distrib, sum_sub_distrib]
      push_cast
      ring
    rw [e']
    refine (abs_add_le _ _).trans (add_le_add (h x) ((abs_sum_le_sum_abs _ _).trans ?_))
    refine (sum_le_card_nsmul univ _ _ fun i _ => h_step_1806 i x).trans ?_
    rw [nsmul_eq_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right aux_sym_5952 (by positivity)

end aux_sym_4249
