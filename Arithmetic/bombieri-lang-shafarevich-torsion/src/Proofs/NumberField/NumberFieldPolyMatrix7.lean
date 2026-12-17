import Proofs.NumberField.NumberFieldMvpolyPoly28

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AuxNs604.M
open Polynomial Height Module

section Field
variable {K : Type} [Field K]

def aux_sym_398 (n : ℕ) (A : K[X]) (v : Fin 2 → K) : K :=
  ∑ t ∈ Finset.range (n + 1), A.coeff t * (v 0 ^ t * v 1 ^ (n - t))

theorem eval_eq_of_poly_lem_23 (n : ℕ) (A : K[X]) (hA : A.natDegree ≤ n) (v : Fin 2 → K) (h1 : v 1 ≠ 0) :
    aux_sym_398 n A v = v 1 ^ n * A.eval (v 0 / v 1) := by
  rw [aux_sym_398, eval_eq_sum_range' (by omega : A.natDegree < n + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t ≤ n := by simp at ht; omega
  have hp : v 1 ^ n = v 1 ^ (n - t) * v 1 ^ t := by rw [← pow_add, Nat.sub_add_cancel ht']
  rw [hp, div_pow]
  field_simp

theorem coeff_eq_of_poly_lem_14 (n : ℕ) (A : K[X]) (v : Fin 2 → K) (h1 : v 1 = 0) :
    aux_sym_398 n A v = A.coeff n * v 0 ^ n := by
  rw [aux_sym_398, Finset.sum_eq_single n]
  · simp
  · intro t ht aux_sym_1982
    have : 0 < n - t := by simp at ht; omega
    simp [h1, zero_pow this.ne']
  · intro h; simp at h

theorem eq_of_poly_lem_60 (n m : ℕ) (A B : K[X]) (hA : A.natDegree ≤ n) (hB : B.natDegree ≤ m)
    (v : Fin 2 → K) : aux_sym_398 (n + m) (A * B) v = aux_sym_398 n A v * aux_sym_398 m B v := by
  by_cases h1 : v 1 = 0
  · rw [coeff_eq_of_poly_lem_14 _ _ _ h1, coeff_eq_of_poly_lem_14 _ _ _ h1, coeff_eq_of_poly_lem_14 _ _ _ h1,
      coeff_mul_add_eq_of_natDegree_le hA hB, pow_add]
    ring
  · rw [eval_eq_of_poly_lem_23 _ _ (natDegree_mul_le.trans (add_le_add hA hB)) _ h1, eval_eq_of_poly_lem_23 _ _ hA _ h1,
      eval_eq_of_poly_lem_23 _ _ hB _ h1, eval_mul, pow_add]
    ring

theorem eq_of_poly_lem_7 (n : ℕ) (A B : K[X]) (v : Fin 2 → K) : aux_sym_398 n (A + B) v = aux_sym_398 n A v + aux_sym_398 n B v := by
  simp [aux_sym_398, add_mul, Finset.sum_add_distrib]

theorem eq_of_poly_lem_178 (n : ℕ) (a : K) (A : K[X]) (v : Fin 2 → K) : aux_sym_398 n (C a * A) v = a * aux_sym_398 n A v := by
  simp [aux_sym_398, Finset.mul_sum, mul_assoc]

theorem aux_eq_lem_3948 (n : ℕ) (v : Fin 2 → K) : aux_sym_398 n (X ^ n) v = v 0 ^ n := by
  rw [aux_sym_398, Finset.sum_eq_single n]
  · simp
  · intro t _ aux_sym_1982; simp [coeff_X_pow, aux_sym_1982]
  · intro h; simp at h

theorem poly_eq_lem_108 (n : ℕ) (v : Fin 2 → K) : aux_sym_398 n (1 : K[X]) v = v 1 ^ n := by
  rw [aux_sym_398, Finset.sum_eq_single 0]
  · simp
  · intro t _ aux_sym_9449; simp [coeff_one, aux_sym_9449]
  · intro h; simp at h

def aux_sym_3436 (n : ℕ) (v : Fin 2 → K) (t : Fin (n + 1)) : K := v 0 ^ (t : ℕ) * v 1 ^ (n - t)

theorem aux_ne_zero_lem_1115 (n : ℕ) {v : Fin 2 → K} (aux_sym_6589 : v ≠ 0) : aux_sym_3436 n v ≠ 0 := by
  intro h
  apply aux_sym_6589
  have h1 : v 0 ^ n * v 1 ^ (n - n) = 0 := congrFun h (Fin.last n)
  have h2 : v 0 ^ 0 * v 1 ^ (n - 0) = 0 := congrFun h ⟨0, n.succ_pos⟩
  rw [Nat.sub_self, pow_zero, mul_one] at h1
  rw [pow_zero, one_mul, Nat.sub_zero] at h2
  exact funext (Fin.forall_fin_two.mpr ⟨by_contra fun h => pow_ne_zero n h h1, by_contra fun h => pow_ne_zero n h h2⟩)


abbrev optionDef_120 (n : ℕ) := Option (Fin 2 × Fin 2 × Fin (n + 1))

abbrev AuxNs4661 (n : ℕ) := Fin 2 × Fin (n + (n + 1) + 1)

def aux_decl_344 (n : ℕ) (k : Fin 2) : ℕ := if k = 0 then n + (n + 1) else 0

def row (n : ℕ) (P : Fin 2 → K[X]) (c₀ : K) (i : AuxNs4661 n) : optionDef_120 n → K
  | none => if (i.2 : ℕ) = aux_decl_344 n i.1 then c₀ else 0
  | some p => if p.1 = i.1 ∧ (p.2.2 : ℕ) ≤ i.2 then (P p.2.1).coeff (i.2 - p.2.2) else 0

def aux_sym_1633 (n : ℕ) (c : optionDef_120 n → K) (k j : Fin 2) : K[X] :=
  ∑ t : Fin (n + 1), C (c (some (k, j, t))) * X ^ (t : ℕ)

theorem aux_sym_718 (n : ℕ) (c : optionDef_120 n → K) (k j : Fin 2) (t : Fin (n + 1)) :
    (aux_sym_1633 n c k j).coeff t = c (some (k, j, t)) := by
  simp [aux_sym_1633, coeff_C_mul, coeff_X_pow, Fin.val_inj]

theorem poly_le_lem_5 (n : ℕ) (c : optionDef_120 n → K) (k j : Fin 2) : (aux_sym_1633 n c k j).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun t _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem aux_eq_lem_12431 (n : ℕ) (P : Fin 2 → K[X]) (c₀ : K) (c : optionDef_120 n → K) (k : Fin 2)
    (e : Fin (n + (n + 1) + 1)) :
    row n P c₀ (k, e) ⬝ᵥ c =
      (∑ j, aux_sym_1633 n c k j * P j).coeff e + (if (e : ℕ) = aux_decl_344 n k then c₀ else 0) * c none := by
  rw [dotProduct, Fintype.sum_option, add_comm]
  congr 1
  simp only [row, aux_sym_1633, Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · simp only [true_and]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  · intro k' _ hk'; simp [hk']
  · simp

theorem sum_eq_zero_of_poly_lem (n : ℕ) (P : Fin 2 → K[X]) (aux_sym_8921 : ∀ j, (P j).natDegree ≤ n + 1) (c₀ : K)
    (c : optionDef_120 n → K) (hc : ∀ i, row n P c₀ i ⬝ᵥ c = 0) (k : Fin 2) :
    ∑ j, aux_sym_1633 n c k j * P j + C (c₀ * c none) * X ^ aux_decl_344 n k = 0 := by
  ext e
  rw [coeff_add, coeff_C_mul_X_pow, coeff_zero]
  by_cases he : e < n + (n + 1) + 1
  · have := hc (k, ⟨e, he⟩)
    rw [aux_eq_lem_12431] at this
    simpa [ite_mul] using this
  · have hd : (∑ j, aux_sym_1633 n c k j * P j).natDegree ≤ n + (n + 1) :=
      natDegree_sum_le_of_forall_le _ _ fun j _ =>
        natDegree_mul_le.trans (add_le_add (poly_le_lem_5 n c k j) (aux_sym_8921 j))
    have h1 : (∑ j, aux_sym_1633 n c k j * P j).coeff e = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : e ≠ aux_decl_344 n k := by unfold aux_decl_344; split_ifs <;> omega
    rw [h1, if_neg h2, add_zero]

theorem aux_ne_zero_lem_995 (n : ℕ) (P : Fin 2 → K[X]) (aux_sym_8921 : ∀ j, (P j).natDegree ≤ n + 1)
    (hcop : IsCoprime (P 0) (P 1)) (htop : (P 0).coeff (n + 1) ≠ 0 ∨ (P 1).coeff (n + 1) ≠ 0)
    (c₀ : K) (c : optionDef_120 n → K) (hc0 : c ≠ 0) (hc : ∀ i, row n P c₀ i ⬝ᵥ c = 0) : c none ≠ 0 := by
  intro h0
  have hA : ∀ k j, aux_sym_1633 n c k j = 0 := by
    intro k
    have e := sum_eq_zero_of_poly_lem n P aux_sym_8921 c₀ c hc k
    rw [h0, mul_zero, map_zero, zero_mul, add_zero, Fin.sum_univ_two] at e
    have hd : ∀ j, (aux_sym_1633 n c k j).natDegree < n + 1 := fun j => Nat.lt_succ_of_le (poly_le_lem_5 n c k j)
    rcases htop with h | h
    · have h_step_28935 : (P 0).natDegree = n + 1 := le_antisymm (aux_sym_8921 0) (le_natDegree_of_ne_zero h)
      have hP0 : P 0 ≠ 0 := fun h' => h (by simp [h'])
      have h1 : aux_sym_1633 n c k 1 = 0 := by
        refine eq_zero_of_dvd_of_natDegree_lt ?_ (by rw [h_step_28935]; exact hd 1)
        exact hcop.dvd_of_dvd_mul_right ⟨-(aux_sym_1633 n c k 0), by linear_combination e⟩
      have h_step_51736 : aux_sym_1633 n c k 0 = 0 := by
        rw [h1, zero_mul, add_zero] at e
        exact (mul_eq_zero.mp e).resolve_right hP0
      exact Fin.forall_fin_two.mpr ⟨h_step_51736, h1⟩
    · have h_step_28935 : (P 1).natDegree = n + 1 := le_antisymm (aux_sym_8921 1) (le_natDegree_of_ne_zero h)
      have hP1 : P 1 ≠ 0 := fun h' => h (by simp [h'])
      have h_step_51736 : aux_sym_1633 n c k 0 = 0 := by
        refine eq_zero_of_dvd_of_natDegree_lt ?_ (by rw [h_step_28935]; exact hd 0)
        exact hcop.symm.dvd_of_dvd_mul_right ⟨-(aux_sym_1633 n c k 1), by linear_combination e⟩
      have h1 : aux_sym_1633 n c k 1 = 0 := by
        rw [h_step_51736, zero_mul, zero_add] at e
        exact (mul_eq_zero.mp e).resolve_right hP1
      exact Fin.forall_fin_two.mpr ⟨h_step_51736, h1⟩
  apply hc0
  funext o
  rcases o with _ | ⟨k, j, t⟩
  · exact h0
  · have := congrArg (fun p => p.coeff t) (hA k j)
    simpa [aux_sym_718] using this

theorem aux_lem_29259 {ι κ : Type} [Fintype ι] [Fintype κ] (row : ι → κ → K)
    (h : Fintype.card ι < Fintype.card κ) : ∃ c : κ → K, c ≠ 0 ∧ ∀ i, row i ⬝ᵥ c = 0 := by
  classical
  have hk : LinearMap.ker (Matrix.mulVecLin (Matrix.of row)) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using h)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp hk
  refine ⟨c, hc0, fun i => ?_⟩
  have := congrFun (LinearMap.mem_ker.mp hc) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec] using this

end Field

section Height
variable {K : Type} [Field K] [AdmissibleAbsValues K]

theorem aux_lem_196 (n : ℕ) {v : Fin 2 → K} (aux_sym_6589 : v ≠ 0) :
    logHeight (aux_sym_3436 n v) ≤ n * logHeight v := by
  have h_step_24489 := logHeight_fun_prod_eq (K := K) (α := Fin n) (ι := fun _ => Fin 2) (x := fun _ => v)
    (fun _ => aux_sym_6589)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_step_24489
  rw [← h_step_24489]
  have : aux_sym_3436 n v = (fun I : Fin n → Fin 2 => ∏ a, v (I a)) ∘
      (fun t : Fin (n + 1) => fun a : Fin n => if (a : ℕ) < t then 0 else 1) := by
    funext t
    have ht := t.isLt
    simp only [Function.comp, aux_sym_3436]
    rw [Fin.prod_univ_eq_prod_range (fun a => v (if a < (t : ℕ) then 0 else 1)) n,
      Finset.prod_apply_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    · rw [show (Finset.range n).filter (fun a => a < (t : ℕ)) = Finset.range t from by
        ext a; simp; omega]
      simp
    · rw [show (Finset.range n).filter (fun a => ¬ a < (t : ℕ)) = Finset.Ico (t : ℕ) n from by
        ext a; simp; omega]
      simp
  rw [this]
  exact logHeight_comp_le _ _

theorem aux_le_lem_3684 {α β : Type} [Finite α] [Finite β] (x : β → K) (y : α → K)
    (h : ∀ a, y a = 0 ∨ ∃ b, y a = x b) : logHeight y ≤ logHeight x := by
  have : ∀ a, ∃ s : β ⊕ Unit, y a = Sum.elim x (0 : Unit → K) s := by
    intro a
    rcases h a with h | ⟨b, hb⟩
    · exact ⟨Sum.inr (), by simp [h]⟩
    · exact ⟨Sum.inl b, hb⟩
  choose g hg using this
  have hy : y = Sum.elim x (0 : Unit → K) ∘ g := funext hg
  rw [hy]
  exact (logHeight_comp_le g _).trans (logHeight_sumElim_zero_eq x).le


end Height

section Main
variable {K : Type} [Field K] [NumberField K]

theorem aux_decl_171 (h4 : AuxStruct23.aux_sym_8862) (h0 : AuxStruct23.aux_sym_67) (n : ℕ) (f : AuxNs2124 K (n + 1)) (v : Fin 2 → K)
    (aux_sym_6589 : v ≠ 0) :
    ((n : ℝ) + 1) * logHeight v ≤ finrank ℚ K * Real.log (((n : ℝ) + 1) * 2) +
      ((4 * n + 5) * mvpolyDef_161 (n + 1) ![f.F, f.G] + finrank ℚ K * (4 * n + 5) ^ 2) +
      logHeight (f.aux_sym_47 v) := by
  obtain ⟨hP, hQ, hcop, htop, h_step_36023, hact, -, hnz, -⟩ := h0 K (n + 1) f
  set aux_sym_3048 := coeffDef_3 (n + 1) ![f.F, f.G] with h_step_5169
  set J := mvpolyDef_161 (n + 1) ![f.F, f.G] with aux_sym_5952
  have h_step_35628 : 0 ≤ J := logHeight_nonneg _
  set PP : Fin 2 → K[X] := ![AuxStruct23.aux_sym_3151 f.F, AuxStruct23.aux_sym_3151 f.G] with h_step_40482
  have aux_sym_8921 : ∀ j, (PP j).natDegree ≤ n + 1 := Fin.forall_fin_two.mpr ⟨hP, hQ⟩
  have hcoe : ∀ j (k : Fin (n + 1 + 1)), (PP j).coeff k = aux_sym_3048 (j, k) :=
    Fin.forall_fin_two.mpr ⟨fun k => (h_step_36023 k).1.symm, fun k => (h_step_36023 k).2.symm⟩
  have h_step_13452 : ∀ j, aux_sym_398 (n + 1) (PP j) v = f.aux_sym_47 v j := by
    intro j
    rw [hact, aux_sym_398, Finset.sum_range]
    simp only [hcoe]
  obtain ⟨p, hp⟩ : ∃ p, aux_sym_3048 p ≠ 0 := by
    rcases htop with h | h
    · exact ⟨(0, Fin.last _), by rw [← hcoe]; exact h⟩
    · exact ⟨(1, Fin.last _), by rw [← hcoe]; exact h⟩
  set c₀ := aux_sym_3048 p
  have hrows : ∀ i, logHeight (row n PP c₀ i) ≤ J := by
    intro i
    refine aux_le_lem_3684 aux_sym_3048 _ fun o => ?_
    rcases o with _ | ⟨k', j, t⟩
    · simp only [row]
      split_ifs
      · exact Or.inr ⟨p, rfl⟩
      · exact Or.inl rfl
    · simp only [row]
      split_ifs with h
      · by_cases hm : (i.2 : ℕ) - t ≤ n + 1
        · exact Or.inr ⟨(j, ⟨(i.2 : ℕ) - t, by omega⟩), hcoe j ⟨_, _⟩⟩
        · exact Or.inl (coeff_eq_zero_of_natDegree_lt ((aux_sym_8921 j).trans_lt (by omega)))
      · exact Or.inl rfl
  have hcard : Fintype.card (AuxNs4661 n) < Fintype.card (optionDef_120 n) := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  obtain ⟨c, hc0, hc⟩ := aux_lem_29259 (row n PP c₀) hcard
  obtain ⟨c', h_step_51377, hc', h_step_20533⟩ := h4 K (AuxNs4661 n) (optionDef_120 n) (row n PP c₀) J c h_step_35628 hrows hc0 hc
  have hR : c' none ≠ 0 := aux_ne_zero_lem_995 n PP aux_sym_8921 hcop htop c₀ c' h_step_51377 hc'
  set r : K := -(c₀ * c' none) with hr
  have hr0 : r ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hp hR)
  have aux_sym_8526 : ∀ k, r * v k ^ (n + (n + 1)) =
      ∑ j, (∑ t : Fin (n + 1), c' (some (k, j, t)) * aux_sym_3436 n v t) * f.aux_sym_47 v j := by
    intro k
    have hk := sum_eq_zero_of_poly_lem n PP aux_sym_8921 c₀ c' hc' k
    have hk' : ∑ j, aux_sym_1633 n c' k j * PP j = C r * X ^ aux_decl_344 n k := by
      rw [hr, map_neg, neg_mul, eq_neg_iff_add_eq_zero]; exact hk
    have h1 := congrArg (fun A => aux_sym_398 (n + (n + 1)) A v) hk'
    simp only [Fin.sum_univ_two, eq_of_poly_lem_7, eq_of_poly_lem_178] at h1
    rw [eq_of_poly_lem_60 n (n + 1) _ _ (poly_le_lem_5 n c' k 0) (aux_sym_8921 0), eq_of_poly_lem_60 n (n + 1) _ _ (poly_le_lem_5 n c' k 1) (aux_sym_8921 1),
      h_step_13452, h_step_13452] at h1
    have hX : aux_sym_398 (n + (n + 1)) (X ^ aux_decl_344 n k) v = v k ^ (n + (n + 1)) := by
      revert k; rw [Fin.forall_fin_two]
      refine ⟨by simp [aux_decl_344, aux_eq_lem_3948], by simp [aux_decl_344, poly_eq_lem_108]⟩
    have hA : ∀ j, aux_sym_398 n (aux_sym_1633 n c' k j) v = ∑ t : Fin (n + 1), c' (some (k, j, t)) * aux_sym_3436 n v t := by
      intro j; rw [aux_sym_398, Finset.sum_range]; simp only [aux_sym_718, aux_sym_3436]
    rw [Fin.sum_univ_two, ← hA, ← hA, ← hX, h1]
  set g : Fin 2 × (Fin (n + 1) × Fin 2) → optionDef_120 n := fun q => some (q.1, q.2.2, q.2.1)
  set A := (r⁻¹ • c') ∘ g
  set z : Fin (n + 1) × Fin 2 → K := fun q => aux_sym_3436 n v q.1 * f.aux_sym_47 v q.2
  have h_step_55675 : (fun k => ∑ i, A (k, i) * z i) = v ^ (n + (n + 1)) := by
    funext k
    rw [Pi.pow_apply, ← mul_right_inj' hr0, aux_sym_8526 k]
    simp only [A, z, g, Function.comp, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
    field_simp
  have aux_sym_8385 := logHeight_linearMap_apply_le A z
  rw [h_step_55675, logHeight_pow, NumberField.totalWeight_eq_finrank] at aux_sym_8385
  have h_step_17840 : logHeight A ≤ logHeight c' :=
    (logHeight_comp_le g _).trans (logHeight_smul_eq_logHeight c' (inv_ne_zero hr0)).le
  have hz : logHeight z = logHeight (aux_sym_3436 n v) + logHeight (f.aux_sym_47 v) :=
    logHeight_fun_mul_eq (aux_ne_zero_lem_1115 n aux_sym_6589) (hnz v aux_sym_6589)
  have hm := aux_lem_196 n aux_sym_6589
  have h_step_45540 : (Fintype.card (optionDef_120 n) : ℝ) = 4 * n + 5 := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_step_34792 : (Nat.card (Fin (n + 1) × Fin 2) : ℝ) = ((n : ℝ) + 1) * 2 := by
    simp
  rw [h_step_45540] at h_step_20533
  rw [h_step_34792, hz] at aux_sym_8385
  have hN : (((n + (n + 1) : ℕ)) : ℝ) * logHeight v = (n : ℝ) * logHeight v + ((n : ℝ) + 1) * logHeight v := by
    push_cast; ring
  linarith

theorem aux_decl_293 (h0 : AuxStruct23.aux_sym_67) (n : ℕ) (f : AuxNs2124 K (n + 1)) (v : Fin 2 → K) (aux_sym_6589 : v ≠ 0) :
    logHeight (f.aux_sym_47 v) ≤ finrank ℚ K * Real.log ((n : ℝ) + 2) + mvpolyDef_161 (n + 1) ![f.F, f.G] +
      ((n : ℝ) + 1) * logHeight v := by
  obtain ⟨-, -, -, -, -, hact, -, -, -⟩ := h0 K (n + 1) f
  have hfv : f.aux_sym_47 v = fun j => ∑ k, coeffDef_3 (n + 1) ![f.F, f.G] (j, k) * aux_sym_3436 (n + 1) v k :=
    funext fun j => hact v j
  have aux_sym_8385 := logHeight_linearMap_apply_le (coeffDef_3 (n + 1) ![f.F, f.G]) (aux_sym_3436 (n + 1) v)
  rw [← hfv, NumberField.totalWeight_eq_finrank] at aux_sym_8385
  have hm := aux_lem_196 (n + 1) aux_sym_6589
  have hc : (Nat.card (Fin (n + 1 + 1)) : ℝ) = (n : ℝ) + 2 := by simp; ring
  rw [hc] at aux_sym_8385
  push_cast at hm
  unfold mvpolyDef_161
  linarith

theorem aux_decl_723 (h4 : AuxStruct23.aux_sym_8862) (h0 : AuxStruct23.aux_sym_67) : AuxStruct23.AuxNs358 := by
  intro de hde
  obtain ⟨n, rfl⟩ : ∃ n, de = n + 1 := ⟨de - 1, by omega⟩
  refine ⟨(4 * (n : ℝ) + 5) ^ 2 + 4 * n + 5, ?_⟩
  intro K _ _ f v aux_sym_6589
  have hL := aux_decl_171 h4 h0 n f v aux_sym_6589
  have hU := aux_decl_293 h0 n f v aux_sym_6589
  have h_step_35628 : 0 ≤ mvpolyDef_161 (n + 1) ![f.F, f.G] := logHeight_nonneg _
  have aux_sym_6653 : (0 : ℝ) ≤ finrank ℚ K := by positivity
  have aux_sym_2965 : AuxStruct23.aux_decl_53 f = finrank ℚ K + mvpolyDef_161 (n + 1) ![f.F, f.G] := rfl
  have aux_sym_2961 : Real.log (((n : ℝ) + 1) * 2) ≤ ((n : ℝ) + 1) * 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have aux_sym_7560 : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have aux_sym_1930 : (0 : ℝ) ≤ n := by positivity
  rw [aux_sym_2965, abs_le]
  push_cast
  constructor
  · nlinarith [mul_nonneg aux_sym_6653 aux_sym_1930, mul_nonneg h_step_35628 aux_sym_1930, mul_nonneg aux_sym_6653 (mul_nonneg aux_sym_1930 aux_sym_1930),
      mul_nonneg h_step_35628 (mul_nonneg aux_sym_1930 aux_sym_1930), mul_le_mul_of_nonneg_left aux_sym_2961 aux_sym_6653]
  · nlinarith [mul_nonneg aux_sym_6653 aux_sym_1930, mul_nonneg h_step_35628 aux_sym_1930, mul_nonneg aux_sym_6653 (mul_nonneg aux_sym_1930 aux_sym_1930),
      mul_nonneg h_step_35628 (mul_nonneg aux_sym_1930 aux_sym_1930), mul_le_mul_of_nonneg_left aux_sym_7560 aux_sym_6653]

end Main
end AuxNs604.M
