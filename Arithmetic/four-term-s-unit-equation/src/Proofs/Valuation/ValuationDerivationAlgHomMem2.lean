import Proofs.Valuation.ValuationDerivationFinsetLe

noncomputable section
namespace aux_sym_5167.AuxNs1603.AuxNs567
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426 Equiv

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F} {v : Valuation F Γ}
  {b : Fin 4 → F} {κ t : F}

section
variable {σ : Type} [SetLike σ F] [SubringClass σ F] {O : σ} (hD : ∀ g ∈ O, D g ∈ O) (hl : lam D b ∈ O)
  (ho : aux_sym_9003 D b ∈ O) (hκ : κ ∈ O) (h7 : (7 : F)⁻¹ ∈ O) (hw : wt b ∈ O)
include hD hl ho hκ h7 hw in
omit [CharZero F] in
theorem aux_decl_305 : aux_sym_3475 D b ∈ O ∧ AuxNs30 D b κ ∈ O := by
  have a1 := hD _ hl
  have a2 := hD _ ho
  simp only [aux_sym_3475, AuxNs30, aux_sym_1100, aux_sym_5656, div_eq_mul_inv]
  exact ⟨by vr, by vr⟩
end

omit [CharZero F] in
theorem aux_decl_202 {R : Subalgebra K F} [CharZero K] (hD : ∀ g ∈ R, D g ∈ R) (hb : ∀ i, b i ∈ R ∧ (b i)⁻¹ ∈ R)
    (hκ : κ ∈ R) : (aux_sym_9003 D b + κ) ^ 7 ∈ R ∧ aux_sym_3150 D b κ ∈ R ∧ aux_sym_3475 D b ∈ R ∧ AuxNs30 D b κ ∈ R := by
  have r : ∀ i j, b i / b j ∈ R := fun i j => div_eq_mul_inv (b i) _ ▸ mul_mem (hb i).1 (hb j).2
  have o : ∀ i j, aux_sym_165 D (b i / b j) ∈ R := fun i j => by
    rw [aux_sym_165, div_eq_mul_inv (D _), inv_div]; exact mul_mem (hD _ (r i j)) (r j i)
  have a : (aux_sym_9003 D b + κ) ^ 7 ∈ R := pow_mem (add_mem (o 0 1) hκ) 7
  refine ⟨a, ?_, aux_decl_305 hD (o 1 3) (o 0 1) hκ (by simpa only [map_inv₀, map_ofNat] using R.algebraMap_mem (7 : K)⁻¹) ?_⟩
  · rw [aux_sym_3150, div_eq_mul_inv (_ * _), inv_div]
    exact mul_mem (mul_mem (mul_mem (r 0 3) (r 1 3)) (r 3 2)) a
  · rw [wt, div_eq_mul_inv (_ ^ 2), ← inv_pow, inv_div]
    exact mul_mem (r 0 1) (mul_mem (pow_mem (r 1 3) 2) (pow_mem (r 3 2) 3))

variable (aux_sym_6589 : aux_sym_9762 K v) (ht : aux_sym_9748 (v t) = 1) (hE : ∀ g ∈ v.valuationSubring, D g ∈ v.valuationSubring)
  (hb : ∀ i, b i ≠ 0) (hκ : κ ∈ v.valuationSubring)

include hE in
omit [CharZero F] in
theorem aux_mem_lem_1574 {g : F} (h : v g = 1) : aux_sym_165 D g ∈ v.valuationSubring := by
  rw [aux_sym_165, div_eq_mul_inv]; exact mul_mem (hE g h.le) (aux_lem_26548 h)

include aux_sym_6589 ht hE hb hκ
omit [CharZero F] in
theorem aux_lem_749 (h2 : v (b 2 / b 3) = 1) (h : ∀ i, aux_sym_9748 (v (b i / b 3)) = 0 ∨ 7 ≤ aux_sym_9748 (v (b i / b 3))) :
    v (aux_sym_3150 D b κ) ≤ 1 := by
  have n := fun i => div_ne_zero (hb i) (hb 3)
  have p := fun i => aux_sym_308 (E := D) aux_sym_6589 ht hE (n i) (Int.toNat_of_nonneg (by have := h i; omega)).symm
  have le : ∀ i, v (b i / b 3) ≤ 1 := fun i => (aux_iff_lem_1548 aux_sym_6589).2 (by have := h i; omega)
  have e : aux_sym_9003 D b = aux_sym_165 D (b 0 / b 3) - aux_sym_165 D (b 1 / b 3) := by
    rw [aux_sym_9003, aux_sym_10012 (hb 0) (hb 1), aux_sym_10012 (hb 0) (hb 3), aux_sym_10012 (hb 1) (hb 3)]; ring
  have a : v (t * (aux_sym_9003 D b + κ)) ≤ 1 := by
    rw [e, mul_add, mul_sub]
    exact (add_mem (sub_mem (p 0).2.2.2.1 (p 1).2.2.2.1) (mul_mem (p 0).1.le hκ) : _ ∈ v.valuationSubring)
  have aux_sym_7269 : ∀ i, 7 ≤ aux_sym_9748 (v (b i / b 3)) → v (b i / b 3) * v (aux_sym_9003 D b + κ) ^ 7 ≤ 1 := fun i z => by
    rw [(p i).2.1]
    refine (mul_le_mul' (pow_le_pow_of_le_one zero_le' (p i).1.le (show 7 ≤ _ by omega)) le_rfl).trans ?_
    rw [← mul_pow, ← map_mul]
    exact pow_le_one₀ zero_le' a
  rw [aux_sym_3150, map_mul, map_div₀ v (_ * _), map_mul, map_pow, h2, div_one]
  rcases h 0 with z0 | z0
  · rw [mul_assoc]
    refine mul_le_one' (le 0) ((h 1).elim (fun aux_sym_7014 => mul_le_one' (le 1) (pow_le_one₀ zero_le' ?_)) (aux_sym_7269 1))
    rw [e]
    exact (add_mem (sub_mem (aux_mem_lem_1574 hE (aux_eq_lem_13886 aux_sym_6589 (n 0) z0)) (aux_mem_lem_1574 hE (aux_eq_lem_13886 aux_sym_6589 (n 1) aux_sym_7014))) hκ :
      _ ∈ v.valuationSubring)
  · rw [mul_right_comm]
    exact mul_le_one' (aux_sym_7269 0 z0) (le 1)

theorem alg_hom_eq_zero_lem_28 (h1 : v (b 1 / b 3) = 1) (h2 : v (b 2 / b 3) = 1)
    (h : aux_sym_9748 (v (b 0 / b 1)) = 0 ∨ 7 ≤ aux_sym_9748 (v (b 0 / b 1))) : v (AuxNs30 D b κ) ≤ 1 ∧
    (v (AuxNs30 D b κ) = 1 → aux_sym_9748 (v (b 0 / b 1)) = 0 ∨ aux_sym_9748 (v (b 0 / b 1)) = 8) ∧
    (aux_sym_9748 (v (b 0 / b 1)) = 8 → v (lam D b) = 1 → (∃ c : K, v (b 1 / b 3 - algebraMap K F c) < 1) →
      v (aux_sym_1100 D b 1 - aux_sym_5656 D b κ - aux_sym_2679 D b) < v (aux_sym_2679 D b)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, aux_sym_9748 (v (b 0 / b 1)) = m := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  have aux_sym_6713 := div_ne_zero (hb 0) (hb 1)
  have l : lam D b ∈ v.valuationSubring := aux_mem_lem_1574 hE h1
  have l' := hE _ l
  have aux_sym_6329 : (7 : F)⁻¹ ∈ v.valuationSubring := by simpa using aux_mem_lem_1462 aux_sym_6589 7
  obtain ⟨a1, a2, a3⟩ := lead aux_sym_6589 ht hE aux_sym_6713 hm (X := aux_sym_1100 D b 1 - aux_sym_5656 D b κ) l
    (show lam D b ^ 2 - D (lam D b) - 12 * 7⁻¹ * lam D b * κ ∈ _ by vr)
    (show -(6 * 7⁻¹ * lam D b * κ ^ 2) ∈ _ by vr) (by simp only [aux_sym_1100, aux_sym_5656, aux_sym_9003]; ring) (by omega)
  have e : v (AuxNs30 D b κ) = v (b 0 / b 1 * (aux_sym_1100 D b 1 - aux_sym_5656 D b κ) ^ 4) := by
    rw [AuxNs30, wt, map_mul, map_mul, map_div₀ v (_ ^ 2), map_pow, map_pow v _ 3, h1, h2, map_mul]; simp
  rw [e, hm]
  refine ⟨a1, fun z => (Classical.em (m = 0)).imp (by omega) fun y => by have := a2 y z; omega, ?_⟩
  rintro aux_sym_9427 l1 ⟨c, hc⟩
  obtain rfl : m = 8 := by omega
  refine (a3 rfl (.inl ?_)).1
  have d1 : v (D (b 1 / b 3 - algebraMap K F c)) = 1 := by
    rw [lam, aux_sym_165, map_div₀, h1, div_one] at l1
    rwa [map_sub, D.map_algebraMap, sub_zero]
  generalize b 1 / b 3 - algebraMap K F c = s at hc d1
  have s0 : s ≠ 0 := fun z => by simp [z] at d1
  have t0 : t ≠ 0 := fun z => by simp [z, aux_sym_8994] at ht
  have aux_sym_543 := (aux_iff_lem_1548 aux_sym_6589).1 hc.le
  have s1 : aux_sym_9748 (v s) = 1 := by
    have p : v (t * aux_sym_165 D s) ≤ 1 := (aux_sym_308 (E := D) aux_sym_6589 ht hE s0 (Int.toNat_of_nonneg aux_sym_543).symm).2.2.2.1
    rw [aux_sym_165, map_mul, map_div₀, d1, mul_one_div, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 s0)),
      aux_lem_31275 aux_sym_6589 t0 s0, ht] at p
    have : aux_sym_9748 (v s) ≠ 0 := fun z => hc.ne (aux_eq_lem_13886 aux_sym_6589 s0 z)
    omega
  have f1 : v (b 0 / b 1 / s ^ 8) = 1 :=
    aux_lem_6361 (pow_ne_zero 8 s0) (by rw [map_pow]; exact (aux_sym_308 (E := D) aux_sym_6589 s1 hE aux_sym_6713 hm).2.1)
  have c1 : ∀ n : ℕ, n ≠ 0 → v (n : F) = 1 := fun n z =>
    aux_eq_lem_13886 aux_sym_6589 (Nat.cast_ne_zero.2 z) (by simpa using aux_sym_6589.2 (n : K))
  have aux_sym_4986 : v (8 * D s) = 1 := by rw [map_mul, d1, mul_one]; simpa using c1 8 (by norm_num)
  have h_step_11961 : v 56 = 1 := by simpa using c1 56 (by norm_num)
  have aux_sym_4919 : v (s * aux_sym_165 D (b 0 / b 1)) = 1 := by
    have : s * aux_sym_165 D (b 0 / b 1) = 8 * D s + s * aux_sym_165 D (b 0 / b 1 / s ^ 8) := by
      rw [aux_sym_10012 aux_sym_6713 (pow_ne_zero 8 s0), aux_sym_165, aux_sym_165, D.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; field_simp; ring
    rw [this, Valuation.map_add_eq_of_lt_left, aux_sym_4986]
    rw [aux_sym_4986, map_mul]
    exact (drop rfl (aux_mem_lem_1574 hE f1)).trans_lt hc
  rw [show b 0 / b 1 * (lam D b * aux_sym_165 D (b 0 / b 1) ^ 2 / 56) ^ 4 =
    b 0 / b 1 / s ^ 8 * (lam D b * (s * aux_sym_165 D (b 0 / b 1)) ^ 2 / 56) ^ 4 by field_simp, map_mul, map_pow,
    map_div₀ v (_ * _), map_mul, map_pow, f1, l1, aux_sym_4919, h_step_11961]
  simp

end aux_sym_5167.AuxNs1603.AuxNs567
