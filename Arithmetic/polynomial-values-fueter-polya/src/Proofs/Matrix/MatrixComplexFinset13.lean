module
public import Proofs.Complex.ComplexMod12

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.aux_sym_5642

private def auxDef_3427 (e z : Fin 4 → ℤ) : Set (Fin 4 → ℤ) :=
  {y | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
    aux_sym_3072 (aux_sym_497 y) ≤ aux_sym_3072 e ∧ aux_sym_3072 (aux_sym_497 (z - y)) ≤ aux_sym_3072 e}

private theorem aux_le_lem_7247 (x : Fin 4 → ℤ) : 0 ≤ aux_sym_3072 x := by
  unfold aux_sym_3072 dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem aux_le_lem_4398 (x : Fin 4 → ℤ) (i : Fin 4) : -aux_sym_3072 x ≤ x i ∧ x i ≤ aux_sym_3072 x := by
  have h : x i * x i ≤ aux_sym_3072 x :=
    Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  have h1 := Int.le_self_sq (x i)
  have h2 := Int.le_self_sq (-x i)
  constructor <;> nlinarith

private theorem aux_eq_lem_4877 (x y : Fin 4 → ℤ) :
    aux_sym_3072 (x - y) + aux_sym_3072 (x + y) = 2 * aux_sym_3072 x + 2 * aux_sym_3072 y := by
  simp only [aux_sym_3072, dotProduct, Pi.sub_apply, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem aux_le_lem_9785 {n : ℕ} {x y : Fin 4 → ℤ} (hx : x ∈ finsetDef_77 4 n)
    (hy : y ∈ finsetDef_77 4 n) : aux_sym_3072 (x - y) ≤ 4 * n ∧ aux_sym_3072 (x + y) ≤ 4 * n := by
  have h := aux_eq_lem_4877 x y
  rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2] at h
  have h1 := aux_le_lem_7247 (x - y)
  have h2 := aux_le_lem_7247 (x + y)
  constructor <;> linarith

private theorem aux_lem_3556 (e z : Fin 4 → ℤ) : (auxDef_3427 e z).Finite := by
  refine (Fintype.piFinset fun _ => Finset.Icc (-aux_sym_3072 z) (aux_sym_3072 z)).finite_toSet.subset ?_
  rintro y ⟨-, -, -, -, hy, -⟩
  have hw : aux_sym_3072 (fun i => 2 * y i - z i) = aux_sym_3072 z - 4 * (y ⬝ᵥ (z - y)) := by
    simp only [aux_sym_3072, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hy, mul_zero, sub_zero] at hw
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  have h1 := aux_le_lem_4398 (fun i => 2 * y i - z i) i
  have h2 := aux_le_lem_4398 z i
  rw [hw] at h1
  rw [Finset.mem_Icc]
  constructor <;> omega

private theorem aux_le_lem_2955 {C : ℝ → ℝ} (hP : auxDef_4977 C) (hL : AuxNs5724) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ C ε := by
  have aux_sym_6589 : (Pi.single 0 1 : Fin 4 → ℤ) ≠ 0 := by simp
  have hv1 : aux_sym_3072 (Pi.single 0 1 : Fin 4 → ℤ) = 1 := by
    simp [aux_sym_3072, dotProduct, Fin.sum_univ_four]
  obtain ⟨-, -, hc, -, -, -, hle⟩ := hL 4 (Pi.single 0 1) 0
  have h := hP ε hε 1 (aux_sym_497 (Pi.single 0 1)) 0 le_rfl (hc aux_sym_6589).2 (by rw [← hv1]; exact hle)
    (by simp [aux_sym_3072])
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at h
  exact (Nat.cast_nonneg _).trans h

private theorem aux_le_lem_9627 {α : Type*} {S : Set α} {K : ℝ} (hK : 0 ≤ K)
    (h : S.Nonempty → (S.ncard : ℝ) ≤ K) : (S.ncard : ℝ) ≤ K := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS, hK]
  · exact h hS

private theorem aux_le_lem_3364 {C : ℝ → ℝ} (hP : auxDef_4977 C) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    {α : Type*} {S : Set α} (f : α → Fin 4 → ℤ) (hf : Set.InjOn f S) (e z : Fin 4 → ℤ)
    (he : aux_sym_552 e = 1) (aux_sym_2136 : aux_sym_3072 e ≤ 4 * n) (hz : aux_sym_3072 z ≤ 4 * n)
    (hmaps : ∀ p ∈ S, f p ∈ auxDef_3427 e z) :
    (S.ncard : ℝ) ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  have h1 : S.ncard ≤ (auxDef_3427 e z).ncard :=
    Set.ncard_le_ncard_of_injOn f hmaps hf (aux_lem_3556 e z)
  have h2 : ((auxDef_3427 e z).ncard : ℝ) ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε :=
    hP ε hε (4 * n) e z (by omega) he (by push_cast; exact aux_sym_2136) (by push_cast; exact hz)
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _), ← mul_assoc] at h2
  exact le_trans (by exact_mod_cast h1) h2

private theorem eq_of_complex_lem_247 (d n : ℕ) (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop)
    (a : (Fin d → ℤ) → ℂ) : complexNormSumDef_9 d n (fun p q r s => R p r s q) a = complexNormSumDef_9 d n R a := by
  unfold complexNormSumDef_9
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> ring

private theorem aux_mem_lem_1758 (hO : auxDef_28) (hL : AuxNs5724) {n : ℕ} {x₁ x₂ x₃ x₄ : Fin 4 → ℤ}
    (h₁ : x₁ ∈ finsetDef_77 4 n) (h₂ : x₂ ∈ finsetDef_77 4 n) (h₃ : x₃ ∈ finsetDef_77 4 n)
    (h₄ : x₄ ∈ finsetDef_77 4 n) (h : x₁ + x₂ = x₃ + x₄) (hl : auxDef_4045 (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) :
    x₁ + x₂ ∈ auxDef_3427 (aux_sym_497 (x₁ - x₄)) (x₁ + x₄) := by
  obtain ⟨hu, aux_sym_6589, hw, hvu, hwu⟩ := hl
  obtain ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337⟩ := hO 4 n x₁ x₂ x₃ x₄ (Finset.mem_filter.1 h₁).2 (Finset.mem_filter.1 h₂).2
    (Finset.mem_filter.1 h₃).2 (Finset.mem_filter.1 h₄).2 h
  have hz : x₁ + x₄ - (x₁ + x₂) = x₁ - x₃ := by
    rw [eq_sub_of_add_eq h.symm]; abel
  have d2 := (hL 4 (x₁ - x₄) (x₁ + x₂)).2.2.2.2.2.1
  have d3 := (hL 4 (x₁ - x₄) (x₁ - x₃)).2.2.2.2.2.1
  rw [dotProduct_comm] at aux_sym_6212 aux_sym_2337
  rw [auxDef_3427, Set.mem_ofPred_eq, hz]
  exact ⟨aux_sym_6589, hw, (d2.1 aux_sym_6212).resolve_right hu, (d3.1 aux_sym_2337).resolve_right hu, aux_sym_9003, hvu, hwu⟩

private theorem aux_mem_lem_1048 (hO : auxDef_28) (hL : AuxNs5724) {n : ℕ} {x₁ x₂ x₃ x₄ : Fin 4 → ℤ}
    (h₁ : x₁ ∈ finsetDef_77 4 n) (h₂ : x₂ ∈ finsetDef_77 4 n) (h₃ : x₃ ∈ finsetDef_77 4 n)
    (h₄ : x₄ ∈ finsetDef_77 4 n) (h : x₁ + x₂ = x₃ + x₄) (hl : auxDef_4045 (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) :
    x₁ + x₂ ∈ auxDef_3427 (aux_sym_497 (x₃ - x₂)) (x₂ + x₃) := by
  obtain ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337⟩ := hO 4 n x₁ x₂ x₃ x₄ (Finset.mem_filter.1 h₁).2 (Finset.mem_filter.1 h₂).2
    (Finset.mem_filter.1 h₃).2 (Finset.mem_filter.1 h₄).2 h
  have hd : x₁ - x₄ = x₃ - x₂ := sub_eq_sub_iff_add_eq_add.2 h
  rw [hd] at hl aux_sym_6212 aux_sym_2337
  obtain ⟨hu, aux_sym_6589, hw, hvu, hwu⟩ := hl
  have hz : x₂ + x₃ - (x₁ + x₂) = -(x₁ - x₃) := by abel
  have d2 := (hL 4 (x₃ - x₂) (x₁ + x₂)).2.2.2.2.2.1
  have d3 := (hL 4 (x₃ - x₂) (x₁ - x₃)).2.2.2.2.2.1
  have hneg := (hL 4 (x₁ - x₃) 0).2.2.2.2.1
  rw [dotProduct_comm] at aux_sym_6212 aux_sym_2337
  rw [auxDef_3427, Set.mem_ofPred_eq, hz, dotProduct_neg, dotProduct_neg, neg_eq_zero, neg_eq_zero, hneg]
  exact ⟨aux_sym_6589, neg_ne_zero.2 hw, (d2.1 aux_sym_6212).resolve_right hu, (d3.1 aux_sym_2337).resolve_right hu, aux_sym_9003, hvu, hwu⟩

theorem aux_lem_12548 (hS : AuxNs226) (hO : auxDef_28) (hL : AuxNs5724) : complexDef_545 := by
  intro C hP ε hε n a hn
  have hK : 0 ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε :=
    mul_nonneg (mul_nonneg (aux_le_lem_2955 hP hL hε) (by positivity)) (by positivity)
  rw [← eq_of_complex_lem_247]
  refine hS 4 n _ _ a ?_ ?_
  · intro p hp q hq
    refine aux_le_lem_9627 hK fun ⟨_, _, _, _, h_step_17229⟩ => ?_
    refine aux_le_lem_3364 hP hε hn (fun aux_sym_4713 => p + aux_sym_4713.1) ?_ (aux_sym_497 (p - q)) (p + q)
      ((hL 4 (p - q) 0).2.2.1 h_step_17229.1).2
      (((hL 4 (p - q) 0).2.2.2.2.2.2).trans (aux_le_lem_9785 hp hq).1) (aux_le_lem_9785 hp hq).2 ?_
    · rintro ⟨a1, a2⟩ ⟨-, -, ha, -⟩ ⟨aux_sym_8407, aux_sym_6691⟩ ⟨-, -, hb, -⟩ hab
      have h1 : a1 = aux_sym_8407 := add_left_cancel hab
      subst h1
      exact Prod.ext rfl (add_right_cancel (ha.symm.trans hb))
    · rintro ⟨x₂, x₃⟩ ⟨h₂, h₃, h, hl⟩
      exact aux_mem_lem_1758 hO hL hp h₂ h₃ hq h hl
  · intro r hr s hs
    refine aux_le_lem_9627 hK fun ⟨_, _, _, h0, h_step_17229⟩ => ?_
    have hsr : s - r ≠ 0 := by
      rw [← sub_eq_sub_iff_add_eq_add.2 h0]; exact h_step_17229.1
    refine aux_le_lem_3364 hP hε hn (fun aux_sym_9366 => aux_sym_9366.1 + r) ?_ (aux_sym_497 (s - r)) (r + s)
      ((hL 4 (s - r) 0).2.2.1 hsr).2
      (((hL 4 (s - r) 0).2.2.2.2.2.2).trans (aux_le_lem_9785 hs hr).1)
      (by rw [add_comm]; exact (aux_le_lem_9785 hs hr).2) ?_
    · rintro ⟨a1, a2⟩ ⟨-, -, ha, -⟩ ⟨aux_sym_8407, aux_sym_6691⟩ ⟨-, -, hb, -⟩ hab
      have h1 : a1 = aux_sym_8407 := add_right_cancel hab
      subst h1
      exact Prod.ext rfl (add_left_cancel (ha.symm.trans hb))
    · rintro ⟨x₁, x₄⟩ ⟨h₁, h₄, h, hl⟩
      exact aux_mem_lem_1048 hO hL h₁ hr hs h₄ h hl

end aux_sym_5167.AuxNs6785.aux_sym_5642
