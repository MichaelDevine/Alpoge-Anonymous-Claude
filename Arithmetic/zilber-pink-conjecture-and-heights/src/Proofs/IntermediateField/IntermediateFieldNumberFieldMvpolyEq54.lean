import Proofs.Derivation.DerivationMvpolyMatrix86
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_2880
open Matrix Complex aux_sym_9078 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
open Height
variable {g r M : ℕ}

theorem prod_eq_of_complex_sum_lem_2 {ι : Type} [Fintype ι] (a : ι → ℂ) (e : ι → ℤ) (h : ∑ o, e o = 0) {n : ℂ} (hn : n ≠ 0) :
    ∏ o, (a o / n) ^ e o = ∏ o, a o ^ e o := by
  classical
  have : ∀ t : Finset ι, ∏ o ∈ t, n ^ e o = n ^ ∑ o ∈ t, e o := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hn, ih]
  simp only [div_zpow, Finset.prod_div_distrib, this, h, zpow_zero, div_one]
def aux_sym_9766 {k : AuxStruct297} [NumberField k] (x : k) : ℝ := logHeight₁ x / Module.finrank ℚ k
section
variable {k : AuxStruct297} [NumberField k]
theorem aux_le_lem_3373 (x : k) : 0 ≤ aux_sym_9766 x := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
theorem eq_of_number_field_complex_lem (h0 : auxDef_6) {k' : AuxStruct297} [NumberField k'] {x : k} {x' : k'} (e : (x : ℂ) = x') : aux_sym_9766 x = aux_sym_9766 x' := by
  have a := finrank_complex_eq_of_number_field_lem h0 k x 1 one_ne_zero
  have b := finrank_complex_eq_of_number_field_lem h0 k' x' 1 one_ne_zero
  rw [div_one] at a b
  have c : (fun i => ((![x, 1] i : k) : ℂ)) = fun i => ((![x', 1] i : k') : ℂ) := funext (Fin.forall_fin_two.2 ⟨e, rfl⟩)
  exact a.symm.trans ((congrArg complexDef_631 c).trans b)
theorem aux_sym_8026 {κ : Type} [Fintype κ] (y : κ → k) : ht y = ∑ i, aux_sym_9766 (y i) := Finset.sum_div _ _ _
theorem aux_le_lem_1191 {κ : Type} [Fintype κ] (y : κ → k) (i : κ) : aux_sym_9766 (y i) ≤ ht y :=
  (Finset.single_le_sum (fun i _ => aux_le_lem_3373 (y i)) (Finset.mem_univ i)).trans (aux_sym_8026 y).ge
theorem aux_eq_lem_5058 (x : k) (n : ℤ) : aux_sym_9766 (x ^ n) = n.natAbs * aux_sym_9766 x := by rw [aux_sym_9766, logHeight₁_zpow, mul_div_assoc, aux_sym_9766]
theorem sum_prod_le_lem_8 {ι : Type} [Fintype ι] (x : ι → k) : aux_sym_9766 (∏ i, x i) ≤ ∑ i, aux_sym_9766 (x i) :=
  (div_le_div_of_nonneg_right (logHeight₁_prod_le _ _) (Nat.cast_nonneg _)).trans (Finset.sum_div _ _ _).le
theorem aux_le_lem_3997 (a b c d : k) : aux_sym_9766 (a * b / (c * d)) ≤ aux_sym_9766 a + aux_sym_9766 b + (aux_sym_9766 c + aux_sym_9766 d) := by
  simp only [aux_sym_9766, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [div_eq_mul_inv]
  exact (logHeight₁_mul_le _ _).trans (add_le_add (logHeight₁_mul_le _ _)
    ((logHeight₁_inv _).le.trans (logHeight₁_mul_le _ _)))
theorem card_sum_ne_zero_of_number_field_lem (h0 : auxDef_6) {X : Type} [Fintype X] {T : aux_sym_3628 (g + r)} {c₀ : aux_sym_6554 r → aux_sym_6119 g M} {e : X → aux_sym_6554 r → ℤ} {k' : AuxStruct297}
    [NumberField k'] {y : aux_sym_3063 g r M × aux_sym_3063 g r M → k'} (hy : ∀ i, (y i : ℂ) = aux_sym_638 (aux_sym_2832.co M T) i)
    (ne : ∀ o, aux_sym_2832.co M T (o, c₀ o) ≠ 0) (he : ∀ χ, ∑ o, e χ o = 0) (z : aux_sym_3063 g r M ⊕ X → k) (hz : ∀ j, (z j : ℂ) = aux_sym_10007 c₀ e T j) :
    (∀ j, aux_sym_9766 (z j) ≤ (1 + ∑ χ, ∑ o, ((e χ o).natAbs : ℝ)) * ht y) ∧
    ((∀ o, aux_sym_2832.co M T (o, c₀ o) = aux_sym_2832.co M T (none, c₀ none) ∨ ∃ χ, e χ o ≠ 0 ∧
      ∀ o' ≠ o, e χ o' = 0 ∨ aux_sym_2832.co M T (o', c₀ o') = aux_sym_2832.co M T (none, c₀ none)) →
      ht y ≤ Fintype.card (aux_sym_3063 g r M × aux_sym_3063 g r M) * (4 * ht z)) := by
  have a1 : ∀ p, aux_sym_9766 (z (.inl p)) = aux_sym_9766 (y (p, p.1, c₀ p.1)) := fun p => eq_of_number_field_complex_lem h0 (by rw [hz, hy]; rfl)
  have a2 : ∀ χ, aux_sym_9766 (z (.inr χ)) = aux_sym_9766 (∏ o, y ((o, c₀ o), none, c₀ none) ^ e χ o) := fun χ => eq_of_number_field_complex_lem h0 (by
    rw [hz]
    change ∏ o, aux_sym_2832.co M T (o, c₀ o) ^ e χ o = algebraMap k' ℂ _
    rw [← prod_eq_of_complex_sum_lem_2 (fun o => aux_sym_2832.co M T (o, c₀ o)) (e χ) (he χ) (ne none), map_prod]
    exact Finset.prod_congr rfl fun o _ => by rw [map_zpow₀, IntermediateField.algebraMap_apply, hy]; rfl)
  have aux_sym_3129 : 0 ≤ ht y := (Finset.sum_nonneg fun i _ => aux_le_lem_3373 (y i)).trans (aux_sym_8026 y).ge
  have s0 : ∀ χ, 0 ≤ ∑ o, ((e χ o).natAbs : ℝ) := fun χ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨?_, fun h => ?_⟩
  · rintro (p | χ)
    · exact ((a1 p).le.trans (aux_le_lem_1191 y _)).trans
        (le_mul_of_one_le_left aux_sym_3129 (le_add_of_nonneg_right (Finset.sum_nonneg fun χ _ => s0 χ)))
    · refine (a2 χ).le.trans ((sum_prod_le_lem_8 _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le
        zero_le_one (Finset.single_le_sum (fun χ _ => s0 χ) (Finset.mem_univ χ))) aux_sym_3129)))
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun o _ => (aux_eq_lem_5058 _ _).le.trans (mul_le_mul_of_nonneg_left (aux_le_lem_1191 y _) (Nat.cast_nonneg _))
  have one : ∀ o, aux_sym_2832.co M T (o, c₀ o) = aux_sym_2832.co M T (none, c₀ none) → y ((o, c₀ o), none, c₀ none) = 1 := fun o h =>
    Subtype.ext (by
      rw [hy]
      change aux_sym_2832.co M T (o, c₀ o) / aux_sym_2832.co M T (none, c₀ none) = 1
      rw [h, div_self (ne none)])
  have a3 : ∀ o, aux_sym_9766 (y ((o, c₀ o), none, c₀ none)) ≤ ht z := fun o => by
    obtain h | ⟨χ, h1, h2⟩ := h o
    · rw [one o h, aux_sym_9766, logHeight₁_one, zero_div]
      exact (aux_le_lem_3373 _).trans (aux_le_lem_1191 z (.inl (o, c₀ o)))
    · refine le_trans ?_ (aux_le_lem_1191 z (.inr χ))
      rw [a2, Finset.prod_eq_single o (fun o' _ ho => ?_) (by simp), aux_eq_lem_5058]
      · exact le_mul_of_one_le_left (aux_le_lem_3373 _) (Nat.one_le_cast.2 (Int.natAbs_pos.2 h1))
      · rcases h2 o' ho with h | h
        · rw [h, zpow_zero]
        · rw [one o' h, _root_.one_zpow]
  rw [aux_sym_8026, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun ⟨p, q⟩ _ => ?_
  have e : y (p, q) = y (p, p.1, c₀ p.1) * y ((p.1, c₀ p.1), none, c₀ none) /
      (y (q, q.1, c₀ q.1) * y ((q.1, c₀ q.1), none, c₀ none)) := (algebraMap k' ℂ).injective (by
    simp only [map_div₀, map_mul, IntermediateField.algebraMap_apply, hy, aux_sym_638, div_mul_div_cancel₀ (ne _),
      div_div_div_cancel_right₀ (ne none)])
  rw [e]
  refine (aux_le_lem_3997 _ _ _ _).trans ?_
  linarith [a1 p, a1 q, a3 p.1, a3 q.1, aux_le_lem_1191 z (.inl p), aux_le_lem_1191 z (.inl q)]
end

theorem mem_of_sum_prod_lem {𝔲 : Sub r} {T : aux_sym_3628 (g + r)} {k : AuxStruct297} (h : ∀ e : aux_sym_3063 g r M → ℤ, ∑ j, e j = 0 →
    (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (aux_sym_7848 S) = 0) → ∏ j, aux_sym_2832.co M T j ^ e j ∈ k) {X : Type} (c₀ : aux_sym_6554 r → aux_sym_6119 g M)
    {e : X → aux_sym_6554 r → ℤ} (he : ∀ χ, aux_sym_8204 𝔲 (e χ)) (j) : aux_sym_10007 c₀ e T j ∈ k := by
  classical
  rcases j with p | χ
  · change aux_sym_2832.co M T p / aux_sym_2832.co M T (p.1, c₀ p.1) ∈ k
    by_cases hp : p = (p.1, c₀ p.1)
    · rw [← hp]
      by_cases z : aux_sym_2832.co M T p = 0
      · rw [z, div_zero]; exact zero_mem _
      · rw [div_self z]; exact one_mem _
    · have := h (Pi.single p 1 - Pi.single (p.1, c₀ p.1) 1) (by simp) fun S _ => by
        simp [sub_mul, Pi.single_apply]
      rw [Fintype.prod_eq_mul _ _ hp fun x hx => by simp [hx.1, hx.2], Pi.sub_apply, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_same, Pi.single_eq_of_ne hp, Pi.single_eq_of_ne (Ne.symm hp)] at this
      simpa [div_eq_mul_inv] using this
  · have := h (fun j => if j.2 = c₀ j.1 then e χ j.1 else 0) (by simpa [Fintype.sum_prod_type] using (he χ).1)
      fun S hS => by simpa [Fintype.sum_prod_type] using (he χ).2 S hS
    simpa [Fintype.prod_prod_type, aux_sym_10007] using this

theorem aux_sym_6638 {a q h : ℕ → ℝ} {C : ℝ} (a0 : ∀ m, 0 ≤ a m) (ha : ∀ m, a m ≤ C * q m) (hq : ∀ m, 0 < q m)
    (hh : ∀ m : ℕ, (m + 1) * q m < h m) : Tendsto (fun m => a m / h m) (hyperfilter ℕ) (𝓝 0) := by
  have p : ∀ m : ℕ, 0 < (m + 1) * q m := fun m => mul_pos (by positivity) (hq m)
  refine (squeeze_zero (fun m => div_nonneg (a0 m) ((p m).trans (hh m)).le) (fun m => ?_)
    (mul_zero C ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)).mono_left Nat.hyperfilter_le_atTop
  refine (div_le_div₀ ((a0 m).trans (ha m)) (ha m) (p m) (hh m).le).trans (le_of_eq ?_)
  rw [mul_div_mul_right _ _ (hq m).ne', mul_one_div]

theorem triv (k : Type) [Field k] : ∃ v : AbsoluteValue k ℝ, (∀ p, v p ≤ 1) ∧ ∀ p q, v (p + q) ≤ Real.exp 0 * max (v p) (v q) := by
  classical
  have a : ∀ p : k, (AbsoluteValue.trivial : AbsoluteValue k ℝ) p ≤ 1 := fun p => by
    by_cases h : p = 0 <;> simp [h]
  refine ⟨_, a, fun p q => ?_⟩
  rw [Real.exp_zero, one_mul]
  by_cases h : p = 0
  · rw [h, zero_add]; exact le_max_right _ _
  · exact (a _).trans (le_max_of_le_left (AbsoluteValue.trivial_apply h).ge)

structure aux_sym_6279 {𝔲 : Sub r} (D : AuxNs462 g r M 𝔲) (E : AuxStruct297) (V : Set (aux_sym_3628 (g + r)))
    (θ : Finset (aux_sym_9930 r) × (aux_sym_6554 r → aux_sym_6119 g M) × Set (aux_sym_3063 g r M)) where
  T : aux_sym_3628 (g + r)
  (k k₁ : AuxStruct297)
  aux_sym_1319 : NumberField k
  number_field_fld : NumberField k₁
  y : aux_sym_3063 g r M × aux_sym_3063 g r M → k₁
  t : ℝ
  mem : T ∈ V
  le : E ≤ k
  ζ : aux_sym_9820 M ∈ k
  rat : ∀ i, aux_sym_638 (D.θ T) i ∈ k
  aux_sym_8060 : aux_sym_7939 M T k₁ y
  aux_sym_8474 : complexDistDef_24 𝔲 V T
  wt : aux_sym_7418 k (AuxNs104 M 𝔲 T) t
  bij : Function.Bijective fun (S : 𝔲) (m : θ.1) => aux_sym_7848 S.1 m.1
  ne : ∀ o, aux_sym_2832.co M T (o, θ.2.1 o) ≠ 0
  nm : ∀ μ ∈ θ.1, aux_sym_2832.co M T (some μ, θ.2.1 (some μ)) = aux_sym_2832.co M T (none, θ.2.1 none)
  aux_sym_1389 : ∀ j, aux_sym_2832.co M T j = 0 ↔ j ∈ θ.2.2
attribute [instance] aux_sym_6279.aux_sym_1319 aux_sym_6279.number_field_fld
theorem aux_lem_24013 (k : AuxStruct297) [NumberField k] {P t} (h : aux_sym_7418 k P t) : 0 ≤ finrankLogDef_3 k ∧ 0 ≤ t ∧ (0 : ℝ) < Module.finrank ℚ k := by
  have d : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  exact ⟨div_nonneg ((Real.log_intCast_nonneg _).trans (Real.log_abs _).ge) d.le,
    nonneg_of_mul_nonneg_left (h ∅ fun _ h => absurd h (Finset.notMem_empty _)) d, d⟩


end aux_sym_2832.aux_sym_7288.aux_sym_2880
