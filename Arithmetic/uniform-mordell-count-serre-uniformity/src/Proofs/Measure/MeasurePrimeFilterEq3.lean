module

public import Proofs.Measure.MeasurePrimeFilterDefs3
import Proofs.Measure.MeasureLinearMapPrimeDefs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033

theorem of_nnreal_lem_39 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {n n' x : X} (h : n ⊞₂ n' = 0)
    (hx : aux_sym_5591 n n' x) (a b : ℝ≥0) :
    aux_sym_2804 (x ⊞₂ a • n ⊞₂ b • n') ^ 2 = aux_sym_2804 x ^ 2 + 2 * (a - b) * aux_sym_6129 x n + (a - b) ^ 2 * aux_sym_2804 n ^ 2 := by
  have hn : aux_sym_5591 n n' (a • n) := (aux_lem_7677 h).smul a
  have h₁ : aux_sym_6129 (x ⊞₂ a • n) n + aux_sym_6129 (x ⊞₂ a • n) n' = 0 := aux_sym_5591.box h hx hn
  have h₂ := aux_sym_5591.aux_eq_lem_12972 h hx hn
  rw [eq_of_nnreal_lem_359, aux_sym_2604, aux_sym_876, aux_sym_876 n x] at h₂
  rw [aux_eq_lem_15214, aux_eq_lem_15214, aux_eq_lem_14871, aux_eq_lem_14871, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, (dist_eq_lem_16 h).1,
    show aux_sym_6129 (x ⊞₂ a • n) n' = -(aux_sym_6129 x n + a * aux_sym_2804 n ^ 2) by linarith]
  ring

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N : Finset (OnePoint K)} {z y : OnePoint K → aux_sym_6424 M} {n n' : aux_sym_6424 M}

omit [Infinite K] in
theorem aux_iff_lem_232 (h : aux_sym_6440.aux_sym_9799 n n') {x : aux_sym_6424 M} : aux_sym_6440.AuxNs5301 n n' x ↔ aux_sym_5591 n n' x := h.aux_sym_6701 x
omit [Infinite K] in
theorem aux_lem_10851 (h : aux_sym_6440.aux_sym_9799 n n') : aux_sym_6440.aux_sym_9799 n' n := (aux_sym_7494 _ _).trans h

theorem sum_eq_lem_550 (h : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n n' (z v)) (s) :
    aux_sym_6129 (aux_sym_10283 p N z s) n = ∑ v ∈ N, aux_sym_6129 (z v) n := by
  have h₁ := sum_le_lem_121 p N z s n
  have h₂ := sum_le_lem_121 p N z s n'
  have h₃ := h.aux_le_lem_6218 (aux_sym_10283 p N z s)
  have h₄ : ∑ v ∈ N, aux_sym_6129 (z v) n + ∑ v ∈ N, aux_sym_6129 (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v aux_sym_6589 => (h.aux_sym_6701 _).1 (hk v aux_sym_6589)
  linarith

theorem nnreal_sum_eq_lem_11 (h : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n n' (z v)) (a b : OnePoint K → ℝ≥0) (s) :
    aux_sym_2804 (aux_sym_10283 p N (fun v => z v ⊞₂ a v • n ⊞₂ b v • n') s) ^ 2 = aux_sym_2804 (aux_sym_10283 p N z s) ^ 2 +
      2 * ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) * ∑ v ∈ N, aux_sym_6129 (z v) n +
      ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) ^ 2 * aux_sym_2804 n ^ 2 := by
  have hk' : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n' n (z v ⊞₂ a v • n) := fun v aux_sym_6589 => (aux_iff_lem_232 (aux_lem_10851 h)).2
    (aux_sym_5591.box h ((aux_iff_lem_232 h).1 (hk v aux_sym_6589)) ((aux_lem_7677 h).smul _)).symm
  rw [sum_eq_of_nnreal_lem_13 p N _ s (aux_lem_10851 h) hk' b, sum_eq_of_nnreal_lem_13 p N z s h hk a,
    of_nnreal_lem_39 h ((aux_iff_lem_232 h).1 (aux_lem_9654 p N z s h hk)), sum_eq_lem_550 h hk]

section h_step_30081
open Classical
variable {a : OnePoint K}
omit [Field K] [Infinite K] in
private theorem nnreal_sum_eq_lem_8 (ha : a ∈ N) : ∑ v ∈ N, (if v = a then 1 else 0 : ℝ≥0) = 1 := by simp [ha]
omit [Field K] [Infinite K] in
private theorem sum_eq_lem_701 (ha : a ∈ N) (c : ℝ≥0) :
    ((∑ v ∈ N, (if v = a then 0 else c) : ℝ≥0) : ℝ) = (N.card - 1) * c := by
  rw [← Finset.add_sum_erase _ _ ha, ite_eq_left rfl, zero_add,
    Finset.sum_congr rfl (g := fun _ => c) fun v aux_sym_6589 => ite_eq_right (Finset.ne_of_mem_erase aux_sym_6589), Finset.sum_const,
    Finset.card_erase_of_mem ha, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
    Nat.cast_sub (Finset.card_pos.2 ⟨a, ha⟩), Nat.cast_one]

theorem sum_le_of_nnreal_card_lem (h : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n n' (z v)) (ha : a ∈ N) (hza : z a = n)
    {c : ℝ≥0} (hc : (N.card - 1 : ℝ) * c = 1) (s) :
    aux_sym_2804 (aux_sym_10283 p N z s) ≤ ∑ v ∈ N.erase a, aux_sym_2804 (z v ⊞₂ c • n) := by
  set u : OnePoint K → aux_sym_6424 M := fun v => if v = a then 0 else z v ⊞₂ c • n with hu
  have hku : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n n' (u v) := fun v aux_sym_6589 => (aux_iff_lem_232 h).2 <| by
    simp only [hu]
    split_ifs
    exacts [aux_lem_28813 _ _, aux_sym_5591.box h ((aux_iff_lem_232 h).1 (hk v aux_sym_6589)) ((aux_lem_7677 h).smul _)]
  have e : ∀ v ∈ N, z v = u v ⊞₂ (if v = a then 1 else 0 : ℝ≥0) • n ⊞₂ (if v = a then 0 else c) • n' := by
    intro v aux_sym_6589
    by_cases hva : v = a
    · simp [hu, hva, hza]
    · simpa [hu, hva] using
        (aux_sym_5591.aux_lem_114 (aux_lem_20007 h c) (x := z v) (((aux_iff_lem_232 h).1 (hk v aux_sym_6589)).aux_lem_238 c)).symm
  have h₁ := nnreal_sum_eq_lem_11 (p := p) h hku (fun v => if v = a then 1 else 0) (fun v => if v = a then 0 else c) s
  rw [← aux_eq_lem_12947 p N z _ s e, nnreal_sum_eq_lem_8 ha, sum_eq_lem_701 ha, hc] at h₁
  have h₂ : aux_sym_2804 (aux_sym_10283 p N z s) = aux_sym_2804 (aux_sym_10283 p N u s) :=
    (sq_eq_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 (by simpa using h₁)
  refine h₂.trans_le ((sum_le_lem_265 p N u s).trans_eq ?_)
  rw [← Finset.add_sum_erase _ _ ha, show u a = 0 from ite_eq_left rfl, aux_eq_zero_lem_2150, zero_add]
  exact Finset.sum_congr rfl fun v aux_sym_6589 => congrArg aux_sym_2804 (ite_eq_right (Finset.ne_of_mem_erase aux_sym_6589))

theorem le_of_card_lem_23 {q : ℕ} (hq : N.card = q + 1) (h0 : 0 < q) {m t : ℝ} (hm : ∀ v ∈ N, aux_sym_2804 (z v) ^ 2 = m)
    (ht : ∀ v ∈ N, ∀ v' ∈ N, v ≠ v' → aux_sym_6129 (z v) (z v') = t) (s) :
    aux_sym_2804 (aux_sym_10283 p N z s) ^ 2 ≤ (q ^ 2 + 1) * m + 2 * q * t := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  obtain ⟨M', d, V', hd⟩ := aux_sym_3844.aux_exists_lem_313 M (z a)
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have h₁ := sum_le_of_nnreal_card_lem (p := p) (z := fun v => d.aux_sym_4638 (z v)) hd.aux_sym_2786 (fun v _ => hd.aux_sym_10934 _) ha rfl
    (c := (q : ℝ≥0)⁻¹) (by rw [hq]; push_cast; field_simp; ring) s
  set r := √(m + m / q ^ 2 + 2 * t / q) with hr
  have aux_sym_805 : ∀ v ∈ N.erase a, aux_sym_2804 (d.aux_sym_4638 (z v) ⊞₂ (q : ℝ≥0)⁻¹ • d.aux_sym_4638 (z a)) ^ 2 = m + m / q ^ 2 + 2 * t / q := by
    intro v aux_sym_6589
    have h_step_54789 := Finset.mem_of_mem_erase aux_sym_6589
    rw [aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, hd.aux_sym_4277, aux_eq_lem_5348, aux_eq_lem_5348, mul_pow, hm v h_step_54789, hm a ha,
      ht v h_step_54789 a ha (Finset.ne_of_mem_erase aux_sym_6589)]
    push_cast
    ring
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (show 0 < (N.erase a).card by rw [Finset.card_erase_of_mem ha]; omega)
  have aux_sym_4352 : r ^ 2 = m + m / q ^ 2 + 2 * t / q := Real.sq_sqrt (aux_sym_805 b hb ▸ sq_nonneg _)
  rw [Finset.sum_congr rfl (g := fun _ => r) fun v aux_sym_6589 => by rw [hr, ← aux_sym_805 v aux_sym_6589, Real.sqrt_sq (aux_sym_6881 _)],
    Finset.sum_const, Finset.card_erase_of_mem ha, hq, Nat.add_sub_cancel, nsmul_eq_mul] at h₁
  calc aux_sym_2804 (aux_sym_10283 p N z s) ^ 2 ≤ (q * r) ^ 2 :=
        pow_le_pow_left₀ (aux_sym_6881 _) ((aux_le_lem_10288 p N z s d s).trans h₁) 2
    _ = (q ^ 2 + 1) * m + 2 * q * t := by rw [mul_pow, aux_sym_4352]; field_simp

theorem card_eq_lem_188 (h : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n n' (z v)) (h0 : ∀ v ∈ N, aux_sym_6129 (z v) n = 0)
    (ha : a ∈ N) (hya : y a = z a ⊞₂ n) (hy : ∀ v ∈ N, v ≠ a → y v = z v ⊞₂ n') (s) :
    aux_sym_2804 (aux_sym_10283 p N y s) ^ 2 = aux_sym_2804 (aux_sym_10283 p N z s) ^ 2 + (N.card - 2) ^ 2 * aux_sym_2804 n ^ 2 := by
  have e : ∀ v ∈ N, y v = z v ⊞₂ (if v = a then 1 else 0 : ℝ≥0) • n ⊞₂ (if v = a then 0 else 1 : ℝ≥0) • n' := by
    intro v aux_sym_6589
    by_cases hva : v = a
    · simp [hva, hya]
    · simp [hva, hy v aux_sym_6589 hva]
  rw [aux_eq_lem_12947 p N y _ s e, nnreal_sum_eq_lem_11 h hk, nnreal_sum_eq_lem_8 ha, sum_eq_lem_701 ha, Finset.sum_eq_zero h0]
  push_cast
  ring
end h_step_30081

omit [Infinite K] in
theorem aux_eq_lem_14239 (hM : M.aux_sym_127 = 1) {b b' : aux_sym_6424 M} (h : aux_sym_6440.aux_sym_9799 b b') :
    ∃ (M' : aux_sym_3844.{0} K) (φ : M.toAuxStruct26.Hom M'.toAuxStruct26) (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := M') (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A)
      (c : aux_sym_3844.AuxStruct334 M M'), aux_sym_3844.AuxNs2751 c b (aux_sym_3844.aux_decl_926 φ hφ b') ∧
        ∀ x, aux_sym_6440.AuxNs5301 b b' x → c.aux_sym_4638 x = aux_sym_3844.aux_decl_926 φ hφ x := by
  let a : AuxStruct247 PUnit.{1} M :=
    { hom _ := { app ι _ := BoundedLatticeHom.id _, aux_sym_2216 _ _ := rfl, matrix_fld_24 _ _ := rfl }
      one _ _ _ := rfl, mul _ _ _ _ _ := rfl, aux_sym_6360 _ _ _ _ := rfl }
  obtain ⟨T, E, c, h₁, h₂, -⟩ := aux_le_lem_7466 (AuxNs12.aux_sym_8607 ⟨M, a, hM⟩) b b' h (fun _ => rfl) fun _ => rfl
  exact ⟨T.src.M, E.i.hom, E.i.aux_sym_6360 Unit, c.toAuxStruct334, h₁, h₂⟩

theorem card_le_lem_382 (hM : M.aux_sym_127 = 1) {m : ℝ} (hy : AuxNs3321 N y m) (h2 : 2 ≤ N.card)
    (h0 : ∀ v ∈ N, ∀ v' ∈ N, aux_sym_6129 (z v) (y v') = 0) (s) :
    aux_sym_2804 (aux_sym_10283 p N (fun v => z v ⊞₂ y v) s) ^ 2 ≤ aux_sym_2804 (aux_sym_10283 p N z s) ^ 2 + (N.card - 2) ^ 2 * m ^ 2 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card from h2)
  have ho := hy.aux_sym_2786 a ha b hb hab
  obtain ⟨M', φ, hφ, c, hc, hi⟩ := aux_eq_lem_14239 hM ho
  have aux_sym_8706 : ∀ v ∈ N, aux_sym_6440.AuxNs5301 (y a) (y b) (z v) := fun v aux_sym_6589 =>
    (ho.aux_sym_6701 _).2 (by rw [h0 v aux_sym_6589 a ha, h0 v aux_sym_6589 b hb, add_zero])
  have aux_sym_741 : c.aux_sym_4638 (y a) = aux_sym_3844.aux_decl_926 φ hφ (y a) := hi _ ((aux_iff_lem_232 ho).2 (aux_lem_7677 ho))
  have aux_sym_3836 : ∀ v ∈ N, v ≠ a → c.aux_sym_4638 (y v) = aux_sym_3844.aux_decl_926 φ hφ (y b) := fun v aux_sym_6589 hva => by
    have hav := hy.aux_sym_2786 a ha v aux_sym_6589 hva.symm
    have h₁ := (aux_lem_29265 hc hav ((aux_iff_lem_232 hav).2 (aux_lem_7677 hav))).1
    exact hc.aux_sym_2786.aux_lem_114 (hc.aux_sym_10934 _) ((aux_iff_lem_232 hc.aux_sym_2786).2 (aux_lem_7677 (aux_lem_10851 hc.aux_sym_2786)).symm)
      (Eq.trans (aux_lem_10851 h₁) (Eq.symm (aux_lem_10851 hc.aux_sym_2786)))
  have box : ∀ v ∈ N, ∀ u ∈ N, c.aux_sym_4638 (y v) = aux_sym_3844.aux_decl_926 φ hφ (y u) →
      c.aux_sym_4638 (z v ⊞₂ y v) = aux_sym_3844.aux_decl_926 φ hφ (z v) ⊞₂ aux_sym_3844.aux_decl_926 φ hφ (y u) := fun v aux_sym_6589 u hu e => by
    rw [aux_eq_lem_12456 c (by rw [hi _ (aux_sym_8706 v aux_sym_6589), e, aux_eq_lem_5471, h0 v aux_sym_6589 u hu, h0 v aux_sym_6589 v aux_sym_6589]), hi _ (aux_sym_8706 v aux_sym_6589), e]
  have h₁ := card_eq_lem_188 (p := p) (z := fun v => aux_sym_3844.aux_decl_926 φ hφ (z v)) (y := fun v => c.aux_sym_4638 (z v ⊞₂ y v))
    ((aux_lem_8935 φ hφ).2 ho) (fun v aux_sym_6589 => (aux_lem_13510 φ hφ).2 (aux_sym_8706 v aux_sym_6589))
    (fun v aux_sym_6589 => (aux_eq_lem_5471 φ hφ _ _).trans (h0 v aux_sym_6589 a ha)) ha (box a ha a ha aux_sym_741)
    (fun v aux_sym_6589 hva => box v aux_sym_6589 b hb (aux_sym_3836 v aux_sym_6589 hva)) s
  rw [aux_eq_lem_12801, aux_eq_lem_7493, aux_eq_lem_7493, hy.norm a ha] at h₁
  exact h₁ ▸ pow_le_pow_left₀ (aux_sym_6881 _) (aux_le_lem_10288 p N _ s c s) 2

end aux_sym_4249.aux_sym_1256
