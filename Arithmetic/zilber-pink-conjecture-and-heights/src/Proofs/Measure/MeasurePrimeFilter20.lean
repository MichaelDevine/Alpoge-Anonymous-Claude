module
public import Proofs.Measure.MeasurePrimeFilterDefs7
import Proofs.Measure.MeasureLinearMapPrimeDefs2
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033

theorem of_nnreal_lem_39 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {n n' x : X}
    (h : n ⊞₂ n' = 0) (hx : aux_sym_5591 n n' x) (a b : ℝ≥0) : aux_sym_2804 (x ⊞₂ a • n ⊞₂ b • n') ^ 2 =
      aux_sym_2804 x ^ 2 + 2 * (a - b) * aux_sym_6129 x n + (a - b) ^ 2 * aux_sym_2804 n ^ 2 := by
  obtain ⟨h1, h2, -⟩ := dist_eq_lem_16 h
  have hn' : aux_sym_5591 n n' n' := (aux_lem_7677 (by rw [aux_sym_7494]; exact h)).symm
  have e := aux_sym_5591.aux_lem_27896 (aux_lem_20007 h a) (hx.aux_lem_238 a) (hn'.aux_lem_238 a)
  have hxn : aux_sym_6129 x n' = -aux_sym_6129 x n := by unfold aux_sym_5591 at hx; linarith
  rw [eq_of_nnreal_lem_359, aux_sym_876 n' n, h2, aux_sym_876 n' x, hxn] at e
  rw [aux_eq_lem_15214, aux_eq_lem_15214, aux_eq_lem_14871, aux_eq_lem_14871, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, aux_sym_876 _ n', e, h1]
  ring

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N : Finset (OnePoint K)} {z y : OnePoint K → aux_sym_6424 M} {n n' : aux_sym_6424 M}

omit [Infinite K] in
theorem aux_iff_lem_232 (h : aux_sym_6440.aux_sym_9799 n n') {x : aux_sym_6424 M} : aux_sym_6440.AuxNs5301 n n' x ↔ aux_sym_5591 n n' x :=
  h.aux_iff_lem_232
omit [Infinite K] in
theorem aux_lem_10851 (h : aux_sym_6440.aux_sym_9799 n n') : aux_sym_6440.aux_sym_9799 n' n := h.symm

theorem sum_eq_lem_550 (h : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n n' (z v)) (s) :
    aux_sym_6129 (aux_sym_10283 p N z s) n = ∑ v ∈ N, aux_sym_6129 (z v) n := by
  have hp := h.aux_iff_lem_232.1 (aux_lem_9654 p N z s h hk)
  have h3 : ∑ v ∈ N, aux_sym_6129 (z v) n + ∑ v ∈ N, aux_sym_6129 (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun v aux_sym_6589 => h.aux_iff_lem_232.1 (hk v aux_sym_6589)
  unfold aux_sym_5591 at hp; linarith [sum_le_lem_121 p N z s n, sum_le_lem_121 p N z s n']

theorem nnreal_sum_eq_lem_11 (h : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n n' (z v))
    (a b : OnePoint K → ℝ≥0) (s) :
    aux_sym_2804 (aux_sym_10283 p N (fun v => z v ⊞₂ a v • n ⊞₂ b v • n') s) ^ 2 = aux_sym_2804 (aux_sym_10283 p N z s) ^ 2 +
      2 * ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) * ∑ v ∈ N, aux_sym_6129 (z v) n +
      ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) ^ 2 * aux_sym_2804 n ^ 2 := by
  have hk' : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n' n (z v ⊞₂ a v • n) := fun v aux_sym_6589 =>
    (h.aux_lem_29127 (hk v aux_sym_6589) (h.aux_sym_5039 h.aux_sym_5519 (a v))).symm
  rw [sum_eq_of_nnreal_lem_13 p N _ s h.symm hk' b, sum_eq_of_nnreal_lem_13 p N z s h hk a,
    of_nnreal_lem_39 h (h.aux_iff_lem_232.1 (aux_lem_9654 p N z s h hk)), sum_eq_lem_550 h hk]

section h_step_30081
open Classical
variable {a : OnePoint K}
omit [Field K] [Infinite K] in
private theorem nnreal_sum_eq_lem_8 (ha : a ∈ N) : ∑ v ∈ N, (if v = a then 1 else 0 : ℝ≥0) = 1 := by simp [ha]
omit [Field K] [Infinite K] in
private theorem sum_eq_lem_701 (ha : a ∈ N) (c : ℝ≥0) :
    ((∑ v ∈ N, (if v = a then 0 else c) : ℝ≥0) : ℝ) = (N.card - 1) * c := by
  rw [← Finset.add_sum_erase N _ ha, Finset.sum_congr rfl fun v aux_sym_6589 =>
    show (if v = a then 0 else c) = c by simp [Finset.ne_of_mem_erase aux_sym_6589]]
  simp [Finset.card_erase_of_mem ha, NNReal.coe_sub (Nat.one_le_cast.2 (Finset.card_pos.2 ⟨a, ha⟩))]

theorem sum_le_of_nnreal_card_lem (h : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n n' (z v)) (ha : a ∈ N)
    (hza : z a = n) {c : ℝ≥0} (hc : (N.card - 1 : ℝ) * c = 1) (s) :
    aux_sym_2804 (aux_sym_10283 p N z s) ≤ ∑ v ∈ N.erase a, aux_sym_2804 (z v ⊞₂ c • n) := by
  have h0 : n ⊞₂ n' = 0 := h
  have hk' : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n' n (z v ⊞₂ (if v = a then 0 else c) • n) := fun v aux_sym_6589 =>
    (h.aux_lem_29127 (hk v aux_sym_6589) (h.aux_sym_5039 h.aux_sym_5519 _)).symm
  have e := sum_eq_of_nnreal_lem_13 p N _ s h.symm hk' fun v => if v = a then 1 else 0
  have hw : ∑ v ∈ N, (if v = a then 0 else c) = 1 := NNReal.eq (by simpa [sum_eq_lem_701 ha c] using hc)
  rw [sum_eq_of_nnreal_lem_13 p N z s h hk, nnreal_sum_eq_lem_8 ha, hw, one_smul, one_smul,
    h.aux_eq_lem_8972 (aux_lem_9654 p N z s h hk)] at e
  rw [← e]; refine (sum_le_lem_265 p N _ s).trans (le_of_eq ?_); rw [← Finset.add_sum_erase N _ ha]
  simp only [↓reduceIte, hza, zero_smul', aux_sym_4274, one_smul, h0, aux_eq_zero_lem_2150, zero_add]
  exact Finset.sum_congr rfl fun v aux_sym_6589 => by simp [Finset.ne_of_mem_erase aux_sym_6589, aux_sym_4274]

theorem le_of_card_lem_23 {q : ℕ} (hq : N.card = q + 1) (h0 : 0 < q) {m t : ℝ}
    (hm : ∀ v ∈ N, aux_sym_2804 (z v) ^ 2 = m) (ht : ∀ v ∈ N, ∀ v' ∈ N, v ≠ v' → aux_sym_6129 (z v) (z v') = t) (s) :
    aux_sym_2804 (aux_sym_10283 p N z s) ^ 2 ≤ (q ^ 2 + 1) * m + 2 * q * t := by
  obtain ⟨a, ha⟩ : N.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨b, hb⟩ : (N.erase a).Nonempty :=
    Finset.card_pos.1 (by rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨M', d, V', g⟩ := aux_sym_3844.aux_exists_lem_313 M (z a)
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast h0
  set c : ℝ≥0 := (q : ℝ≥0)⁻¹
  have h_step_9736 : (q : ℝ) * c = 1 := by simp [c, aux_sym_2439.ne']
  set X := m + c ^ 2 * m + 2 * c * t
  have hsq : ∀ v ∈ N.erase a, aux_sym_2804 (d.aux_sym_4638 (z v) ⊞₂ c • d.aux_sym_4638 (z a)) ^ 2 = X := fun v aux_sym_6589 => by
    obtain ⟨hva, aux_sym_6589⟩ := Finset.mem_erase.1 aux_sym_6589
    rw [aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, d.aux_eq_lem_13179, d.aux_eq_lem_13179, g.aux_sym_4277, mul_pow, hm a ha,
      hm v aux_sym_6589, ht v aux_sym_6589 a ha hva]; ring
  have hX : 0 ≤ X := hsq b hb ▸ sq_nonneg _
  have hle := (aux_le_lem_10288 p N z s d s).trans (sum_le_of_nnreal_card_lem (z := fun v => d.aux_sym_4638 (z v)) g.aux_sym_2786
    (fun v _ => g.aux_sym_10934 _) ha rfl (c := c) (by rw [hq]; push_cast; simpa using h_step_9736) s)
  rw [Finset.sum_congr rfl fun v aux_sym_6589 =>
    show aux_sym_2804 _ = √X by rw [← hsq v aux_sym_6589, Real.sqrt_sq (aux_sym_6881 _)], Finset.sum_const,
    Finset.card_erase_of_mem ha, hq, nsmul_eq_mul, Nat.add_sub_cancel] at hle
  calc aux_sym_2804 (aux_sym_10283 p N z s) ^ 2 ≤ (q * √X) ^ 2 := pow_le_pow_left₀ (aux_sym_6881 _) hle 2
    _ = (q ^ 2 + 1) * m + 2 * q * t := by
      rw [mul_pow, Real.sq_sqrt hX]
      linear_combination (m * (q * c + 1) + 2 * q * t) * h_step_9736

theorem card_eq_lem_188 (h : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n n' (z v))
    (h0 : ∀ v ∈ N, aux_sym_6129 (z v) n = 0) (ha : a ∈ N) (hya : y a = z a ⊞₂ n)
    (hy : ∀ v ∈ N, v ≠ a → y v = z v ⊞₂ n') (s) :
    aux_sym_2804 (aux_sym_10283 p N y s) ^ 2 = aux_sym_2804 (aux_sym_10283 p N z s) ^ 2 + (N.card - 2) ^ 2 * aux_sym_2804 n ^ 2 := by
  have e := nnreal_sum_eq_lem_11 (p := p) h hk (fun v => if v = a then 1 else 0)
    (fun v => if v = a then 0 else 1) s
  rw [nnreal_sum_eq_lem_8 ha, sum_eq_lem_701 ha, Finset.sum_eq_zero h0] at e
  rw [aux_eq_lem_12947 p N y _ s fun v aux_sym_6589 => ?_, e]
  · push_cast; ring
  by_cases hva : v = a
  · subst hva; simp [hya, aux_sym_4274]
  · simp [hy v aux_sym_6589 hva, hva, aux_sym_4274]

end h_step_30081
omit [Infinite K] in
theorem aux_eq_lem_14239 (hM : M.aux_sym_127 = 1) {b b' : aux_sym_6424 M} (h : aux_sym_6440.aux_sym_9799 b b') :
    ∃ (M' : aux_sym_3844.{0} K) (φ : M.toAuxStruct26.Hom M'.toAuxStruct26)
      (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := M') (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A)
      (c : aux_sym_3844.AuxStruct334 M M'), aux_sym_3844.AuxNs2751 c b (aux_sym_3844.aux_decl_926 φ hφ b') ∧
        ∀ x, aux_sym_6440.AuxNs5301 b b' x → c.aux_sym_4638 x = aux_sym_3844.aux_decl_926 φ hφ x := by
  let a : AuxStruct247 Unit M :=
    { hom := fun _ => AuxStruct26.Hom.aux_decl_6 _
      one := fun _ _ _ => rfl
      mul := fun _ _ _ _ _ => rfl
      aux_sym_6360 := fun _ _ _ _ => rfl }
  obtain ⟨T, E, c, hg, hk, -⟩ := aux_le_lem_7466 (⟨M, a, hM⟩ : AuxNs12 K Unit).aux_sym_8607 b b' h
    (fun _ => AuxStruct247.aux_eq_lem_5438 _) fun _ => AuxStruct247.aux_eq_lem_5438 _
  exact ⟨_, E.i.hom, E.i.aux_sym_6360 Unit, c.toAuxStruct334, hg, hk⟩

theorem card_le_lem_382 (hM : M.aux_sym_127 = 1) {m : ℝ} (hy : AuxNs3321 N y m) (h2 : 2 ≤ N.card)
    (h0 : ∀ v ∈ N, ∀ v' ∈ N, aux_sym_6129 (z v) (y v') = 0) (s) :
    aux_sym_2804 (aux_sym_10283 p N (fun v => z v ⊞₂ y v) s) ^ 2 ≤
      aux_sym_2804 (aux_sym_10283 p N z s) ^ 2 + (N.card - 2) ^ 2 * m ^ 2 := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card by omega)
  obtain ⟨M', φ, hφ, c, hg, hc⟩ := aux_eq_lem_14239 hM (hy.aux_sym_2786 a ha b hb hab)
  have aux_sym_5649 : ∀ x, aux_sym_6129 (c.aux_sym_4638 x) (c.aux_sym_4638 (y a)) + aux_sym_6129 (c.aux_sym_4638 x) (aux_sym_3844.aux_decl_926 φ hφ (y b)) = 0 := fun x =>
    hg.aux_sym_2786.aux_iff_lem_232.1 (hg.aux_sym_10934 x)
  have h_step_18726 : ∀ v ∈ N, aux_sym_6129 (c.aux_sym_4638 (z v)) (c.aux_sym_4638 (y a)) = 0 := fun v aux_sym_6589 => by
    rw [hg.aux_sym_4277, h0 v aux_sym_6589 a ha]
  have hyv : ∀ v ∈ N, v ≠ a → c.aux_sym_4638 (y v) = aux_sym_3844.aux_decl_926 φ hφ (y b) := fun v aux_sym_6589 hva => by
    have e1 := hg.aux_sym_4277 (y v)
    rw [aux_sym_876 (y v), (dist_eq_lem_16 (hy.aux_sym_2786 a ha v aux_sym_6589 (Ne.symm hva))).2.1, hy.norm a ha] at e1
    have e2 := aux_sym_5649 (y v)
    have aux_sym_7858 : aux_sym_2804 (aux_sym_3844.aux_decl_926 φ hφ (y b)) = m := by rw [(dist_eq_lem_16 hg.aux_sym_2786).1, c.aux_eq_lem_13179, hy.norm a ha]
    refine dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm ?_ (sq_nonneg _)))
    rw [dist_lem, c.aux_eq_lem_13179, hy.norm v aux_sym_6589, aux_sym_7858]; linarith
  have e := card_eq_lem_188 (p := p) (z := fun v => c.aux_sym_4638 (z v))
    (y := fun v => c.aux_sym_4638 (z v ⊞₂ y v)) hg.aux_sym_2786 (fun v _ => hg.aux_sym_10934 _) h_step_18726 ha
    (c.aux_eq_lem_15705 (hg.aux_sym_4277 (z a))) (fun v aux_sym_6589 hva => by
      rw [c.aux_eq_lem_15705, hyv v aux_sym_6589 hva]; rw [hyv v aux_sym_6589 hva, h0 v aux_sym_6589 v aux_sym_6589]
      linarith [aux_sym_5649 (z v), h_step_18726 v aux_sym_6589]) s
  rw [aux_eq_lem_12947 p N _ (fun v => aux_sym_3844.aux_decl_926 φ hφ (z v)) s fun v aux_sym_6589 => hc _
      ((hy.aux_sym_2786 a ha b hb hab).aux_iff_lem_232.2 (by simp [aux_sym_5591, h0 v aux_sym_6589 a ha, h0 v aux_sym_6589 b hb])),
    aux_eq_lem_12801, aux_eq_lem_7493, c.aux_eq_lem_13179, hy.norm a ha] at e
  exact (pow_le_pow_left₀ (aux_sym_6881 _) (aux_le_lem_10288 p N _ s c s) 2).trans e.le

end aux_sym_4249.aux_sym_1256
