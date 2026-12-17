module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs13
public import Proofs.Measure.MeasurableMeasureZmod59

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_9833.Field

namespace MeasurableMeasureNs30

private theorem zmod_finset_ne_lem {D : Type} [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q] (j : D)
    (F : ZMod q → ({i // i ≠ j} → ZMod q) → Prop) [∀ t y, Decidable (F t y)] (K : ℕ)
    (hK : ∀ y, (Finset.univ.filter fun t => F t y).card = K) :
    (Finset.univ.filter fun x : D → ZMod q => F (x j) (fun i => x i)).card =
      K * Fintype.card ({i // i ≠ j} → ZMod q) := by
  have he : (∑ x : D → ZMod q, if F (x j) (fun i => x i) then 1 else 0) =
      ∑ p : ZMod q × ({i // i ≠ j} → ZMod q), if F p.1 p.2 then 1 else 0 :=
    Fintype.sum_equiv (Equiv.piSplitAt j fun _ => ZMod q) _ _ (fun x => rfl)
  rw [Finset.card_filter, he, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [← Finset.card_filter, hK, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

private theorem zmod_card_ne_lem {D : Type} [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q] (j : D) :
    Fintype.card (D → ZMod q) = q * Fintype.card ({i // i ≠ j} → ZMod q) := by
  rw [Fintype.card_congr (Equiv.piSplitAt j fun _ => ZMod q), Fintype.card_prod, ZMod.card]

private theorem zmod_eq_lem_48 {D : Type} [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q] (j : D)
    (F : ZMod q → ({i // i ≠ j} → ZMod q) → Prop) (K : ℕ)
    (hK : ∀ y, aux_sym_10343.aux_sym_297 (fun t => F t y) = (K : ℝ) / q) :
    aux_sym_10343.aux_sym_297 (fun x : D → ZMod q => F (x j) (fun i => x i)) = (K : ℝ) / q := by
  classical
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hK' : ∀ y, (Finset.univ.filter fun t => F t y).card = K := by
    intro y
    have h := hK y
    simp only [aux_sym_10343.aux_sym_297, ZMod.card] at h
    rw [div_left_inj' hq] at h
    exact_mod_cast h
  have h1 := zmod_finset_ne_lem j F K hK'
  have hC : (0 : ℝ) < Fintype.card ({i // i ≠ j} → ZMod q) := by exact_mod_cast Fintype.card_pos
  simp only [aux_sym_10343.aux_sym_297]
  rw [zmod_card_ne_lem j]
  rw [h1]
  push_cast
  field_simp

private theorem aux_exists_lem_62 {O : Type} [CommRing O] [Nontrivial O] {D : Type} [Fintype D]
    (b : Module.Basis D ℤ O) (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (ρ : O →+* ZMod (p ^ n)) :
    ∃ j, IsUnit (ρ (b j)) := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨j⟩ := b.index_nonempty
    haveI : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    exact ⟨j, isUnit_of_subsingleton _⟩
  · let π : ZMod (p ^ n) →+* ZMod p := ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)
    have hex : ∃ j, π (ρ (b j)) ≠ 0 := by
      by_contra h
      push_neg at h
      have h1 : π (ρ 1) = 0 := by
        rw [← b.sum_repr 1, map_sum, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_zsmul, map_zsmul, h j, smul_zero]
      rw [map_one, map_one] at h1
      exact one_ne_zero h1
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, ?_⟩
    have hx : (((ρ (b j)).val : ℕ) : ZMod (p ^ n)) = ρ (b j) := ZMod.natCast_zmod_val _
    have hnd : ¬ p ∣ (ρ (b j)).val := by
      intro hd
      apply hj
      rw [← hx, map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).2 hd
    rw [← hx, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hnd).symm

end MeasurableMeasureNs30

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs4512.mono {w : AuxNs1686 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ τ' : ℝ}
    {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} {V : aux_sym_1797 → 𝓞 L} (h : w.AuxNs4512 P n τ E V) (hτ : τ ≤ τ') :
    w.AuxNs4512 P n τ' E V :=
  ⟨h.1, h.2.trans hτ⟩

theorem AuxNs4512.aux_sym_4795 {w : AuxNs1686 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} {V : aux_sym_1797 → 𝓞 L} (h : w.AuxNs4512 P n τ E V) : AuxNs2909 E :=
  h.1

theorem AuxNs4512.aux_lem_22193 {w : AuxNs1686 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ τ' : ℝ}
    {E E' : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} {V : aux_sym_1797 → 𝓞 L} (h : w.AuxNs4512 P n τ E V) (h' : w.AuxNs4512 P n τ' E' V) :
    aux_sym_297 (fun o => E o ≠ E' o) ≤ τ + τ' := by
  have hsub : {o | E o ≠ E' o} ⊆ {o | E o ≠ w.aux_sym_3555 P n (V o)} ∪ {o | E' o ≠ w.aux_sym_3555 P n (V o)} := by
    intro o ho
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact ho (hc.1.trans hc.2.symm)
  calc aux_sym_297 (fun o => E o ≠ E' o) = aux_sym_7730.real {o | E o ≠ E' o} := rfl
    _ ≤ aux_sym_7730.real ({o | E o ≠ w.aux_sym_3555 P n (V o)} ∪ {o | E' o ≠ w.aux_sym_3555 P n (V o)}) := measureReal_mono hsub
    _ ≤ aux_sym_7730.real {o | E o ≠ w.aux_sym_3555 P n (V o)} + aux_sym_7730.real {o | E' o ≠ w.aux_sym_3555 P n (V o)} := measureReal_union_le _ _
    _ ≤ τ + τ' := add_le_add h.2 h'.2

theorem aux_lem_4050 (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) :
    ∃ E : aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      w.AuxNs4512 P n ((((P : ℕ) ^ n : ℕ) : ℝ) / q) E (fun o => aux_sym_1850 (w.aux_decl_33 β) (X o)) := by
  classical
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  set m := (P : ℕ) ^ n with h_step_20199
  set b := w.aux_decl_33 β
  set ρ := w.ring_hom_zmod_fld P hP n
  have hrd : ∀ a, w.aux_sym_3555 P n a = ρ a := fun a => by rw [AuxNs1686.aux_sym_3555, dif_pos hP]; rfl
  obtain ⟨j, hu⟩ := MeasurableMeasureNs30.aux_exists_lem_62 b (P : ℕ) n ρ
  set u := ρ (b j)
  let g : ({i // i ≠ j} → ZMod q) → ZMod m := fun y => ∑ i, ((y i).val : ZMod m) * ρ (b i)
  have h_step_47105 : ∀ x : aux_sym_8728 w.D q, ρ (aux_sym_9833.Field.aux_sym_1850 b x) = ((x j).val : ZMod m) * u + g (fun i => x i) := by
    intro x
    simp only [aux_sym_9833.Field.aux_sym_1850, map_sum, g]
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun c => ρ (((x c).val : ℤ) • b c)) j]
    simp only [map_zsmul, zsmul_eq_mul, Int.cast_natCast, map_mul, map_natCast, u]
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Z, aux_sym_5944, h_step_24688⟩ := aux_lem_9289 (ZMod m) hX.1
  have hXZ : Indep X Z := h_step_24688.symm
  set k := q / m with hk
  have aux_sym_9143 : k * m ≤ q := Nat.div_mul_le_self q m
  have hrm : q - k * m < m := by
    have h1 : m * k + q % m = q := Nat.div_add_mod q m
    have h2 : q % m < m := Nat.mod_lt _ hm
    rw [mul_comm] at h1
    generalize k * m = t at *
    omega
  let B : ZMod q → Prop := fun x => k * m ≤ x.val
  let E : aux_sym_1797 → ZMod m := fun o => if B (X o j) then Z o else ρ (aux_sym_9833.Field.aux_sym_1850 b (X o))
  have h_step_21567 : (Finset.univ.filter B).card = q - k * m := by
    rw [← Nat.card_Ico (k * m) q]
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hx
      exact Finset.mem_Ico.2 ⟨hx, ZMod.val_lt x⟩
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      rw [Finset.mem_Ico] at hn
      refine ⟨(n : ZMod q), ?_, ZMod.val_cast_of_lt hn.2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, ZMod.val_cast_of_lt hn.2]
      exact hn.1
  have h_step_40890 : ∀ c : ZMod m, (Finset.univ.filter fun x : ZMod q => ¬ B x ∧ ((x.val : ZMod m) = c)).card = k := by
    intro c
    have hc : ((Finset.range (k * m)).filter fun n => n ≡ c.val [MOD m]).card = k := by
      have h0 := Nat.count_modEq_card (k * m) hm c.val
      rw [Nat.count_eq_card_filter_range] at h0
      rw [h0, Nat.mul_div_cancel _ hm, Nat.mul_mod_left]
      simp
    refine Eq.trans ?_ hc
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_le] at hx
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hx.1, ?_⟩
      exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (hx.2.trans (ZMod.natCast_zmod_val c).symm)
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      have hnq : n < q := lt_of_lt_of_le hn.1 aux_sym_9143
      refine ⟨(n : ZMod q), ?_, ZMod.val_cast_of_lt hnq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_le, ZMod.val_cast_of_lt hnq]
      exact ⟨hn.1, ((ZMod.natCast_eq_natCast_iff _ _ _).2 hn.2).trans (ZMod.natCast_zmod_val c)⟩
  have h_step_36702 : aux_sym_297 (fun o => B (X o j)) = ((q - k * m : ℕ) : ℝ) / q := by
    rw [aux_eq_lem_2616 hX (fun x => B (x j))]
    refine MeasurableMeasureNs30.zmod_eq_lem_48 j (fun t _ => B t) (q - k * m) (fun _ => ?_)
    rw [aux_sym_10343.aux_sym_297, ZMod.card]
    congr 2
    convert h_step_21567
  have h_step_54838 : ∀ c : ZMod m, aux_sym_297 (fun o => ¬ B (X o j) ∧ ρ (aux_sym_9833.Field.aux_sym_1850 b (X o)) = c) = (k : ℝ) / q := by
    intro c
    have h_step_55675 : (fun o => ¬ B (X o j) ∧ ρ (aux_sym_9833.Field.aux_sym_1850 b (X o)) = c) =
        fun o => (fun x : aux_sym_8728 w.D q => ¬ B (x j) ∧ ((x j).val : ZMod m) * u + g (fun i => x i) = c) (X o) := by
      funext o
      simp only [h_step_47105]
    rw [h_step_55675]
    refine (aux_eq_lem_2616 hX
      (fun x : aux_sym_8728 w.D q => ¬ B (x j) ∧ ((x j).val : ZMod m) * u + g (fun i => x i) = c)).trans ?_
    refine MeasurableMeasureNs30.zmod_eq_lem_48 j (fun t y => ¬ B t ∧ (t.val : ZMod m) * u + g y = c) k (fun y => ?_)
    have hiff : ∀ t : ZMod q, (¬ B t ∧ (t.val : ZMod m) * u + g y = c) ↔
        (¬ B t ∧ (t.val : ZMod m) = (c - g y) * ↑hu.unit⁻¹) := by
      intro t
      refine and_congr_right fun _ => ?_
      constructor
      · intro h
        rw [← h, add_sub_cancel_right, mul_assoc, IsUnit.mul_val_inv, mul_one]
      · intro h
        rw [h, mul_assoc, IsUnit.val_inv_mul, mul_one, sub_add_cancel]
    have hc := h_step_40890 ((c - g y) * ↑hu.unit⁻¹)
    rw [aux_sym_10343.aux_sym_297, ZMod.card]
    congr 2
    rw [← hc]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hiff t
  have hloc : Loc E := (hX.1.aux_sym_352 aux_sym_5944.1).aux_decl_1006 fun o o' h => by
    simp only [Prod.mk.injEq] at h
    simp only [E, h.1, h.2]
  refine ⟨E, ⟨hloc, fun c => ?_⟩, ?_⟩
  · have hsplit : {o | E o = c} =
        {o | B (X o j) ∧ Z o = c} ∪ {o | ¬ B (X o j) ∧ ρ (aux_sym_9833.Field.aux_sym_1850 b (X o)) = c} := by
      ext o
      simp only [E, Set.mem_setOf_eq, Set.mem_union]
      by_cases hb : B (X o j) <;> simp [hb]
    have hdisj : Disjoint {o | B (X o j) ∧ Z o = c} {o | ¬ B (X o j) ∧ ρ (aux_sym_9833.Field.aux_sym_1850 b (X o)) = c} := by
      rw [Set.disjoint_left]
      intro o h1 h2
      exact h2.1 h1.1
    have hmeas : MeasurableSet {o | ¬ B (X o j) ∧ ρ (aux_sym_9833.Field.aux_sym_1850 b (X o)) = c} :=
      measurable_lem_141 (hX.1.aux_decl_1006 (aux_lem_24822 X fun x => ¬ B (x j) ∧ ρ (aux_sym_9833.Field.aux_sym_1850 b x) = c))
    have hind := aux_eq_lem_14729 hXZ (fun x => B (x j)) (fun z => z = c)
    have hZc := aux_sym_5944.2 c
    calc aux_sym_297 (fun o => E o = c) = aux_sym_7730.real {o | E o = c} := rfl
      _ = aux_sym_7730.real {o | B (X o j) ∧ Z o = c} + aux_sym_7730.real {o | ¬ B (X o j) ∧ ρ (aux_sym_9833.Field.aux_sym_1850 b (X o)) = c} := by
        rw [hsplit, measureReal_union hdisj hmeas]
      _ = aux_sym_297 (fun o => B (X o j)) * aux_sym_297 (fun o => Z o = c) +
          aux_sym_297 (fun o => ¬ B (X o j) ∧ ρ (aux_sym_9833.Field.aux_sym_1850 b (X o)) = c) := by
        rw [← hind]; rfl
      _ = 1 / Fintype.card (ZMod m) := by
        rw [h_step_36702, hZc, h_step_54838 c, ZMod.card, Nat.cast_sub aux_sym_9143, Nat.cast_mul]
        have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp
        ring
  · have hsub : {o | E o ≠ w.aux_sym_3555 P n (aux_sym_9833.Field.aux_sym_1850 b (X o))} ⊆ {o | B (X o j)} := by
      intro o ho
      by_contra hb
      apply ho
      have hb' : ¬ B (X o j) := hb
      simp only [E, if_neg hb', hrd]
    calc aux_sym_297 (fun o => E o ≠ w.aux_sym_3555 P n (aux_sym_9833.Field.aux_sym_1850 b (X o))) = aux_sym_7730.real {o | E o ≠ w.aux_sym_3555 P n (aux_sym_9833.Field.aux_sym_1850 b (X o))} := rfl
      _ ≤ aux_sym_7730.real {o | B (X o j)} := measureReal_mono hsub
      _ = ((q - k * m : ℕ) : ℝ) / q := h_step_36702
      _ ≤ (m : ℝ) / q := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
        exact_mod_cast hrm.le

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
