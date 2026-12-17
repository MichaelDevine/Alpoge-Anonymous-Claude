module
public import Proofs.Measure.MeasurableMeasureZmod59
public import Proofs.Measure.MeasurableMeasureFinsetLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem zmod_finset_le_lem_16 {q m : ℕ} [NeZero q] [NeZero m] (c : ZMod m) :
    (Finset.univ.filter fun u : ZMod q => ((u.val : ℤ) : ZMod m) = c).card ≤ q / m + 1 := by
  classical
  have hinj : Set.InjOn (fun u : ZMod q => u.val / m)
      ↑(Finset.univ.filter fun u : ZMod q => ((u.val : ℤ) : ZMod m) = c) := by
    intro u hu u' hu' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hu'
    push_cast at hu hu'
    have hm : u.val % m = u'.val % m := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hu.trans hu'.symm)
    apply ZMod.val_injective
    simp only at h
    rw [← Nat.div_add_mod u.val m, ← Nat.div_add_mod u'.val m, hm, h]
  calc _ ≤ (Finset.range (q / m + 1)).card := by
        refine Finset.card_le_card_of_injOn _ ?_ hinj
        intro u _
        simp only [Finset.coe_range, Set.mem_Iio]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (ZMod.val_lt u).le)
    _ = q / m + 1 := Finset.card_range _

theorem zmod_le_lem_35 {q m : ℕ} [NeZero q] [NeZero m] (g : ZMod m → ℝ) (h0 : ∀ c, 0 ≤ g c)
    (h1 : ∀ c, g c ≤ 1) : (𝔼 u : ZMod q, g ((u.val : ℤ) : ZMod m)) ≤ (𝔼 c : ZMod m, g c) + (m : ℝ) / q := by
  classical
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.card_univ, ZMod.card,
    ZMod.card]
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have h_step_23817 : ∑ u : ZMod q, g ((u.val : ℤ) : ZMod m) = ∑ c : ZMod m,
      ((Finset.univ.filter fun u : ZMod q => ((u.val : ℤ) : ZMod m) = c).card : ℝ) * g c := by
    rw [← Finset.sum_fiberwise Finset.univ (fun u : ZMod q => ((u.val : ℤ) : ZMod m))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.1 hu).2]), Finset.sum_const, nsmul_eq_mul]
  have hbound : ∀ c : ZMod m,
      ((Finset.univ.filter fun u : ZMod q => ((u.val : ℤ) : ZMod m) = c).card : ℝ) ≤ (q : ℝ) / m + 1 := by
    intro c
    have h := zmod_finset_le_lem_16 (q := q) (m := m) c
    have h2 : ((q / m : ℕ) : ℝ) ≤ (q : ℝ) / m := Nat.cast_div_le
    calc _ ≤ ((q / m + 1 : ℕ) : ℝ) := by exact_mod_cast h
      _ ≤ _ := by push_cast; linarith
  have hsum : ∑ c : ZMod m, ((Finset.univ.filter fun u : ZMod q => ((u.val : ℤ) : ZMod m) = c).card : ℝ) * g c
      ≤ ((q : ℝ) / m + 1) * ∑ c : ZMod m, g c := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hbound c) (h0 c)
  have hg : ∑ c : ZMod m, g c ≤ m := by
    calc _ ≤ ∑ _c : ZMod m, (1 : ℝ) := Finset.sum_le_sum fun c _ => h1 c
      _ = m := by simp [ZMod.card]
  have hg0 : 0 ≤ ∑ c : ZMod m, g c := Finset.sum_nonneg fun c _ => h0 c
  rw [h_step_23817, div_le_iff₀ hq,
    show ((∑ c : ZMod m, g c) / m + (m : ℝ) / q) * q = (q : ℝ) / m * ∑ c : ZMod m, g c + m by field_simp]
  nlinarith

theorem aux_lem_16378 {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m] {Z : aux_sym_1797 → ZMod q} {U : aux_sym_1797 → ZMod q'}
    (h : AuxNs2909 (aux_sym_352 Z U)) : ∃ E : aux_sym_1797 → ZMod m, AuxNs2068 ((m : ℝ) / q') E (aux_sym_1850 U) ∧ Indep E Z := by
  obtain ⟨aux_sym_5944, hU, hZU⟩ := aux_sym_3104.1 h
  have hV : Loc (aux_sym_4713 m (aux_sym_1850 U)) := by
    have := AuxNs325.aux_sym_9630 hU.1 (AuxNs325.aux_lem_10750 ()) (fun u (_ : Unit) => ((u.val : ℤ) : ZMod m))
    exact this
  obtain ⟨E, hE, h_step_26938, hpr⟩ := AuxNs325.aux_lem_21860 (Γ := ZMod m) aux_sym_5944.1 hV (τ := (m : ℝ) / q') (by
    intro A
    have e1 : aux_sym_297 (fun ω => (Z ω, aux_sym_4713 m (aux_sym_1850 U) ω) ∈ A) =
        𝔼 u : ZMod q', aux_sym_297 (fun ω => (Z ω, ((u.val : ℤ) : ZMod m)) ∈ A) :=
      AuxNs325.aux_eq_lem_14091 hU hZU.symm (fun z u => (z, ((u.val : ℤ) : ZMod m)) ∈ A)
    rw [e1]
    exact zmod_le_lem_35 (fun c => aux_sym_297 fun ω => (Z ω, c) ∈ A) (fun c => AuxNs325.aux_sym_9130 _) (fun c => AuxNs325.aux_sym_607 _))
  exact ⟨E, ⟨hE, hpr⟩, h_step_26938⟩

end aux_sym_9833
