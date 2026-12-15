module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154AbsLePred88

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial

namespace CombinatoricsGraphNs198

theorem combinatorics_graph_iff_lem_486 (f : ℤ[X]) (n x : ℕ) :
    (n : ℤ) ∣ f.eval (x : ℤ) ↔ (n : ℤ) ∣ f.eval ((x % n : ℕ) : ℤ) := by
  have hsub : (n : ℤ) ∣ f.eval (x : ℤ) - f.eval ((x % n : ℕ) : ℤ) := by
    refine dvd_trans ?_ (Polynomial.sub_dvd_eval_sub _ _ f)
    refine ⟨((x / n : ℕ) : ℤ), ?_⟩
    have h : ((x % n : ℕ) : ℤ) + (n : ℤ) * ((x / n : ℕ) : ℤ) = (x : ℤ) := by
      exact_mod_cast Nat.mod_add_div x n
    linarith
  constructor
  · intro hx
    simpa using dvd_sub hx hsub
  · intro hr
    simpa using dvd_add hsub hr

theorem combinatorics_graph_iff_of_coprime_lem {a b : ℕ} (h : a.Coprime b) (z : ℤ) :
    ((a * b : ℕ) : ℤ) ∣ z ↔ (a : ℤ) ∣ z ∧ (b : ℤ) ∣ z := by
  push_cast
  refine ⟨fun hz => ⟨dvd_trans (dvd_mul_right _ _) hz, dvd_trans (dvd_mul_left _ _) hz⟩, fun hz => ?_⟩
  exact (Nat.isCoprime_iff_coprime.mpr h).mul_dvd hz.1 hz.2

end CombinatoricsGraphNs198

open CombinatoricsGraphNs198 in
theorem card_eq_lem_320 : CombinatoricsGraphNs198 := by
  intro f a b h
  unfold abelianHeightsDef_528
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun x => (x % a, x % b))
    (fun p => (Nat.chineseRemainder h p.1 p.2 : ℕ)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    obtain ⟨h_val_lt_hyp_24, hdvd⟩ := hx
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at h_val_lt_hyp_24)
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at h_val_lt_hyp_24)
    rw [combinatorics_graph_iff_of_coprime_lem h] at hdvd
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨⟨Nat.mod_lt _ ha, (combinatorics_graph_iff_lem_486 f a x).mp hdvd.1⟩,
      ⟨Nat.mod_lt _ hb, (combinatorics_graph_iff_lem_486 f b x).mp hdvd.2⟩⟩
  · intro p hp
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod,
      Set.mem_ofPred_eq] at hp
    obtain ⟨⟨h_lt_hyp_548, h1⟩, ⟨h_step_hyp_44336, h2⟩⟩ := hp
    have ha : a ≠ 0 := by rintro rfl; simp at h_lt_hyp_548
    have hb : b ≠ 0 := by rintro rfl; simp at h_step_hyp_44336
    have hc := (Nat.chineseRemainder h p.1 p.2).2
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨Nat.chineseRemainder_lt_mul h p.1 p.2 ha hb, ?_⟩
    rw [combinatorics_graph_iff_of_coprime_lem h, combinatorics_graph_iff_lem_486 f a, combinatorics_graph_iff_lem_486 f b, hc.1, hc.2,
      Nat.mod_eq_of_lt h_lt_hyp_548, Nat.mod_eq_of_lt h_step_hyp_44336]
    exact ⟨h1, h2⟩
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    have hc := (Nat.chineseRemainder h (x % a) (x % b)).2
    have absDef_164 : (Nat.chineseRemainder h (x % a) (x % b) : ℕ) ≡ x [MOD a * b] :=
      (Nat.modEq_and_modEq_iff_modEq_mul h).mp
        ⟨hc.1.trans (Nat.mod_modEq x a), hc.2.trans (Nat.mod_modEq x b)⟩
    have ha : a ≠ 0 := by rintro rfl; simp at hx
    have hb : b ≠ 0 := by rintro rfl; simp at hx
    exact absDef_164.eq_of_lt_of_lt (Nat.chineseRemainder_lt_mul h _ _ ha hb) hx.1
  · intro p hp
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod,
      Set.mem_ofPred_eq] at hp
    have hc := (Nat.chineseRemainder h p.1 p.2).2
    ext
    · exact Eq.trans hc.1 (Nat.mod_eq_of_lt hp.1.1)
    · exact Eq.trans hc.2 (Nat.mod_eq_of_lt hp.2.1)

end Arithmetic2.LinearRecurrenceNs154
