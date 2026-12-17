module
public import Proofs.Polynomial.PolyPrimeCoprime2
public import Proofs.Polynomial.PolyCoprimeFinsetIff

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial

namespace AuxNs512

theorem coprime_iff_lem (x n : ℕ) : (x % n).Coprime n ↔ x.Coprime n := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm]

theorem finset_card_mem_of_coprime_lem {a b : ℕ} (h : a.Coprime b) (P R : ℕ → Prop) [DecidablePred P] [DecidablePred R]
    (hP : ∀ x, P x ↔ P (x % a)) (hR : ∀ x, R x ↔ R (x % b)) :
    {x ∈ Finset.range (a * b) | P x ∧ R x}.card =
      {x ∈ Finset.range a | P x}.card * {x ∈ Finset.range b | R x}.card := by
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun x => (x % a, x % b))
    (fun p => (Nat.chineseRemainder h p.1 p.2 : ℕ)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    obtain ⟨h_step_39617, hPx, h_step_33415⟩ := hx
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at h_step_39617)
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at h_step_39617)
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨⟨Nat.mod_lt _ ha, (hP x).mp hPx⟩, ⟨Nat.mod_lt _ hb, (hR x).mp h_step_33415⟩⟩
  · intro p hp
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod,
      Set.mem_ofPred_eq] at hp
    obtain ⟨⟨h_step_14482, h1⟩, ⟨h_step_39173, h2⟩⟩ := hp
    have ha : a ≠ 0 := by rintro rfl; simp at h_step_14482
    have hb : b ≠ 0 := by rintro rfl; simp at h_step_39173
    have hc := (Nat.chineseRemainder h p.1 p.2).2
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨Nat.chineseRemainder_lt_mul h p.1 p.2 ha hb, (hP _).mpr ?_, (hR _).mpr ?_⟩
    · rw [hc.1, Nat.mod_eq_of_lt h_step_14482]
      exact h1
    · rw [hc.2, Nat.mod_eq_of_lt h_step_39173]
      exact h2
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    have hc := (Nat.chineseRemainder h (x % a) (x % b)).2
    have aux_sym_3024 : (Nat.chineseRemainder h (x % a) (x % b) : ℕ) ≡ x [MOD a * b] :=
      (Nat.modEq_and_modEq_iff_modEq_mul h).mp
        ⟨hc.1.trans (Nat.mod_modEq x a), hc.2.trans (Nat.mod_modEq x b)⟩
    have ha : a ≠ 0 := by rintro rfl; simp at hx
    have hb : b ≠ 0 := by rintro rfl; simp at hx
    exact aux_sym_3024.eq_of_lt_of_lt (Nat.chineseRemainder_lt_mul h _ _ ha hb) hx.1
  · intro p hp
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod,
      Set.mem_ofPred_eq] at hp
    have hc := (Nat.chineseRemainder h p.1 p.2).2
    ext
    · exact Eq.trans hc.1 (Nat.mod_eq_of_lt hp.1.1)
    · exact Eq.trans hc.2 (Nat.mod_eq_of_lt hp.2.1)

theorem eval_iff_of_poly_lem_8 (f : ℤ[X]) {n m : ℕ} (hnm : n ^ 2 ∣ m) (x : ℕ) :
    (n : ℤ) ^ 2 ∣ f.eval (x : ℤ) ↔ (n : ℤ) ^ 2 ∣ f.eval ((x % m : ℕ) : ℤ) := by
  have key := AuxNs1475.eval_iff_of_poly_lem_7 f (n ^ 2)
  have hcast : ((n ^ 2 : ℕ) : ℤ) = (n : ℤ) ^ 2 := by push_cast; rfl
  rw [← hcast, key x, key (x % m), Nat.mod_mod_of_dvd x hnm]

theorem eq_of_prime_lem_2 {z : ℕ} (hp : (z + 1).Prime) : primorial (z + 1) = primorial z * (z + 1) := by
  unfold primorial
  rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_left hp,
    Finset.prod_insert (by simp), mul_comm]

theorem eq_of_prime_lem_39 {z : ℕ} (hp : ¬ (z + 1).Prime) : primorial (z + 1) = primorial z := by
  unfold primorial
  rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_right hp]

theorem eq_of_prime_lem_110 {z : ℕ} (hp : (z + 1).Prime) : auxDef_13184 (z + 1) = auxDef_13184 z * (z + 1) ^ 2 := by
  unfold auxDef_13184
  rw [eq_of_prime_lem_2 hp, mul_pow]

theorem coprime_of_prime_lem_4 {z : ℕ} (hp : (z + 1).Prime) : (auxDef_13184 z).Coprime ((z + 1) ^ 2) := by
  unfold auxDef_13184
  refine Nat.Coprime.pow _ _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr ?_).symm
  rw [hp.dvd_primorial_iff]
  omega

theorem card_eq_of_poly_prime_lem (f : ℤ[X]) {z : ℕ} (hp : (z + 1).Prime) :
    (aux_decl_59 f (z + 1)).card = (aux_decl_59 f z).card * aux_sym_7284 f (z + 1) := by
  have hcop := coprime_of_prime_lem_4 hp
  set l := z + 1 with hl
  unfold aux_decl_59 aux_sym_7284
  rw [eq_of_prime_lem_110 hp, ← finset_card_mem_of_coprime_lem hcop
    (fun x => x.Coprime (auxDef_13184 z) ∧
      ∀ l' ∈ Finset.range (z + 1), l'.Prime → ¬ (l' : ℤ) ^ 2 ∣ f.eval ((x : ℕ) : ℤ))
    (fun x => x.Coprime l ∧ ¬ (l : ℤ) ^ 2 ∣ f.eval ((x : ℕ) : ℤ))]
  · refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    rw [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff two_pos, hl, Finset.range_add_one (n := z + 1),
      Finset.forall_mem_insert]
    constructor
    · rintro ⟨⟨hQx, h_step_13788⟩, hlast, h_step_12352⟩
      exact ⟨⟨hQx, h_step_12352⟩, h_step_13788, hlast hp⟩
    · rintro ⟨⟨hQx, h_step_12352⟩, h_step_13788, hlast⟩
      exact ⟨⟨hQx, h_step_13788⟩, fun _ => hlast, h_step_12352⟩
  · intro x
    refine and_congr (coprime_iff_lem x _).symm (forall₂_congr fun l' hl' => imp_congr_right fun h_step_40723 => ?_)
    refine not_congr (eval_iff_of_poly_lem_8 f ?_ x)
    unfold auxDef_13184
    refine pow_dvd_pow_of_dvd ((h_step_40723.dvd_primorial_iff).mpr ?_) 2
    simpa [Nat.lt_succ_iff] using hl'
  · intro x
    refine and_congr ?_ (not_congr (eval_iff_of_poly_lem_8 f dvd_rfl x))
    rw [← Nat.coprime_pow_right_iff two_pos x l, ← Nat.coprime_pow_right_iff two_pos (x % l ^ 2) l,
      coprime_iff_lem]

theorem eq_of_poly_prime_lem_2 (f : ℤ[X]) {z : ℕ} (hp : ¬ (z + 1).Prime) :
    aux_decl_59 f (z + 1) = aux_decl_59 f z := by
  unfold aux_decl_59
  rw [auxDef_13184, eq_of_prime_lem_39 hp, ← auxDef_13184]
  refine Finset.filter_congr fun x _ => and_congr_right fun _ => ?_
  rw [Finset.range_add_one (n := z + 1), Finset.forall_mem_insert]
  exact ⟨fun h => h.2, fun h => ⟨fun h' => absurd h' hp, h⟩⟩

end AuxNs512

open AuxNs512 in
theorem aux_lem_19721 : AuxNs512 := by
  intro f z
  induction z with
  | zero =>
    have hadm : aux_decl_59 f 0 = {0} := by
      ext x
      simp [aux_decl_59, auxDef_13184, primorial_zero, Nat.not_prime_zero]
    simp [polyCardDef, hadm, auxDef_13184, primorial_zero, Finset.filter_singleton, Nat.not_prime_zero]
  | succ z ih =>
    by_cases hp : (z + 1).Prime
    · rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_left hp, Finset.prod_insert (by simp), ← ih]
      unfold polyCardDef
      rw [card_eq_of_poly_prime_lem f hp, eq_of_prime_lem_110 hp, Nat.totient_mul (coprime_of_prime_lem_4 hp)]
      push_cast
      rw [mul_div_mul_comm, mul_comm]
    · rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_right hp, ← ih]
      unfold polyCardDef
      rw [eq_of_poly_prime_lem_2 f hp, auxDef_13184, eq_of_prime_lem_39 hp, ← auxDef_13184]

end aux_sym_5167.AuxNs6011
