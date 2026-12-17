import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation8

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.E

namespace AuxNs5968

open Polynomial aux_sym_8266.G

section auxDef_1317

variable {κ K : Type} [Field κ] [Field K] [Algebra κ K] {s : K}
  {v : AddValuation K (WithTop ℤ)} {π : K}

theorem alg_hom_le_lem_3 (aux_sym_6589 : algHomDef_258 (κ := κ) s v π) (c : κ) :
    0 ≤ v (algebraMap κ K c) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [aux_sym_6589.1 c hc]

theorem aux_sym_9730 (aux_sym_6589 : algHomDef_258 (κ := κ) s v π) (f : κ[X]) :
    0 ≤ v (aeval s f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) (v.map_add _ _)
  | monomial n c =>
    rw [aeval_monomial, v.map_mul, v.map_pow]
    exact add_nonneg (alg_hom_le_lem_3 aux_sym_6589 c) (nsmul_nonneg aux_sym_6589.2.1 n)

theorem aux_lem_25461 (aux_sym_6589 : algHomDef_258 (κ := κ) s v π) (u : κ[X]) (hu : IsUnit u) :
    v (aeval s u) = 0 := by
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hu
  rw [aeval_C]
  exact aux_sym_6589.1 r hr.ne_zero

theorem aeval_ne_zero_lem_12 (hs : Transcendental κ s) {f : κ[X]} (hf : f ≠ 0) :
    aeval s f ≠ 0 := fun h => hs ⟨f, hf, h⟩

theorem aux_sym_7383 (aux_sym_6589 : algHomDef_258 (κ := κ) s v π) {p q : κ[X]} (hp : Irreducible p)
    (hq : Irreducible q) (hpos : 0 < v (aeval s p)) :
    v (aeval s q) = 0 ∨ v (aeval s q) = v (aeval s p) := by
  by_cases hd : p ∣ q
  · obtain ⟨c, rfl⟩ := hd
    have hc : IsUnit c := (hq.isUnit_or_isUnit rfl).resolve_left hp.not_isUnit
    right
    rw [map_mul, v.map_mul, aux_lem_25461 aux_sym_6589 c hc, add_zero]
  · left
    have hcop : IsCoprime p q := (Irreducible.coprime_iff_not_dvd hp).mpr hd
    obtain ⟨a, b, hab⟩ := hcop
    refine le_antisymm ?_ (aux_sym_9730 aux_sym_6589 q)
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have h1 : v (aeval s (a * p + b * q)) = 0 := by rw [hab, map_one, v.map_one]
    have h2 : 0 < v (aeval s (a * p + b * q)) := by
      rw [map_add, map_mul, map_mul]
      refine lt_of_lt_of_le (lt_min ?_ ?_) (v.map_add _ _)
      · rw [v.map_mul]; exact lt_of_lt_of_le hpos (le_add_of_nonneg_left (aux_sym_9730 aux_sym_6589 a))
      · rw [v.map_mul]; exact lt_of_lt_of_le hlt (le_add_of_nonneg_left (aux_sym_9730 aux_sym_6589 b))
    rw [h1] at h2
    exact lt_irrefl _ h2

theorem aeval_eq_lem_91 (aux_sym_6589 : algHomDef_258 (κ := κ) s v π) {p : κ[X]}
    (hp : Irreducible p) (e : ℕ) (he : v (aeval s p) = ((e : ℤ) : WithTop ℤ)) (hpos : 0 < e)
    (f : κ[X]) (hf : f ≠ 0) :
    ∃ n : ℕ, v (aeval s f) = (((n : ℤ) * e : ℤ) : WithTop ℤ) := by
  have h_step_47541 : 0 < v (aeval s p) := by rw [he]; exact_mod_cast hpos
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hf
  | unit u hu => exact ⟨0, by rw [aux_lem_25461 aux_sym_6589 u hu]; simp⟩
  | mul a i ha hi ih =>
    obtain ⟨n, hn⟩ := ih ha
    rcases aux_sym_7383 aux_sym_6589 hp hi h_step_47541 with h | h
    · exact ⟨n, by rw [map_mul, v.map_mul, h, zero_add, hn]⟩
    · refine ⟨n + 1, ?_⟩
      rw [map_mul, v.map_mul, h, hn, he, ← WithTop.coe_add]
      congr 1
      push_cast
      ring

theorem eq_of_intermediate_field_aeval_lem (aux_sym_6589 : algHomDef_258 (κ := κ) s v π) {p : κ[X]}
    (hp : Irreducible p) (e : ℕ) (he : v (aeval s p) = ((e : ℤ) : WithTop ℤ))
    (hpos : 0 < e) (c : IntermediateField.adjoin κ {s}) (hc : c ≠ 0) :
    ∃ t : ℤ, v (c : K) = ((t * e : ℤ) : WithTop ℤ) := by
  obtain ⟨f, g, hfg⟩ := (IntermediateField.mem_adjoin_simple_iff (F := κ) (c : K)).mp c.2
  have hc' : (c : K) ≠ 0 := by exact_mod_cast hc
  have hg : aeval s g ≠ 0 := by intro h; rw [h, div_zero] at hfg; exact hc' hfg
  have hf : aeval s f ≠ 0 := by intro h; rw [h, zero_div] at hfg; exact hc' hfg
  have hg0 : g ≠ 0 := by rintro rfl; exact hg (map_zero _)
  have aux_sym_706 : f ≠ 0 := by rintro rfl; exact hf (map_zero _)
  obtain ⟨aux_sym_1319, aux_sym_6672⟩ := aeval_eq_lem_91 aux_sym_6589 hp e he hpos f aux_sym_706
  obtain ⟨aux_sym_6568, hng⟩ := aeval_eq_lem_91 aux_sym_6589 hp e he hpos g hg0
  have hmul : (c : K) * aeval s g = aeval s f := by rw [hfg, div_mul_cancel₀ _ hg]
  obtain ⟨t0, aux_sym_9449⟩ := WithTop.ne_top_iff_exists.mp (fun h => hc' ((v.top_iff).mp h))
  have h3 := congrArg v hmul
  rw [v.map_mul, aux_sym_6672, hng, ← aux_sym_9449, ← WithTop.coe_add, WithTop.coe_inj] at h3
  exact ⟨(aux_sym_1319 : ℤ) - aux_sym_6568, by rw [← aux_sym_9449]; congr 1; linarith⟩

theorem aux_lem_998 (aux_sym_6589 : algHomDef_258 (κ := κ) s v π) {p : κ[X]}
    (hp : Irreducible p) (e : ℕ) (he : v (aeval s p) = ((e : ℤ) : WithTop ℤ)) (hpos : 0 < e) :
    LinearIndependent (IntermediateField.adjoin κ {s}) (fun i : Fin e => π ^ (i : ℕ)) := by
  classical
  rw [linearIndependent_iff']
  intro S g hsum i hi
  by_contra hgi
  set T := S.filter (fun j => g j ≠ 0) with hT
  have h_step_9666 : T.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  have aux_sym_1515 : ∀ j ∈ T, ∃ t : ℤ, v (g j • π ^ (j : ℕ)) = ((t * e + (j : ℕ) : ℤ) : WithTop ℤ) := by
    intro j hj
    obtain ⟨t, ht⟩ := eq_of_intermediate_field_aeval_lem aux_sym_6589 hp e he hpos (g j) (Finset.mem_filter.mp hj).2
    refine ⟨t, ?_⟩
    rw [Algebra.smul_def, v.map_mul, v.map_pow, aux_sym_6589.2.2, IntermediateField.algebraMap_apply, ht,
      ← WithTop.coe_one, ← WithTop.coe_nsmul, ← WithTop.coe_add, nsmul_one]
  obtain ⟨i0, h_step_46291, aux_sym_2099⟩ := T.exists_min_image (fun j => v (g j • π ^ (j : ℕ))) h_step_9666
  obtain ⟨t0, aux_sym_9449⟩ := aux_sym_1515 i0 h_step_46291
  have hlt : ∀ j ∈ T.erase i0, v (g i0 • π ^ (i0 : ℕ)) < v (g j • π ^ (j : ℕ)) := by
    intro j hj
    obtain ⟨hji, h_step_23378⟩ := Finset.mem_erase.mp hj
    refine lt_of_le_of_ne (aux_sym_2099 j h_step_23378) ?_
    intro heq
    obtain ⟨aux_sym_2646, aux_sym_3332⟩ := aux_sym_1515 j h_step_23378
    rw [aux_sym_9449, aux_sym_3332, WithTop.coe_inj] at heq
    apply hji
    apply Fin.ext
    have hm1 : (t0 * e + ((i0 : ℕ) : ℤ)) % (e : ℤ) = (i0 : ℕ) := by
      rw [add_comm, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i0.2)
    have aux_sym_3668 : (aux_sym_2646 * e + ((j : ℕ) : ℤ)) % (e : ℤ) = (j : ℕ) := by
      rw [add_comm, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.2)
    rw [heq, aux_sym_3668] at hm1
    exact_mod_cast hm1
  have h_step_33816 : ∑ j ∈ T, g j • π ^ (j : ℕ) = 0 := by
    rw [hT, Finset.sum_filter_of_ne]
    · exact hsum
    · intro x _ hx h0; rw [h0, zero_smul] at hx; exact hx rfl
  rw [← Finset.add_sum_erase T _ h_step_46291] at h_step_33816
  have htop : v (g i0 • π ^ (i0 : ℕ)) ≠ ⊤ := by rw [aux_sym_9449]; exact WithTop.coe_ne_top
  have h_step_12352 := v.map_lt_sum htop hlt
  have := v.map_add_eq_of_lt_left h_step_12352
  rw [h_step_33816, v.map_zero] at this
  exact htop this.symm

end auxDef_1317

end AuxNs5968

open Polynomial in
theorem aux_lem_5163 : intermediateFieldPolyFinrankDef := by
  intro κ K _ _ _ _ s hs hfin v π aux_sym_6589 p hp hpos
  have aux_sym_8036 : aeval s p ≠ 0 := AuxNs5968.aeval_ne_zero_lem_12 hs hp.ne_zero
  obtain ⟨E, hE⟩ := WithTop.ne_top_iff_exists.mp (fun h => aux_sym_8036 ((v.top_iff).mp h))
  have hEpos : 0 < E := by rw [← hE] at hpos; exact_mod_cast hpos
  lift E to ℕ using hEpos.le with e
  have hli := AuxNs5968.aux_lem_998 aux_sym_6589 hp e hE.symm (by exact_mod_cast hEpos)
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  rw [← hE]
  exact_mod_cast this


namespace AuxNs5968

open Polynomial aux_sym_8266.G

theorem intermediate_field_poly_le_lem {κ K : Type} [Field κ] [CharZero κ] [Field K] [Algebra κ K] {s : K}
    (hs : Transcendental κ s) [FiniteDimensional (IntermediateField.adjoin κ {s}) K]
    {v : AddValuation K (WithTop ℤ)} {π : K}
    (aux_sym_6589 : algHomDef_258 (κ := κ) s v π) (f : κ[X]) (hf : f ≠ 0) :
    v (aeval s f) ≤
      (((f.natDegree * Module.finrank (IntermediateField.adjoin κ {s}) K : ℕ) : ℤ) : WithTop ℤ) := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hf
  | unit u hu => rw [aux_lem_25461 aux_sym_6589 u hu]; exact_mod_cast (Nat.zero_le _)
  | mul a i ha hi ih =>
    have hq : v (aeval s i) ≤
        ((Module.finrank (IntermediateField.adjoin κ {s}) K : ℤ) : WithTop ℤ) := by
      rcases (aux_sym_9730 aux_sym_6589 i).lt_or_eq with h | h
      · exact aux_lem_5163 κ K s hs inferInstance v π aux_sym_6589 i hi h
      · rw [← h]; exact_mod_cast (Nat.zero_le _)
    have hdi : 1 ≤ i.natDegree :=
      Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hi)
    rw [map_mul, v.map_mul, natDegree_mul hi.ne_zero ha]
    refine le_trans (add_le_add hq (ih ha)) ?_
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    push_cast
    nlinarith

end AuxNs5968

end aux_sym_8266.E
