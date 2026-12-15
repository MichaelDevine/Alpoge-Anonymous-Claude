import Mathlib
import Proofs.PolynomialRings.EPolynomialRingsLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.E

namespace ArtinGaloisNs2746

open Polynomial AbelianHeightsNs446.G

section IsArtinGaloisEqPred166

variable {κ K : Type} [Field κ] [Field K] [Algebra κ K] {s : K}
  {v : AddValuation K (WithTop ℤ)} {π : K}

theorem artin_galois_le_lem_208 (core_arithmetic_eq_lem_15176 : IsWittSubspacePropPred56 (κ := κ) s v π) (c : κ) :
    0 ≤ v (algebraMap κ K c) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [core_arithmetic_eq_lem_15176.1 c hc]

theorem polynomial_rings_le_lem_1720 (core_arithmetic_eq_lem_15176 : IsWittSubspacePropPred56 (κ := κ) s v π) (f : κ[X]) :
    0 ≤ v (aeval s f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) (v.map_add _ _)
  | monomial n c =>
    rw [aeval_monomial, v.map_mul, v.map_pow]
    exact add_nonneg (artin_galois_le_lem_208 core_arithmetic_eq_lem_15176 c) (nsmul_nonneg core_arithmetic_eq_lem_15176.2.1 n)

theorem artin_galois_eq_zero_lem_766 (core_arithmetic_eq_lem_15176 : IsWittSubspacePropPred56 (κ := κ) s v π) (u : κ[X]) (hu : IsUnit u) :
    v (aeval s u) = 0 := by
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hu
  rw [aeval_C]
  exact core_arithmetic_eq_lem_15176.1 r hr.ne_zero

theorem artin_galois_ne_zero_lem_344 (hs : Transcendental κ s) {f : κ[X]} (hf : f ≠ 0) :
    aeval s f ≠ 0 := fun h => hs ⟨f, hf, h⟩

theorem artin_galois_eq_zero_of_irred_lem (core_arithmetic_eq_lem_15176 : IsWittSubspacePropPred56 (κ := κ) s v π) {p q : κ[X]} (hp : Irreducible p)
    (hq : Irreducible q) (hpos : 0 < v (aeval s p)) :
    v (aeval s q) = 0 ∨ v (aeval s q) = v (aeval s p) := by
  by_cases hd : p ∣ q
  · obtain ⟨c, rfl⟩ := hd
    have hc : IsUnit c := (hq.isUnit_or_isUnit rfl).resolve_left hp.not_isUnit
    right
    rw [map_mul, v.map_mul, artin_galois_eq_zero_lem_766 core_arithmetic_eq_lem_15176 c hc, add_zero]
  · left
    have hcop : IsCoprime p q := (Irreducible.coprime_iff_not_dvd hp).mpr hd
    obtain ⟨a, b, hab⟩ := hcop
    refine le_antisymm ?_ (polynomial_rings_le_lem_1720 core_arithmetic_eq_lem_15176 q)
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have h1 : v (aeval s (a * p + b * q)) = 0 := by rw [hab, map_one, v.map_one]
    have h2 : 0 < v (aeval s (a * p + b * q)) := by
      rw [map_add, map_mul, map_mul]
      refine lt_of_lt_of_le (lt_min ?_ ?_) (v.map_add _ _)
      · rw [v.map_mul]; exact lt_of_lt_of_le hpos (le_add_of_nonneg_left (polynomial_rings_le_lem_1720 core_arithmetic_eq_lem_15176 a))
      · rw [v.map_mul]; exact lt_of_lt_of_le hlt (le_add_of_nonneg_left (polynomial_rings_le_lem_1720 core_arithmetic_eq_lem_15176 b))
    rw [h1] at h2
    exact lt_irrefl _ h2

theorem artin_galois_eq_of_irred_lem_2 (core_arithmetic_eq_lem_15176 : IsWittSubspacePropPred56 (κ := κ) s v π) {p : κ[X]}
    (hp : Irreducible p) (e : ℕ) (he : v (aeval s p) = ((e : ℤ) : WithTop ℤ)) (hpos : 0 < e)
    (f : κ[X]) (hf : f ≠ 0) :
    ∃ n : ℕ, v (aeval s f) = (((n : ℤ) * e : ℤ) : WithTop ℤ) := by
  have h_lt_hyp_1972 : 0 < v (aeval s p) := by rw [he]; exact_mod_cast hpos
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hf
  | unit u hu => exact ⟨0, by rw [artin_galois_eq_zero_lem_766 core_arithmetic_eq_lem_15176 u hu]; simp⟩
  | mul a i ha hi ih =>
    obtain ⟨n, hn⟩ := ih ha
    rcases artin_galois_eq_zero_of_irred_lem core_arithmetic_eq_lem_15176 hp hi h_lt_hyp_1972 with h | h
    · exact ⟨n, by rw [map_mul, v.map_mul, h, zero_add, hn]⟩
    · refine ⟨n + 1, ?_⟩
      rw [map_mul, v.map_mul, h, hn, he, ← WithTop.coe_add]
      congr 1
      push_cast
      ring

theorem artin_galois_eq_of_irred_lem (core_arithmetic_eq_lem_15176 : IsWittSubspacePropPred56 (κ := κ) s v π) {p : κ[X]}
    (hp : Irreducible p) (e : ℕ) (he : v (aeval s p) = ((e : ℤ) : WithTop ℤ))
    (hpos : 0 < e) (c : IntermediateField.adjoin κ {s}) (hc : c ≠ 0) :
    ∃ t : ℤ, v (c : K) = ((t * e : ℤ) : WithTop ℤ) := by
  obtain ⟨f, g, hfg⟩ := (IntermediateField.mem_adjoin_simple_iff (F := κ) (c : K)).mp c.2
  have hc' : (c : K) ≠ 0 := by exact_mod_cast hc
  have hg : aeval s g ≠ 0 := by intro h; rw [h, div_zero] at hfg; exact hc' hfg
  have hf : aeval s f ≠ 0 := by intro h; rw [h, zero_div] at hfg; exact hc' hfg
  have hg0 : g ≠ 0 := by rintro rfl; exact hg (map_zero _)
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by rintro rfl; exact hf (map_zero _)
  obtain ⟨sum_exists_of_lin_indep_lem, submodule_le_lem_172⟩ := artin_galois_eq_of_irred_lem_2 core_arithmetic_eq_lem_15176 hp e he hpos f core_arithmetic_eq_zero_lem_46
  obtain ⟨matrix_linear_eq_lem_8260, hng⟩ := artin_galois_eq_of_irred_lem_2 core_arithmetic_eq_lem_15176 hp e he hpos g hg0
  have hmul : (c : K) * aeval s g = aeval s f := by rw [hfg, div_mul_cancel₀ _ hg]
  obtain ⟨t0, matrix_linear_exists_lem_1318⟩ := WithTop.ne_top_iff_exists.mp (fun h => hc' ((v.top_iff).mp h))
  have h3 := congrArg v hmul
  rw [v.map_mul, submodule_le_lem_172, hng, ← matrix_linear_exists_lem_1318, ← WithTop.coe_add, WithTop.coe_inj] at h3
  exact ⟨(sum_exists_of_lin_indep_lem : ℤ) - matrix_linear_eq_lem_8260, by rw [← matrix_linear_exists_lem_1318]; congr 1; linarith⟩

theorem matrix_linear_eq_zero_of_nat_deg_sum_lem (core_arithmetic_eq_lem_15176 : IsWittSubspacePropPred56 (κ := κ) s v π) {p : κ[X]}
    (hp : Irreducible p) (e : ℕ) (he : v (aeval s p) = ((e : ℤ) : WithTop ℤ)) (hpos : 0 < e) :
    LinearIndependent (IntermediateField.adjoin κ {s}) (fun i : Fin e => π ^ (i : ℕ)) := by
  classical
  rw [linearIndependent_iff']
  intro S g hsum i hi
  by_contra hgi
  set T := S.filter (fun j => g j ≠ 0) with hT
  have h_ne_zero_hyp_318 : T.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  have zmodDef_48 : ∀ j ∈ T, ∃ t : ℤ, v (g j • π ^ (j : ℕ)) = ((t * e + (j : ℕ) : ℤ) : WithTop ℤ) := by
    intro j hj
    obtain ⟨t, ht⟩ := artin_galois_eq_of_irred_lem core_arithmetic_eq_lem_15176 hp e he hpos (g j) (Finset.mem_filter.mp hj).2
    refine ⟨t, ?_⟩
    rw [Algebra.smul_def, v.map_mul, v.map_pow, core_arithmetic_eq_lem_15176.2.2, IntermediateField.algebraMap_apply, ht,
      ← WithTop.coe_one, ← WithTop.coe_nsmul, ← WithTop.coe_add, nsmul_one]
  obtain ⟨i0, h_step_hyp_52300, artin_galois_exists_of_submodule_matrix_lem⟩ := T.exists_min_image (fun j => v (g j • π ^ (j : ℕ))) h_ne_zero_hyp_318
  obtain ⟨t0, matrix_linear_exists_lem_1318⟩ := zmodDef_48 i0 h_step_hyp_52300
  have hlt : ∀ j ∈ T.erase i0, v (g i0 • π ^ (i0 : ℕ)) < v (g j • π ^ (j : ℕ)) := by
    intro j hj
    obtain ⟨hji, h_step_hyp_26426⟩ := Finset.mem_erase.mp hj
    refine lt_of_le_of_ne (artin_galois_exists_of_submodule_matrix_lem j h_step_hyp_26426) ?_
    intro heq
    obtain ⟨norm_abs_exists_lem_4, matrix_linear_eq_lem_4026⟩ := zmodDef_48 j h_step_hyp_26426
    rw [matrix_linear_exists_lem_1318, matrix_linear_eq_lem_4026, WithTop.coe_inj] at heq
    apply hji
    apply Fin.ext
    have hm1 : (t0 * e + ((i0 : ℕ) : ℤ)) % (e : ℤ) = (i0 : ℕ) := by
      rw [add_comm, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i0.2)
    have matrix_linear_eq_zero_lem_508 : (norm_abs_exists_lem_4 * e + ((j : ℕ) : ℤ)) % (e : ℤ) = (j : ℕ) := by
      rw [add_comm, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.2)
    rw [heq, matrix_linear_eq_zero_lem_508] at hm1
    exact_mod_cast hm1
  have h_sum_hyp_202 : ∑ j ∈ T, g j • π ^ (j : ℕ) = 0 := by
    rw [hT, Finset.sum_filter_of_ne]
    · exact hsum
    · intro x _ hx h0; rw [h0, zero_smul] at hx; exact hx rfl
  rw [← Finset.add_sum_erase T _ h_step_hyp_52300] at h_sum_hyp_202
  have htop : v (g i0 • π ^ (i0 : ℕ)) ≠ ⊤ := by rw [matrix_linear_exists_lem_1318]; exact WithTop.coe_ne_top
  have h_prod_mem_hyp_4 := v.map_lt_sum htop hlt
  have := v.map_add_eq_of_lt_left h_prod_mem_hyp_4
  rw [h_sum_hyp_202, v.map_zero] at this
  exact htop this.symm

end IsArtinGaloisEqPred166

end ArtinGaloisNs2746

open Polynomial in
theorem artin_galois_ne_zero_lem_114 : PolynomialRingsStruct62 := by
  intro κ K _ _ _ _ s hs hfin v π core_arithmetic_eq_lem_15176 p hp hpos
  have coeff_ne_zero_of_val_lem : aeval s p ≠ 0 := ArtinGaloisNs2746.artin_galois_ne_zero_lem_344 hs hp.ne_zero
  obtain ⟨E, hE⟩ := WithTop.ne_top_iff_exists.mp (fun h => coeff_ne_zero_of_val_lem ((v.top_iff).mp h))
  have hEpos : 0 < E := by rw [← hE] at hpos; exact_mod_cast hpos
  lift E to ℕ using hEpos.le with e
  have hli := ArtinGaloisNs2746.matrix_linear_eq_zero_of_nat_deg_sum_lem core_arithmetic_eq_lem_15176 hp e hE.symm (by exact_mod_cast hEpos)
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  rw [← hE]
  exact_mod_cast this


namespace ArtinGaloisNs2746

open Polynomial AbelianHeightsNs446.G

theorem artin_galois_prop_lem_460 {κ K : Type} [Field κ] [CharZero κ] [Field K] [Algebra κ K] {s : K}
    (hs : Transcendental κ s) [FiniteDimensional (IntermediateField.adjoin κ {s}) K]
    {v : AddValuation K (WithTop ℤ)} {π : K}
    (core_arithmetic_eq_lem_15176 : IsWittSubspacePropPred56 (κ := κ) s v π) (f : κ[X]) (hf : f ≠ 0) :
    v (aeval s f) ≤
      (((f.natDegree * Module.finrank (IntermediateField.adjoin κ {s}) K : ℕ) : ℤ) : WithTop ℤ) := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hf
  | unit u hu => rw [artin_galois_eq_zero_lem_766 core_arithmetic_eq_lem_15176 u hu]; exact_mod_cast (Nat.zero_le _)
  | mul a i ha hi ih =>
    have hq : v (aeval s i) ≤
        ((Module.finrank (IntermediateField.adjoin κ {s}) K : ℤ) : WithTop ℤ) := by
      rcases (polynomial_rings_le_lem_1720 core_arithmetic_eq_lem_15176 i).lt_or_eq with h | h
      · exact artin_galois_ne_zero_lem_114 κ K s hs inferInstance v π core_arithmetic_eq_lem_15176 i hi h
      · rw [← h]; exact_mod_cast (Nat.zero_le _)
    have hdi : 1 ≤ i.natDegree :=
      Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hi)
    rw [map_mul, v.map_mul, natDegree_mul hi.ne_zero ha]
    refine le_trans (add_le_add hq (ih ha)) ?_
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    push_cast
    nlinarith

end ArtinGaloisNs2746

end AbelianHeightsNs446.E
