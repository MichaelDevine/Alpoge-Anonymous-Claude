module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs3894

@[expose] public section

namespace ArtinDedekindLSeries

open scoped Classical

open Module


theorem prime_exists_lem_28 {X : Type*} [Finite X] (R : AddSubgroup (X → ℤ))
    (hmul : ∀ a ∈ R, ∀ b ∈ R, a * b ∈ R) (h1 : (1 : X → ℤ) ∉ R) :
    ∃ (x : X) (p : ℕ), p.Prime ∧ ∀ r ∈ R, (p : ℤ) ∣ r x := by
  by_contra hcon
  push_neg at hcon
  have hx : ∀ x : X, ∃ r ∈ R, r x = 1 := by
    intro x
    obtain ⟨d, hd⟩ := Int.subgroup_cyclic (R.map (Pi.evalAddMonoidHom (fun _ => ℤ) x))
    have hmem : ∀ r ∈ R, ∃ n : ℤ, n • d = r x := by
      intro r hr
      have : r x ∈ R.map (Pi.evalAddMonoidHom (fun _ => ℤ) x) := ⟨r, hr, rfl⟩
      rw [hd] at this
      exact AddSubgroup.mem_closure_singleton.mp this
    have hdmem : d ∈ R.map (Pi.evalAddMonoidHom (fun _ => ℤ) x) := by
      rw [hd]
      exact AddSubgroup.subset_closure rfl
    obtain ⟨abelianHeightsDef_526, hr0, h_step_hyp_11904⟩ := hdmem
    simp only [Pi.evalAddMonoidHom_apply] at h_step_hyp_11904
    by_cases core_arithmetic_eq_lem_3242 : d.natAbs = 1
    · rcases Int.natAbs_eq_iff.mp core_arithmetic_eq_lem_3242 with h | h
      · exact ⟨abelianHeightsDef_526, hr0, by rw [h_step_hyp_11904, h]; rfl⟩
      · exact ⟨-abelianHeightsDef_526, R.neg_mem hr0, by rw [Pi.neg_apply, h_step_hyp_11904, h]; rfl⟩
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd core_arithmetic_eq_lem_3242
      obtain ⟨r, hr, h_dvd_hyp_104⟩ := hcon x p hp
      obtain ⟨n, hn⟩ := hmem r hr
      apply absurd _ h_dvd_hyp_104
      rw [← hn, smul_eq_mul]
      exact Dvd.dvd.mul_left (Int.ofNat_dvd_left.mpr hpd) n
  choose r hrR hr1 using hx
  haveI := Fintype.ofFinite X
  have key : ∀ s : Finset X, ∃ t ∈ R, ∏ x ∈ s, (1 - r x) = 1 - t := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, R.zero_mem, by simp⟩
    | insert a s ha ih =>
      obtain ⟨t, ht, primeSpectrumIdealPrimeDef⟩ := ih
      refine ⟨r a + t - r a * t, R.sub_mem (R.add_mem (hrR a) ht) (hmul _ (hrR a) _ ht), ?_⟩
      rw [Finset.prod_insert ha, primeSpectrumIdealPrimeDef]
      ring
  obtain ⟨t, ht, primeSpectrumIdealPrimeDef⟩ := key Finset.univ
  have h0 : ∏ x ∈ Finset.univ, (1 - r x) = 0 := by
    funext y
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ y) (by simp [hr1 y])
  have : t = 1 := by
    rw [h0] at primeSpectrumIdealPrimeDef
    linear_combination primeSpectrumIdealPrimeDef
  exact h1 (this ▸ ht)

end ArtinDedekindLSeries
