module
public import Proofs.Topology.TendstoEventuallyNhds25

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028
namespace AuxStruct10

theorem aux_iff_lem_51 {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ aux_decl_429 m ↔ (ℓ : ℕ) ∈ m.primeFactors :=
  Finset.mem_subtype

theorem aux_eq_lem_5266 (ℓ : Nat.Primes) : aux_decl_429 ℓ = {ℓ} := by
  ext q
  rw [aux_iff_lem_51, ℓ.2.primeFactors, Finset.mem_singleton, Finset.mem_singleton]
  exact ⟨fun e => Subtype.ext e, fun e => e ▸ rfl⟩

theorem log_sum_eq_lem_33 {m : ℕ} (h : Squarefree m) : ∑ ℓ ∈ aux_decl_429 m, Real.log ℓ = Real.log m := by
  have hm : m ≠ 0 := by rintro rfl; exact not_squarefree_zero h
  refine (Finset.sum_subtype_eq_sum_filter (s := m.primeFactors) (fun p : ℕ => Real.log p)).trans ?_
  rw [Finset.filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp,
    ← Real.log_prod fun p hp => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors hp).ne',
    ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree h]

theorem prod_mem_of_prime_finset_lem_2 {s : Finset ℕ} (h : ∀ P ∈ s, P.Prime) : Squarefree (∏ P ∈ s, P) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ P ∈ s, P.Prime := fun P hP => h P (Finset.mem_insert_of_mem hP)
    have hcop : a.Coprime (∏ P ∈ s, P) := Nat.Coprime.prod_right fun P hP =>
      (Nat.coprime_primes (h a (Finset.mem_insert_self a s)) (hs P hP)).2 fun e => ha (e ▸ hP)
    rw [Finset.prod_insert ha, Nat.squarefree_mul hcop]
    exact ⟨(h a (Finset.mem_insert_self a s)).prime.squarefree, ih hs⟩

variable {R : AuxNs6363} (S : AuxStruct10 R)

abbrev nnrealDef_43 (u : ℕ → ℕ) (y : ℕ → S.A.M.F) : S.aux_sym_7939 :=
  fun i ℓ => (S.A.pl ℓ).aux_sym_344 (((u i).factorization ℓ : ℝ≥0) • y i)

theorem tendsto_nhds_lem_234 {u : ℕ → ℕ} (h : (aux_sym_360.fin u).AuxNs149 R) {x z : S.X} {y y'} (hy : S.aux_sym_96 y x.1)
    (hy' : S.aux_sym_96 y' z.1) : Tendsto (S.distLogSumDef u (S.nnrealDef_43 u y) (S.nnrealDef_43 u y')) (R.U : Filter ℕ)
      (𝓝 (dist ((S.aux_sym_195 (.fin u)).ν x) ((S.aux_sym_195 (.fin u)).ν z) ^ 2)) := by
  have L := S.aux_lem_26901 h
  obtain ⟨hb, hx⟩ := L.fld_893 x y hy
  obtain ⟨hb', hz⟩ := L.fld_893 z y' hy'
  rw [hx, hz]
  exact L.aux_sym_9312 _ _ hb hb'

theorem dist_log_mem_lem {u : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (y y' : ℕ → S.A.M.F) :
    S.distLogSumDef u (S.nnrealDef_43 u y) (S.nnrealDef_43 u y') i =
      (∑ ℓ ∈ aux_decl_429 (u i), Real.log ℓ * dist ((S.A.pl ℓ).aux_sym_344 (y i)) ((S.A.pl ℓ).aux_sym_344 (y' i)) ^ 2) /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := by
  unfold distLogSumDef nnrealDef_43
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hf : (u i).factorization ℓ = 1 :=
    Nat.factorization_eq_one_of_squarefree h ℓ.2 (Nat.dvd_of_mem_primeFactors (aux_iff_lem_51.1 hℓ))
  simp [hf]

theorem le_of_dist_lem_33 {u P : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (h2 : 2 ≤ u i) {y y' : ℕ → S.A.M.F}
    {h_step_2559 : Nat.Primes} (hP : P i = h_step_2559) (aux_sym_10433 : ∀ ℓ ∈ aux_decl_429 (u i),
      dist ((S.A.pl ℓ).aux_sym_344 (y i)) ((S.A.pl ℓ).aux_sym_344 (y' i)) ≤ dist ((S.A.pl h_step_2559).aux_sym_344 (y i)) ((S.A.pl h_step_2559).aux_sym_344 (y' i))) :
    S.distLogSumDef u (S.nnrealDef_43 u y) (S.nnrealDef_43 u y') i ≤ S.distLogSumDef P (S.nnrealDef_43 P y) (S.nnrealDef_43 P y') i := by
  have hPi : Squarefree (P i) := hP ▸ h_step_2559.2.prime.squarefree
  rw [S.dist_log_mem_lem h y y', S.dist_log_mem_lem hPi y y', hP, aux_eq_lem_5266, Finset.sum_singleton]
  have hl : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have hl₀ : 0 < Real.log (h_step_2559 : ℕ) := Real.log_pos (by exact_mod_cast h_step_2559.2.one_lt)
  have hsum : ∑ ℓ ∈ aux_decl_429 (u i), Real.log ℓ * dist ((S.A.pl ℓ).aux_sym_344 (y i)) ((S.A.pl ℓ).aux_sym_344 (y' i)) ^ 2 ≤
      Real.log (u i) * dist ((S.A.pl h_step_2559).aux_sym_344 (y i)) ((S.A.pl h_step_2559).aux_sym_344 (y' i)) ^ 2 := by
    rw [← log_sum_eq_lem_33 h, Finset.sum_mul]
    exact Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg (aux_sym_10433 ℓ hℓ) 2) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
  calc _ ≤ Real.log (u i) * dist ((S.A.pl h_step_2559).aux_sym_344 (y i)) ((S.A.pl h_step_2559).aux_sym_344 (y' i)) ^ 2 /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := div_le_div_of_nonneg_right hsum (mul_nonneg hl.le (sq_nonneg _))
    _ = _ := by rw [mul_div_mul_left _ _ hl.ne', mul_div_mul_left _ _ hl₀.ne']

theorem of_eventually_filter_lem_18 {u : ℕ → ℕ} (h : (aux_sym_360.fin u).AuxNs149 R) {ℓ : ℕ → Nat.Primes}
    (hℓ : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ aux_decl_429 (u i)) : (aux_sym_360.fin fun i => (ℓ i : ℕ)).AuxNs149 R := by
  obtain ⟨h2, ⟨C, hC⟩, -⟩ := h
  refine ⟨Filter.Eventually.of_forall fun i => (ℓ i).2.two_le, ⟨C, ?_⟩, fun v aux_sym_6589 => aux_sym_360.noConfusion aux_sym_6589⟩
  filter_upwards [hC, hℓ, h2] with i hi hl h2i
  have hu : (u i : ℕ) ≠ 0 := by change 2 ≤ u i at h2i; omega
  have hle : (ℓ i : ℕ) ≤ u i :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hu) (Nat.dvd_of_mem_primeFactors (aux_iff_lem_51.1 hl))
  change |(((u i : ℕ) : ℤ) : ℝ)| ≤ _ at hi
  change |((((ℓ i : ℕ)) : ℤ) : ℝ)| ≤ _
  rw [Int.cast_natCast, Nat.abs_cast] at hi ⊢
  exact le_trans (by exact_mod_cast hle) hi

theorem eventually_filter_le_lem_21 {u : ℕ → ℕ} (h : (aux_sym_360.fin u).AuxNs149 R) (sq : ∀ i, Squarefree (u i)) (x z : S.X) :
    ∃ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ (u i).primeFactors) ∧
      dist ((S.aux_sym_195 (.fin u)).ν x) ((S.aux_sym_195 (.fin u)).ν z) ≤
        dist ((S.aux_sym_195 (.fin P)).ν x) ((S.aux_sym_195 (.fin P)).ν z) := by
  have key : ∀ i, ∃ h_step_2559 : Nat.Primes, (aux_decl_429 (u i)).Nonempty → h_step_2559 ∈ aux_decl_429 (u i) ∧ ∀ ℓ ∈ aux_decl_429 (u i),
      dist ((S.A.pl ℓ).aux_sym_344 (S.rep x i)) ((S.A.pl ℓ).aux_sym_344 (S.rep z i)) ≤
        dist ((S.A.pl h_step_2559).aux_sym_344 (S.rep x i)) ((S.A.pl h_step_2559).aux_sym_344 (S.rep z i)) := by
    intro i
    by_cases hs : (aux_decl_429 (u i)).Nonempty
    · obtain ⟨h_step_2559, hm, hmax⟩ := Finset.exists_max_image _
        (fun ℓ : Nat.Primes => dist ((S.A.pl ℓ).aux_sym_344 (S.rep x i)) ((S.A.pl ℓ).aux_sym_344 (S.rep z i))) hs
      exact ⟨h_step_2559, fun _ => ⟨hm, hmax⟩⟩
    · exact ⟨⟨2, Nat.prime_two⟩, fun h' => absurd h' hs⟩
  choose ℓ hℓ using key
  have h2 : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := h.1
  have aux_sym_8036 : ∀ᶠ i in (R.U : Filter ℕ), (aux_decl_429 (u i)).Nonempty := h2.mono fun i hi =>
    ⟨⟨(u i).minFac, Nat.minFac_prime (by omega)⟩,
      aux_iff_lem_51.2 (Nat.mem_primeFactors.2 ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩)⟩
  have hmem : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ aux_decl_429 (u i) := aux_sym_8036.mono fun i hi => (hℓ i hi).1
  refine ⟨fun i => ℓ i, hmem.mono fun i hi => aux_iff_lem_51.1 hi, ?_⟩
  have hle := le_of_tendsto_of_tendsto (S.tendsto_nhds_lem_234 h (S.aux_lem_28598 x) (S.aux_lem_28598 z))
    (S.tendsto_nhds_lem_234 (of_eventually_filter_lem_18 h hmem) (S.aux_lem_28598 x) (S.aux_lem_28598 z)) (by
      filter_upwards [h2, aux_sym_8036] with i hi hn
      exact S.le_of_dist_lem_33 (sq i) hi rfl (hℓ i hn).2)
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hle

end AuxStruct10
end aux_sym_4249.AuxNs1028
