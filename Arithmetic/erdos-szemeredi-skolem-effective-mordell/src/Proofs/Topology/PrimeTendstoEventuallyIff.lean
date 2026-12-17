module

public import Proofs.Topology.TendstoEventuallyNhds11

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028
namespace AuxStruct10

theorem aux_iff_lem_51 {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ aux_decl_429 m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype

theorem aux_eq_lem_5266 (ℓ : Nat.Primes) : aux_decl_429 ℓ = {ℓ} := by
  ext aux_sym_3989
  rw [aux_iff_lem_51, ℓ.2.primeFactors, Finset.mem_singleton, Finset.mem_singleton]
  exact Subtype.ext_iff.symm

theorem log_sum_eq_lem_33 {m : ℕ} (h : Squarefree m) : ∑ ℓ ∈ aux_decl_429 m, Real.log ℓ = Real.log m := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p) (p := Nat.Prime)
    fun p hp => Nat.prime_of_mem_primeFactors hp
  refine e.trans ?_
  rw [← Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree h]

theorem prod_mem_of_prime_finset_lem_2 {s : Finset ℕ} (h : ∀ P ∈ s, P.Prime) : Squarefree (∏ P ∈ s, P) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (h p hp) (h q hq)).2 ne))
    fun p hp => (h p hp).squarefree

variable {R : AuxNs6363} (S : AuxStruct10 R)

abbrev nnrealDef_43 (u : ℕ → ℕ) (y : ℕ → S.A.M.F) : S.aux_sym_7939 :=
  fun i ℓ => (S.A.pl ℓ).aux_sym_344 (((u i).factorization ℓ : ℝ≥0) • y i)

theorem tendsto_nhds_lem_234 {u : ℕ → ℕ} (h : (aux_sym_360.fin u).AuxNs149 R) {x z : S.X} {y y'} (hy : S.aux_sym_96 y x.1)
    (hy' : S.aux_sym_96 y' z.1) : Tendsto (S.distLogSumDef u (S.nnrealDef_43 u y) (S.nnrealDef_43 u y')) (R.U : Filter ℕ)
      (𝓝 (dist ((S.aux_sym_195 (.fin u)).ν x) ((S.aux_sym_195 (.fin u)).ν z) ^ 2)) := by
  obtain ⟨b, e⟩ := (S.aux_lem_26901 h).fld_893 x y hy
  obtain ⟨b', e'⟩ := (S.aux_lem_26901 h).fld_893 z y' hy'
  rw [e, e']
  exact (S.aux_lem_26901 h).aux_sym_9312 _ _ b b'

theorem dist_log_mem_lem {u : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (y y' : ℕ → S.A.M.F) :
    S.distLogSumDef u (S.nnrealDef_43 u y) (S.nnrealDef_43 u y') i =
      (∑ ℓ ∈ aux_decl_429 (u i), Real.log ℓ * dist ((S.A.pl ℓ).aux_sym_344 (y i)) ((S.A.pl ℓ).aux_sym_344 (y' i)) ^ 2) /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := by
  rw [distLogSumDef]
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  simp only [nnrealDef_43, Nat.factorization_eq_one_of_squarefree h ℓ.2 (Nat.dvd_of_mem_primeFactors (aux_iff_lem_51.1 hℓ)),
    Nat.cast_one, div_one, one_smul]

theorem le_of_dist_lem_33 {u P : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (h2 : 2 ≤ u i) {y y' : ℕ → S.A.M.F}
    {h_step_2559 : Nat.Primes} (hP : P i = h_step_2559) (aux_sym_10433 : ∀ ℓ ∈ aux_decl_429 (u i),
      dist ((S.A.pl ℓ).aux_sym_344 (y i)) ((S.A.pl ℓ).aux_sym_344 (y' i)) ≤ dist ((S.A.pl h_step_2559).aux_sym_344 (y i)) ((S.A.pl h_step_2559).aux_sym_344 (y' i))) :
    S.distLogSumDef u (S.nnrealDef_43 u y) (S.nnrealDef_43 u y') i ≤ S.distLogSumDef P (S.nnrealDef_43 P y) (S.nnrealDef_43 P y') i := by
  have hu : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have hℓ : 0 < Real.log h_step_2559 := Real.log_pos (by exact_mod_cast h_step_2559.2.one_lt)
  rw [S.dist_log_mem_lem h, S.dist_log_mem_lem (hP ▸ h_step_2559.2.squarefree), hP, aux_eq_lem_5266, Finset.sum_singleton,
    mul_div_mul_left _ _ hℓ.ne', ← mul_div_mul_left _ ((S.lam i : ℝ) ^ 2) hu.ne']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← log_sum_eq_lem_33 h, Finset.sum_mul]
  exact Finset.sum_le_sum fun ℓ hℓ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (aux_sym_10433 ℓ hℓ) 2) (Real.log_natCast_nonneg _)

theorem of_eventually_filter_lem_18 {u : ℕ → ℕ} (h : (aux_sym_360.fin u).AuxNs149 R) {ℓ : ℕ → Nat.Primes}
    (hℓ : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ aux_decl_429 (u i)) : (aux_sym_360.fin fun i => (ℓ i : ℕ)).AuxNs149 R := by
  obtain ⟨-, ⟨C, hC⟩, -⟩ := h
  refine ⟨.of_forall fun i => (ℓ i).2.two_le, ⟨C, ?_⟩, fun _ e => by cases e⟩
  filter_upwards [hC, hℓ] with i hi mem
  refine le_trans ?_ hi
  simp only [aux_sym_360.u, aux_sym_2745, Int.cast_natCast, Nat.abs_cast, Nat.cast_le]
  exact Nat.le_of_mem_primeFactors (aux_iff_lem_51.1 mem)

theorem eventually_filter_le_lem_21 {u : ℕ → ℕ} (h : (aux_sym_360.fin u).AuxNs149 R) (sq : ∀ i, Squarefree (u i)) (x z : S.X) :
    ∃ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ (u i).primeFactors) ∧
      dist ((S.aux_sym_195 (.fin u)).ν x) ((S.aux_sym_195 (.fin u)).ν z) ≤
        dist ((S.aux_sym_195 (.fin P)).ν x) ((S.aux_sym_195 (.fin P)).ν z) := by
  have pick : ∀ i, ∃ h_step_2559 : Nat.Primes, 2 ≤ u i → h_step_2559 ∈ aux_decl_429 (u i) ∧ ∀ ℓ ∈ aux_decl_429 (u i),
      dist ((S.A.pl ℓ).aux_sym_344 (S.rep x i)) ((S.A.pl ℓ).aux_sym_344 (S.rep z i)) ≤
        dist ((S.A.pl h_step_2559).aux_sym_344 (S.rep x i)) ((S.A.pl h_step_2559).aux_sym_344 (S.rep z i)) := fun i => by
    by_cases h2 : 2 ≤ u i
    · obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.2 h2
      obtain ⟨h_step_2559, h₀⟩ := (aux_decl_429 (u i)).exists_max_image
        (fun ℓ => dist ((S.A.pl ℓ).aux_sym_344 (S.rep x i)) ((S.A.pl ℓ).aux_sym_344 (S.rep z i)))
        ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, aux_iff_lem_51.2 hp⟩
      exact ⟨h_step_2559, fun _ => h₀⟩
    · exact ⟨⟨2, Nat.prime_two⟩, fun h => absurd h h2⟩
  choose ℓ hℓ using pick
  have mem : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ aux_decl_429 (u i) := h.1.mono fun i hi => (hℓ i hi).1
  refine ⟨fun i => ℓ i, mem.mono fun i hi => aux_iff_lem_51.1 hi, ?_⟩
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 (le_of_tendsto_of_tendsto
    (S.tendsto_nhds_lem_234 h (S.aux_lem_28598 x) (S.aux_lem_28598 z))
    (S.tendsto_nhds_lem_234 (of_eventually_filter_lem_18 h mem) (S.aux_lem_28598 x) (S.aux_lem_28598 z)) ?_)
  exact h.1.mono fun i hi => S.le_of_dist_lem_33 (sq i) hi rfl (hℓ i hi).2

end AuxStruct10
end aux_sym_4249.AuxNs1028
