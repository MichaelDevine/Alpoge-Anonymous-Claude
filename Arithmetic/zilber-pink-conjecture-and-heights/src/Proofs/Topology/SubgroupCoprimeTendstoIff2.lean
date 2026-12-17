module
public import Proofs.Topology.TendstoEventuallyNhds24
import Proofs.Topology.FilterContinuousDistEq

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

open aux_sym_10020
namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R) {u : ℕ → ℕ}

theorem aux_lem_449 {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ aux_decl_429 m ↔ (ℓ : ℕ) ∈ m.primeFactors := by
  unfold aux_decl_429
  exact Finset.mem_subtype

private theorem aux_lt_lem_1339 {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ aux_decl_429 m) :
    (0 : ℝ) < m.factorization ℓ := by
  obtain ⟨hp, hd, hm⟩ := Nat.mem_primeFactors.1 (aux_lem_449.1 h)
  exact_mod_cast hp.factorization_pos_of_dvd hm hd

theorem aux_lt_lem_10 {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ aux_decl_429 m) : 0 < Real.log ℓ / m.factorization ℓ :=
  div_pos (Real.log_pos (by exact_mod_cast ℓ.2.one_lt)) (aux_lt_lem_1339 h)

theorem log_sum_eq_lem_23 (m : ℕ) : ∑ ℓ ∈ aux_decl_429 m, (m.factorization ℓ : ℝ) * Real.log ℓ = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  unfold aux_decl_429
  exact Finset.sum_subtype_of_mem (fun p : ℕ => (m.factorization p : ℝ) * Real.log p)
    fun p hp => Nat.prime_of_mem_primeFactors hp

private theorem aux_le_lem_70 (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ / m.factorization ℓ :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

private theorem log_le_lem_285 (i : ℕ) : 0 ≤ Real.log (u i) * (S.lam i : ℝ) ^ 2 :=
  mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _)

theorem aux_le_lem_3592 (n n' : S.aux_sym_7939) (i : ℕ) : 0 ≤ S.distLogSumDef u n n' i :=
  div_nonneg (Finset.sum_nonneg fun ℓ _ => mul_nonneg (aux_le_lem_70 _ ℓ) (sq_nonneg _))
    (S.log_le_lem_285 i)

theorem aux_le_lem_5997 (n n' n'' : S.aux_sym_7939) (i : ℕ) : S.distLogSumDef u n n'' i ≤ 2 * S.distLogSumDef u n n' i + 2 * S.distLogSumDef u n' n'' i := by
  unfold distLogSumDef
  rw [mul_div_assoc', mul_div_assoc', ← add_div, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ℓ _ => ?_) (S.log_le_lem_285 i)
  have hw := aux_le_lem_70 (u i) ℓ
  have ht := dist_triangle (n i ℓ) (n' i ℓ) (n'' i ℓ)
  have h₀ := dist_nonneg (x := n i ℓ) (y := n'' i ℓ)
  have h2 : dist (n i ℓ) (n'' i ℓ) ^ 2 ≤
      2 * dist (n i ℓ) (n' i ℓ) ^ 2 + 2 * dist (n' i ℓ) (n'' i ℓ) ^ 2 := by
    nlinarith [sq_nonneg (dist (n i ℓ) (n' i ℓ) - dist (n' i ℓ) (n'' i ℓ))]
  nlinarith [mul_le_mul_of_nonneg_left h2 hw]

theorem dist_log_le_lem_42 (n n' : S.aux_sym_7939) {i : ℕ} (hu : 2 ≤ u i) (hl : 0 < (S.lam i : ℝ)) :
    (∑ ℓ ∈ aux_decl_429 (u i), dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 ≤
      (Real.log (u i) * S.lam i) ^ 2 * S.distLogSumDef u n n' i := by
  have aux_sym_5417 : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hu)
  have hcs := Finset.sq_sum_div_le_sum_sq_div (aux_decl_429 (u i))
    (fun ℓ => dist (n i ℓ) (n' i ℓ) * Real.log ℓ)
    (g := fun ℓ : Nat.Primes => ((u i).factorization ℓ : ℝ) * Real.log ℓ)
    fun ℓ hℓ => mul_pos (aux_lt_lem_1339 hℓ) (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))
  rw [log_sum_eq_lem_23, div_le_iff₀ aux_sym_5417] at hcs
  refine hcs.trans (le_of_eq ?_)
  have hsum : ∑ ℓ ∈ aux_decl_429 (u i), (dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 /
      (((u i).factorization ℓ : ℝ) * Real.log ℓ) =
      ∑ ℓ ∈ aux_decl_429 (u i), Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2 := by
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hl : Real.log ℓ ≠ 0 := (Real.log_pos (by exact_mod_cast ℓ.2.one_lt)).ne'
    have aux_sym_6589 := (aux_lt_lem_1339 hℓ).ne'
    field_simp
  unfold distLogSumDef
  rw [hsum]
  field_simp

private theorem of_coprime_lem_10 {a b : ℕ} (h : Nat.Coprime a b) {ℓ : Nat.Primes} (ha : ℓ ∈ aux_decl_429 a)
    (hb : ℓ ∈ aux_decl_429 b) : False :=
  ℓ.2.ne_one (Nat.eq_one_of_dvd_coprimes h (Nat.dvd_of_mem_primeFactors (aux_lem_449.1 ha))
    (Nat.dvd_of_mem_primeFactors (aux_lem_449.1 hb)))

theorem _root_.aux_sym_4249.AuxNs1028.coprime_sum_eq_lem {A : aux_sym_279} {m : ℕ} (hm : 0 < m) (v : Fin m → ℕ)
    (n : Fin m → ∀ ℓ, A.X ℓ) (hn : ∀ k ℓ, (A.pl ℓ).aux_sym_10069 (n k ℓ) = 0) :
    ∃ (ν : aux_sym_279.AuxNs3 A) (c : Nat.Primes → Fin m), (∀ ℓ ∈ ν.supp, ℓ ∈ aux_decl_429 (v (c ℓ))) ∧
      (∀ ℓ, ν.n ℓ = n (c ℓ) ℓ) ∧ ((Pairwise fun k k' => Nat.Coprime (v k) (v k')) → ∀ f : ∀ ℓ, A.X ℓ → ℝ,
        ∑ ℓ ∈ ν.supp, f ℓ (ν.n ℓ) = ∑ k, ∑ ℓ ∈ aux_decl_429 (v k), f ℓ (n k ℓ)) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : Nat.Primes → Fin m, ∀ ℓ k, ℓ ∈ aux_decl_429 (v k) → ℓ ∈ aux_decl_429 (v (c ℓ)) :=
    ⟨fun ℓ => if h : ∃ k, ℓ ∈ aux_decl_429 (v k) then h.choose else ⟨0, hm⟩, fun ℓ k hk => by
      have h : ∃ k, ℓ ∈ aux_decl_429 (v k) := ⟨k, hk⟩
      simpa only [h, ↓reduceDIte] using h.choose_spec⟩
  refine ⟨⟨Finset.univ.biUnion fun k => aux_decl_429 (v k), fun ℓ => n (c ℓ) ℓ, fun ℓ => hn _ ℓ⟩, c,
    fun ℓ hℓ => ?_, fun _ => rfl, fun aux_sym_6589 f => ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hℓ
    exact hc ℓ k hk
  · have key : ∀ k, ∀ ℓ ∈ aux_decl_429 (v k), c ℓ = k := fun k ℓ hℓ => by
      by_contra aux_sym_8036
      exact of_coprime_lem_10 (aux_sym_6589 aux_sym_8036) (hc ℓ k hℓ) hℓ
    rw [Finset.sum_biUnion fun k _ k' _ hkk' =>
      Finset.disjoint_left.2 fun ℓ h h' => of_coprime_lem_10 (aux_sym_6589 hkk') h h']
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ℓ hℓ => by
      dsimp only
      rw [key k ℓ hℓ]

variable (hu : (aux_sym_360.fin u).AuxNs149 R)
include hu

theorem tendsto_nhds_lem_22 :
    Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((aux_sym_360.fin u).depth R)) :=
  (AuxNs6363.AuxNs408.tendsto_filter_lem_8 hu.2.1).1

theorem aux_eq_lem_6368 : S.AuxNs5439 u (fun _ _ => AuxNs423.o) ∧ (S.aux_sym_195 (.fin u)).ν 0 = S.aux_sym_283 u fun _ _ => AuxNs423.o := by
  refine ⟨⟨fun _ ℓ => aux_sym_9762.aux_eq_zero_lem_1065 _, 0, .of_forall fun i => by simp [distLogSumDef]⟩, ?_⟩
  have h := ((S.aux_lem_26901 hu).fld_893 0 _ S.aux_lem_22072).2
  simpa [aux_sym_9762.aux_lem_1131] using h

theorem eq_of_subgroup_lem_13 (Γ : ℕ → Subgroup aux_sym_4202) (p : (S.aux_sym_195 (.fin u)).B)
    (hp : ∀ h : aux_sym_7646, (∀ i, h i ∈ Γ i) → h • p = p) :
    ∃ n, S.AuxNs5439 u n ∧ S.aux_sym_283 u n = p ∧ ∀ i, ∀ ℓ ∈ aux_decl_429 (u i), ∀ h ∈ Γ i, h • n i ℓ = n i ℓ := by
  obtain ⟨n₀, hn₀, rfl⟩ := (S.aux_lem_26901 hu).surj p
  have step : ∀ i, ∃ (q : ∀ ℓ, S.A.X ℓ) (g₀ : Γ i), (∀ ℓ, (S.A.pl ℓ).aux_sym_10069 (q ℓ) = 0) ∧
      (∀ ℓ ∈ aux_decl_429 (u i), ∀ h ∈ Γ i, h • q ℓ = q ℓ) ∧
      ∑ ℓ ∈ aux_decl_429 (u i), Real.log ℓ / (u i).factorization ℓ * dist (q ℓ) (n₀ i ℓ) ^ 2 ≤
        2 * ∑ ℓ ∈ aux_decl_429 (u i),
          Real.log ℓ / (u i).factorization ℓ * dist ((g₀ : aux_sym_4202) • n₀ i ℓ) (n₀ i ℓ) ^ 2 := by
    intro i
    have : ∀ ℓ, IsIsometricSMul (Γ i) (S.A.X ℓ) := fun ℓ =>
      ⟨fun g => isometry_smul (S.A.X ℓ) (g : aux_sym_4202)⟩
    obtain ⟨q, g₀, hK, hfix, hle⟩ := AuxNs355.aux_lem_31849 (G := Γ i) (aux_decl_429 (u i))
      (w := fun ℓ => Real.log ℓ / (u i).factorization ℓ) (fun ℓ hℓ => aux_lt_lem_10 hℓ)
      (K := fun ℓ => {n | n ∈ (S.A.pl ℓ).B ∧ (S.A.pl ℓ).aux_sym_10069 n = 0}) (fun ℓ => aux_sym_9762.aux_lem_15692 _)
      (fun _ => AuxNs423.o) (fun g ℓ => (S.A.aux_eq_lem_12039 ℓ g AuxNs423.o).2) (n₀ i)
      (fun g ℓ => ⟨by rw [S.A.fld_550]; trivial, (S.A.aux_eq_lem_12039 ℓ g _).1.trans (hn₀.1 i ℓ)⟩)
    exact ⟨q, g₀, fun ℓ => (hK ℓ).2, fun ℓ hℓ h hh => hfix ⟨h, hh⟩ ℓ hℓ, hle⟩
  choose q g₀ hq hfix hle using step
  let h : aux_sym_7646 := fun i => (g₀ i : aux_sym_4202)
  obtain ⟨h_step_24058, aux_sym_2202⟩ := (S.aux_lem_26901 hu).aux_sym_9272 h n₀ hn₀
  rw [hp h fun i => (g₀ i).2] at aux_sym_2202
  have aux_sym_4717 := (S.aux_lem_26901 hu).aux_sym_9312 _ _ h_step_24058 hn₀
  rw [← aux_sym_2202, dist_self, sq, zero_mul] at aux_sym_4717
  have h_step_18966 : Tendsto (S.distLogSumDef u q n₀) (R.U : Filter ℕ) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using aux_sym_4717.const_mul 2) (fun i => S.aux_le_lem_3592 _ _ i) fun i => ?_
    unfold distLogSumDef
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (hle i) (S.log_le_lem_285 i)
  have hq' : S.AuxNs5439 u q := by
    obtain ⟨C, hC⟩ := hn₀.2
    refine ⟨hq, 2 * 1 + 2 * C, ?_⟩
    filter_upwards [hC, h_step_18966.eventually (ge_mem_nhds one_pos)] with i hi hi'
    exact (S.aux_le_lem_5997 q n₀ _ i).trans (by linarith)
  refine ⟨q, hq', ?_, hfix⟩
  have hd := (S.aux_lem_26901 hu).aux_sym_9312 q n₀ hq' hn₀
  have h0 := tendsto_nhds_unique hd h_step_18966
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)

theorem tendsto_nhds_mem_lem {x : S.X} {y} {n : S.aux_sym_7939} (hy : S.aux_sym_96 y x.1) (hn : S.AuxNs5439 u n) :
    Tendsto (fun i => (∑ ℓ ∈ aux_decl_429 (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((aux_sym_360.fin u).depth R * (S.aux_sym_195 (.fin u)).aux_sym_5047 x (S.aux_sym_283 u n))) := by
  refine ((tendsto_nhds_lem_22 hu).mul ((S.aux_lem_26901 hu).tendsto_fld x y n hy hn)).congr' ?_
  filter_upwards [hu.1, S.aux_lem_21404] with i hi hs
  have hL : Real.log (u i) ≠ 0 := (Real.log_pos (by exact_mod_cast hi)).ne'
  obtain ⟨hl, aux_sym_5952⟩ := mul_ne_zero_iff.1 hs.ne'
  field_simp

theorem dist_sum_le_lem {n : S.aux_sym_7939} (hn : S.AuxNs5439 u n) {a : ℝ}
    (ha : (aux_sym_360.fin u).depth R * dist (S.aux_sym_283 u n) ((S.aux_sym_195 (.fin u)).ν 0) < a) : ∀ᶠ i in (R.U : Filter ℕ),
    ∑ ℓ ∈ aux_decl_429 (u i), dist (n i ℓ) AuxNs423.o * Real.log ℓ ≤ a * (S.lam i * R.J i) := by
  obtain ⟨ho, hν⟩ := S.aux_eq_lem_6368 hu
  have hw := (S.aux_lem_26901 hu).aux_sym_9312 n _ hn ho
  rw [← hν] at hw
  have hlim := (tendsto_nhds_lem_22 hu).mul (hw.sqrt)
  rw [Real.sqrt_sq dist_nonneg] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds ha), hu.1, S.aux_lem_21404] with i hi h2 hs
  obtain ⟨hl, aux_sym_5952⟩ := mul_ne_zero_iff.1 hs.ne'
  have aux_sym_6910 : 0 < (S.lam i : ℝ) :=
    (Nat.cast_nonneg _).lt_of_ne' (pow_ne_zero_iff two_ne_zero |>.1 hl)
  have hJ' : 0 < R.J i := by
    have := hs
    rw [mul_comm] at this
    exact pos_of_mul_pos_left this (sq_nonneg _)
  have hcs := S.dist_log_le_lem_42 n (fun _ _ => AuxNs423.o) h2 aux_sym_6910
  have hX : 0 ≤ Real.log (u i) * S.lam i := mul_nonneg (Real.log_natCast_nonneg _) aux_sym_6910.le
  have hle : ∑ ℓ ∈ aux_decl_429 (u i), dist (n i ℓ) AuxNs423.o * Real.log ℓ ≤
      Real.log (u i) * S.lam i * √(S.distLogSumDef u n (fun _ _ => AuxNs423.o) i) := by
    rw [← Real.sqrt_sq hX, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  refine hle.trans ?_
  have : Real.log (u i) * S.lam i * √(S.distLogSumDef u n (fun _ _ => AuxNs423.o) i) =
      Real.log (u i) / R.J i * √(S.distLogSumDef u n (fun _ _ => AuxNs423.o) i) * (S.lam i * R.J i) := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right hi.le (by positivity)

end AuxStruct10
end aux_sym_4249.AuxNs1028
