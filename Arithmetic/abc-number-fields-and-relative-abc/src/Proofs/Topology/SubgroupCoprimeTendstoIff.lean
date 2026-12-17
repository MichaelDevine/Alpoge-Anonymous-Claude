module

public import Proofs.Topology.TendstoEventuallyNhds10
import Proofs.Topology.FilterContinuousDistLe

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

open aux_sym_10020
namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R) {u : ℕ → ℕ}

theorem aux_lem_449 {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ aux_decl_429 m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype

theorem aux_lt_lem_10 {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ aux_decl_429 m) : 0 < Real.log ℓ / m.factorization ℓ := by
  obtain ⟨hp, hd, h0⟩ := Nat.mem_primeFactors.1 (aux_lem_449.1 h)
  exact div_pos (Real.log_pos (by exact_mod_cast hp.one_lt)) (by exact_mod_cast hp.factorization_pos_of_dvd h0 hd)

theorem log_sum_eq_lem_23 (m : ℕ) : ∑ ℓ ∈ aux_decl_429 m, (m.factorization ℓ : ℝ) * Real.log ℓ = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  exact Finset.sum_subtype_of_mem (fun p : ℕ => (m.factorization p : ℝ) * Real.log p)
    fun p hp => Nat.prime_of_mem_primeFactors hp

theorem aux_le_lem_3592 (n n' : S.aux_sym_7939) (i : ℕ) : 0 ≤ S.distLogSumDef u n n' i :=
  div_nonneg (Finset.sum_nonneg fun _ h => mul_nonneg (aux_lt_lem_10 h).le (sq_nonneg _))
    (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))

theorem aux_le_lem_5997 (n n' n'' : S.aux_sym_7939) (i : ℕ) : S.distLogSumDef u n n'' i ≤ 2 * S.distLogSumDef u n n' i + 2 * S.distLogSumDef u n' n'' i := by
  simp only [distLogSumDef, ← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ℓ h => ?_)
    (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have aux_sym_9805 := pow_le_pow_left₀ dist_nonneg (dist_triangle (n i ℓ) (n' i ℓ) (n'' i ℓ)) 2
  have sq := aux_sym_9805.trans (add_sq_le (a := dist (n i ℓ) (n' i ℓ)) (b := dist (n' i ℓ) (n'' i ℓ)))
  linarith [mul_le_mul_of_nonneg_left sq (aux_lt_lem_10 h).le]

theorem dist_log_le_lem_42 (n n' : S.aux_sym_7939) {i : ℕ} (hu : 2 ≤ u i) (hl : 0 < (S.lam i : ℝ)) :
    (∑ ℓ ∈ aux_decl_429 (u i), dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 ≤
      (Real.log (u i) * S.lam i) ^ 2 * S.distLogSumDef u n n' i := by
  have log : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hu)
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (aux_decl_429 (u i))
    (f := fun ℓ => ((u i).factorization ℓ : ℝ) * Real.log ℓ)
    (g := fun ℓ => Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2)
    (fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
    (fun ℓ h => mul_nonneg (aux_lt_lem_10 h).le (sq_nonneg _)) fun ℓ h => le_of_eq ?_).trans_eq ?_
  · have : ((u i).factorization ℓ : ℝ) ≠ 0 := fun e => by simpa [e] using aux_lt_lem_10 h
    field_simp
  · rw [log_sum_eq_lem_23, distLogSumDef]
    field_simp

theorem _root_.aux_sym_4249.AuxNs1028.coprime_sum_eq_lem {A : aux_sym_279} {m : ℕ} (hm : 0 < m) (v : Fin m → ℕ)
    (n : Fin m → ∀ ℓ, A.X ℓ) (hn : ∀ k ℓ, (A.pl ℓ).aux_sym_10069 (n k ℓ) = 0) :
    ∃ (ν : aux_sym_279.AuxNs3 A) (c : Nat.Primes → Fin m), (∀ ℓ ∈ ν.supp, ℓ ∈ aux_decl_429 (v (c ℓ))) ∧
      (∀ ℓ, ν.n ℓ = n (c ℓ) ℓ) ∧ ((Pairwise fun k k' => Nat.Coprime (v k) (v k')) → ∀ f : ∀ ℓ, A.X ℓ → ℝ,
        ∑ ℓ ∈ ν.supp, f ℓ (ν.n ℓ) = ∑ k, ∑ ℓ ∈ aux_decl_429 (v k), f ℓ (n k ℓ)) := by
  classical
  have block : ∀ ℓ : Nat.Primes, ∃ k, ∀ k', ℓ ∈ aux_decl_429 (v k') → ℓ ∈ aux_decl_429 (v k) := fun ℓ => by
    by_cases h : ∃ k, ℓ ∈ aux_decl_429 (v k)
    exacts [h.imp fun _ hk _ _ => hk, ⟨⟨0, hm⟩, fun k hk => absurd ⟨k, hk⟩ h⟩]
  choose c hc using block
  refine ⟨⟨Finset.univ.biUnion fun k => aux_decl_429 (v k), fun ℓ => n (c ℓ) ℓ, fun ℓ => hn _ ℓ⟩, c, fun ℓ hℓ => ?_,
    fun _ => rfl, fun aux_sym_1175 f => ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hℓ
    exact hc ℓ k hk
  · have aux_sym_9193 : Pairwise fun k k' => Disjoint (aux_decl_429 (v k)) (aux_decl_429 (v k')) := fun k k' h =>
      Finset.disjoint_left.2 fun ℓ h₁ h₂ =>
        Finset.disjoint_left.1 (aux_sym_1175 h).disjoint_primeFactors (aux_lem_449.1 h₁) (aux_lem_449.1 h₂)
    rw [Finset.sum_biUnion fun k _ k' _ h => aux_sym_9193 h]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ℓ hℓ => ?_
    have e : c ℓ = k := by_contra fun h => Finset.disjoint_left.1 (aux_sym_9193 h) (hc ℓ k hℓ) hℓ
    rw [← e]

variable (hu : (aux_sym_360.fin u).AuxNs149 R)
include hu

theorem tendsto_nhds_lem_22 :
    Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((aux_sym_360.fin u).depth R)) :=
  hu.2.1.tendsto_filter_lem_8.1

theorem aux_eq_lem_6368 : S.AuxNs5439 u (fun _ _ => AuxNs423.o) ∧ (S.aux_sym_195 (.fin u)).ν 0 = S.aux_sym_283 u fun _ _ => AuxNs423.o := by
  simpa only [aux_sym_10020.eq_zero_of_nnreal_lem, aux_sym_9762.aux_lem_1131] using (S.aux_lem_26901 hu).fld_893 0 _ aux_lem_22072

theorem eq_of_subgroup_lem_13 (Γ : ℕ → Subgroup aux_sym_4202) (p : (S.aux_sym_195 (.fin u)).B)
    (hp : ∀ h : aux_sym_7646, (∀ i, h i ∈ Γ i) → h • p = p) :
    ∃ n, S.AuxNs5439 u n ∧ S.aux_sym_283 u n = p ∧ ∀ i, ∀ ℓ ∈ aux_decl_429 (u i), ∀ h ∈ Γ i, h • n i ℓ = n i ℓ := by
  have link := S.aux_lem_26901 hu
  obtain ⟨n, aux_sym_2926, rfl⟩ := link.surj p
  have : ∀ i ℓ, IsIsometricSMul (Γ i) (S.A.X ℓ) := fun i ℓ => ⟨fun g => isometry_smul (S.A.X ℓ) g.1⟩
  have one := fun i => AuxNs355.aux_lem_31849 (G := Γ i) (X := S.A.X) (aux_decl_429 (u i)) (fun _ => aux_lt_lem_10)
    (fun ℓ => (S.A.pl ℓ).aux_lem_15692) (fun _ => AuxNs423.o) (fun g ℓ => (S.A.aux_eq_lem_12039 ℓ g.1 AuxNs423.o).2) (n i)
    fun g ℓ => ⟨S.A.fld_550 ℓ ▸ Set.mem_univ _, (S.A.aux_eq_lem_12039 ℓ g.1 _).1.trans (aux_sym_2926.1 i ℓ)⟩
  choose n' h mem fix aux_sym_3679 using one
  obtain ⟨aux_sym_2114, aux_sym_8600⟩ := link.aux_sym_9272 (fun i => h i) n aux_sym_2926
  have aux_sym_864 := link.aux_sym_9312 _ _ aux_sym_2114 aux_sym_2926
  rw [← aux_sym_8600, hp _ fun i => (h i).2, dist_self, zero_pow two_ne_zero] at aux_sym_864
  have close : Tendsto (S.distLogSumDef u n' n) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero (S.aux_le_lem_3592 _ _) (fun i => ?_) (by simpa using aux_sym_864.const_mul 2)
    rw [distLogSumDef, distLogSumDef, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (aux_sym_3679 i) (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have aux_sym_6964 : S.AuxNs5439 u n' := by
    obtain ⟨C, hC⟩ := aux_sym_2926.2
    refine ⟨fun i ℓ => (mem i ℓ).2, 2 * 1 + 2 * C, ?_⟩
    filter_upwards [hC, close.eventually_le_const one_pos] with i h₁ h₂
    linarith [S.aux_le_lem_5997 (u := u) n' n (fun _ _ => AuxNs423.o) i]
  refine ⟨n', aux_sym_6964, ?_, fun i ℓ hℓ g hg => fix i ⟨g, hg⟩ ℓ hℓ⟩
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (tendsto_nhds_unique (link.aux_sym_9312 _ _ aux_sym_6964 aux_sym_2926) close))

theorem tendsto_nhds_mem_lem {x : S.X} {y} {n : S.aux_sym_7939} (hy : S.aux_sym_96 y x.1) (hn : S.AuxNs5439 u n) :
    Tendsto (fun i => (∑ ℓ ∈ aux_decl_429 (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((aux_sym_360.fin u).depth R * (S.aux_sym_195 (.fin u)).aux_sym_5047 x (S.aux_sym_283 u n))) := by
  refine ((tendsto_nhds_lem_22 hu).mul ((S.aux_lem_26901 hu).tendsto_fld x y n hy hn)).congr' ?_
  filter_upwards [hu.1] with i hi
  have log : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hi)
  field_simp

theorem dist_sum_le_lem {n : S.aux_sym_7939} (hn : S.AuxNs5439 u n) {a : ℝ}
    (ha : (aux_sym_360.fin u).depth R * dist (S.aux_sym_283 u n) ((S.aux_sym_195 (.fin u)).ν 0) < a) : ∀ᶠ i in (R.U : Filter ℕ),
    ∑ ℓ ∈ aux_decl_429 (u i), dist (n i ℓ) AuxNs423.o * Real.log ℓ ≤ a * (S.lam i * R.J i) := by
  have h0 : 0 ≤ (aux_sym_360.fin u).depth R * dist (S.aux_sym_283 u n) ((S.aux_sym_195 (.fin u)).ν 0) :=
    mul_nonneg hu.2.1.tendsto_filter_lem_8.2 dist_nonneg
  have lim := ((tendsto_nhds_lem_22 hu).pow 2).mul ((S.aux_lem_26901 hu).aux_sym_9312 _ _ hn (S.aux_eq_lem_6368 hu).1)
  rw [← (S.aux_eq_lem_6368 hu).2, ← mul_pow] at lim
  filter_upwards [lim.eventually_le_const (pow_lt_pow_left₀ ha h0 two_ne_zero), hu.1, S.aux_sym_5878]
    with i hi h2 ⟨hl, aux_sym_5952, _⟩
  have a0 : 0 ≤ a := h0.trans ha.le
  refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (Real.log_natCast_nonneg _))
    (by positivity) two_ne_zero).1 ((S.dist_log_le_lem_42 (u := u) n (fun _ _ => AuxNs423.o) h2 (by positivity)).trans ?_)
  refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_right hi (sq_nonneg (S.lam i * R.J i))).trans_eq (by ring))
  field_simp

end AuxStruct10
end aux_sym_4249.AuxNs1028
