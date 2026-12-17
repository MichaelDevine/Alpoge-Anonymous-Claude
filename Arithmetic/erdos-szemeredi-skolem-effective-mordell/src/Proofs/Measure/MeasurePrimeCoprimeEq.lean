module

public import Proofs.Measure.MeasureTendstoEventuallyMem
import Proofs.Topology.TendstoEventuallyNhds11
import Proofs.General.LogEnnrealNnreal2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020 AuxStruct315

namespace AuxStruct10
variable {R : AuxNs6363} {S : AuxStruct10 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.AuxNs4330}
variable {u : ℕ → ℕ} {g : ℝ}

section Index
variable {m : ℕ} {φ : ℝ} {U U' h_step_3945 : S.A.M.Sub Unit}

private theorem log_sum_eq_lem_42 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ aux_decl_429 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

private theorem log_sum_le_lem_75 {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

private theorem aux_le_lem_1718 (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

theorem aux_le_lem_1328 : 0 ≤ S.logSumDef_29 m φ U U' :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

theorem aux_le_lem_8575 (hφ : 0 ≤ φ) : S.logSumDef_29 m φ U U' ≤ Real.log m * φ * rel U U' := by
  rw [log_sum_eq_lem_42]
  exact log_sum_le_lem_75 fun ℓ => AuxNs6456.aux_le_lem_9732 ℓ (aux_le_lem_1718 hφ ℓ) U U'

theorem aux_le_lem_7536 (hφ : 0 ≤ φ) : S.logSumDef_29 m φ U h_step_3945 ≤ S.logSumDef_29 m φ U U' + S.logSumDef_29 m φ U' h_step_3945 := by
  simp only [logSumDef_29, ← Finset.sum_add_distrib, ← mul_add]
  exact log_sum_le_lem_75 fun ℓ => AuxNs6456.aux_le_lem_3222 ℓ (aux_le_lem_1718 hφ ℓ) U U' h_step_3945

theorem log_sum_le_lem_18 (hφ : 0 ≤ φ) (h : S.A.AuxNs457 U) (h' : S.A.AuxNs457 U') : S.logSumDef_29 m φ (U ⊔ U') h_step_3945 ≤
    S.logSumDef_29 m φ U h_step_3945 + S.logSumDef_29 m φ U' h_step_3945 + ∑ ℓ ∈ aux_decl_429 m, Real.log ℓ * S.A.auxDef_9267 ℓ U U' := by
  simp only [logSumDef_29, ← Finset.sum_add_distrib, ← mul_add]
  exact log_sum_le_lem_75 fun ℓ => AuxNs6456.aux_le_lem_1218 ℓ S.d (aux_le_lem_1718 hφ ℓ) h h' h_step_3945

theorem log_sum_le_lem_6 (hφ : 0 ≤ φ) (h : S.A.AuxNs457 U) (h' : S.A.AuxNs457 U') : S.logSumDef_29 m φ h_step_3945 (U ⊓ U') ≤
    S.logSumDef_29 m φ h_step_3945 U + S.logSumDef_29 m φ h_step_3945 U' + ∑ ℓ ∈ aux_decl_429 m, Real.log ℓ * S.A.auxDef_9267 ℓ U U' := by
  simp only [logSumDef_29, ← Finset.sum_add_distrib, ← mul_add]
  exact log_sum_le_lem_75 fun ℓ => AuxNs6456.aux_le_lem_182 ℓ S.d (aux_le_lem_1718 hφ ℓ) h h' h_step_3945

theorem log_sum_le_lem_23 (hφ : 0 ≤ φ) (h : S.A.AuxNs457 U) (h' : S.A.AuxNs457 U') :
    Real.log m * φ * rel U U' - S.logSumDef_29 m φ U U' ≤ ∑ ℓ ∈ aux_decl_429 m, Real.log ℓ * S.A.auxDef_9267 ℓ U U' := by
  rw [sub_le_iff_le_add', log_sum_eq_lem_42]
  simp only [logSumDef_29, ← Finset.sum_add_distrib, ← mul_add]
  exact log_sum_le_lem_75 fun ℓ => AuxNs6456.aux_le_lem_5790 ℓ S.d (aux_le_lem_1718 hφ ℓ) h h'

private theorem log_le_lem_752 (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ * S.A.auxDef_9267 ℓ U U' :=
  mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

theorem log_sum_le_of_finset_lem_30 (h : S.A.AuxNs457 U) (h' : S.A.AuxNs457 U') (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * S.A.auxDef_9267 ℓ U U' ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.auxDef_9267 ℓ U U' :=
  (AuxNs6456.log_lem_21 S.d h h').sum_le_tsum s fun ℓ _ => log_le_lem_752 ℓ

private theorem log_sum_le_of_coprime_lem (h : S.A.AuxNs457 U) (h' : S.A.AuxNs457 U') {ι : Type} [Fintype ι] {m : ι → ℕ} {φ : ι → ℝ}
    (hφ : ∀ f, 0 ≤ φ f) (hm : Pairwise fun f f' => Nat.Coprime (m f) (m f')) :
    ∑ f, (Real.log (m f) * φ f * rel U U' - S.logSumDef_29 (m f) (φ f) U U') ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.auxDef_9267 ℓ U U' := by
  classical
  have aux_sym_9193 : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => aux_decl_429 (m f) := fun f _ f' _ ne =>
    Finset.disjoint_left.2 fun ℓ hℓ h_step_30142 => Finset.disjoint_left.1 (hm ne).disjoint_primeFactors
      (Finset.mem_subtype.1 hℓ) (Finset.mem_subtype.1 h_step_30142)
  refine (Finset.sum_le_sum fun f _ => log_sum_le_lem_23 (hφ f) h h').trans ?_
  rw [← Finset.sum_biUnion aux_sym_9193]
  exact log_sum_le_of_finset_lem_30 h h' _

end Index

private theorem aux_lem_21404 : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) * R.J i :=
  S.eventually_filter_le_lem_83.mono fun _ h => mul_pos (zero_lt_one.trans_le h.1) (zero_lt_one.trans_le h.2)

private theorem aux_le_lem_5060 (hg : 0 ≤ g) (i : ℕ) : 0 ≤ g * S.lam i := mul_nonneg hg (Nat.cast_nonneg _)

private theorem aux_le_lem_8031 {f f' : ℕ → ℝ} {a a' : ℝ}
    (h : Tendsto (fun i => f i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a))
    (h' : Tendsto (fun i => f' i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a'))
    (le : ∀ᶠ i in (R.U : Filter ℕ), f i ≤ f' i) : a ≤ a' :=
  le_of_tendsto_of_tendsto h h' <| by
    filter_upwards [le, S.aux_lem_21404] with i hi pos using div_le_div_of_nonneg_right hi pos.le

private theorem tendsto_nhds_lem_279 (hu : (aux_sym_360.fin u).AuxNs149 R) (g : ℝ) (T T' : S.AuxNs4330) :
    Tendsto (fun i => Real.log (u i) * (g * S.lam i) * rel (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ)
      (𝓝 ((aux_sym_360.fin u).depth R * g * rel (S.aux_sym_205 T) (S.aux_sym_205 T'))) := by
  refine ((hu.tendsto_nhds_lem_22.mul_const g).mul (S.aux_sym_7520.tendsto_nhds_lem_214 T T')).congr' ?_
  filter_upwards [S.eventually_filter_le_lem_83] with i ⟨h₁, h₂⟩
  simp only [aux_sym_360.u]
  field_simp

theorem tendsto_nhds_lem_212 (hu : (aux_sym_360.fin u).AuxNs149 R) (hg : 0 ≤ g) (T T' : S.AuxNs4330) : Tendsto
    (fun i => S.logSumDef_29 (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.aux_sym_272 u g T T')) := by
  refine tendsto_nhds_lem_109 R.U (C := (aux_sym_360.fin u).depth R * g * rel (S.aux_sym_205 T) (S.aux_sym_205 T') + 1) ?_
  filter_upwards [(tendsto_nhds_lem_279 hu g T T').eventually_le_const (lt_add_one _), S.aux_lem_21404] with i hi pos
  rw [abs_of_nonneg (div_nonneg aux_le_lem_1328 pos.le)]
  exact (div_le_div_of_nonneg_right (aux_le_lem_8575 (aux_le_lem_5060 hg i)) pos.le).trans hi

theorem aux_sym_4947 (hu : (aux_sym_360.fin u).AuxNs149 R) (hg : 0 ≤ g) (T T' : S.AuxNs4330) :
    S.aux_sym_272 u g T T' ≤ (aux_sym_360.fin u).depth R * g * rel (S.aux_sym_205 T) (S.aux_sym_205 T') :=
  aux_le_lem_8031 (tendsto_nhds_lem_212 hu hg T T') (tendsto_nhds_lem_279 hu g T T') (.of_forall fun i => aux_le_lem_8575 (aux_le_lem_5060 hg i))

theorem aux_le_lem_8359 (hu : (aux_sym_360.fin u).AuxNs149 R) (hg : 0 ≤ g) (T T' T'' : S.AuxNs4330) :
    S.aux_sym_272 u g T T'' ≤ S.aux_sym_272 u g T T' + S.aux_sym_272 u g T' T'' :=
  aux_le_lem_8031 (tendsto_nhds_lem_212 hu hg T T'')
    (((tendsto_nhds_lem_212 hu hg T T').add (tendsto_nhds_lem_212 hu hg T' T'')).congr fun _ => (add_div _ _ _).symm)
    (.of_forall fun i => aux_le_lem_7536 (aux_le_lem_5060 hg i))

theorem aux_eq_lem_11824 (hu : (aux_sym_360.fin u).AuxNs149 R) (hg : 0 ≤ g) {V V' : S.AuxNs4330} (e : S.aux_sym_205 T = S.aux_sym_205 V) (e' : S.aux_sym_205 T' = S.aux_sym_205 V') :
    S.aux_sym_272 u g T T' = S.aux_sym_272 u g V V' := by
  have key : ∀ {T T' V V' : S.AuxNs4330}, S.aux_sym_205 T = S.aux_sym_205 V → S.aux_sym_205 T' = S.aux_sym_205 V' → S.aux_sym_272 u g T T' ≤ S.aux_sym_272 u g V V' :=
    fun {T T' V V'} e e' => by
      have h₁ := aux_sym_4947 hu hg T V
      have h₂ := aux_sym_4947 hu hg V' T'
      rw [aux_sym_7315 e.le, mul_zero] at h₁
      rw [aux_sym_7315 e'.ge, mul_zero] at h₂
      linarith [aux_le_lem_8359 hu hg T V T', aux_le_lem_8359 hu hg V V' T']
  exact (key e e').antisymm (key e.symm e'.symm)

theorem aux_sym_2464.aux_le_lem_2050 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') (hu : (aux_sym_360.fin u).AuxNs149 R) (hg : 0 ≤ g) (V : S.AuxNs4330) :
    S.aux_sym_272 u g (T ⊔ T') V ≤ S.aux_sym_272 u g T V + S.aux_sym_272 u g T' V + S.aux_decl_345 T T' :=
  aux_le_lem_8031 (tendsto_nhds_lem_212 hu hg (T ⊔ T') V)
    ((((tendsto_nhds_lem_212 hu hg T V).add (tendsto_nhds_lem_212 hu hg T' V)).add (h.tendsto_nhds_lem_54 h')).congr fun _ => by
      rw [← add_div, ← add_div])
    (.of_forall fun i => (log_sum_le_lem_18 (aux_le_lem_5060 hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (log_sum_le_of_finset_lem_30 (h.word i) (h'.word i) _)))

theorem aux_sym_2464.aux_le_lem_5205 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') (hu : (aux_sym_360.fin u).AuxNs149 R) (hg : 0 ≤ g) (V : S.AuxNs4330) :
    S.aux_sym_272 u g V (T ⊓ T') ≤ S.aux_sym_272 u g V T + S.aux_sym_272 u g V T' + S.aux_decl_345 T T' :=
  aux_le_lem_8031 (tendsto_nhds_lem_212 hu hg V (T ⊓ T'))
    ((((tendsto_nhds_lem_212 hu hg V T).add (tendsto_nhds_lem_212 hu hg V T')).add (h.tendsto_nhds_lem_54 h')).congr fun _ => by
      rw [← add_div, ← add_div])
    (.of_forall fun i => (log_sum_le_lem_6 (aux_le_lem_5060 hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (log_sum_le_of_finset_lem_30 (h.word i) (h'.word i) _)))

theorem aux_sym_2464.sum_le_lem_147 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ}
    (hu : ∀ f, (aux_sym_360.fin (u f)).AuxNs149 R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (aux_sym_360.fin (u f)).AuxNs5081 R (.fin (u f'))) :
    ∑ f, ((aux_sym_360.fin (u f)).depth R * g f * rel (S.aux_sym_205 T) (S.aux_sym_205 T') - S.aux_sym_272 (u f) (g f) T T') ≤ S.aux_decl_345 T T' := by
  have coprime : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun f f' => Nat.Coprime (u f i) (u f' i) :=
    eventually_all.2 fun f => eventually_all.2 fun f' => eventually_all.2 fun ne => hd ne
  have lim := tendsto_finsetSum Finset.univ fun f _ =>
    (tendsto_nhds_lem_279 (hu f).1 (g f) T T').sub (tendsto_nhds_lem_212 (hu f).1 (hu f).2 T T')
  simp only [← sub_div, ← Finset.sum_div] at lim
  exact aux_le_lem_8031 lim (h.tendsto_nhds_lem_54 h') (coprime.mono fun i hi =>
    log_sum_le_of_coprime_lem (h.word i) (h'.word i) (fun f => aux_le_lem_5060 (hu f).2 i) hi)

end AuxStruct10
end aux_sym_4249.AuxNs1028
