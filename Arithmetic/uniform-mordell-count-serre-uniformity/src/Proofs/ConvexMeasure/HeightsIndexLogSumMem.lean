module

public import Proofs.ConvexMeasure.HeightsSumMem1092
import Proofs.CoreArithmetic.HeightsTendstoLogEq
import Proofs.CoreArithmetic.CoreArithmeticNs3746CoreArithmetic2672

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666 ConvexMeasureNs2062

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.MatrixLinearNs1734}
variable {u : ℕ → ℕ} {g : ℝ}

section Index
variable {m : ℕ} {φ : ℝ} {U U' h_step_hyp_4496 : S.A.M.Sub Unit}

private theorem log_sum_mem_lem_46 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

private theorem log_sum_le_of_prime_lem_58 {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

private theorem convex_measure_le_of_prime_lem_2 (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

theorem log_le_lem_220 : 0 ≤ S.logSumDef_22 m φ U U' :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

theorem log_le_lem_1318 (hφ : 0 ≤ φ) : S.logSumDef_22 m φ U U' ≤ Real.log m * φ * rel U U' := by
  rw [log_sum_mem_lem_46]
  exact log_sum_le_of_prime_lem_58 fun ℓ => CoreArithmeticNs3746.core_arithmetic_le_lem_6172 ℓ (convex_measure_le_of_prime_lem_2 hφ ℓ) U U'

theorem log_sum_le_lem_120 (hφ : 0 ≤ φ) : S.logSumDef_22 m φ U h_step_hyp_4496 ≤ S.logSumDef_22 m φ U U' + S.logSumDef_22 m φ U' h_step_hyp_4496 := by
  simp only [logSumDef_22, ← Finset.sum_add_distrib, ← mul_add]
  exact log_sum_le_of_prime_lem_58 fun ℓ => CoreArithmeticNs3746.core_arithmetic_le_lem_2130 ℓ (convex_measure_le_of_prime_lem_2 hφ ℓ) U U' h_step_hyp_4496

theorem log_sum_le_lem_56 (hφ : 0 ≤ φ) (h : S.A.ConvexMeasureNs104 U) (h' : S.A.ConvexMeasureNs104 U') : S.logSumDef_22 m φ (U ⊔ U') h_step_hyp_4496 ≤
    S.logSumDef_22 m φ U h_step_hyp_4496 + S.logSumDef_22 m φ U' h_step_hyp_4496 + ∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ * S.A.matrixPrimeDef_8 ℓ U U' := by
  simp only [logSumDef_22, ← Finset.sum_add_distrib, ← mul_add]
  exact log_sum_le_of_prime_lem_58 fun ℓ => CoreArithmeticNs3746.core_arithmetic_le_lem_868 ℓ S.d (convex_measure_le_of_prime_lem_2 hφ ℓ) h h' h_step_hyp_4496

theorem log_sum_le_lem_20 (hφ : 0 ≤ φ) (h : S.A.ConvexMeasureNs104 U) (h' : S.A.ConvexMeasureNs104 U') : S.logSumDef_22 m φ h_step_hyp_4496 (U ⊓ U') ≤
    S.logSumDef_22 m φ h_step_hyp_4496 U + S.logSumDef_22 m φ h_step_hyp_4496 U' + ∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ * S.A.matrixPrimeDef_8 ℓ U U' := by
  simp only [logSumDef_22, ← Finset.sum_add_distrib, ← mul_add]
  exact log_sum_le_of_prime_lem_58 fun ℓ => CoreArithmeticNs3746.core_arithmetic_le_lem_156 ℓ S.d (convex_measure_le_of_prime_lem_2 hφ ℓ) h h' h_step_hyp_4496

theorem log_sum_le_lem_62 (hφ : 0 ≤ φ) (h : S.A.ConvexMeasureNs104 U) (h' : S.A.ConvexMeasureNs104 U') :
    Real.log m * φ * rel U U' - S.logSumDef_22 m φ U U' ≤ ∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ * S.A.matrixPrimeDef_8 ℓ U U' := by
  rw [sub_le_iff_le_add', log_sum_mem_lem_46]
  simp only [logSumDef_22, ← Finset.sum_add_distrib, ← mul_add]
  exact log_sum_le_of_prime_lem_58 fun ℓ => CoreArithmeticNs3746.core_arithmetic_le_lem_3806 ℓ S.d (convex_measure_le_of_prime_lem_2 hφ ℓ) h h'

private theorem log_prime_sum_le_lem_30 (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ * S.A.matrixPrimeDef_8 ℓ U U' :=
  mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

theorem log_prime_prop_lem_2 (h : S.A.ConvexMeasureNs104 U) (h' : S.A.ConvexMeasureNs104 U') (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * S.A.matrixPrimeDef_8 ℓ U U' ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.matrixPrimeDef_8 ℓ U U' :=
  (CoreArithmeticNs3746.log_prime_eq_lem_2 S.d h h').sum_le_tsum s fun ℓ _ => log_prime_sum_le_lem_30 ℓ

private theorem log_prime_prop_of_coprime_lem (h : S.A.ConvexMeasureNs104 U) (h' : S.A.ConvexMeasureNs104 U') {ι : Type} [Fintype ι] {m : ι → ℕ} {φ : ι → ℝ}
    (hφ : ∀ f, 0 ≤ φ f) (hm : Pairwise fun f f' => Nat.Coprime (m f) (m f')) :
    ∑ f, (Real.log (m f) * φ f * rel U U' - S.logSumDef_22 (m f) (φ f) U U') ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.matrixPrimeDef_8 ℓ U U' := by
  classical
  have lin_indep_submodule_disjoint_exists_lem : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => coreArithmeticDef_100 (m f) := fun f _ f' _ ne =>
    Finset.disjoint_left.2 fun ℓ hℓ h_le_hyp_8414 => Finset.disjoint_left.1 (hm ne).disjoint_primeFactors
      (Finset.mem_subtype.1 hℓ) (Finset.mem_subtype.1 h_le_hyp_8414)
  refine (Finset.sum_le_sum fun f _ => log_sum_le_lem_62 (hφ f) h h').trans ?_
  rw [← Finset.sum_biUnion lin_indep_submodule_disjoint_exists_lem]
  exact log_prime_prop_lem_2 h h' _

end Index

private theorem convex_measure_eventually_lem_100 : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) * R.J i :=
  S.tendsto_log_eventually_lem_8.mono fun _ h => mul_pos (zero_lt_one.trans_le h.1) (zero_lt_one.trans_le h.2)

private theorem tendsto_eventually_lem_18 (hg : 0 ≤ g) (i : ℕ) : 0 ≤ g * S.lam i := mul_nonneg hg (Nat.cast_nonneg _)

private theorem convex_measure_le_of_tendsto_lem_36 {f f' : ℕ → ℝ} {a a' : ℝ}
    (h : Tendsto (fun i => f i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a))
    (h' : Tendsto (fun i => f' i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a'))
    (le : ∀ᶠ i in (R.U : Filter ℕ), f i ≤ f' i) : a ≤ a' :=
  le_of_tendsto_of_tendsto h h' <| by
    filter_upwards [le, S.convex_measure_eventually_lem_100] with i hi pos using div_le_div_of_nonneg_right hi pos.le

private theorem tendsto_eq_lem_582 (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (g : ℝ) (T T' : S.MatrixLinearNs1734) :
    Tendsto (fun i => Real.log (u i) * (g * S.lam i) * rel (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ)
      (𝓝 ((CoreArithmeticNs226.fin u).depth R * g * rel (S.IsSubmoduleIffPred T) (S.IsSubmoduleIffPred T'))) := by
  refine ((hu.tendsto_log_eq_lem_6.mul_const g).mul (S.IrredStruct2.tendsto_eq_lem_432 T T')).congr' ?_
  filter_upwards [S.tendsto_log_eventually_lem_8] with i ⟨h₁, h₂⟩
  simp only [CoreArithmeticNs226.u]
  field_simp

theorem tendsto_eq_lem_428 (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hg : 0 ≤ g) (T T' : S.MatrixLinearNs1734) : Tendsto
    (fun i => S.logSumDef_22 (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.mvpolyPolySuppDef u g T T')) := by
  refine tendsto_eq_lem_214 R.U (C := (CoreArithmeticNs226.fin u).depth R * g * rel (S.IsSubmoduleIffPred T) (S.IsSubmoduleIffPred T') + 1) ?_
  filter_upwards [(tendsto_eq_lem_582 hu g T T').eventually_le_const (lt_add_one _), S.convex_measure_eventually_lem_100] with i hi pos
  rw [abs_of_nonneg (div_nonneg log_le_lem_220 pos.le)]
  exact (div_le_div_of_nonneg_right (log_le_lem_1318 (tendsto_eventually_lem_18 hg i)) pos.le).trans hi

theorem witt_subspace_le_lem_564 (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hg : 0 ≤ g) (T T' : S.MatrixLinearNs1734) :
    S.mvpolyPolySuppDef u g T T' ≤ (CoreArithmeticNs226.fin u).depth R * g * rel (S.IsSubmoduleIffPred T) (S.IsSubmoduleIffPred T') :=
  convex_measure_le_of_tendsto_lem_36 (tendsto_eq_lem_428 hu hg T T') (tendsto_eq_lem_582 hu g T T') (.of_forall fun i => log_le_lem_1318 (tendsto_eventually_lem_18 hg i))

theorem convex_measure_le_lem_3394 (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hg : 0 ≤ g) (T T' T'' : S.MatrixLinearNs1734) :
    S.mvpolyPolySuppDef u g T T'' ≤ S.mvpolyPolySuppDef u g T T' + S.mvpolyPolySuppDef u g T' T'' :=
  convex_measure_le_of_tendsto_lem_36 (tendsto_eq_lem_428 hu hg T T'')
    (((tendsto_eq_lem_428 hu hg T T').add (tendsto_eq_lem_428 hu hg T' T'')).congr fun _ => (add_div _ _ _).symm)
    (.of_forall fun i => log_sum_le_lem_120 (tendsto_eventually_lem_18 hg i))

theorem convex_measure_eq_lem_5342 (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hg : 0 ≤ g) {V V' : S.MatrixLinearNs1734} (e : S.IsSubmoduleIffPred T = S.IsSubmoduleIffPred V) (e' : S.IsSubmoduleIffPred T' = S.IsSubmoduleIffPred V') :
    S.mvpolyPolySuppDef u g T T' = S.mvpolyPolySuppDef u g V V' := by
  have key : ∀ {T T' V V' : S.MatrixLinearNs1734}, S.IsSubmoduleIffPred T = S.IsSubmoduleIffPred V → S.IsSubmoduleIffPred T' = S.IsSubmoduleIffPred V' → S.mvpolyPolySuppDef u g T T' ≤ S.mvpolyPolySuppDef u g V V' :=
    fun {T T' V V'} e e' => by
      have h₁ := witt_subspace_le_lem_564 hu hg T V
      have h₂ := witt_subspace_le_lem_564 hu hg V' T'
      rw [convex_measure_eq_zero_lem_766 e.le, mul_zero] at h₁
      rw [convex_measure_eq_zero_lem_766 e'.ge, mul_zero] at h₂
      linarith [convex_measure_le_lem_3394 hu hg T V T', convex_measure_le_lem_3394 hu hg V V' T']
  exact (key e e').antisymm (key e.symm e'.symm)

theorem WittSubspaceNs282.convex_measure_le_lem_860 (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hg : 0 ≤ g) (V : S.MatrixLinearNs1734) :
    S.mvpolyPolySuppDef u g (T ⊔ T') V ≤ S.mvpolyPolySuppDef u g T V + S.mvpolyPolySuppDef u g T' V + S.logPrimeSumDef T T' :=
  convex_measure_le_of_tendsto_lem_36 (tendsto_eq_lem_428 hu hg (T ⊔ T') V)
    ((((tendsto_eq_lem_428 hu hg T V).add (tendsto_eq_lem_428 hu hg T' V)).add (h.tendsto_log_prime_eq_lem h')).congr fun _ => by
      rw [← add_div, ← add_div])
    (.of_forall fun i => (log_sum_le_lem_56 (tendsto_eventually_lem_18 hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (log_prime_prop_lem_2 (h.word i) (h'.word i) _)))

theorem WittSubspaceNs282.convex_measure_le_lem_2098 (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hg : 0 ≤ g) (V : S.MatrixLinearNs1734) :
    S.mvpolyPolySuppDef u g V (T ⊓ T') ≤ S.mvpolyPolySuppDef u g V T + S.mvpolyPolySuppDef u g V T' + S.logPrimeSumDef T T' :=
  convex_measure_le_of_tendsto_lem_36 (tendsto_eq_lem_428 hu hg V (T ⊓ T'))
    ((((tendsto_eq_lem_428 hu hg V T).add (tendsto_eq_lem_428 hu hg V T')).add (h.tendsto_log_prime_eq_lem h')).congr fun _ => by
      rw [← add_div, ← add_div])
    (.of_forall fun i => (log_sum_le_lem_20 (tendsto_eventually_lem_18 hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (log_prime_prop_lem_2 (h.word i) (h'.word i) _)))

theorem WittSubspaceNs282.sum_le_lem_496 (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ}
    (hu : ∀ f, (CoreArithmeticNs226.fin (u f)).ConvexMeasureSitesNs2 R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (CoreArithmeticNs226.fin (u f)).ArtinGaloisNs2326 R (.fin (u f'))) :
    ∑ f, ((CoreArithmeticNs226.fin (u f)).depth R * g f * rel (S.IsSubmoduleIffPred T) (S.IsSubmoduleIffPred T') - S.mvpolyPolySuppDef (u f) (g f) T T') ≤ S.logPrimeSumDef T T' := by
  have coprime : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun f f' => Nat.Coprime (u f i) (u f' i) :=
    eventually_all.2 fun f => eventually_all.2 fun f' => eventually_all.2 fun ne => hd ne
  have lim := tendsto_finsetSum Finset.univ fun f _ =>
    (tendsto_eq_lem_582 (hu f).1 (g f) T T').sub (tendsto_eq_lem_428 (hu f).1 (hu f).2 T T')
  simp only [← sub_div, ← Finset.sum_div] at lim
  exact convex_measure_le_of_tendsto_lem_36 lim (h.tendsto_log_prime_eq_lem h') (coprime.mono fun i hi =>
    log_prime_prop_of_coprime_lem (h.word i) (h'.word i) (fun f => tendsto_eventually_lem_18 (hu f).2 i) hi)

end ConvexMeasureNs30
end PlacedTensorLiouville.Heights
