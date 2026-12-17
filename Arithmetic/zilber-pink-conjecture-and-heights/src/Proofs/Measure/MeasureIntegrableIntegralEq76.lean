module
public import Proofs.Measure.MeasurableMeasureZmod70
public import Proofs.Measure.MeasureEventuallyFilterLe58
public import Proofs.Finset.LogNnrealFinsetLe4
public import Proofs.Prime.PrimeLogFinsetLe16
public import Proofs.Measure.MeasureMatrixDetEq11
public import Proofs.Measure.MeasureDistLogMem
public import Proofs.Matrix.MatrixLogFinsetLe4
public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Measure.MeasurePolyMatrixEq20
public import Proofs.Finset.EnnrealFinsetMultisetLe
public import Proofs.Measure.MeasureIntegrableIntegralLe73

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace MeasureIntegrableNs16
open aux_sym_279 aux_sym_10033

variable {A : aux_sym_279} (d : AuxNs273 A) {k : ℕ} (E : aux_sym_279.AuxNs3693 A k)

theorem log_eq_lem_96 {Q : ℕ} (hQ : 1 ≤ Q) : ht ((Q : ℤ), (1 : ℤ)) = Real.log Q := by
  simp [ht, Int.natAbs_natCast, Nat.max_eq_left hQ]

theorem aux_lem_13978 {p : ℤ × ℤ} (hc : IsCoprime p.1 p.2) (hp : E.aux_sym_10349 (aux_sym_154 p)) {j : ℕ} (hj : j < 2 * E.aux_sym_5734)
    (s : Finset Nat.Primes) :
    d.deg (E.aux_decl_973 (j + 1)) - d.deg (E.aux_decl_973 j) + aux_sym_3844.aux_sym_6360 (E.aux_decl_973 j) * ht p -
        j * ht p * aux_sym_3844.aux_sym_6360 ((E.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j)) +
        ∑ ℓ ∈ s, Real.log ℓ * A.aux_sym_9836 ℓ (aux_sym_8762 p (j + 1)) (E.aux_decl_973 (j + 1)) -
        2 * aux_sym_9945 (2 * j + 1) - 3 * aux_sym_9945 (4 * E.aux_sym_5734 + 1) ≤
      d.deg ((E.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j)) := by
  have hw : ∀ e, A.AuxNs457 (E.aux_decl_973 e) := fun e => aux_sym_279.aux_lem_26930 E.toAuxStruct29 E.fin e
  have h1 := d.log_sum_le_of_matrix_lem (ν := AuxNs3.triv A) (aux_sym_8762 p (j + 1)) (hw (j + 1)) s
    (by simp [AuxNs3.triv])
  have h2 := AuxNs4796.aux_le_lem_4700 d (AuxNs3.triv A) hc (hw j)
  have h3 := AuxNs4796.aux_le_lem_6139 d E hc hp hj
  rw [AuxNs4796.aux_eq_lem_1661 E hp j, AuxNs4796.aux_eq_lem_13550 E hp j] at h1
  simp only [AuxNs273.aux_eq_lem_12969] at h1 h2
  linarith

theorem aux_eq_lem_2703 {p : ℤ × ℤ} (hp : E.aux_sym_10349 (aux_sym_154 p)) (j : ℕ) :
    aux_sym_3844.aux_sym_6360 ((E.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j)) = E.aux_sym_7793 (j + 1) := by
  rw [← AuxNs4796.aux_eq_lem_13550 E hp j]
  have h0 : aux_sym_154 p ≠ 0 := hp.1
  have := (E.toAuxStruct29.aux_sym_7152 (j + 1)).aux_sym_5305 h0
  rw [E.toAuxStruct29.aux_eq_lem_3714 (j + 1) hp, E.toAuxStruct29.aux_eq_lem_9195] at this
  simpa [aux_sym_279.aux_sym_4418, AuxNs4796.aux_eq_lem_2212] using this

theorem aux_eq_lem_10402 (j : ℕ) : aux_sym_3844.aux_sym_6360 (E.aux_decl_973 (j + 1)) = aux_sym_3844.aux_sym_6360 (E.aux_decl_973 j) + E.aux_sym_7793 (j + 1) := by
  simp [aux_sym_10033.AuxStruct29.aux_sym_7793]

theorem aux_le_lem_6517 (e : ℕ) : e * E.aux_sym_7793 e - (E.toAuxStruct29.aux_sym_7152 e).aux_sym_92 ≤ aux_sym_3844.aux_sym_6360 (E.toAuxStruct29.aux_sym_10797 e e) := by
  have hm := (E.toAuxStruct29.aux_sym_7152 e).aux_mono_lem_150
  have ht := (E.toAuxStruct29.aux_lem_24474 e).tendsto_nhds_lem_8
  have := hm.ge_of_tendsto ht e
  rw [E.toAuxStruct29.aux_eq_lem_9195] at this
  have hb : (E.toAuxStruct29.aux_sym_7152 e).b e = E.toAuxStruct29.aux_sym_10797 e e := rfl
  rw [hb] at this
  linarith

theorem finset_sum_eq_lem_61 {p : ℤ × ℤ} (hc : IsCoprime p.1 p.2) (hp : E.aux_sym_10349 (aux_sym_154 p)) :
    d.D (E.aux_sym_347 (aux_sym_154 p)) = ∑ j ∈ Finset.range (2 * E.aux_sym_5734), -d.deg ((E.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j)) := by
  have := AuxNs2280.finset_sum_lem_16 d E hc
  rwa [E.toAuxStruct29.aux_eq_lem_13012 hp] at this

theorem sum_le_lem_13 {p : ℚ × ℚ} (hp : p ≠ 0) :
    E.aux_sym_228.aux_sym_92 ≤ ∑ v, aux_sym_6129 (E.z v) (E.aux_sym_228.aux_sym_347 (-(E.g v 0 1), E.g v 0 0)) - aux_sym_2804 (E.aux_sym_228.aux_sym_347 p) ^ 2 := by
  have h1 := E.toAuxStruct29.aux_eq_lem_4728
  have h2 := E.aux_sym_228.aux_eq_lem_7502 hp
  have h3 : ∀ v, E.aux_sym_228.matrixDef_241 (E.g v) (E.z v) (E.R v) ≤ aux_sym_6129 (E.z v) (E.aux_sym_228.aux_sym_347 (-(E.g v 0 1), E.g v 0 0)) :=
    fun v => (aux_sym_10033.aux_le_lem_914 (E.det v) E.aux_sym_228 (E.z v) (E.R v) (E.int v)).2
  simp only [aux_sym_10033.AuxStruct29.AuxNs6552] at h1
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h3 v
  linarith

theorem log_sum_le_lem_21 (hR : 1 ≤ E.aux_sym_5734) :
    ∑ v, -d.D (E.z v) - 90 * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) ≤ d.deg (E.aux_decl_973 (2 * E.aux_sym_5734)) := by
  have := AuxNs6798.log_sum_le_of_finset_lem_21 E d hR (e := 2 * E.aux_sym_5734) (by omega) ∅
  simpa using this

theorem aux_eq_zero_lem_2098 : d.deg (E.aux_decl_973 0) = 0 := by
  have : E.aux_decl_973 0 = ⊥ := Subtype.ext (Subsingleton.elim _ _)
  rw [this, ← AuxNs273.aux_eq_lem_12969 d, AuxNs273.aux_eq_zero_lem_23]

theorem aux_eq_lem_16355 (hg : ∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : ℤ); 0, 1]) (Q : ℕ) (v : Fin k) :
    E.u v ((Q : ℤ), (1 : ℤ)) = (Q : ℤ) + (v : ℕ) := by
  simp [aux_sym_279.AuxNs3693.u, hg v]

theorem log_finset_le_lem_16 (d : AuxNs273 A) (hg : ∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) {e : ℕ} (he₁ : 1 ≤ e)
    (he : e ≤ 2 * E.aux_sym_5734) :
    ∃ s : Finset Nat.Primes, Real.log Q * (aux_sym_3844.aux_sym_6360 (E.aux_sym_10797 e e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e)) ≤
      ∑ ℓ ∈ s, Real.log ℓ * A.aux_sym_9836 ℓ (aux_sym_8762 ((Q : ℤ), (1 : ℤ)) e) (E.aux_decl_973 e) := by
  have hc : IsCoprime ((Q : ℤ), (1 : ℤ)).1 ((Q : ℤ), (1 : ℤ)).2 := isCoprime_one_right
  have hp : E.aux_sym_10349 (aux_sym_154 ((Q : ℤ), (1 : ℤ))) := AuxNs284.aux_lem_29916 E hg hQ
  obtain ⟨c, hc0, hcs, hτ⟩ := ennreal_sum_le_lem_2 E hc hp he₁ he
  set s : Finset Nat.Primes := Finset.univ.biUnion fun v =>
    (AuxNs4796.aux_lem_31494 (AuxNs4796.aux_ne_zero_lem_900 E hp v)).toFinset with hs
  refine ⟨s, ?_⟩
  have hw : A.AuxNs457 (E.aux_decl_973 e) := aux_sym_279.aux_lem_26930 E.toAuxStruct29 E.fin e
  have hfin : ∀ ℓ : Nat.Primes, A.matrixEnnrealNnrealDef_2 ℓ (aux_sym_8762 ((Q : ℤ), (1 : ℤ)) e) (E.aux_decl_973 e) ≠ ⊤ :=
    fun ℓ => aux_sym_279.aux_ne_lem_227 ℓ (d.summable _ _ hw)
  have h1 : ∀ ℓ : Nat.Primes, ∑ v, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * c v ≤
      A.aux_sym_9836 ℓ (aux_sym_8762 ((Q : ℤ), (1 : ℤ)) e) (E.aux_decl_973 e) := fun ℓ => by
    rw [aux_sym_279.eq_of_matrix_lem_838]
    exact (ENNReal.ofReal_le_iff_le_toReal (hfin ℓ)).1 (hτ ℓ)
  have aux_sym_5417 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h2 : ∀ v, Real.log Q ≤ ∑ ℓ ∈ s, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * Real.log ℓ := by
    intro v
    rw [AuxNs4796.log_sum_eq_of_finset_lem_7 (s := s) (u := E.u v ((Q : ℤ), (1 : ℤ))) (fun ℓ hℓ => by
      rw [hs, Finset.mem_biUnion]
      exact ⟨v, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 hℓ⟩)]
    rw [aux_eq_lem_16355 E hg Q v]
    apply Real.log_le_log (by exact_mod_cast hQ)
    push_cast
    rw [abs_of_nonneg (by positivity)]
    linarith [(Nat.cast_nonneg (v : ℕ) : (0 : ℝ) ≤ (v : ℕ))]
  calc Real.log Q * (aux_sym_3844.aux_sym_6360 (E.aux_sym_10797 e e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e)) = ∑ v, c v * Real.log Q := by
        rw [← hcs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => mul_comm _ _
    _ ≤ ∑ v, c v * ∑ ℓ ∈ s, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * Real.log ℓ :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h2 v) (hc0 v)
    _ = ∑ ℓ ∈ s, Real.log ℓ * ∑ v, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * c v := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ ℓ ∈ s, Real.log ℓ * A.aux_sym_9836 ℓ (aux_sym_8762 ((Q : ℤ), (1 : ℤ)) e) (E.aux_decl_973 e) :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h1 ℓ) (aux_sym_5417 ℓ)

theorem aux_lem_27594 {m m' : ℕ} (hm : 1 ≤ m) (h : m ≤ m') : aux_sym_9945 m ≤ aux_sym_9945 m' := by
  unfold aux_sym_9945
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmm : (m : ℝ) ≤ m' := by exact_mod_cast h
  have hl : Real.log (2 * m) ≤ Real.log (2 * m') := Real.log_le_log (by positivity) (by linarith)
  have h_step_17229 : 0 ≤ Real.log (2 * m) := Real.log_nonneg (by linarith)
  exact mul_le_mul hmm hl h_step_17229 (by linarith)

theorem log_le_lem_662 (hg : ∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) {j : ℕ}
    (hj : j < 2 * E.aux_sym_5734) :
    d.deg (E.aux_decl_973 (j + 1)) - d.deg (E.aux_decl_973 j) - Real.log Q * (E.toAuxStruct29.aux_sym_7152 (j + 1)).aux_sym_92 -
        5 * aux_sym_9945 (4 * E.aux_sym_5734 + 1) ≤ d.deg ((E.aux_sym_347 (aux_sym_154 ((Q : ℤ), (1 : ℤ)))).step (E.aux_sym_5734 - j)) := by
  have hc : IsCoprime ((Q : ℤ), (1 : ℤ)).1 ((Q : ℤ), (1 : ℤ)).2 := isCoprime_one_right
  have hp : E.aux_sym_10349 (aux_sym_154 ((Q : ℤ), (1 : ℤ))) := AuxNs284.aux_lem_29916 E hg hQ
  obtain ⟨s, hs⟩ := log_finset_le_lem_16 E d hg hQ (e := j + 1) (by omega) (by omega)
  have h := aux_lem_13978 d E hc hp hj s
  rw [aux_eq_lem_2703 E hp j, log_eq_lem_96 hQ] at h
  have h3 := aux_le_lem_6517 E (j + 1)
  have h4 := aux_eq_lem_10402 E j
  have hm : aux_sym_9945 (2 * j + 1) ≤ aux_sym_9945 (4 * E.aux_sym_5734 + 1) := aux_lem_27594 (by omega) (by omega)
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have h5 := mul_le_mul_of_nonneg_left h3 hL
  push_cast at h5 h
  nlinarith

theorem aux_eq_lem_14208 {j : ℕ} {a : ℝ} (ha : a ∈ Set.Ioc ((E.aux_sym_5734 : ℝ) - j - 1) (E.aux_sym_5734 - j)) :
    E.toAuxStruct29.aux_sym_204 a = j + 1 := by
  have hc : ⌈a⌉ = (E.aux_sym_5734 : ℤ) - j := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [ha.1, ha.2]
  simp only [aux_sym_10033.AuxStruct29.aux_sym_204, hc]
  omega

theorem finset_sum_le_lem_48 : ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (E.toAuxStruct29.aux_sym_7152 (j + 1)).aux_sym_92 ≤ E.aux_sym_228.aux_sym_92 := by
  set f : ℝ → ℝ := fun a => (E.aux_sym_228.step a).aux_sym_92 with hf
  have aux_sym_706 : ∀ a, 0 ≤ f a := fun a => aux_sym_10033.AuxNs4727.aux_le_lem_6648 _
  have hint : Integrable f := aux_sym_10033.AuxNs6356.integrable_lem_10 E.aux_sym_228
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((E.aux_sym_5734 : ℝ) - j - 1) (E.aux_sym_5734 - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * E.aux_sym_5734)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    simp only [hs, Set.mem_Ioc] at hx hy
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  have aux_sym_1515 : ∀ j, ∫ a in s j, f a = (E.toAuxStruct29.aux_sym_7152 (j + 1)).aux_sym_92 := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (E.toAuxStruct29.aux_sym_7152 (j + 1)).aux_sym_92)
      (fun a ha => by simp only [hf]; rw [show E.aux_sym_228.step a = E.toAuxStruct29.aux_sym_7152 (E.toAuxStruct29.aux_sym_204 a) from rfl,
        aux_eq_lem_14208 E ha])]
    simp [setIntegral_const, Real.volume_real_Ioc]
  calc ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (E.toAuxStruct29.aux_sym_7152 (j + 1)).aux_sym_92
      = ∑ j ∈ Finset.range (2 * E.aux_sym_5734), ∫ a in s j, f a := Finset.sum_congr rfl fun j _ => (aux_sym_1515 j).symm
    _ = ∫ a in ⋃ j ∈ Finset.range (2 * E.aux_sym_5734), s j, f a :=
        (integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn).symm
    _ ≤ ∫ a, f a := setIntegral_le_integral hint (Filter.Eventually.of_forall aux_sym_706)
    _ = E.aux_sym_228.aux_sym_92 := rfl

end MeasureIntegrableNs16

theorem log_sum_le_lem_24 {A : aux_sym_279} {d : AuxNs273 A} (hA : d.aux_decl_646 2000) {k : ℕ} (E : aux_sym_279.AuxNs3693 A k)
    {R Q : ℕ} (hk : 1 ≤ k) (hR1 : 1 ≤ R) (hQ : 1 ≤ Q) (hR : ∀ v, E.R v = R) (hH : E.H = k)
    (hg : ∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : ℤ); 0, 1]) :
    d.D (E.aux_sym_347 (aux_sym_154 (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (∑ v, aux_sym_6129 (E.z v) (E.aux_sym_228.aux_sym_347 (aux_sym_154 (-((v : ℕ) : ℤ), 1))) -
        aux_sym_2804 (E.aux_sym_347 (aux_sym_154 (Q, 1))) ^ 2) +
      2000 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Real.log (4 * (k : ℝ) ^ 2 * R) := by
  classical
  set p : ℤ × ℤ := ((Q : ℤ), (1 : ℤ)) with h_step_12248
  have hc : IsCoprime p.1 p.2 := isCoprime_one_right
  have hp : E.aux_sym_10349 (aux_sym_154 p) := AuxNs284.aux_lem_29916 E hg hQ
  have h_step_10213 : E.aux_sym_5734 = k * R := by
    simp [aux_sym_10033.AuxStruct29.aux_sym_5734, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have h_step_12387 : 1 ≤ E.aux_sym_5734 := by rw [h_step_10213]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have hD := MeasureIntegrableNs16.finset_sum_eq_lem_61 d E hc hp
  have hsum : ∑ j ∈ Finset.range (2 * E.aux_sym_5734), -d.deg ((E.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j)) ≤
      ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (-(d.deg (E.aux_decl_973 (j + 1)) - d.deg (E.aux_decl_973 j)) +
        Real.log Q * (E.toAuxStruct29.aux_sym_7152 (j + 1)).aux_sym_92 + 5 * aux_sym_9945 (4 * E.aux_sym_5734 + 1)) :=
    Finset.sum_le_sum fun j hj => by
      have := MeasureIntegrableNs16.log_le_lem_662 d E hg hQ (Finset.mem_range.1 hj)
      linarith
  have h_step_24092 : ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (d.deg (E.aux_decl_973 (j + 1)) - d.deg (E.aux_decl_973 j)) =
      d.deg (E.aux_decl_973 (2 * E.aux_sym_5734)) - d.deg (E.aux_decl_973 0) := Finset.sum_range_sub (fun j => d.deg (E.aux_decl_973 j)) _
  have hrhs : ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (-(d.deg (E.aux_decl_973 (j + 1)) - d.deg (E.aux_decl_973 j)) +
        Real.log Q * (E.toAuxStruct29.aux_sym_7152 (j + 1)).aux_sym_92 + 5 * aux_sym_9945 (4 * E.aux_sym_5734 + 1)) =
      -(d.deg (E.aux_decl_973 (2 * E.aux_sym_5734)) - d.deg (E.aux_decl_973 0)) +
        Real.log Q * ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (E.toAuxStruct29.aux_sym_7152 (j + 1)).aux_sym_92 +
        ((2 * E.aux_sym_5734 : ℕ) : ℝ) * (5 * aux_sym_9945 (4 * E.aux_sym_5734 + 1)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, h_step_24092, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hrhs, ← hD] at hsum
  have hΓ := MeasureIntegrableNs16.log_sum_le_lem_21 d E h_step_12387
  rw [Finset.sum_neg_distrib] at hΓ
  have h_step_44099 := MeasureIntegrableNs16.aux_eq_zero_lem_2098 d E
  have aux_sym_4448 := MeasureIntegrableNs16.finset_sum_le_lem_48 E
  have h_step_24058 := MeasureIntegrableNs16.sum_le_lem_13 E (p := aux_sym_154 p) hp.1
  rw [E.toAuxStruct29.aux_eq_lem_13012 hp] at h_step_24058
  have aux_sym_10268 : ∀ v, (-(E.g v 0 1), E.g v 0 0) = aux_sym_154 (-((v : ℕ) : ℤ), 1) := fun v => by
    simp [E.cast v, hg v, aux_sym_9362, aux_sym_154]
  simp only [aux_sym_10268] at h_step_24058
  have h_step_33369 := AuxNs4796.aux_le_lem_7763 E.aux_sym_5734
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_46246 : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have h_step_22889 : (E.aux_sym_5734 : ℝ) = k * R := by exact_mod_cast h_step_10213
  have h_step_5067 : (E.H : ℝ) = k := by exact_mod_cast hH
  have h_step_25706 : 0 ≤ Real.log (4 * (k : ℝ) ^ 2 * R) := Real.log_nonneg (by nlinarith)
  have h_step_46586 : Real.log (2 * E.H * E.aux_sym_5734) ≤ Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [h_step_5067, h_step_22889]; exact Real.log_le_log (by positivity) (by nlinarith)
  have h_step_47213 : Real.log (2 * E.aux_sym_5734) ≤ Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [h_step_22889]; exact Real.log_le_log (by positivity) (by nlinarith)
  have hcast : ((2 * E.aux_sym_5734 : ℕ) : ℝ) = 2 * (E.aux_sym_5734 : ℝ) := by push_cast; ring
  rw [hcast] at h_step_33369 hsum
  have aux_sym_9068 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
  have hsq : (E.aux_sym_5734 : ℝ) ^ 2 = (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by rw [h_step_22889]; ring
  have hA : 90 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) ≤
      90 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [← hsq]; exact mul_le_mul_of_nonneg_left h_step_46586 (by positivity)
  have hB : 200 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.aux_sym_5734) ≤
      200 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [← hsq]; exact mul_le_mul_of_nonneg_left h_step_47213 (by positivity)
  have hC : 290 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (4 * (k : ℝ) ^ 2 * R) ≤
      2000 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Real.log (4 * (k : ℝ) ^ 2 * R) := by
    have : 290 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) ≤ 2000 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 := by
      have h_step_2433 : 0 ≤ (R : ℝ) ^ 2 := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right this h_step_25706
  have h_step_37786 := mul_le_mul_of_nonneg_left (aux_sym_4448.trans h_step_24058) hL
  rw [h_step_44099] at hsum
  linarith

end aux_sym_9833
