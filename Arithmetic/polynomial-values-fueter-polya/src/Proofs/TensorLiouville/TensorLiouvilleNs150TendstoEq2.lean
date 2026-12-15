module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart22
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTendsto26

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.TensorLiouvilleNs150
universe u
variable {R : Type} [CommRing R] {I : Type} (𝒰 : Ultrafilter I) (M : I → CoreArithmeticNs3730.{u} R)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem tendsto_eq_lem_2 (f : I → ℝ≥0∞) : Tendsto f 𝒰 (𝓝 (limUnder (𝒰 : Filter I) f)) :=
  tendsto_nhds_limUnder ⟨_, (𝒰.map f).le_nhds_lim⟩

def IsTendstoEqPred2 (A B : (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (M i).toCoreArithmeticNs170).Sub ι) : ℝ≥0∞ :=
  limUnder (𝒰 : Filter I) fun i => (M i).rel (CoreArithmeticNs170.matrixLinearDef_948 A i) (CoreArithmeticNs170.matrixLinearDef_948 B i)

theorem tendsto_eq_lem_76 (S T : ∀ i, (M i).toCoreArithmeticNs170.Sub ι) :
    Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (IsTendstoEqPred2 𝒰 M (CoreArithmeticNs170.IsSubmoduleIffPred52 S) (CoreArithmeticNs170.IsSubmoduleIffPred52 T))) := by
  rw [IsTendstoEqPred2, CoreArithmeticNs170.matrix_linear_eq_lem_2384, CoreArithmeticNs170.matrix_linear_eq_lem_2384]
  exact tendsto_eq_lem_2 𝒰 _

theorem tensor_liouville_eq_lem_540 : ConvexMeasureStruct74 (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (M i).toCoreArithmeticNs170) (IsTendstoEqPred2 𝒰 M) where
  convex_measure_eq_zero_lem_766 {ι _ A B} h := by
    obtain ⟨S, rfl⟩ := CoreArithmeticNs170.bij_eq_lem_42.2 A
    obtain ⟨T, rfl⟩ := CoreArithmeticNs170.bij_eq_lem_42.2 B
    refine tendsto_nhds_unique (tendsto_eq_lem_76 𝒰 M S T) ?_
    simp only [fun i => (M i).convex_measure_eq_zero_lem_766 (CoreArithmeticNs170.matrix_linear_iff_lem_296.1 h i), tendsto_const_nhds]
  prop_fld_2318 {ι _} A B := by
    obtain ⟨S, rfl⟩ := CoreArithmeticNs170.bij_eq_lem_42.2 A
    obtain ⟨T, rfl⟩ := CoreArithmeticNs170.bij_eq_lem_42.2 B
    rw [← CoreArithmeticNs170.matrix_linear_eq_lem_8580]
    refine tendsto_nhds_unique (tendsto_eq_lem_76 𝒰 M S (S ⊓ T)) ?_
    simpa only [Pi.inf_apply, CoreArithmeticNs3730.prop_fld_2318] using tendsto_eq_lem_76 𝒰 M S T
  rel_add {ι _ A B C} h h' := by
    obtain ⟨S, rfl⟩ := CoreArithmeticNs170.bij_eq_lem_42.2 A
    obtain ⟨T, rfl⟩ := CoreArithmeticNs170.bij_eq_lem_42.2 B
    obtain ⟨V, rfl⟩ := CoreArithmeticNs170.bij_eq_lem_42.2 C
    refine tendsto_nhds_unique (tendsto_eq_lem_76 𝒰 M S V) ?_
    simpa only [fun i => (M i).rel_add (CoreArithmeticNs170.matrix_linear_iff_lem_296.1 h i) (CoreArithmeticNs170.matrix_linear_iff_lem_296.1 h' i)] using
      (tendsto_eq_lem_76 𝒰 M S T).add (tendsto_eq_lem_76 𝒰 M T V)
  rel_map {ι κ _ _} t A B := by
    obtain ⟨S, rfl⟩ := CoreArithmeticNs170.bij_eq_lem_42.2 A
    obtain ⟨T, rfl⟩ := CoreArithmeticNs170.bij_eq_lem_42.2 B
    rw [← CoreArithmeticNs170.matrix_eq_lem_1476, ← CoreArithmeticNs170.matrix_linear_eq_lem_7894, ← CoreArithmeticNs170.matrix_linear_eq_of_matrix_lem_1148]
    refine tendsto_nhds_unique (tendsto_eq_lem_76 𝒰 M _ T) ?_
    simpa only [Pi.sup_apply, CoreArithmeticNs3730.rel_map] using tendsto_eq_lem_76 𝒰 M S fun i => (T i).tensorLiouvilleDef_10 t

abbrev pre : CoreArithmeticNs3730.{u} R := CoreArithmeticNs3730.convexMeasureDef_16 (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (M i).toCoreArithmeticNs170) (IsTendstoEqPred2 𝒰 M) (tensor_liouville_eq_lem_540 𝒰 M)

def sym (N : CoreArithmeticNs3730.{u} R) (A B : N.toCoreArithmeticNs170.Sub ι) : ℝ≥0∞ := N.rel A B + N.rel B A

theorem tendsto_le_lem_36 (N : CoreArithmeticNs3730.{u} R) (A B C : N.toCoreArithmeticNs170.Sub ι) : sym N A C ≤ sym N A B + sym N B C := by
  rw [sym, sym, sym, add_add_add_comm, add_comm (N.rel B A)]
  exact add_le_add (N.convex_measure_le_lem_2974 A B C) (N.convex_measure_le_lem_2974 C B A)

theorem tendsto_eq_lem_186 (S T : ∀ i, (M i).toCoreArithmeticNs170.Sub ι) :
    Tendsto (fun i => sym (M i) (S i) (T i)) 𝒰 (𝓝 (sym (pre 𝒰 M) (CoreArithmeticNs170.IsSubmoduleIffPred52 S) (CoreArithmeticNs170.IsSubmoduleIffPred52 T))) :=
  (tendsto_eq_lem_76 𝒰 M S T).add (tendsto_eq_lem_76 𝒰 M T S)

theorem tensor_liouville_le_of_tendsto_lem {N : CoreArithmeticNs3730.{u} R} {T : ℕ → N.toCoreArithmeticNs170.Sub ι} {B : N.toCoreArithmeticNs170.Sub ι}
    (hB : Tendsto (fun n => sym N (T n) B) atTop (𝓝 0)) {j : ℕ} {δ : ℝ≥0∞}
    (h : ∀ n ≥ j, sym N (T j) (T n) ≤ δ) : sym N (T j) B ≤ δ := by
  refine ge_of_tendsto (x := atTop) (f := fun n => δ + sym N (T n) B) (by simpa using hB.const_add δ) ?_
  exact (eventually_ge_atTop j).mono fun n hn => (tendsto_le_lem_36 N _ _ _).trans (add_le_add (h n hn) le_rfl)

theorem tensor_liouville_le_of_tendsto_lem_2 {N : CoreArithmeticNs3730.{u} R} (T : ℕ → N.toCoreArithmeticNs170.Sub ι) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (m : ℕ∞) (hm : m = ⊤ → N.CompleteVarieties) (h : ∀ n : ℕ, n < m → ∀ j ≤ n, sym N (T j) (T n) ≤ δ j) :
    ∃ B, ∀ j : ℕ, j < m → sym N (T j) B ≤ δ j := by
  induction m using ENat.recTopCoe with
  | top =>
    have tail : ∀ j, ∀ n ≥ j, sym N (T j) (T n) ≤ δ j := fun j n hn => h n (ENat.natCast_lt_top n) j hn
    obtain ⟨B, hB⟩ := (hm rfl).tendsto_eq_lem_416 T fun ε hε => by
      obtain ⟨k, hk⟩ := (ENNReal.tendsto_atTop_zero.1 hδ) ε hε
      refine ⟨k, fun a ha b hb => ?_⟩
      rcases le_total a b with l | l
      · exact (le_self_add.trans (tail a b l)).trans (hk a ha)
      · exact (le_add_self.trans (tail b a l)).trans (hk b hb)
    exact ⟨B, fun j _ => tensor_liouville_le_of_tendsto_lem hB (tail j)⟩
  | coe m =>
    refine ⟨T (m - 1), fun j hj => ?_⟩
    have hj' : j < m := by exact_mod_cast hj
    exact h (m - 1) (by exact_mod_cast (by omega : m - 1 < m)) j (by omega)

theorem tensor_liouville_exists_of_tendsto_lem (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).CompleteVarieties)
    (S : ℕ → ∀ i, (M i).toCoreArithmeticNs170.Sub ι) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ n, ∀ j ≤ n, sym (pre 𝒰 M) (CoreArithmeticNs170.IsSubmoduleIffPred52 (S j)) (CoreArithmeticNs170.IsSubmoduleIffPred52 (S n)) < δ j) :
    ∃ B, ∀ j, sym (pre 𝒰 M) (CoreArithmeticNs170.IsSubmoduleIffPred52 (S j)) B ≤ δ j := by
  obtain ⟨s, hs, hc⟩ := hc
  have sum_ne_zero_of_abs_lem : ∀ n, ∀ᶠ i in (𝒰 : Filter I), ∀ j ≤ n, sym (M i) (S j i) (S n i) ≤ δ j := fun n =>
    (Set.finite_le_nat n).eventually_all.2 fun j hj =>
      ((tendsto_eq_lem_186 𝒰 M (S j) (S n)).eventually_lt_const (h n j hj)).mono fun _ => le_of_lt
  obtain ⟨m, hm, hp⟩ := tensor_liouville_lt_lem_42 𝒰 (fun n i => i ∈ s n ∧ ∀ j ≤ n, sym (M i) (S j i) (S n i) ≤ δ j)
    fun n => Eventually.and (hs n) (sum_ne_zero_of_abs_lem n)
  choose B hB using fun i => tensor_liouville_le_of_tendsto_lem_2 (fun n => S n i) hδ (m i)
    (fun e => hc i fun n => (hp i n (e ▸ ENat.natCast_lt_top n)).1) fun n hn => (hp i n hn).2
  refine ⟨CoreArithmeticNs170.IsSubmoduleIffPred52 B, fun j => le_of_tendsto (tendsto_eq_lem_186 𝒰 M (S j) B) ?_⟩
  exact (hm (j + 1)).mono fun i hi => hB i j (lt_of_lt_of_le (by exact_mod_cast j.lt_succ_self) hi)

theorem tensor_liouville_prop_of_tendsto_lem_18 {N : CoreArithmeticNs3730.{u} R} {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0)) (pos : ∀ j, 0 < δ j)
    (h : ∀ ι [Fintype ι] (A : ℕ → N.toCoreArithmeticNs170.Sub ι), (∀ n, ∀ j ≤ n, sym N (A j) (A n) < δ j) →
      ∃ B, ∀ j, sym N (A j) B ≤ δ j) : N.CompleteVarieties := by
  refine CoreArithmeticNs3730.core_arithmetic_prop_of_tendsto_lem_18 fun ι _ A hA => ?_
  have matrix_linear_le_lem_666 : ∀ j, ∃ k, ∀ a ≥ k, ∀ b ≥ k, sym N (A a) (A b) < δ j := fun j => by
    obtain ⟨ε, h₀, h₁⟩ := exists_between (pos j)
    obtain ⟨k, hk⟩ := hA (ε / 2) (ENNReal.half_pos h₀.ne')
    refine ⟨k, fun a ha b hb => lt_of_le_of_lt ?_ h₁⟩
    exact (add_le_add (hk a ha b hb) (hk b hb a ha)).trans_eq (ENNReal.add_halves ε)
  choose k₀ hk₀ using matrix_linear_le_lem_666
  have h_step_hyp_53168 : ∀ {j n}, j ≤ n → k₀ j ≤ partialSups k₀ n := fun l => le_partialSups_of_le k₀ l
  obtain ⟨B, hB⟩ := h ι (fun n => A (partialSups k₀ n)) fun n j l => hk₀ j _ (h_step_hyp_53168 le_rfl) _ (h_step_hyp_53168 l)
  refine ⟨B, ENNReal.tendsto_atTop_zero.2 fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := ENNReal.tendsto_atTop_zero.1 hδ (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨k₀ j, fun n hn => (tendsto_le_lem_36 N _ (A (partialSups k₀ j)) B).trans ?_⟩
  refine le_trans (add_le_add (hk₀ j _ hn _ (h_step_hyp_53168 le_rfl)).le (hB j)) ?_
  exact (add_le_add (hj j le_rfl) (hj j le_rfl)).trans_eq (ENNReal.add_halves ε)

theorem tensor_liouville_prop_lem_112 (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).CompleteVarieties) :
    (pre 𝒰 M).CompleteVarieties := by
  refine tensor_liouville_prop_of_tendsto_lem_18 ENNReal.tendsto_inv_nat_nhds_zero (fun j => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top j))
    fun ι _ A hA => ?_
  choose S hS using fun n => CoreArithmeticNs170.bij_eq_lem_42.2 (A n)
  obtain rfl : A = fun n => CoreArithmeticNs170.IsSubmoduleIffPred52 (S n) := funext fun n => (hS n).symm
  exact tensor_liouville_exists_of_tendsto_lem 𝒰 M hc S ENNReal.tendsto_inv_nat_nhds_zero hA

theorem tendsto_surj_exists_lem (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).CompleteVarieties) :
    ∃ (N : CoreArithmeticNs3872.{u} R) (φ : (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (M i).toCoreArithmeticNs170).Hom N.toCoreArithmeticNs170), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toCoreArithmeticNs170.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (CoreArithmeticNs170.IsSubmoduleIffPred52 S)) (φ.app ι (CoreArithmeticNs170.IsSubmoduleIffPred52 T)))) := by
  obtain ⟨N, φ, hs, h⟩ := (pre 𝒰 M).tendsto_surj_exists_lem (tensor_liouville_prop_lem_112 𝒰 M hc)
  exact ⟨N, φ, hs, fun ι _ S T => (h ι _ _).symm ▸ tendsto_eq_lem_76 𝒰 M S T⟩

end PlacedTensorLiouville.TensorLiouvilleNs150
