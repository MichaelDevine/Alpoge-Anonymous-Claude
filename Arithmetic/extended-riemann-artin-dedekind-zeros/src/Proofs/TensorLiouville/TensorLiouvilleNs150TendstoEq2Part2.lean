module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart53
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTendsto26Part2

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
  simpa only [IsTendstoEqPred2, CoreArithmeticNs170.matrix_linear_eq_lem_2384] using tendsto_eq_lem_2 𝒰 fun i => (M i).rel (S i) (T i)

private theorem tensor_liouville_eq_of_tendsto_lem_8 {A B : (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (M i).toCoreArithmeticNs170).Sub ι} {a : ℝ≥0∞}
    (h : Tendsto (fun i => (M i).rel (CoreArithmeticNs170.matrixLinearDef_948 A i) (CoreArithmeticNs170.matrixLinearDef_948 B i)) 𝒰 (𝓝 a)) :
    IsTendstoEqPred2 𝒰 M A B = a :=
  tendsto_nhds_unique (tendsto_eq_lem_2 𝒰 _) h

private theorem sum_eq_lem_1878 {A B : (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (M i).toCoreArithmeticNs170).Sub ι} (h : A ≤ B) :
    CoreArithmeticNs170.matrixLinearDef_948 A ≤ CoreArithmeticNs170.matrixLinearDef_948 B :=
  CoreArithmeticNs170.matrix_linear_iff_lem_296.1 (by rwa [CoreArithmeticNs170.matrix_linear_eq_lem_6486, CoreArithmeticNs170.matrix_linear_eq_lem_6486])

theorem tensor_liouville_eq_lem_540 : ConvexMeasureStruct74 (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (M i).toCoreArithmeticNs170) (IsTendstoEqPred2 𝒰 M) where
  convex_measure_eq_zero_lem_766 h := tensor_liouville_eq_of_tendsto_lem_8 𝒰 M <| tendsto_const_nhds.congr fun i =>
    ((M i).convex_measure_eq_zero_lem_766 (sum_eq_lem_1878 M h i)).symm
  prop_fld_2318 A B := by
    rw [← CoreArithmeticNs170.matrix_linear_eq_lem_6486 A, ← CoreArithmeticNs170.matrix_linear_eq_lem_6486 B, ← CoreArithmeticNs170.matrix_linear_eq_lem_8580]
    simp only [IsTendstoEqPred2, CoreArithmeticNs170.matrix_linear_eq_lem_2384, Pi.inf_apply, CoreArithmeticNs3730.prop_fld_2318]
  rel_add hCB hBA := tensor_liouville_eq_of_tendsto_lem_8 𝒰 M <| ((tendsto_eq_lem_2 𝒰 _).add (tendsto_eq_lem_2 𝒰 _)).congr
    fun i => ((M i).rel_add (sum_eq_lem_1878 M hCB i) (sum_eq_lem_1878 M hBA i)).symm
  rel_map t A B := by
    rw [← CoreArithmeticNs170.matrix_linear_eq_lem_6486 A, ← CoreArithmeticNs170.matrix_linear_eq_lem_6486 B, ← CoreArithmeticNs170.matrix_eq_lem_1476, ← CoreArithmeticNs170.matrix_linear_eq_of_matrix_lem_1148, ← CoreArithmeticNs170.matrix_linear_eq_lem_7894]
    simp only [IsTendstoEqPred2, CoreArithmeticNs170.matrix_linear_eq_lem_2384, Pi.sup_apply, CoreArithmeticNs3730.rel_map]

abbrev pre : CoreArithmeticNs3730.{u} R :=
  CoreArithmeticNs3730.convexMeasureDef_16 (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (M i).toCoreArithmeticNs170) (IsTendstoEqPred2 𝒰 M) (tensor_liouville_eq_lem_540 𝒰 M)

def sym (N : CoreArithmeticNs3730.{u} R) (A B : N.toCoreArithmeticNs170.Sub ι) : ℝ≥0∞ := N.rel A B + N.rel B A

theorem tendsto_le_lem_36 (N : CoreArithmeticNs3730.{u} R) (A B C : N.toCoreArithmeticNs170.Sub ι) :
    sym N A C ≤ sym N A B + sym N B C := by
  unfold sym
  exact (add_le_add (N.convex_measure_le_lem_2974 A B C) (N.convex_measure_le_lem_2974 C B A)).trans_eq (by ring)

theorem tendsto_eq_lem_186 (S T : ∀ i, (M i).toCoreArithmeticNs170.Sub ι) :
    Tendsto (fun i => sym (M i) (S i) (T i)) 𝒰
      (𝓝 (sym (pre 𝒰 M) (CoreArithmeticNs170.IsSubmoduleIffPred52 S) (CoreArithmeticNs170.IsSubmoduleIffPred52 T))) :=
  (tendsto_eq_lem_76 𝒰 M S T).add (tendsto_eq_lem_76 𝒰 M T S)

theorem tensor_liouville_le_of_tendsto_lem {N : CoreArithmeticNs3730.{u} R} {T : ℕ → N.toCoreArithmeticNs170.Sub ι} {B : N.toCoreArithmeticNs170.Sub ι}
    (hB : Tendsto (fun n => sym N (T n) B) atTop (𝓝 0)) {j : ℕ} {δ : ℝ≥0∞}
    (h : ∀ n ≥ j, sym N (T j) (T n) ≤ δ) : sym N (T j) B ≤ δ :=
  ge_of_tendsto (by simpa using (tendsto_const_nhds (x := δ)).add hB) <| eventually_atTop.2
    ⟨j, fun n hn => (tendsto_le_lem_36 N _ (T n) _).trans (add_le_add_left (h n hn) _)⟩

theorem tensor_liouville_le_of_tendsto_lem_2 {N : CoreArithmeticNs3730.{u} R} (T : ℕ → N.toCoreArithmeticNs170.Sub ι) {δ : ℕ → ℝ≥0∞}
    (hδ : Tendsto δ atTop (𝓝 0))
    (m : ℕ∞) (hm : m = ⊤ → N.CompleteVarieties) (h : ∀ n : ℕ, n < m → ∀ j ≤ n, sym N (T j) (T n) ≤ δ j) :
    ∃ B, ∀ j : ℕ, j < m → sym N (T j) B ≤ δ j := by
  induction m using ENat.recTopCoe with
  | top =>
    obtain ⟨B, hB⟩ := (hm rfl).tendsto_eq_lem_416 T fun ε hε => by
      obtain ⟨k, hk⟩ := eventually_atTop.1 (hδ.eventually (gt_mem_nhds hε))
      refine ⟨k, fun a ha b hb => ?_⟩
      rcases le_total a b with hab | hab
      · exact le_self_add.trans ((h b (ENat.natCast_lt_top b) a hab).trans (hk a ha).le)
      · exact le_add_self.trans ((h a (ENat.natCast_lt_top a) b hab).trans (hk b hb).le)
    exact ⟨B, fun j _ => tensor_liouville_le_of_tendsto_lem hB fun n hn => h n (ENat.natCast_lt_top n) j hn⟩
  | coe k =>
    refine ⟨T (k - 1), fun j hj => ?_⟩
    rw [Nat.cast_lt] at hj
    exact h _ (Nat.cast_lt.2 (by omega)) j (by omega)

theorem tensor_liouville_exists_of_tendsto_lem
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).CompleteVarieties)
    (S : ℕ → ∀ i, (M i).toCoreArithmeticNs170.Sub ι) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ n, ∀ j ≤ n, sym (pre 𝒰 M) (CoreArithmeticNs170.IsSubmoduleIffPred52 (S j)) (CoreArithmeticNs170.IsSubmoduleIffPred52 (S n)) < δ j) :
    ∃ B, ∀ j, sym (pre 𝒰 M) (CoreArithmeticNs170.IsSubmoduleIffPred52 (S j)) B ≤ δ j := by
  obtain ⟨s, hs, mvpoly_poly_supp_mem_lem_114⟩ := hc
  have hp : ∀ n, ∀ᶠ i in (𝒰 : Filter I),
      i ∈ s n ∧ ∀ j ∈ Set.Iic n, sym (M i) (S j i) (S n i) ≤ δ j := fun n =>
    Filter.Eventually.and (hs n) <| (Set.finite_Iic n).eventually_all.2 fun j hj =>
      ((tendsto_eq_lem_186 𝒰 M (S j) (S n)).eventually (gt_mem_nhds (h n j hj))).mono fun _ => le_of_lt
  obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508⟩ := tensor_liouville_lt_lem_42 𝒰 _ hp
  choose B hB using fun i => tensor_liouville_le_of_tendsto_lem_2 (fun n => S n i) hδ (m i)
    (fun htop => mvpoly_poly_supp_mem_lem_114 i fun n => (matrix_linear_eq_zero_lem_508 i n (htop ▸ ENat.natCast_lt_top n)).1)
    (fun n hn j hj => (matrix_linear_eq_zero_lem_508 i n hn).2 j hj)
  exact ⟨CoreArithmeticNs170.IsSubmoduleIffPred52 B, fun j => le_of_tendsto (tendsto_eq_lem_186 𝒰 M (S j) B) <|
    (hm1 (j + 1)).mono fun i hi => hB i j ((Nat.cast_lt.2 (Nat.lt_add_one j)).trans_le hi)⟩

theorem tensor_liouville_prop_of_tendsto_lem_18 {N : CoreArithmeticNs3730.{u} R} {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (pos : ∀ j, 0 < δ j)
    (h : ∀ ι [Fintype ι] (A : ℕ → N.toCoreArithmeticNs170.Sub ι), (∀ n, ∀ j ≤ n, sym N (A j) (A n) < δ j) →
      ∃ B, ∀ j, sym N (A j) B ≤ δ j) : N.CompleteVarieties := by
  refine CoreArithmeticNs3730.core_arithmetic_prop_of_tendsto_lem_18 fun ι _ A hA => ?_
  choose ε hε0 hεδ using fun j => exists_between (pos j)
  choose k hk using fun j => hA _ (ENNReal.half_pos (hε0 j).ne')
  have hsym : ∀ j a b, k j ≤ a → k j ≤ b → sym N (A a) (A b) < δ j := fun j a b ha hb =>
    (add_le_add (hk j a ha b hb) (hk j b hb a ha)).trans_lt
      ((ENNReal.add_halves _).trans_lt (hεδ j))
  obtain ⟨K, hK⟩ : ∃ K : ℕ → ℕ, ∀ j n, j ≤ n → k j ≤ K n :=
    ⟨fun n => (Finset.range (n + 1)).sup k,
      fun j n hjn => Finset.le_sup (f := k) (Finset.mem_range.2 (by omega))⟩
  obtain ⟨B, hB⟩ := h ι (fun n => A (K n)) fun n j hjn => hsym j _ _ (hK j j le_rfl) (hK j n hjn)
  refine ⟨B, ENNReal.tendsto_nhds_zero.2 fun e he => ?_⟩
  obtain ⟨j, hj⟩ := ((hδ.add hδ).eventually (gt_mem_nhds (by rwa [add_zero]))).exists
  exact eventually_atTop.2 ⟨k j, fun n hn => (tendsto_le_lem_36 N _ (A (K j)) _).trans
    ((add_le_add (hsym j n (K j) hn (hK j j le_rfl)).le (hB j)).trans hj.le)⟩

theorem tensor_liouville_prop_lem_112
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).CompleteVarieties) :
    (pre 𝒰 M).CompleteVarieties :=
  tensor_liouville_prop_of_tendsto_lem_18 ENNReal.tendsto_inv_nat_nhds_zero (fun j => by simp) fun ι _ A hA => by
    simpa only [CoreArithmeticNs170.matrix_linear_eq_lem_6486] using tensor_liouville_exists_of_tendsto_lem 𝒰 M hc (fun n => CoreArithmeticNs170.matrixLinearDef_948 (A n))
      ENNReal.tendsto_inv_nat_nhds_zero (by simpa only [CoreArithmeticNs170.matrix_linear_eq_lem_6486] using hA)

theorem tendsto_surj_exists_lem
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).CompleteVarieties) :
    ∃ (N : CoreArithmeticNs3872.{u} R) (φ : (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (M i).toCoreArithmeticNs170).Hom N.toCoreArithmeticNs170),
      (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toCoreArithmeticNs170.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (CoreArithmeticNs170.IsSubmoduleIffPred52 S)) (φ.app ι (CoreArithmeticNs170.IsSubmoduleIffPred52 T)))) := by
  obtain ⟨N, φ, hs, hr⟩ := CoreArithmeticNs3730.tendsto_surj_exists_lem (pre 𝒰 M) (tensor_liouville_prop_lem_112 𝒰 M hc)
  exact ⟨N, φ, hs, fun ι _ S T => hr ι _ _ ▸ tendsto_eq_lem_76 𝒰 M S T⟩

end PlacedTensorLiouville.TensorLiouvilleNs150
