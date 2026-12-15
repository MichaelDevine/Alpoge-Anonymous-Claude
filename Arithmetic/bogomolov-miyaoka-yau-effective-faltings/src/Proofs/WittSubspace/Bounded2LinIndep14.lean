import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70

private theorem lin_indep_prop_lem_14 {K ι : Type} [Field K] [Finite ι]
    (c : ι → ℕ) (v : ι → ι → K) (hd : ∀ i, v i i = 1)
    (ho : ∀ i i', i' ≠ i → v i' i ≠ 0 → c i' < c i) : LinearIndependent K v := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg
  suffices h : ∀ m i, c i = m → g i = 0 from fun i => h _ i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi
    have hs := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
    rw [Finset.sum_eq_single i (fun i' _ coeff_ne_zero_of_val_lem => ?_) (by simp)] at hs
    · simpa [hd] using hs
    · by_cases core_arithmetic_eq_lem_15176 : v i' i = 0
      · simp [core_arithmetic_eq_lem_15176]
      · rw [ih (c i') (hi ▸ ho i i' coeff_ne_zero_of_val_lem core_arithmetic_eq_lem_15176) i' rfl, zero_mul]

private theorem witt_subspace_subset_lem_2 {A : ConvexMeasureReductionNs} {r : ℕ} (s : Fin r → A.CoreArithmeticNs16) (T : Finset (Fin r))
    (P : A.CoreArithmeticInjNs2) : ConvexMeasureNs2250 P fun I I' : {I // I ⊆ T} => absProdMatrixDef s I.1 I'.1 := by
  refine lin_indep_prop_lem_14 (fun I => I.1.card) _ (fun I => ?_)
    (fun I I' coeff_ne_zero_of_val_lem core_arithmetic_eq_lem_15176 => ?_)
  · simp [Matrix.of_apply, absProdMatrixDef]
  · have hsub : I'.1 ⊆ I.1 := by
      by_contra h
      exact core_arithmetic_eq_lem_15176 (by simp only [Matrix.of_apply, absProdMatrixDef, h, ↓reduceIte, map_zero,
        WittVector.zero_coeff])
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun h => coeff_ne_zero_of_val_lem (Subtype.ext h)⟩)

private def wittSubspaceDef_812 (r : ℕ) : Unit ≃ {I : Finset (Fin r) // I ⊆ ∅} where
  toFun _ := ⟨∅, Finset.Subset.refl _⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv I := Subtype.ext (Finset.subset_empty.mp I.2).symm

private def bijAbsDef {r : ℕ} (a : Fin r) (T : Finset (Fin r)) :
    {I // I ⊆ T} ⊕ {I // I ⊆ T} → {I // I ⊆ insert a T}
  | .inl I => ⟨I.1, I.2.trans (Finset.subset_insert a T)⟩
  | .inr I => ⟨insert a I.1, Finset.insert_subset_insert a I.2⟩

private theorem bij_prop_lem_28 {r : ℕ} {a : Fin r} {T : Finset (Fin r)} (ha : a ∉ T) :
    Function.Bijective (bijAbsDef a T) := by
  have hI : ∀ I : {I // I ⊆ T}, a ∉ I.1 := fun I h => ha (I.2 h)
  constructor
  · rintro (I | I) (J | J) h <;> simp only [bijAbsDef, Subtype.mk.injEq] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (hI I (by rw [h]; exact Finset.mem_insert_self _ _)).elim
    · exact (hI J (by rw [← h]; exact Finset.mem_insert_self _ _)).elim
    · exact congrArg Sum.inr (Subtype.ext (by
        rw [← Finset.erase_insert (hI I), h, Finset.erase_insert (hI J)]))
  · intro K
    by_cases hK : a ∈ K.1
    · exact ⟨.inr ⟨K.1.erase a, Finset.subset_insert_iff.mp K.2⟩,
        Subtype.ext (Finset.insert_erase hK)⟩
    · exact ⟨.inl ⟨K.1, (Finset.subset_insert_iff_of_notMem hK).mp K.2⟩, rfl⟩

private def wittSubspaceDef_102 {r : ℕ} {a : Fin r} {T : Finset (Fin r)} (ha : a ∉ T) :
    {I // I ⊆ T} ⊕ {I // I ⊆ T} ≃ {I // I ⊆ insert a T} :=
  Equiv.ofBijective _ (bij_prop_lem_28 ha)

private theorem witt_subspace_eq_lem_180 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (hI : a ∉ I) (matrix_eq_zero_lem_168 : a ∉ J) :
    absProdMatrixDef s I (insert a J) = s a * absProdMatrixDef s I J := by
  unfold absProdMatrixDef
  by_cases h : I ⊆ J
  · have h' : I ⊆ insert a J := (Finset.subset_insert_iff_of_notMem hI).mpr h
    simp only [h, h', ↓reduceIte, Finset.insert_sdiff_of_notMem _ hI]
    exact Finset.prod_insert fun h'' => matrix_eq_zero_lem_168 (Finset.mem_sdiff.mp h'').1
  · have h' : ¬I ⊆ insert a J := mt (Finset.subset_insert_iff_of_notMem hI).mp h
    simp only [h, h', ↓reduceIte, mul_zero]

private theorem witt_subspace_eq_lem_2966 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (hI : a ∉ I) (matrix_eq_zero_lem_168 : a ∉ J) :
    absProdMatrixDef s (insert a I) (insert a J) = absProdMatrixDef s I J := by
  simp only [absProdMatrixDef, Finset.insert_subset_insert_iff hI, Finset.insert_sdiff_insert,
    Finset.sdiff_insert_of_notMem matrix_eq_zero_lem_168]

private theorem witt_subspace_eq_zero_lem_80 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (matrix_eq_zero_lem_168 : a ∉ J) : absProdMatrixDef s (insert a I) J = 0 := by
  have h : ¬insert a I ⊆ J := fun h => matrix_eq_zero_lem_168 (h (Finset.mem_insert_self a I))
  simp only [absProdMatrixDef, h, ↓reduceIte]

private theorem witt_subspace_subset_lem_8 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {T : Finset (Fin r)} (ha : a ∉ T) (β l : {I // I ⊆ T} ⊕ {I // I ⊆ T}) :
    absProdMatrixDef s (wittSubspaceDef_102 ha β).1 (wittSubspaceDef_102 ha l).1 = coreArithmeticDef_198 Sum.inl Sum.inr (fun _ => s a)
      (absDef_190 (fun I I' : {I // I ⊆ T} => absProdMatrixDef s I.1 I'.1)
        fun I I' : {I // I ⊆ T} => absProdMatrixDef s I.1 I'.1) β l := by
  have hI : ∀ I : {I // I ⊆ T}, a ∉ I.1 := fun I h => ha (I.2 h)
  simp only [wittSubspaceDef_102, Equiv.ofBijective_apply, coreArithmeticDef_198]
  rcases β with I | I <;> rcases l with J | J <;>
    simp [bijAbsDef, absDef_190, witt_subspace_eq_lem_180 s (hI I) (hI J),
      witt_subspace_eq_lem_2966 s (hI I) (hI J), witt_subspace_eq_zero_lem_80 s (hI J)]

private theorem witt_subspace_prop_lem_136 (hB : CoreArithmeticNs3218) {A : ConvexMeasureReductionNs} {n : ℕ} {L : CoreArithmeticGeneratorsNs A n}
    (hU : L.WittSubspaceNs36) {𝒜 σ 𝒜' σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] (e : 𝒜 ≃ 𝒜') (f : σ ≃ σ')
    {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.CoreArithmeticNs16} {o : σ → ℕ} {D : ℝ} {c : ℕ} (h : L.MatrixLinearNs1664 z w o D c)
    {z' : 𝒜' → ℝ} {w' : σ' → 𝒜' → A.CoreArithmeticNs16} {o' : σ' → ℕ} (hz : ∀ l, z' (e l) = z l)
    (hw : ∀ α l, w' (f α) (e l) = w α l) (ho : ∀ α, o' (f α) = o α) :
    L.MatrixLinearNs1664 z' w' o' D c := by
  classical
  unfold CoreArithmeticGeneratorsNs.MatrixLinearNs1664 at h ⊢
  have h1 := (((hB L hU).2 z w).2 _ _ c h).2.1 f.symm f.symm.injective
    fun q hq => (hq (f.symm.surjective q.1)).elim
  have h2 := (((hB L hU).2 z (w ∘ f.symm)).2 _ _ c h1).2.2 e z' w' e.injective (funext hz)
    fun α v => (Fintype.sum_equiv e _ _ fun l => ?_).symm
  · have ha' : coreArithmeticDef_992 (n := n) o' = fun q => coreArithmeticDef_992 o (f.symm q.1, q.2) :=
      funext fun q => by simp only [coreArithmeticDef_992, ← ho, f.apply_symm_apply]
    rw [ha']
    exact h2
  · have := hw (f.symm α) l
    rw [f.apply_symm_apply] at this
    simp [this]

private theorem convex_measure_le_lem (t j : ℕ) :
    (t + 1) ^ (j + 1) + (t + 1) ^ j ≤ (t + 1 + 1) ^ (j + 1) := by
  have h := Nat.pow_le_pow_left (Nat.le_succ (t + 1)) j
  rw [pow_succ, pow_succ]
  nlinarith

private theorem combinatorics_graph_le_lem_1892 (c₀ t k : ℕ) :
    (c₀ + 3) * (t + 1) ^ (k + 1) - 3 + ((c₀ + 3) * (t + 1) ^ k - 3) + 2 + 1 ≤
      (c₀ + 3) * (t + 1 + 1) ^ (k + 1) - 3 := by
  have h := Nat.mul_le_mul_left (c₀ + 3) (convex_measure_le_lem t k)
  have h1 := Nat.one_le_pow k (t + 1) (by omega)
  have h2 : 3 ≤ (c₀ + 3) * (t + 1) ^ k := by nlinarith
  have h3 : 3 ≤ (c₀ + 3) * (t + 1) ^ (k + 1) := by
    have := Nat.one_le_pow (k + 1) (t + 1) (by omega)
    nlinarith
  rw [mul_add] at h
  generalize (c₀ + 3) * (t + 1) ^ (k + 1) = X at h h3 ⊢
  generalize (c₀ + 3) * (t + 1) ^ k = Y at h h2 ⊢
  generalize (c₀ + 3) * (t + 1 + 1) ^ (k + 1) = Z at h ⊢
  omega

private theorem card_sum_le_lem_80 {r : ℕ} (T : Finset (Fin r)) (j : ℕ) :
    (∑ I ∈ T.powerset, if I.card ≤ j then 1 else 0 : ℕ) ≤ (T.card + 1) ^ j := by
  induction T using Finset.induction_on generalizing j with
  | empty =>
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, zero_le,
      ↓reduceIte, zero_add, one_pow, le_refl]
  | insert a T ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha]
    have hc : (∑ I ∈ T.powerset, if (insert a I).card ≤ j then 1 else 0 : ℕ) =
        ∑ I ∈ T.powerset, if I.card + 1 ≤ j then 1 else 0 :=
      Finset.sum_congr rfl fun I hI => by
        rw [Finset.card_insert_of_notMem fun h => ha (Finset.mem_powerset.mp hI h)]
    rw [hc]
    cases j with
    | zero =>
      have h0 : (∑ I ∈ T.powerset, if I.card + 1 ≤ 0 then 1 else 0 : ℕ) = 0 :=
        Finset.sum_eq_zero fun I _ => by simp
      have h1 := ih 0
      rw [pow_zero] at h1 ⊢
      omega
    | succ j =>
      have h0 : (∑ I ∈ T.powerset, if I.card + 1 ≤ j + 1 then 1 else 0 : ℕ) =
          ∑ I ∈ T.powerset, if I.card ≤ j then 1 else 0 :=
        Finset.sum_congr rfl fun I _ => by simp only [Nat.add_le_add_iff_right]
      have h1 := ih (j + 1)
      have h2 := ih j
      have h3 := convex_measure_le_lem T.card j
      omega

private theorem card_le_of_sum_lem_8 {r n : ℕ} (S : Finset (Fin r)) (j : ℕ) (hS : S.card ≤ r)
    (hj : j ≤ n) : ∑ I : {I // I ⊆ S}, (j - I.1.card) ≤ n * (r + 1) ^ n := by
  have h1 : ∀ I : {I // I ⊆ S}, j - I.1.card ≤ j * (if I.1.card ≤ j then 1 else 0) :=
    fun I => by split_ifs with h <;> omega
  calc ∑ I : {I // I ⊆ S}, (j - I.1.card)
      ≤ ∑ I : {I // I ⊆ S}, j * (if I.1.card ≤ j then 1 else 0) :=
        Finset.sum_le_sum fun I _ => h1 I
    _ = j * ∑ I ∈ S.powerset, (if I.card ≤ j then 1 else 0) := by
        rw [← Finset.mul_sum, Finset.sum_subtype S.powerset fun _ => Finset.mem_powerset]
    _ ≤ j * (S.card + 1) ^ j := Nat.mul_le_mul_left _ (card_sum_le_lem_80 S j)
    _ ≤ n * (r + 1) ^ n := Nat.mul_le_mul hj
        ((Nat.pow_le_pow_left (by omega) j).trans (Nat.pow_le_pow_right (by omega) hj))

private theorem card_subset_lem_4 {r : ℕ} (S : Finset (Fin r)) :
    Fintype.card {I // I ⊆ S} = 2 ^ S.card := by
  rw [Fintype.card_of_subtype S.powerset fun _ => Finset.mem_powerset, Finset.card_powerset]

private theorem matrix_linear_prop_of_poly_inj_lem {n c₀ P U : ℕ} (hn : 0 < n) (hP : 1 ≤ P)
    (h : 100 * n ^ 2 * (c₀ + 1) * P ≤ U) : 8 * (n * P) + 12 + 2 * ((c₀ + 3) * P) ≤ U := by
  have hn2 : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  have h1 : n * P ≤ n ^ 2 * (c₀ + 1) * P := by
    have : n ≤ n ^ 2 * (c₀ + 1) := hn2.trans (Nat.le_mul_of_pos_right _ (by omega))
    exact Nat.mul_le_mul_right _ this
  have h2 : (c₀ + 1) * P ≤ n ^ 2 * (c₀ + 1) * P := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have h3 : 1 ≤ (c₀ + 1) * P := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h4 : (c₀ + 3) * P ≤ 3 * ((c₀ + 1) * P) := by nlinarith
  rw [mul_assoc, mul_assoc] at h
  rw [mul_assoc] at h1 h2
  omega

private theorem witt_subspace_le_lem_90 {A : ConvexMeasureReductionNs} {n : ℕ} {L : CoreArithmeticGeneratorsNs A n} (hU : L.WittSubspaceNs36) {H T : ℝ}
    {G : ExpAbsStruct6 A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : MatrixLinearNs364 L G c₀) : G.r + 1 ≤ L.U := by
  have h := hF.count.2
  have hn : n ≠ 0 := (hU.combinatorics_graph_le_lem_2790.2.1).ne'
  have h1 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn _
  have h2 : 1 ≤ 100 * n ^ 2 * (c₀ + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc G.r + 1 ≤ (G.r + 1) ^ n := h1
    _ ≤ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ h2
    _ ≤ L.U := h

private theorem combinatorics_graph_le_lem_2138 {A : ConvexMeasureReductionNs} {n : ℕ} {L : CoreArithmeticGeneratorsNs A n} (hU : L.WittSubspaceNs36) {H T : ℝ}
    {G : ExpAbsStruct6 A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : MatrixLinearNs364 L G c₀) {m : ℕ} (hm : m ≤ G.r) :
    L.x ≤ L.J - (G.ℓ + 4 * L.x) * m ∧ L.J - (G.ℓ + 4 * L.x) * m ≤ L.J := by
  have h_le_hyp_166 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.combinatorics_graph_le_lem_2790.1
  have hxU : (L.U : ℝ) ≤ L.x := hU.size.2.2.2
  have hx0 : 0 ≤ L.x := by linarith
  have hH : 1 ≤ L.H := hU.size.2.2.1
  have h_eq_hyp_8478 : (L.U : ℝ) ^ 2 ≤ (L.U : ℝ) ^ 36 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hUx : (L.U : ℝ) ^ 36 * L.x ≤ L.J := by
    have := hU.size.1
    have : 0 ≤ (L.U : ℝ) ^ 36 * L.H := by positivity
    nlinarith
  have hxJ : 4 * L.U * L.x ≤ 3 / 4 * L.J := by
    have h1 : (L.U : ℝ) ^ 2 * L.x ≤ (L.U : ℝ) ^ 36 * L.x := mul_le_mul_of_nonneg_right h_eq_hyp_8478 hx0
    have h2 : 100 * L.U * L.x ≤ (L.U : ℝ) ^ 2 * L.x := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_le_hyp_166 (by linarith)) hx0
    nlinarith
  have hℓ := G.weight
  have h_eq_hyp_4918 := hF.size.1
  have hm' : (m : ℝ) ≤ G.r := by exact_mod_cast hm
  have hr : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast witt_subspace_le_lem_90 hU hF
  have h1 : G.ℓ * m ≤ G.ℓ * G.r := mul_le_mul_of_nonneg_left hm' hℓ.1
  have h2 : L.x * m ≤ L.x * G.r := mul_le_mul_of_nonneg_left hm' hx0
  have h3 : L.x * (G.r + 1) ≤ L.x * L.U := mul_le_mul_of_nonneg_left hr hx0
  have h4 : 0 ≤ (G.ℓ + 4 * L.x) * m := mul_nonneg (by linarith) (Nat.cast_nonneg m)
  constructor <;> nlinarith

private theorem witt_subspace_le_of_card_lem_2 {A : ConvexMeasureReductionNs} {n : ℕ} {L : CoreArithmeticGeneratorsNs A n} (hU : L.WittSubspaceNs36) {H T : ℝ}
    {G : ExpAbsStruct6 A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : MatrixLinearNs364 L G c₀) {i : ℕ}
    {I : Finset (Fin G.r)} (h : i + I.card ≤ G.r) :
    L.x ≤ IsMatrixLinearIffPred80 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I ∧
      IsMatrixLinearIffPred80 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I ≤ L.J := by
  have e : IsMatrixLinearIffPred80 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I =
      L.J - (G.ℓ + 4 * L.x) * ((i + I.card : ℕ) : ℝ) := by
    unfold IsMatrixLinearIffPred80
    push_cast
    ring
  rw [e]
  exact combinatorics_graph_le_lem_2138 hU hF h

private theorem sum_le_lem_1096 {ι : Type} [Fintype ι] (o : ι → ℕ) (z : ι → ℝ) (J : ℝ)
    (h0 : ∀ l, 0 ≤ z l) (matrix_eq_zero_lem_168 : ∀ l, z l ≤ J) :
    0 ≤ ∑ l, (o l : ℝ) * z l ∧ ∑ l, (o l : ℝ) * z l ≤ J * ((∑ l, o l : ℕ) : ℝ) := by
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (h0 l), ?_⟩
  rw [Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => by
    rw [mul_comm J]
    exact mul_le_mul_of_nonneg_left (matrix_eq_zero_lem_168 l) (Nat.cast_nonneg _)

private theorem witt_subspace_le_lem_440 {κ lam J U D M c : ℝ} (hκ : κ ≤ 2 / 5 * lam ^ 2) (matrix_eq_zero_lem_168 : 0 ≤ J)
    (hU : 0 < U) (hD0 : 0 ≤ D) (hD : D ≤ J * (2 * M)) (hc : c ≤ U) (hM : 8 / 5 * M + 2 ≤ U) :
    2 * (κ * D + c * (lam ^ 2 * J / U)) ≤ U * lam ^ 2 * J := by
  have hΛ : 0 ≤ lam ^ 2 * J := mul_nonneg (sq_nonneg _) matrix_eq_zero_lem_168
  have h1 : κ * D ≤ 2 / 5 * lam ^ 2 * (J * (2 * M)) :=
    mul_le_mul hκ hD hD0 (by positivity)
  have h2 : c * (lam ^ 2 * J / U) ≤ lam ^ 2 * J := by
    rw [← mul_div_assoc, div_le_iff₀ hU]
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right hM hΛ
  nlinarith

theorem witt_subspace_le_lem_1016 : IsCoreArithmeticEqPred2484 := by
  intro hB hO hM hSp hSB A n L hU H T G c₀ hF S
  have hx0 : 0 ≤ L.x := by linarith [hU.size.2.2.2, (show (0 : ℝ) ≤ L.U from Nat.cast_nonneg _)]
  have h_lt_hyp_1466 : 0 ≤ L.J := by
    have := (combinatorics_graph_le_lem_2138 hU hF (Nat.zero_le G.r)).1
    rw [Nat.cast_zero, mul_zero, sub_zero] at this
    linarith
  induction S using Finset.induction_on with
  | empty =>
    intro i j hi hj
    have hi' : i ≤ G.r := by simpa using hi
    have h1 := hF.base.2 i hi' j hj
    have hc : (c₀ + 3) * ((∅ : Finset (Fin G.r)).card + 1) ^ j - 3 = c₀ := by simp
    have hD : ∑ I : {I // I ⊆ (∅ : Finset (Fin G.r))}, ((j - I.1.card : ℕ) : ℝ) *
        IsMatrixLinearIffPred80 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1 =
        j * (L.J - (G.ℓ + 4 * L.x) * i) := by
      rw [← (wittSubspaceDef_812 G.r).sum_comp]
      simp [wittSubspaceDef_812, IsMatrixLinearIffPred80]
    rw [hc, hD]
    exact witt_subspace_prop_lem_136 hB hU (wittSubspaceDef_812 G.r) (wittSubspaceDef_812 G.r) h1
      (fun _ => by simp [wittSubspaceDef_812, IsMatrixLinearIffPred80])
      (fun _ _ => by simp [wittSubspaceDef_812, absProdMatrixDef]) fun _ => by simp [wittSubspaceDef_812]
  | insert a S ha ih =>
    intro i j hi hj
    have hct : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
    rw [hct] at hi ⊢
    rcases j with _ | k
    · have h0 := hSB L hU
        (fun I : {I // I ⊆ insert a S} => IsMatrixLinearIffPred80 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
        (fun I I' : {I // I ⊆ insert a S} => absProdMatrixDef G.s I.1 I'.1) 0 0 0
      have h1 := (h0.2 (h0.1 fun P => witt_subspace_subset_lem_2 G.s _ P)).1 0
        ((c₀ + 3) * (S.card + 1 + 1) ^ 0 - 3) le_rfl (Nat.zero_le _)
      simp only [Nat.zero_sub, Nat.cast_zero, zero_mul, Finset.sum_const_zero]
      exact h1
    · have hX := ih i (k + 1) (by omega) hj
      have hY := ih (i + 1) k (by omega) (by omega)
      set val_fld_6270 := fun I : {I // I ⊆ S} =>
        IsMatrixLinearIffPred80 (L.J - (G.ℓ + 4 * L.x) * (i : ℕ)) (G.ℓ + 4 * L.x) I.1 with h_eq_hyp_6500
      set h_step_hyp_57978 := fun I : {I // I ⊆ S} =>
        IsMatrixLinearIffPred80 (L.J - (G.ℓ + 4 * L.x) * ((i + 1 : ℕ) : ℝ)) (G.ℓ + 4 * L.x) I.1 with h_lt_hyp_340
      set h_step_hyp_39778 := fun I I' : {I // I ⊆ S} => absProdMatrixDef G.s I.1 I'.1 with h_step_hyp_60128
      set h_card_subset_hyp_2 := fun I : {I // I ⊆ S} => k + 1 - I.1.card with h_eq_hyp_3738
      set h_card_subset_hyp := fun I : {I // I ⊆ S} => k - I.1.card with h_step_hyp_59658
      set h_card_sum_subset_hyp := ∑ I : {I // I ⊆ S}, ((k + 1 - I.1.card : ℕ) : ℝ) * val_fld_6270 I with hDX
      set PolynomialRingsNs2250 := ∑ I : {I // I ⊆ S}, ((k - I.1.card : ℕ) : ℝ) * h_step_hyp_57978 I with h_step_hyp_3816
      set mvpoly_poly_coeff_le_lem_128 := (c₀ + 3) * (S.card + 1) ^ (k + 1) - 3 with h_subset_hyp_160
      set abelianHeightsDef_244 := (c₀ + 3) * (S.card + 1) ^ k - 3 with h_exp_le_hyp_126
      have hP1 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
      have hN := matrix_linear_prop_of_poly_inj_lem hU.combinatorics_graph_le_lem_2790.2.1 hP1 hF.count.2
      have h_le_hyp_5052 : ∑ I, h_card_subset_hyp_2 I ≤ n * (G.r + 1) ^ n := card_le_of_sum_lem_8 S (k + 1) (by omega) hj
      have hsY : ∑ I, h_card_subset_hyp I ≤ n * (G.r + 1) ^ n := card_le_of_sum_lem_8 S k (by omega) (by omega)
      have h_le_hyp_11278 : n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_right _ hP1
      have hpX : (S.card + 1) ^ (k + 1) ≤ (G.r + 1) ^ n :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hj)
      have card_le_fld_18 : (S.card + 1) ^ k ≤ (G.r + 1) ^ n :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have h_le_hyp_9330 : mvpoly_poly_coeff_le_lem_128 ≤ (c₀ + 3) * (G.r + 1) ^ n :=
        (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hpX)
      have h_le_hyp_11830 : abelianHeightsDef_244 ≤ (c₀ + 3) * (G.r + 1) ^ n :=
        (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ card_le_fld_18)
      have hcard : Fintype.card {I // I ⊆ S} ≤ 2 ^ G.r := by
        rw [card_subset_lem_4]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h_le_hyp_4490 := hF.count.1
      have h_le_hyp_11688 : ∀ I, L.x ≤ val_fld_6270 I ∧ val_fld_6270 I ≤ L.J := fun I =>
        witt_subspace_le_of_card_lem_2 hU hF (by have := Finset.card_le_card I.2; omega)
      have h_le_hyp_6514 : ∀ I, L.x ≤ h_step_hyp_57978 I ∧ h_step_hyp_57978 I ≤ L.J := fun I =>
        witt_subspace_le_of_card_lem_2 hU hF (by have := Finset.card_le_card I.2; omega)
      have h_le_hyp_6640 : 0 ≤ h_card_sum_subset_hyp ∧ h_card_sum_subset_hyp ≤ L.J * ((∑ I, h_card_subset_hyp_2 I : ℕ) : ℝ) :=
        sum_le_lem_1096 h_card_subset_hyp_2 val_fld_6270 L.J (fun I => hx0.trans (h_le_hyp_11688 I).1) fun I => (h_le_hyp_11688 I).2
      have h_le_hyp_15260 : 0 ≤ PolynomialRingsNs2250 ∧ PolynomialRingsNs2250 ≤ L.J * ((∑ I, h_card_subset_hyp I : ℕ) : ℝ) :=
        sum_le_lem_1096 h_card_subset_hyp h_step_hyp_57978 L.J (fun I => hx0.trans (h_le_hyp_6514 I).1) fun I => (h_le_hyp_6514 I).2
      have h_sum_le_hyp_48 : ((∑ I, h_card_subset_hyp_2 I : ℕ) : ℝ) + ((∑ I, h_card_subset_hyp I : ℕ) : ℝ) ≤ 2 * (n * (G.r + 1) ^ n : ℕ) := by
        have : ∑ I, h_card_subset_hyp_2 I + ∑ I, h_card_subset_hyp I ≤ 2 * (n * (G.r + 1) ^ n) := by omega
        exact_mod_cast this
      have hD : h_card_sum_subset_hyp + PolynomialRingsNs2250 ≤ L.J * (2 * (n * (G.r + 1) ^ n : ℕ)) := by nlinarith
      have h_le_hyp_1910 : (8 * (n * (G.r + 1) ^ n) + 12 : ℕ) ≤ (L.U : ℝ) := by
        exact_mod_cast (show 8 * (n * (G.r + 1) ^ n) + 12 ≤ L.U by omega)
      have h_le_hyp_6554 : (0 : ℝ) < L.U := by exact_mod_cast (show 0 < L.U by omega)
      push_cast at h_le_hyp_1910
      have h_step_hyp_2238 : L.ConvexMeasureSitesNs2 (Sum.elim val_fld_6270 h_step_hyp_57978) (coreArithmeticDef_992 (Sum.elim h_card_subset_hyp_2 h_card_subset_hyp))
          (L.S.κ * (h_card_sum_subset_hyp + PolynomialRingsNs2250) + ((mvpoly_poly_coeff_le_lem_128 + abelianHeightsDef_244 + 1 : ℕ) : ℝ) * L.IsLogPrimeEqPred) (mvpoly_poly_coeff_le_lem_128 + abelianHeightsDef_244) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [Fintype.card_sum]
          omega
        · rintro (I | I)
          · exact (h_le_hyp_11688 I).1
          · exact (h_le_hyp_6514 I).1
        · have h := (hO L.S (Sum.elim h_card_subset_hyp_2 h_card_subset_hyp) (by rintro (I | I) <;> simp [h_eq_hyp_3738, h_step_hyp_59658] <;> omega)).2.1
          rw [Fintype.sum_sum_type] at h
          refine h.trans ?_
          exact_mod_cast (show ∑ I, h_card_subset_hyp_2 I + ∑ I, h_card_subset_hyp I ≤ L.U by omega)
        · unfold CoreArithmeticGeneratorsNs.IsLogPrimeEqPred CoreArithmeticGeneratorsNs.top
          have hc : ((mvpoly_poly_coeff_le_lem_128 + abelianHeightsDef_244 + 1 : ℕ) : ℝ) ≤ L.U := by
            exact_mod_cast (show mvpoly_poly_coeff_le_lem_128 + abelianHeightsDef_244 + 1 ≤ L.U by omega)
          exact witt_subspace_le_lem_440 hU.lam.2.2 h_lt_hyp_1466 h_le_hyp_6554 (add_nonneg h_le_hyp_6640.1 h_le_hyp_15260.1) hD hc
            (by push_cast; linarith)
        · omega
      have h_step_hyp_6654 := ((hSB L hU val_fld_6270 h_step_hyp_39778 h_card_subset_hyp_2 h_card_sum_subset_hyp mvpoly_poly_coeff_le_lem_128).2 hX).2.2.2.2.2 h_step_hyp_57978 h_step_hyp_39778 h_card_subset_hyp PolynomialRingsNs2250 abelianHeightsDef_244 h_step_hyp_2238 hY
      have h_step_hyp_6722 : L.ConvexMeasureNs326 (Sum.elim val_fld_6270 h_step_hyp_57978) (Sum.elim h_card_subset_hyp_2 h_card_subset_hyp) (h_card_sum_subset_hyp + PolynomialRingsNs2250) (mvpoly_poly_coeff_le_lem_128 + abelianHeightsDef_244 + 2) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Fintype.card_sum]
          omega
        · rintro (I | I)
          · exact (h_le_hyp_11688 I).1
          · exact (h_le_hyp_6514 I).1
        · rintro (I | I) <;> simp [h_eq_hyp_3738, h_step_hyp_59658] <;> omega
        · rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr]
          omega
        · rw [abs_of_nonneg (add_nonneg h_le_hyp_6640.1 h_le_hyp_15260.1)]
          have := mul_le_mul_of_nonneg_right
            (show (8 * (n * (G.r + 1) ^ n : ℕ) : ℝ) ≤ L.U by push_cast; linarith) h_lt_hyp_1466
          push_cast at hD this
          nlinarith
        · omega
      have hPl : CombinatoricsGraphPairNs (Sum.inl : {I // I ⊆ S} → _) Sum.inr (Sum.elim h_card_subset_hyp_2 h_card_subset_hyp) :=
        ⟨by rw [Sum.elim_inl_inr]; exact Function.injective_id,
          fun β => by simp only [Sum.elim_inl, Sum.elim_inr, h_eq_hyp_3738, h_step_hyp_59658]; omega⟩
      have h_step_hyp_61964 : L.ConvexMeasureNs1152 (Sum.elim val_fld_6270 h_step_hyp_57978) (absDef_190 h_step_hyp_39778 h_step_hyp_39778) Sum.inl Sum.inr (G.ℓ + 2 * L.x) :=
        hM L hU val_fld_6270 h_step_hyp_57978 h_step_hyp_39778 h_step_hyp_39778 id id (G.ℓ + 2 * L.x) (by omega) fun N hN b =>
          ⟨fun l => if l = b then N else 0, fun l => by
            by_cases hl : l = b
            · subst hl
              simp only [↓reduceIte]
              calc |(N : ℝ)| * Real.exp (h_step_hyp_57978 l + 2 * L.x)
                  ≤ Real.exp (G.ℓ + 2 * L.x) * Real.exp (h_step_hyp_57978 l + 2 * L.x) :=
                    mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le
                _ = Real.exp (val_fld_6270 l) := by
                    rw [← Real.exp_add]
                    congr 1
                    simp only [h_eq_hyp_6500, h_lt_hyp_340, IsMatrixLinearIffPred80]
                    push_cast
                    ring
            · simp [hl, (Real.exp_pos _).le], fun α => by simp [sum_eq_lem_32, h_step_hyp_60128, mul_comm]⟩
      have hlh : logHeightFinrankDef_2 (G.s a) ≤ G.ℓ := by
        unfold logHeightFinrankDef_2
        rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
        exact max_le (Real.one_le_exp G.weight.1) (G.inf_place_exp_le_lem_6 a)
      have h_mem_hyp_2592 : G.ℓ + 2 * L.x ≤ 2 * L.J := by
        have hr1 : (1 : ℝ) ≤ G.r := by exact_mod_cast Fin.pos a
        have h1 : G.ℓ ≤ G.ℓ * G.r := le_mul_of_one_le_right G.weight.1 hr1
        have h2 := (combinatorics_graph_le_lem_2138 hU hF (le_refl G.r)).1
        have h3 : G.ℓ + 4 * L.x ≤ (G.ℓ + 4 * L.x) * G.r :=
          le_mul_of_one_le_right (by linarith [G.weight.1]) hr1
        linarith [G.weight.2, hF.size.1]
      have h_eq_hyp_9126 := hSp L hU (Sum.elim val_fld_6270 h_step_hyp_57978) (absDef_190 h_step_hyp_39778 h_step_hyp_39778) (Sum.elim h_card_subset_hyp_2 h_card_subset_hyp) Sum.inl Sum.inr
        (G.s a) (G.ℓ + 2 * L.x) (h_card_sum_subset_hyp + PolynomialRingsNs2250) (mvpoly_poly_coeff_le_lem_128 + abelianHeightsDef_244 + 2) h_step_hyp_6722 hPl h_step_hyp_61964 (by linarith) h_mem_hyp_2592
        (fun v core_arithmetic_eq_lem_15176 => G.off a v (by exact_mod_cast core_arithmetic_eq_lem_15176)) h_step_hyp_6654
      have hmono := ((hSB L hU _ _ _ _ _).2 h_eq_hyp_9126).1 (h_card_sum_subset_hyp + PolynomialRingsNs2250)
        ((c₀ + 3) * (S.card + 1 + 1) ^ (k + 1) - 3) le_rfl (combinatorics_graph_le_lem_1892 c₀ S.card k)
      have hI : ∀ I : {I // I ⊆ S}, (insert a I.1).card = I.1.card + 1 := fun I =>
        Finset.card_insert_of_notMem fun h => ha (I.2 h)
      have hz : ∀ l, IsMatrixLinearIffPred80 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) (wittSubspaceDef_102 ha l).1 =
          Sum.elim val_fld_6270 h_step_hyp_57978 l := by
        rintro (I | I)
        · rfl
        · simp only [wittSubspaceDef_102, Equiv.ofBijective_apply, bijAbsDef, Sum.elim_inr, h_lt_hyp_340,
            IsMatrixLinearIffPred80, hI]
          push_cast
          ring
      have ho : ∀ β, k + 1 - (wittSubspaceDef_102 ha β).1.card = Sum.elim h_card_subset_hyp_2 h_card_subset_hyp β := by
        rintro (I | I)
        · rfl
        · simp only [wittSubspaceDef_102, Equiv.ofBijective_apply, bijAbsDef, Sum.elim_inr, h_step_hyp_59658, hI]
          omega
      have h_step_hyp_27566 : ∑ K : {I // I ⊆ insert a S}, ((k + 1 - K.1.card : ℕ) : ℝ) *
          IsMatrixLinearIffPred80 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) K.1 = h_card_sum_subset_hyp + PolynomialRingsNs2250 := by
        rw [← (wittSubspaceDef_102 ha).sum_comp]
        simp_rw [ho, hz]
        rw [Fintype.sum_sum_type]
        rfl
      rw [h_step_hyp_27566]
      exact witt_subspace_prop_lem_136 hB hU (wittSubspaceDef_102 ha) (wittSubspaceDef_102 ha) hmono hz
        (fun β l => witt_subspace_subset_lem_8 G.s ha β l) ho

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
