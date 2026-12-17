import Proofs.General.AuxLemmas1399

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349

private theorem lin_indep_lem_10 {K ι : Type} [Field K] [Finite ι]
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
    rw [Finset.sum_eq_single i (fun i' _ aux_sym_8036 => ?_) (by simp)] at hs
    · simpa [hd] using hs
    · by_cases aux_sym_6589 : v i' i = 0
      · simp [aux_sym_6589]
      · rw [ih (c i') (hi ▸ ho i i' aux_sym_8036 aux_sym_6589) i' rfl, zero_mul]

private theorem subset_of_finset_lem_7 {A : AuxStruct6} {r : ℕ} (s : Fin r → A.AuxStruct4) (T : Finset (Fin r))
    (P : A.aux_sym_7730) : AuxNs6901 P fun I I' : {I // I ⊆ T} => auxDef_10582 s I.1 I'.1 := by
  refine lin_indep_lem_10 (fun I => I.1.card) _ (fun I => ?_)
    (fun I I' aux_sym_8036 aux_sym_6589 => ?_)
  · simp [Matrix.of_apply, auxDef_10582]
  · have hsub : I'.1 ⊆ I.1 := by
      by_contra h
      exact aux_sym_6589 (by simp only [Matrix.of_apply, auxDef_10582, h, ↓reduceIte, map_zero,
        WittVector.zero_coeff])
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun h => aux_sym_8036 (Subtype.ext h)⟩)

private def finsetDef_345 (r : ℕ) : Unit ≃ {I : Finset (Fin r) // I ⊆ ∅} where
  toFun _ := ⟨∅, Finset.Subset.refl _⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv I := Subtype.ext (Finset.subset_empty.mp I.2).symm

private def aux_sym_7942 {r : ℕ} (a : Fin r) (T : Finset (Fin r)) :
    {I // I ⊆ T} ⊕ {I // I ⊆ T} → {I // I ⊆ insert a T}
  | .inl I => ⟨I.1, I.2.trans (Finset.subset_insert a T)⟩
  | .inr I => ⟨insert a I.1, Finset.insert_subset_insert a I.2⟩

private theorem bijective_of_finset_lem {r : ℕ} {a : Fin r} {T : Finset (Fin r)} (ha : a ∉ T) :
    Function.Bijective (aux_sym_7942 a T) := by
  have hI : ∀ I : {I // I ⊆ T}, a ∉ I.1 := fun I h => ha (I.2 h)
  constructor
  · rintro (I | I) (J | J) h <;> simp only [aux_sym_7942, Subtype.mk.injEq] at h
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

private def auxDef_1021 {r : ℕ} {a : Fin r} {T : Finset (Fin r)} (ha : a ∉ T) :
    {I // I ⊆ T} ⊕ {I // I ⊆ T} ≃ {I // I ⊆ insert a T} :=
  Equiv.ofBijective _ (bijective_of_finset_lem ha)

private theorem eq_of_finset_lem_26 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (hI : a ∉ I) (aux_sym_5952 : a ∉ J) :
    auxDef_10582 s I (insert a J) = s a * auxDef_10582 s I J := by
  unfold auxDef_10582
  by_cases h : I ⊆ J
  · have h' : I ⊆ insert a J := (Finset.subset_insert_iff_of_notMem hI).mpr h
    simp only [h, h', ↓reduceIte, Finset.insert_sdiff_of_notMem _ hI]
    exact Finset.prod_insert fun h'' => aux_sym_5952 (Finset.mem_sdiff.mp h'').1
  · have h' : ¬I ⊆ insert a J := mt (Finset.subset_insert_iff_of_notMem hI).mp h
    simp only [h, h', ↓reduceIte, mul_zero]

private theorem eq_of_finset_lem_371 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (hI : a ∉ I) (aux_sym_5952 : a ∉ J) :
    auxDef_10582 s (insert a I) (insert a J) = auxDef_10582 s I J := by
  simp only [auxDef_10582, Finset.insert_subset_insert_iff hI, Finset.insert_sdiff_insert,
    Finset.sdiff_insert_of_notMem aux_sym_5952]

private theorem eq_zero_of_finset_lem_14 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (aux_sym_5952 : a ∉ J) : auxDef_10582 s (insert a I) J = 0 := by
  have h : ¬insert a I ⊆ J := fun h => aux_sym_5952 (h (Finset.mem_insert_self a I))
  simp only [auxDef_10582, h, ↓reduceIte]

private theorem eq_of_finset_lem_340 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {T : Finset (Fin r)} (ha : a ∉ T) (β l : {I // I ⊆ T} ⊕ {I // I ⊆ T}) :
    auxDef_10582 s (auxDef_1021 ha β).1 (auxDef_1021 ha l).1 = auxDef_653 Sum.inl Sum.inr (fun _ => s a)
      (aux_sym_3491 (fun I I' : {I // I ⊆ T} => auxDef_10582 s I.1 I'.1)
        fun I I' : {I // I ⊆ T} => auxDef_10582 s I.1 I'.1) β l := by
  have hI : ∀ I : {I // I ⊆ T}, a ∉ I.1 := fun I h => ha (I.2 h)
  simp only [auxDef_1021, Equiv.ofBijective_apply, auxDef_653]
  rcases β with I | I <;> rcases l with J | J <;>
    simp [aux_sym_7942, aux_sym_3491, eq_of_finset_lem_26 s (hI I) (hI J),
      eq_of_finset_lem_371 s (hI I) (hI J), eq_zero_of_finset_lem_14 s (hI J)]

private theorem aux_lem_4529 (hB : AuxNs5493) {A : AuxStruct6} {n : ℕ} {L : aux_sym_1884 A n}
    (hU : L.AuxNs220) {𝒜 σ 𝒜' σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] (e : 𝒜 ≃ 𝒜') (f : σ ≃ σ')
    {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.AuxStruct4} {o : σ → ℕ} {D : ℝ} {c : ℕ} (h : L.aux_sym_6479 z w o D c)
    {z' : 𝒜' → ℝ} {w' : σ' → 𝒜' → A.AuxStruct4} {o' : σ' → ℕ} (hz : ∀ l, z' (e l) = z l)
    (hw : ∀ α l, w' (f α) (e l) = w α l) (ho : ∀ α, o' (f α) = o α) :
    L.aux_sym_6479 z' w' o' D c := by
  classical
  unfold aux_sym_1884.aux_sym_6479 at h ⊢
  have h1 := (((hB L hU).2 z w).2 _ _ c h).2.1 f.symm f.symm.injective
    fun q hq => (hq (f.symm.surjective q.1)).elim
  have h2 := (((hB L hU).2 z (w ∘ f.symm)).2 _ _ c h1).2.2 e z' w' e.injective (funext hz)
    fun α v => (Fintype.sum_equiv e _ _ fun l => ?_).symm
  · have ha' : aux_sym_3699 (n := n) o' = fun q => aux_sym_3699 o (f.symm q.1, q.2) :=
      funext fun q => by simp only [aux_sym_3699, ← ho, f.apply_symm_apply]
    rw [ha']
    exact h2
  · have := hw (f.symm α) l
    rw [f.apply_symm_apply] at this
    simp [this]

private theorem aux_le_lem_10 (t j : ℕ) :
    (t + 1) ^ (j + 1) + (t + 1) ^ j ≤ (t + 1 + 1) ^ (j + 1) := by
  have h := Nat.pow_le_pow_left (Nat.le_succ (t + 1)) j
  rw [pow_succ, pow_succ]
  nlinarith

private theorem aux_le_lem_6393 (c₀ t k : ℕ) :
    (c₀ + 3) * (t + 1) ^ (k + 1) - 3 + ((c₀ + 3) * (t + 1) ^ k - 3) + 2 + 1 ≤
      (c₀ + 3) * (t + 1 + 1) ^ (k + 1) - 3 := by
  have h := Nat.mul_le_mul_left (c₀ + 3) (aux_le_lem_10 t k)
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

private theorem card_sum_le_of_finset_lem_7 {r : ℕ} (T : Finset (Fin r)) (j : ℕ) :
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
      have h3 := aux_le_lem_10 T.card j
      omega

private theorem sum_le_lem_218 {r n : ℕ} (S : Finset (Fin r)) (j : ℕ) (hS : S.card ≤ r)
    (hj : j ≤ n) : ∑ I : {I // I ⊆ S}, (j - I.1.card) ≤ n * (r + 1) ^ n := by
  have h1 : ∀ I : {I // I ⊆ S}, j - I.1.card ≤ j * (if I.1.card ≤ j then 1 else 0) :=
    fun I => by split_ifs with h <;> omega
  calc ∑ I : {I // I ⊆ S}, (j - I.1.card)
      ≤ ∑ I : {I // I ⊆ S}, j * (if I.1.card ≤ j then 1 else 0) :=
        Finset.sum_le_sum fun I _ => h1 I
    _ = j * ∑ I ∈ S.powerset, (if I.card ≤ j then 1 else 0) := by
        rw [← Finset.mul_sum, Finset.sum_subtype S.powerset fun _ => Finset.mem_powerset]
    _ ≤ j * (S.card + 1) ^ j := Nat.mul_le_mul_left _ (card_sum_le_of_finset_lem_7 S j)
    _ ≤ n * (r + 1) ^ n := Nat.mul_le_mul hj
        ((Nat.pow_le_pow_left (by omega) j).trans (Nat.pow_le_pow_right (by omega) hj))

private theorem card_eq_of_finset_lem_17 {r : ℕ} (S : Finset (Fin r)) :
    Fintype.card {I // I ⊆ S} = 2 ^ S.card := by
  rw [Fintype.card_of_subtype S.powerset fun _ => Finset.mem_powerset, Finset.card_powerset]

private theorem aux_le_lem_100 {n c₀ P U : ℕ} (hn : 0 < n) (hP : 1 ≤ P)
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

private theorem aux_sym_1154 {A : AuxStruct6} {n : ℕ} {L : aux_sym_1884 A n} (hU : L.AuxNs220) {H T : ℝ}
    {G : NumberFieldExpStruct A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : AuxNs1035 L G c₀) : G.r + 1 ≤ L.U := by
  have h := hF.count.2
  have hn : n ≠ 0 := (hU.aux_sym_9825.2.1).ne'
  have h1 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn _
  have h2 : 1 ≤ 100 * n ^ 2 * (c₀ + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc G.r + 1 ≤ (G.r + 1) ^ n := h1
    _ ≤ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ h2
    _ ≤ L.U := h

private theorem aux_le_lem_7309 {A : AuxStruct6} {n : ℕ} {L : aux_sym_1884 A n} (hU : L.AuxNs220) {H T : ℝ}
    {G : NumberFieldExpStruct A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : AuxNs1035 L G c₀) {m : ℕ} (hm : m ≤ G.r) :
    L.x ≤ L.J - (G.ℓ + 4 * L.x) * m ∧ L.J - (G.ℓ + 4 * L.x) * m ≤ L.J := by
  have h_step_655 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.aux_sym_9825.1
  have hxU : (L.U : ℝ) ≤ L.x := hU.size.2.2.2
  have hx0 : 0 ≤ L.x := by linarith
  have hH : 1 ≤ L.H := hU.size.2.2.1
  have h_step_48463 : (L.U : ℝ) ^ 2 ≤ (L.U : ℝ) ^ 36 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hUx : (L.U : ℝ) ^ 36 * L.x ≤ L.J := by
    have := hU.size.1
    have : 0 ≤ (L.U : ℝ) ^ 36 * L.H := by positivity
    nlinarith
  have hxJ : 4 * L.U * L.x ≤ 3 / 4 * L.J := by
    have h1 : (L.U : ℝ) ^ 2 * L.x ≤ (L.U : ℝ) ^ 36 * L.x := mul_le_mul_of_nonneg_right h_step_48463 hx0
    have h2 : 100 * L.U * L.x ≤ (L.U : ℝ) ^ 2 * L.x := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_655 (by linarith)) hx0
    nlinarith
  have hℓ := G.weight
  have h_step_28446 := hF.size.1
  have hm' : (m : ℝ) ≤ G.r := by exact_mod_cast hm
  have hr : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast aux_sym_1154 hU hF
  have h1 : G.ℓ * m ≤ G.ℓ * G.r := mul_le_mul_of_nonneg_left hm' hℓ.1
  have h2 : L.x * m ≤ L.x * G.r := mul_le_mul_of_nonneg_left hm' hx0
  have h3 : L.x * (G.r + 1) ≤ L.x * L.U := mul_le_mul_of_nonneg_left hr hx0
  have h4 : 0 ≤ (G.ℓ + 4 * L.x) * m := mul_nonneg (by linarith) (Nat.cast_nonneg m)
  constructor <;> nlinarith

private theorem le_of_finset_card_lem_10 {A : AuxStruct6} {n : ℕ} {L : aux_sym_1884 A n} (hU : L.AuxNs220) {H T : ℝ}
    {G : NumberFieldExpStruct A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : AuxNs1035 L G c₀) {i : ℕ}
    {I : Finset (Fin G.r)} (h : i + I.card ≤ G.r) :
    L.x ≤ aux_sym_6678 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I ∧
      aux_sym_6678 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I ≤ L.J := by
  have e : aux_sym_6678 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I =
      L.J - (G.ℓ + 4 * L.x) * ((i + I.card : ℕ) : ℝ) := by
    unfold aux_sym_6678
    push_cast
    ring
  rw [e]
  exact aux_le_lem_7309 hU hF h

private theorem aux_le_lem_7615 {ι : Type} [Fintype ι] (o : ι → ℕ) (z : ι → ℝ) (J : ℝ)
    (h0 : ∀ l, 0 ≤ z l) (aux_sym_5952 : ∀ l, z l ≤ J) :
    0 ≤ ∑ l, (o l : ℝ) * z l ∧ ∑ l, (o l : ℝ) * z l ≤ J * ((∑ l, o l : ℕ) : ℝ) := by
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (h0 l), ?_⟩
  rw [Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => by
    rw [mul_comm J]
    exact mul_le_mul_of_nonneg_left (aux_sym_5952 l) (Nat.cast_nonneg _)

private theorem aux_le_lem_3599 {κ lam J U D M c : ℝ} (hκ : κ ≤ 2 / 5 * lam ^ 2) (aux_sym_5952 : 0 ≤ J)
    (hU : 0 < U) (hD0 : 0 ≤ D) (hD : D ≤ J * (2 * M)) (hc : c ≤ U) (hM : 8 / 5 * M + 2 ≤ U) :
    2 * (κ * D + c * (lam ^ 2 * J / U)) ≤ U * lam ^ 2 * J := by
  have hΛ : 0 ≤ lam ^ 2 * J := mul_nonneg (sq_nonneg _) aux_sym_5952
  have h1 : κ * D ≤ 2 / 5 * lam ^ 2 * (J * (2 * M)) :=
    mul_le_mul hκ hD hD0 (by positivity)
  have h2 : c * (lam ^ 2 * J / U) ≤ lam ^ 2 * J := by
    rw [← mul_div_assoc, div_le_iff₀ hU]
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right hM hΛ
  nlinarith

theorem aux_lem_25011 : auxDef_11676 := by
  intro hB hO hM hSp hSB A n L hU H T G c₀ hF S
  have hx0 : 0 ≤ L.x := by linarith [hU.size.2.2.2, (show (0 : ℝ) ≤ L.U from Nat.cast_nonneg _)]
  have h_step_35628 : 0 ≤ L.J := by
    have := (aux_le_lem_7309 hU hF (Nat.zero_le G.r)).1
    rw [Nat.cast_zero, mul_zero, sub_zero] at this
    linarith
  induction S using Finset.induction_on with
  | empty =>
    intro i j hi hj
    have hi' : i ≤ G.r := by simpa using hi
    have h1 := hF.base.2 i hi' j hj
    have hc : (c₀ + 3) * ((∅ : Finset (Fin G.r)).card + 1) ^ j - 3 = c₀ := by simp
    have hD : ∑ I : {I // I ⊆ (∅ : Finset (Fin G.r))}, ((j - I.1.card : ℕ) : ℝ) *
        aux_sym_6678 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1 =
        j * (L.J - (G.ℓ + 4 * L.x) * i) := by
      rw [← (finsetDef_345 G.r).sum_comp]
      simp [finsetDef_345, aux_sym_6678]
    rw [hc, hD]
    exact aux_lem_4529 hB hU (finsetDef_345 G.r) (finsetDef_345 G.r) h1
      (fun _ => by simp [finsetDef_345, aux_sym_6678])
      (fun _ _ => by simp [finsetDef_345, auxDef_10582]) fun _ => by simp [finsetDef_345]
  | insert a S ha ih =>
    intro i j hi hj
    have hct : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
    rw [hct] at hi ⊢
    rcases j with _ | k
    · have h0 := hSB L hU
        (fun I : {I // I ⊆ insert a S} => aux_sym_6678 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
        (fun I I' : {I // I ⊆ insert a S} => auxDef_10582 G.s I.1 I'.1) 0 0 0
      have h1 := (h0.2 (h0.1 fun P => subset_of_finset_lem_7 G.s _ P)).1 0
        ((c₀ + 3) * (S.card + 1 + 1) ^ 0 - 3) le_rfl (Nat.zero_le _)
      simp only [Nat.zero_sub, Nat.cast_zero, zero_mul, Finset.sum_const_zero]
      exact h1
    · have hX := ih i (k + 1) (by omega) hj
      have hY := ih (i + 1) k (by omega) (by omega)
      set aux_sym_10236 := fun I : {I // I ⊆ S} =>
        aux_sym_6678 (L.J - (G.ℓ + 4 * L.x) * (i : ℕ)) (G.ℓ + 4 * L.x) I.1 with h_step_37400
      set h_step_51291 := fun I : {I // I ⊆ S} =>
        aux_sym_6678 (L.J - (G.ℓ + 4 * L.x) * ((i + 1 : ℕ) : ℝ)) (G.ℓ + 4 * L.x) I.1 with h_step_8591
      set h_step_35127 := fun I I' : {I // I ⊆ S} => auxDef_10582 G.s I.1 I'.1 with h_step_53232
      set h_step_29963 := fun I : {I // I ⊆ S} => k + 1 - I.1.card with h_step_21165
      set h_step_25304 := fun I : {I // I ⊆ S} => k - I.1.card with h_step_52802
      set h_step_5170 := ∑ I : {I // I ⊆ S}, ((k + 1 - I.1.card : ℕ) : ℝ) * aux_sym_10236 I with hDX
      set aux_sym_10601 := ∑ I : {I // I ⊆ S}, ((k - I.1.card : ℕ) : ℝ) * h_step_51291 I with h_step_3358
      set aux_sym_8599 := (c₀ + 3) * (S.card + 1) ^ (k + 1) - 3 with h_step_31711
      set aux_sym_2906 := (c₀ + 3) * (S.card + 1) ^ k - 3 with h_step_44954
      have hP1 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
      have hN := aux_le_lem_100 hU.aux_sym_9825.2.1 hP1 hF.count.2
      have h_step_18188 : ∑ I, h_step_29963 I ≤ n * (G.r + 1) ^ n := sum_le_lem_218 S (k + 1) (by omega) hj
      have hsY : ∑ I, h_step_25304 I ≤ n * (G.r + 1) ^ n := sum_le_lem_218 S k (by omega) (by omega)
      have h_step_40366 : n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_right _ hP1
      have hpX : (S.card + 1) ^ (k + 1) ≤ (G.r + 1) ^ n :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hj)
      have aux_sym_4677 : (S.card + 1) ^ k ≤ (G.r + 1) ^ n :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have h_step_33255 : aux_sym_8599 ≤ (c₀ + 3) * (G.r + 1) ^ n :=
        (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hpX)
      have h_step_42488 : aux_sym_2906 ≤ (c₀ + 3) * (G.r + 1) ^ n :=
        (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ aux_sym_4677)
      have hcard : Fintype.card {I // I ⊆ S} ≤ 2 ^ G.r := by
        rw [card_eq_of_finset_lem_17]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h_step_16341 := hF.count.1
      have h_step_42041 : ∀ I, L.x ≤ aux_sym_10236 I ∧ aux_sym_10236 I ≤ L.J := fun I =>
        le_of_finset_card_lem_10 hU hF (by have := Finset.card_le_card I.2; omega)
      have h_step_23354 : ∀ I, L.x ≤ h_step_51291 I ∧ h_step_51291 I ≤ L.J := fun I =>
        le_of_finset_card_lem_10 hU hF (by have := Finset.card_le_card I.2; omega)
      have h_step_23784 : 0 ≤ h_step_5170 ∧ h_step_5170 ≤ L.J * ((∑ I, h_step_29963 I : ℕ) : ℝ) :=
        aux_le_lem_7615 h_step_29963 aux_sym_10236 L.J (fun I => hx0.trans (h_step_42041 I).1) fun I => (h_step_42041 I).2
      have h_step_55450 : 0 ≤ aux_sym_10601 ∧ aux_sym_10601 ≤ L.J * ((∑ I, h_step_25304 I : ℕ) : ℝ) :=
        aux_le_lem_7615 h_step_25304 h_step_51291 L.J (fun I => hx0.trans (h_step_23354 I).1) fun I => (h_step_23354 I).2
      have h_step_20044 : ((∑ I, h_step_29963 I : ℕ) : ℝ) + ((∑ I, h_step_25304 I : ℕ) : ℝ) ≤ 2 * (n * (G.r + 1) ^ n : ℕ) := by
        have : ∑ I, h_step_29963 I + ∑ I, h_step_25304 I ≤ 2 * (n * (G.r + 1) ^ n) := by omega
        exact_mod_cast this
      have hD : h_step_5170 + aux_sym_10601 ≤ L.J * (2 * (n * (G.r + 1) ^ n : ℕ)) := by nlinarith
      have h_step_7080 : (8 * (n * (G.r + 1) ^ n) + 12 : ℕ) ≤ (L.U : ℝ) := by
        exact_mod_cast (show 8 * (n * (G.r + 1) ^ n) + 12 ≤ L.U by omega)
      have h_step_23455 : (0 : ℝ) < L.U := by exact_mod_cast (show 0 < L.U by omega)
      push_cast at h_step_7080
      have h_step_1921 : L.AuxNs149 (Sum.elim aux_sym_10236 h_step_51291) (aux_sym_3699 (Sum.elim h_step_29963 h_step_25304))
          (L.S.κ * (h_step_5170 + aux_sym_10601) + ((aux_sym_8599 + aux_sym_2906 + 1 : ℕ) : ℝ) * L.aux_sym_7170) (aux_sym_8599 + aux_sym_2906) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [Fintype.card_sum]
          omega
        · rintro (I | I)
          · exact (h_step_42041 I).1
          · exact (h_step_23354 I).1
        · have h := (hO L.S (Sum.elim h_step_29963 h_step_25304) (by rintro (I | I) <;> simp [h_step_21165, h_step_52802] <;> omega)).2.1
          rw [Fintype.sum_sum_type] at h
          refine h.trans ?_
          exact_mod_cast (show ∑ I, h_step_29963 I + ∑ I, h_step_25304 I ≤ L.U by omega)
        · unfold aux_sym_1884.aux_sym_7170 aux_sym_1884.top
          have hc : ((aux_sym_8599 + aux_sym_2906 + 1 : ℕ) : ℝ) ≤ L.U := by
            exact_mod_cast (show aux_sym_8599 + aux_sym_2906 + 1 ≤ L.U by omega)
          exact aux_le_lem_3599 hU.lam.2.2 h_step_35628 h_step_23455 (add_nonneg h_step_23784.1 h_step_55450.1) hD hc
            (by push_cast; linarith)
        · omega
      have h_step_5812 := ((hSB L hU aux_sym_10236 h_step_35127 h_step_29963 h_step_5170 aux_sym_8599).2 hX).2.2.2.2.2 h_step_51291 h_step_35127 h_step_25304 aux_sym_10601 aux_sym_2906 h_step_1921 hY
      have h_step_5876 : L.AuxNs1240 (Sum.elim aux_sym_10236 h_step_51291) (Sum.elim h_step_29963 h_step_25304) (h_step_5170 + aux_sym_10601) (aux_sym_8599 + aux_sym_2906 + 2) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Fintype.card_sum]
          omega
        · rintro (I | I)
          · exact (h_step_42041 I).1
          · exact (h_step_23354 I).1
        · rintro (I | I) <;> simp [h_step_21165, h_step_52802] <;> omega
        · rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr]
          omega
        · rw [abs_of_nonneg (add_nonneg h_step_23784.1 h_step_55450.1)]
          have := mul_le_mul_of_nonneg_right
            (show (8 * (n * (G.r + 1) ^ n : ℕ) : ℝ) ≤ L.U by push_cast; linarith) h_step_35628
          push_cast at hD this
          nlinarith
        · omega
      have hPl : aux_sym_6449 (Sum.inl : {I // I ⊆ S} → _) Sum.inr (Sum.elim h_step_29963 h_step_25304) :=
        ⟨by rw [Sum.elim_inl_inr]; exact Function.injective_id,
          fun β => by simp only [Sum.elim_inl, Sum.elim_inr, h_step_21165, h_step_52802]; omega⟩
      have h_step_54861 : L.AuxNs3684 (Sum.elim aux_sym_10236 h_step_51291) (aux_sym_3491 h_step_35127 h_step_35127) Sum.inl Sum.inr (G.ℓ + 2 * L.x) :=
        hM L hU aux_sym_10236 h_step_51291 h_step_35127 h_step_35127 id id (G.ℓ + 2 * L.x) (by omega) fun N hN b =>
          ⟨fun l => if l = b then N else 0, fun l => by
            by_cases hl : l = b
            · subst hl
              simp only [↓reduceIte]
              calc |(N : ℝ)| * Real.exp (h_step_51291 l + 2 * L.x)
                  ≤ Real.exp (G.ℓ + 2 * L.x) * Real.exp (h_step_51291 l + 2 * L.x) :=
                    mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le
                _ = Real.exp (aux_sym_10236 l) := by
                    rw [← Real.exp_add]
                    congr 1
                    simp only [h_step_37400, h_step_8591, aux_sym_6678]
                    push_cast
                    ring
            · simp [hl, (Real.exp_pos _).le], fun α => by simp [aux_sym_198, h_step_53232, mul_comm]⟩
      have hlh : aux_sym_2211 (G.s a) ≤ G.ℓ := by
        unfold aux_sym_2211
        rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
        exact max_le (Real.one_le_exp G.weight.1) (G.aux_sym_7599 a)
      have h_step_33477 : G.ℓ + 2 * L.x ≤ 2 * L.J := by
        have hr1 : (1 : ℝ) ≤ G.r := by exact_mod_cast Fin.pos a
        have h1 : G.ℓ ≤ G.ℓ * G.r := le_mul_of_one_le_right G.weight.1 hr1
        have h2 := (aux_le_lem_7309 hU hF (le_refl G.r)).1
        have h3 : G.ℓ + 4 * L.x ≤ (G.ℓ + 4 * L.x) * G.r :=
          le_mul_of_one_le_right (by linarith [G.weight.1]) hr1
        linarith [G.weight.2, hF.size.1]
      have h_step_52284 := hSp L hU (Sum.elim aux_sym_10236 h_step_51291) (aux_sym_3491 h_step_35127 h_step_35127) (Sum.elim h_step_29963 h_step_25304) Sum.inl Sum.inr
        (G.s a) (G.ℓ + 2 * L.x) (h_step_5170 + aux_sym_10601) (aux_sym_8599 + aux_sym_2906 + 2) h_step_5876 hPl h_step_54861 (by linarith) h_step_33477
        (fun v aux_sym_6589 => G.off a v (by exact_mod_cast aux_sym_6589)) h_step_5812
      have hmono := ((hSB L hU _ _ _ _ _).2 h_step_52284).1 (h_step_5170 + aux_sym_10601)
        ((c₀ + 3) * (S.card + 1 + 1) ^ (k + 1) - 3) le_rfl (aux_le_lem_6393 c₀ S.card k)
      have hI : ∀ I : {I // I ⊆ S}, (insert a I.1).card = I.1.card + 1 := fun I =>
        Finset.card_insert_of_notMem fun h => ha (I.2 h)
      have hz : ∀ l, aux_sym_6678 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) (auxDef_1021 ha l).1 =
          Sum.elim aux_sym_10236 h_step_51291 l := by
        rintro (I | I)
        · rfl
        · simp only [auxDef_1021, Equiv.ofBijective_apply, aux_sym_7942, Sum.elim_inr, h_step_8591,
            aux_sym_6678, hI]
          push_cast
          ring
      have ho : ∀ β, k + 1 - (auxDef_1021 ha β).1.card = Sum.elim h_step_29963 h_step_25304 β := by
        rintro (I | I)
        · rfl
        · simp only [auxDef_1021, Equiv.ofBijective_apply, aux_sym_7942, Sum.elim_inr, h_step_52802, hI]
          omega
      have h_step_24382 : ∑ K : {I // I ⊆ insert a S}, ((k + 1 - K.1.card : ℕ) : ℝ) *
          aux_sym_6678 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) K.1 = h_step_5170 + aux_sym_10601 := by
        rw [← (auxDef_1021 ha).sum_comp]
        simp_rw [ho, hz]
        rw [Fintype.sum_sum_type]
        rfl
      rw [h_step_24382]
      exact aux_lem_4529 hB hU (auxDef_1021 ha) (auxDef_1021 ha) hmono hz
        (fun β l => eq_of_finset_lem_340 G.s ha β l) ho

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
