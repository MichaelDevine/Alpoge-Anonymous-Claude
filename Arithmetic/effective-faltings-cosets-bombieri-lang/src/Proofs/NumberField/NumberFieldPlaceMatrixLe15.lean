module
public import Proofs.Galois.GaloisNumberFieldPlace

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField Matrix Filter Topology

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem exp_le_of_place_lem_6 (A : aux_sym_10109 K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (w : InfinitePlace K) (i : Fin n) :
    Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) ≤ placeExpISupDef A b z :=
  le_trans (le_ciSup (f := fun i => Real.exp (-b w i) * w ((A.inf w *ᵥ z) i))
      (Set.finite_range _).bddAbove i)
    (le_ciSup (f := fun w => ⨆ i, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i))
      (Set.finite_range _).bddAbove w)

theorem ne_zero_of_place_lem_5 (A : aux_sym_10109 K n) (a : FinitePlace K → Fin n → ℕ) :
    ∃ c : K, c ≠ 0 ∧ ∀ j, Pi.single j c ∈ aux_sym_5846 A a := by
  classical
  set N : ℕ := ∏ u ∈ A.T, Ideal.absNorm u.maximalIdeal.asIdeal
  have aux_sym_6804 : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ =>
    fun h => u.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h_step_34140 : ∀ v ∈ A.T, v (N : K) < 1 := by
    intro v aux_sym_6589
    have hmem : (N : 𝓞 K) ∈ v.maximalIdeal.asIdeal := by
      obtain ⟨c, hc⟩ : Ideal.absNorm v.maximalIdeal.asIdeal ∣ N := Finset.dvd_prod_of_mem _ aux_sym_6589
      rw [hc, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
    have h := (FinitePlace.norm_lt_one_iff_mem (K := K) (v := v.maximalIdeal) (N : 𝓞 K)).2 hmem
    rwa [FinitePlace.norm_embedding_eq, map_natCast] at h
  have hP : ∀ v : FinitePlace K, 0 < placeIdealDef_2 v := fun v => by
    unfold placeIdealDef_2
    exact_mod_cast Nat.pos_of_ne_zero fun h => v.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have aux_sym_398 : ∀ᶠ e in atTop, ∀ v ∈ A.T, ∀ i j,
      v (A.fin v i j) * v (N : K) ^ e < placeIdealDef_2 v ^ (-(a v i : ℤ)) := by
    rw [eventually_all_finset]
    intro v aux_sym_6589
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    have ht : Tendsto (fun e : ℕ => v (A.fin v i j) * v (N : K) ^ e) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (apply_nonneg v _) (h_step_34140 v aux_sym_6589)).const_mul
        (v (A.fin v i j))
    exact ht.eventually (gt_mem_nhds (zpow_pos (hP v) _))
  obtain ⟨e, he⟩ := aux_sym_398.exists
  refine ⟨((N ^ e : ℕ) : K), Nat.cast_ne_zero.mpr (pow_ne_zero _ aux_sym_6804), fun j => ⟨?_, ?_⟩⟩
  · intro i
    rw [Pi.single_apply]
    split_ifs
    · exact isIntegral_natCast _
    · exact isIntegral_zero
  · intro v aux_sym_6589 i
    have h1 : (A.fin v *ᵥ Pi.single j ((N ^ e : ℕ) : K)) i = A.fin v i j * (N : K) ^ e := by
      simp [Matrix.mulVec, dotProduct_single]
    rw [h1, map_mul, map_pow]
    exact (he v aux_sym_6589 i j).le

theorem mem_of_place_submodule_lem (A : aux_sym_10109 K n) (a : FinitePlace K → Fin n → ℕ)
    {W : Submodule K (Fin n → K)} (hW : W ≠ ⊤) : ∃ z ∈ aux_sym_5846 A a, z ∉ W := by
  classical
  obtain ⟨c, hc, aux_sym_446⟩ := ne_zero_of_place_lem_5 A a
  have hj : ∃ j : Fin n, (Pi.single j (1 : K) : Fin n → K) ∉ W := by
    by_contra h
    push Not at h
    apply hW
    rw [eq_top_iff, ← (Pi.basisFun K (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa using h j
  obtain ⟨j, hj⟩ := hj
  refine ⟨Pi.single j c, aux_sym_446 j, fun h => hj ?_⟩
  have h' : c • (Pi.single j (1 : K) : Fin n → K) ∈ W := by
    rwa [← Pi.single_smul, smul_eq_mul, mul_one]
  exact (Submodule.smul_mem_iff W hc).mp h'

theorem le_of_place_lem_98 (A : aux_sym_10109 K n) (hA : ∀ w, IsUnit (A.inf w))
    (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ) (B : ℝ) :
    {z | z ∈ aux_sym_5846 A a ∧ placeExpISupDef A b z ≤ B}.Finite := by
  set B' := max B 0
  have hB0 : 0 ≤ B' := le_max_right _ _
  set c : InfinitePlace K → Fin n → ℝ := fun w j =>
    ∑ i, w ((A.inf w)⁻¹ j i) * (Real.exp (b w i) * B')
  have hc0 : ∀ w j, 0 ≤ c w j := fun w j =>
    Finset.sum_nonneg fun i _ => mul_nonneg (apply_nonneg w _) (mul_nonneg (Real.exp_pos _).le hB0)
  set D : ℝ := ∑ w, ∑ j, c w j
  have h_step_40667 : ∀ z, placeExpISupDef A b z ≤ B → ∀ w j, w (z j) ≤ c w j := by
    intro z hz w j
    have hM : IsUnit (A.inf w).det := (Matrix.isUnit_iff_isUnit_det _).mp (hA w)
    have hz' : z = (A.inf w)⁻¹ *ᵥ (A.inf w *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
    have hi : ∀ i, w ((A.inf w *ᵥ z) i) ≤ Real.exp (b w i) * B' := by
      intro i
      have h1 := exp_le_of_place_lem_6 A b z w i
      have h2 : w ((A.inf w *ᵥ z) i) =
          Real.exp (b w i) * (Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [h2]
      exact mul_le_mul_of_nonneg_left (h1.trans (hz.trans (le_max_left _ _))) (Real.exp_pos _).le
    have h_step_281 : z j = ∑ i, (A.inf w)⁻¹ j i * (A.inf w *ᵥ z) i := by
      conv_lhs => rw [hz']
      rfl
    calc w (z j) = ‖w.embedding (∑ i, (A.inf w)⁻¹ j i * (A.inf w *ᵥ z) i)‖ := by
          rw [InfinitePlace.norm_embedding_eq, ← h_step_281]
      _ ≤ ∑ i, ‖w.embedding ((A.inf w)⁻¹ j i * (A.inf w *ᵥ z) i)‖ := by
          rw [map_sum]
          exact norm_sum_le _ _
      _ = ∑ i, w ((A.inf w)⁻¹ j i) * w ((A.inf w *ᵥ z) i) := by
          simp only [map_mul, norm_mul, InfinitePlace.norm_embedding_eq]
      _ ≤ c w j := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hi i) (apply_nonneg w _)
  refine (Set.Finite.pi (t := fun _ : Fin n =>
      {x : K | IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ D})
      fun _ => Embeddings.finite_of_norm_le K ℂ D).subset ?_
  rintro z ⟨h_step_8231, h_step_31160⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, forall_const]
  intro j
  refine ⟨h_step_8231.1 j, fun φ => ?_⟩
  rw [← InfinitePlace.apply]
  calc (InfinitePlace.mk φ) (z j) ≤ c (InfinitePlace.mk φ) j := h_step_40667 z h_step_31160 _ j
    _ ≤ ∑ j', c (InfinitePlace.mk φ) j' :=
        Finset.single_le_sum (fun j' _ => hc0 _ j') (Finset.mem_univ j)
    _ ≤ D := Finset.single_le_sum (f := fun w => ∑ j', c w j')
        (fun w _ => Finset.sum_nonneg fun j' _ => hc0 w j') (Finset.mem_univ _)

theorem le_of_place_submodule_lem (A : aux_sym_10109 K n) (hA : ∀ w, IsUnit (A.inf w))
    (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
    {W : Submodule K (Fin n → K)} (hW : W ≠ ⊤) :
    ∃ y ∈ aux_sym_5846 A a, y ∉ W ∧ ∀ z ∈ aux_sym_5846 A a, z ∉ W → placeExpISupDef A b y ≤ placeExpISupDef A b z := by
  obtain ⟨z₀, hz₀, h_step_40901⟩ := mem_of_place_submodule_lem A a hW
  have hfin : {z | (z ∈ aux_sym_5846 A a ∧ z ∉ W) ∧ placeExpISupDef A b z ≤ placeExpISupDef A b z₀}.Finite :=
    (le_of_place_lem_98 A hA a b (placeExpISupDef A b z₀)).subset fun z hz => ⟨hz.1.1, hz.2⟩
  obtain ⟨y, ⟨⟨hy, h_step_4077⟩, h_step_27977⟩, aux_sym_2099⟩ :=
    Set.exists_min_image _ (placeExpISupDef A b) hfin ⟨z₀, ⟨hz₀, h_step_40901⟩, le_rfl⟩
  refine ⟨y, hy, h_step_4077, fun z hz h_step_52143 => ?_⟩
  by_cases h : placeExpISupDef A b z ≤ placeExpISupDef A b z₀
  · exact aux_sym_2099 z ⟨⟨hz, h_step_52143⟩, h⟩
  · exact h_step_27977.trans (not_le.mp h).le

def submoduleDef_6 (g : Submodule K (Fin n → K) → Fin n → K) : ℕ → Submodule K (Fin n → K)
  | 0 => ⊥
  | k + 1 => submoduleDef_6 g k ⊔ K ∙ g (submoduleDef_6 g k)

omit [NumberField K] in
theorem finrank_le_of_submodule_lem_8 (g : Submodule K (Fin n → K) → Fin n → K)
    (hg : ∀ U : Submodule K (Fin n → K), U ≠ ⊤ → g U ∉ U) :
    ∀ k ≤ n, Module.finrank K (submoduleDef_6 g k) = k
  | 0, _ => finrank_bot K _
  | k + 1, hk => by
    have ih := finrank_le_of_submodule_lem_8 g hg k (by omega)
    have aux_sym_8036 : submoduleDef_6 g k ≠ ⊤ := by
      intro h
      rw [h, finrank_top, Module.finrank_fin_fun] at ih
      omega
    have hy := hg _ aux_sym_8036
    have hy0 : g (submoduleDef_6 g k) ≠ 0 := fun h => hy (h ▸ Submodule.zero_mem _)
    have hinf : submoduleDef_6 g k ⊓ K ∙ g (submoduleDef_6 g k) = ⊥ :=
      disjoint_iff.mp ((Submodule.disjoint_span_singleton' hy0).mpr hy)
    have h := Submodule.finrank_sup_add_finrank_inf_eq (submoduleDef_6 g k) (K ∙ g (submoduleDef_6 g k))
    rw [hinf, finrank_bot, add_zero, ih, finrank_span_singleton hy0] at h
    exact h

omit [NumberField K] in
theorem le_of_submodule_lem_62 (g : Submodule K (Fin n → K) → Fin n → K) :
    ∀ k ≤ n, aux_sym_140 (fun i : Fin n => g (submoduleDef_6 g i.val)) k = submoduleDef_6 g k
  | 0, _ => by simp [aux_sym_140, submoduleDef_6]
  | k + 1, hk => by
    have ih := le_of_submodule_lem_62 g k (by omega)
    have hs : {j : Fin n | j.val < k + 1} = insert ⟨k, hk⟩ {j : Fin n | j.val < k} := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]
      omega
    unfold aux_sym_140 at ih ⊢
    rw [hs, Set.image_insert_eq, Submodule.span_insert, ih, sup_comm]
    rfl

theorem aux_lem_25581 : numberFieldPlaceFinsetDef_7 := by
  intro n R K _ _ L T h_step_14247 aux_sym_5389 hF a b
  set A := aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389
  have hA : ∀ w, IsUnit (A.inf w) := fun w =>
    Matrix.linearIndependent_rows_iff_isUnit.mp (hF.1 w)
  have hex : ∀ U : Submodule K (Fin n → K), U ≠ ⊤ → ∃ y ∈ aux_sym_5846 A a, y ∉ U ∧
      ∀ z ∈ aux_sym_5846 A a, z ∉ U → placeExpISupDef A b y ≤ placeExpISupDef A b z :=
    fun U hU => le_of_place_submodule_lem A hA a b hU
  choose! g hgl hgU h_step_42173 using hex
  set x : Fin n → Fin n → K := fun i => g (submoduleDef_6 g i.val)
  have hrank := finrank_le_of_submodule_lem_8 g hgU
  have h_step_24349 := le_of_submodule_lem_62 g
  have aux_sym_8036 : ∀ k < n, submoduleDef_6 g k ≠ ⊤ := by
    intro k hk h
    have := hrank k hk.le
    rw [h, finrank_top, Module.finrank_fin_fun] at this
    omega
  refine ⟨x, fun k => placeExpISupDef A b (x k), ?_, fun k => ?_⟩
  · apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · have htop : submoduleDef_6 g n = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hrank n le_rfl, Module.finrank_fin_fun])
      have hr : Set.range x = x '' {j : Fin n | j.val < n} := by
        rw [← Set.image_univ]
        congr 1
        ext j
        simp
      rw [hr, ← htop, ← h_step_24349 n le_rfl]
      rfl
    · simp
  · have hk := aux_sym_8036 k.val k.isLt
    refine ⟨hgl _ hk, rfl, fun z hz hzf => ?_⟩
    rw [h_step_24349 k.val k.isLt.le] at hzf
    exact h_step_42173 _ hk z hz hzf

end aux_sym_5167.AuxNs191.AuxNs380
