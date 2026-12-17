module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly93
public import Proofs.General.AuxLeLemmas21
public import Proofs.IntermediateField.IntermediateFieldDerivationPoly20

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs228
open aux_sym_4157 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs289 aux_sym_5167.V.AuxNs289.AuxNs294 aux_sym_5167.V.aux_sym_6479 AuxNs5957 AuxNs1101.AuxNs100
open aux_sym_5167.V.aux_sym_6479.AuxNs3730.aux_sym_141 (optionDef_6 eq_of_option_lem_17 aux_sym_4397)
open aux_sym_5167.V.aux_sym_6479.AuxNs3730.IntermediateFieldDerivationNs17 (sum_eq_of_derivation_lem_17 of_intermediate_field_derivation_lem_6)

theorem aux_lem_21915 : auxDef_13082 := by
  intro dual ext lift aux_sym_9131 G G' hL hS hC hE hV X g b J ξ D t hR h_step_13483 h_step_31574 hξ ht ht' w
  classical
  obtain ⟨hAdd, h_step_50180, -, -, -, -, -, h_step_10585, -⟩ := hS
  have hG : aux_sym_8606 G := hL.1
  obtain ⟨aux_sym_2965, -, -, hgen⟩ := hR
  let E₀ : AuxNs1828 := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := aux_sym_2965.indep }
  have hcard := aux_sym_2965.card_le
  have hyg : Fintype.card (Fin X.m ⊕ Fin X.s) ≤ g := by omega
  have hsg : X.s ≤ g := by omega
  have h_step_29888 : IsTranscendenceBasis X.κ ξ :=
    (of_intermediate_field_derivation_lem_6 X.κ h_step_13483).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [← X.basis.cardinalMk_eq_trdeg])
  have hbs : b ≤ X.s := by
    have h := ht.cardinalMk_le_trdeg
    rw [← X.basis.cardinalMk_eq_trdeg] at h
    simpa using h
  have aux_sym_6565 : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have h_step_21305 : ∀ {k k' : ℕ}, k ≤ k' → G^[k] g ≤ G^[k'] g := fun h => hG.aux_sym_3857 h le_rfl
  have hmono : ∀ {k k' : ℕ} {x : X.K}, k ≤ k' → aux_sym_9536 (G^[k] g) X.y x → aux_sym_9536 (G^[k'] g) X.y x :=
    fun h hx => aux_sym_10705 (h_step_21305 h) hx
  have h_step_15700 : ∀ {k : ℕ} {x : X.K}, k ≤ 99 → aux_sym_9536 (G^[k] g) X.y x → x ∈ X.z.A :=
    fun hk hx => hgen _ (aux_sym_10705 (hL.le le_rfl hk) hx)
  have aux_sym_6647 : ∀ {k : ℕ}, 1 ≤ k → aux_sym_9536 (G^[k] g) X.y 0 := fun hk =>
    aux_lem_19447 ((show 1 ≤ G^[1] g from (hG.aux_le_lem_2123 g).trans' (by omega)).trans (h_step_21305 hk))
  have hinv : ∀ {k : ℕ} {x : X.K}, aux_sym_9536 (G^[k] g) X.y x → aux_sym_9536 (G^[k + 1] g) X.y x⁻¹ := by
    intro k x hx
    have h := (hAdd E₀ _ x x hx hx).2.2.2.1
    rwa [aux_sym_6565] at h
  have hmul : ∀ {k : ℕ} {x x' : X.K}, aux_sym_9536 (G^[k] g) X.y x → aux_sym_9536 (G^[k] g) X.y x' →
      aux_sym_9536 (G^[k + 1] g) X.y (x * x') := by
    intro k x x' hx hx'
    have h := (hAdd E₀ _ x x' hx hx').2.1
    rwa [aux_sym_6565] at h
  have aux_sym_2075 : ∀ {k : ℕ} {x x' : X.K}, aux_sym_9536 (G^[k] g) X.y x → aux_sym_9536 (G^[k] g) X.y x' →
      aux_sym_9536 (G^[k + 2] g) X.y (x / x') := by
    intro k x x' hx hx'
    rw [div_eq_mul_inv]
    exact hmul (hmono (Nat.le_succ k) hx) (hinv hx')
  have h_step_12033 : ∀ j i, aux_sym_9536 (G^[1] g) X.y (D j (X.y i)) := by
    intro j i
    cases i with
    | inl k =>
      have hc : X.c (X.j k) ∈ X.κ := by
        rw [aux_sym_2965.base]
        exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
      change aux_sym_9536 _ _ (D j (X.c (X.j k)))
      rw [h_step_13483.1 j _ hc]
      exact aux_sym_6647 le_rfl
    | inr i => exact hmono (Nat.zero_le 1) (h_step_31574.2.2 j i)
  have h_step_14152 : ∀ {k : ℕ} {x : X.K} (j : Fin X.s), 1 ≤ k → aux_sym_9536 (G^[k] g) X.y x →
      aux_sym_9536 (G^[k + 1] g) X.y (D j x) := by
    intro k x j hk hx
    have h := h_step_10585 E₀ (G^[k] g) (D j) x ⟨hyg.trans (hG.aux_sym_582 k g), hyg.trans (hG.aux_sym_582 k g),
      fun i => hmono hk (h_step_12033 j i)⟩ hx
    rwa [aux_sym_6565] at h
  have h_step_4656 : ∀ (u : Fin b → X.K) (B : Fin b → Fin X.s), (∀ k, aux_sym_9536 (G^[1] g) X.y (u k)) →
      aux_sym_9536 (G^[5] g) X.y (aux_sym_7846 (D ∘ B) u) := by
    intro u B hu
    have h_step_1308 : ∀ a i, aux_sym_9536 (G^[4] g) X.y ((D ∘ B) a (u i) / u i) := fun a i =>
      aux_sym_2075 (h_step_14152 (B a) le_rfl (hu i)) (hmono (by norm_num) (hu i))
    have h := (h_step_50180 E₀ (G^[4] g) (Fin b)).2 (Matrix.of fun a i => (D ∘ B) a (u i) / u i)
      (by rw [Fintype.card_fin]; exact hbs.trans (hsg.trans (hG.aux_sym_582 4 g))) fun a i => h_step_1308 a i
    rwa [aux_sym_6565] at h
  obtain ⟨h_step_7639, h_step_35042⟩ := hC E₀ (G^[1] g) (hyg.trans (hG.aux_sym_582 1 g))
  have h_step_39743 : {f : X.K | f ∈ intermediateFieldDef_48 X.κ t ∧ f ≠ 0 ∧ aux_sym_9536 (G^[1] g) X.y f}.Finite :=
    h_step_7639.subset fun f hf => hf.2.2
  let h_step_31312 : Finset X.K := h_step_39743.toFinset
  have h_step_39905 : ∀ f, f ∈ h_step_31312 ↔ f ∈ intermediateFieldDef_48 X.κ t ∧ f ≠ 0 ∧ aux_sym_9536 (G^[1] g) X.y f := fun f =>
    h_step_39743.mem_toFinset
  have h_step_34264 : Fintype.card h_step_31312 ≤ G^[2] g := by
    rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card _ h_step_39743, ← aux_sym_6565]
    exact (Set.ncard_le_ncard (fun f hf => hf.2.2) h_step_7639).trans h_step_35042
  have aux_sym_9449 : ∀ k, t k ≠ 0 := ht.ne_zero
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : Fin b → Fin X.s, aux_sym_7846 (D ∘ B₀) t ≠ 0 := by
    obtain ⟨AuxStruct50, h_step_50947, hBs⟩ :=
      exists_isTranscendenceBasis_superset (R := X.κ) (s := Set.range t) ht.to_subtype_range
    obtain ⟨h_step_10850, h_step_47960⟩ := dual X.K X.κ AuxStruct50 Subtype.val hBs
    have h_step_21322 : ∀ k l, h_step_10850 ⟨t k, h_step_50947 ⟨k, rfl⟩⟩ (t l) = if k = l then 1 else 0 := by
      intro k l
      have h := h_step_47960.2 ⟨t k, h_step_50947 ⟨k, rfl⟩⟩ ⟨t l, h_step_50947 ⟨l, rfl⟩⟩
      by_cases aux_sym_8910 : k = l
      · subst aux_sym_8910
        simpa using h
      · have aux_sym_8036 : (⟨t k, h_step_50947 ⟨k, rfl⟩⟩ : AuxStruct50) ≠ ⟨t l, h_step_50947 ⟨l, rfl⟩⟩ :=
          fun e => aux_sym_8910 (ht.injective (congrArg Subtype.val e))
        simpa [aux_sym_8910, aux_sym_8036] using h
    have h := det_sum_lem_5 X.κ ext h_step_29888 h_step_13483 (L := X.K) (fun k => h_step_10850 ⟨t k, h_step_50947 ⟨k, rfl⟩⟩)
      (fun k => h_step_47960.1 _) t
    have hdiag : (Matrix.of fun a i => h_step_10850 ⟨t a, h_step_50947 ⟨a, rfl⟩⟩ (t i) / algebraMap X.K X.K (t i)) =
        Matrix.diagonal fun i => (t i)⁻¹ := by
      ext a i
      rw [Matrix.of_apply, h_step_21322, Matrix.diagonal_apply, Algebra.algebraMap_self, RingHom.id_apply]
      split_ifs with hai <;> simp [hai]
    rw [hdiag, Matrix.det_diagonal] at h
    obtain ⟨B, -, hB⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (h ▸ Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (aux_sym_9449 i))
    exact ⟨B, fun h0 => hB (by rw [h0, map_zero, mul_zero])⟩
  have h_step_5423 : ∀ k, t k ∈ h_step_31312 := fun k => (h_step_39905 _).2 ⟨(le_sup_right : _ ≤ intermediateFieldDef_48 X.κ t)
    (IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩), aux_sym_9449 k, hmono (Nat.zero_le 1) (ht' k)⟩
  have h_step_12302 : ∀ u : Fin b → X.K, (∀ k, u k ∈ h_step_31312) →
      aux_sym_7846 (D ∘ B₀) u ∈ X.z.A ∧ (aux_sym_7846 (D ∘ B₀) u)⁻¹ ∈ X.z.A := fun u hu =>
    have h := h_step_4656 u B₀ fun k => ((h_step_39905 _).1 (hu k)).2.2
    ⟨h_step_15700 (by norm_num) h, h_step_15700 (by norm_num) (hinv h)⟩
  let aux_sym_10603 : (Fin b → h_step_31312) → ℚ := fun σ => X.z.val (aux_sym_7846 (D ∘ B₀) fun k => (σ k : X.K))
  have hj : aux_sym_10603 ≠ 0 := by
    intro h
    exact aux_lem_253 X.z (h_step_12302 t h_step_5423).1 (h_step_12302 t h_step_5423).2 hB₀ (congrFun h fun k => ⟨t k, h_step_5423 k⟩)
  obtain ⟨σ, h_step_41279, hσ⟩ := aux_sym_9131 ℚ h_step_31312 (optionDef_6 w) b (fun f => X.z.val (f : X.K)) aux_sym_10603 hj
  let h_step_44369 : Fin b → X.K := fun k => (σ k : X.K)
  have h_step_45023 : ∀ k, h_step_44369 k ∈ h_step_31312 := fun k => (σ k).2
  have h_step_31128 : ∀ k, h_step_44369 k ≠ 0 := fun k => ((h_step_39905 _).1 (h_step_45023 k)).2.1
  have h_step_28212 : ∀ a (f : h_step_31312), (fun k => (Function.update σ a f k : X.K)) = Function.update h_step_44369 a (f : X.K) := by
    intro a f
    funext k
    by_cases hk : k = a
    · subst hk
      simp [h_step_44369]
    · simp [h_step_44369, Function.update_of_ne hk]
  have h_step_53629 : ∀ a (f : h_step_31312) k, Function.update h_step_44369 a (f : X.K) k ∈ h_step_31312 := by
    intro a f k
    rw [← h_step_28212]
    exact (Function.update σ a f k).2
  have h_step_8173 : aux_sym_7846 (D ∘ B₀) h_step_44369 ≠ 0 := fun h => h_step_41279 (by
    change X.z.val (aux_sym_7846 (D ∘ B₀) h_step_44369) = 0
    rw [h, aux_sym_290])
  let r : Fin b → h_step_31312 → X.K := fun a f => aux_sym_7846 (D ∘ B₀) (Function.update h_step_44369 a (f : X.K)) / aux_sym_7846 (D ∘ B₀) h_step_44369
  have h_step_52135 : ∀ a f, aux_sym_9536 (G^[7] g) X.y (r a f) := fun a f =>
    aux_sym_2075 (h_step_4656 _ B₀ fun k => ((h_step_39905 _).1 (h_step_53629 a f k)).2.2) (h_step_4656 h_step_44369 B₀ fun k => ((h_step_39905 _).1 (h_step_45023 k)).2.2)
  have h_step_45181 : ∀ a f, optionDef_6 w (X.z.val (r a f)) =
      optionDef_6 w (aux_sym_10603 (Function.update σ a f)) / optionDef_6 w (aux_sym_10603 σ) := by
    intro a f
    rw [aux_lem_517 X.z (h_step_12302 _ (h_step_53629 a f)).1 (h_step_12302 h_step_44369 h_step_45023).1 (h_step_12302 h_step_44369 h_step_45023).2, map_div₀]
    simp only [aux_sym_10603, h_step_28212]
    rfl
  have h_step_35333 : 0 < optionDef_6 w (aux_sym_10603 σ) := (optionDef_6 w).pos h_step_41279
  have h_step_48368 : ∀ a f, optionDef_6 w (X.z.val (r a f)) ≤ 1 := fun a f => by
    rw [h_step_45181, div_le_one h_step_35333]
    exact (hσ a f).1
  have h_step_32803 : ∀ a (f : h_step_31312), optionDef_6 w (X.z.val (f : X.K)) = 1 → optionDef_6 w (X.z.val (h_step_44369 a)) ≠ 1 →
      optionDef_6 w (X.z.val (r a f)) < 1 := fun a f h1 h2 => by
    rw [h_step_45181, div_lt_one h_step_35333]
    exact (hσ a f).2 h1 h2
  let aux_sym_998 : Matrix (Fin b) (Fin b) X.K := Matrix.of fun c i => D (B₀ c) (h_step_44369 i) / h_step_44369 i
  let aux_sym_5977 : Fin b → Derivation ℚ X.K X.K := fun a => ∑ c, aux_sym_998⁻¹ a c • D (B₀ c)
  have h_step_41128 : ∀ a y, aux_sym_5977 a y / y = aux_sym_7846 (D ∘ B₀) (Function.update h_step_44369 a y) / aux_sym_7846 (D ∘ B₀) h_step_44369 := by
    intro a y
    have h1 : aux_sym_5977 a y / y = Matrix.mulVec aux_sym_998⁻¹ (fun c => D (B₀ c) y / y) a := by
      simp only [aux_sym_5977, sum_eq_of_derivation_lem_17, Finset.sum_div, Matrix.mulVec, dotProduct, mul_div_assoc]
    rw [h1, Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply,
      smul_eq_mul, Matrix.cramer_apply, Ring.inverse_eq_inv', inv_mul_eq_div]
    simp only [aux_sym_7846]
    congr 2
    ext c i
    by_cases hi : i = a
    · subst hi
      simp [aux_sym_998]
    · simp [hi, aux_sym_998]
  have h_step_1905 : ∀ a, ∀ x ∈ X.κ, aux_sym_5977 a x = 0 := by
    intro a x hx
    simp only [aux_sym_5977, sum_eq_of_derivation_lem_17]
    exact Finset.sum_eq_zero fun c _ => by rw [h_step_13483.1 _ x hx, mul_zero]
  have h_step_11265 : ∀ a i, aux_sym_5977 a (h_step_44369 i) = if a = i then h_step_44369 i else 0 := by
    intro a i
    have h := h_step_41128 a (h_step_44369 i)
    by_cases hai : a = i
    · subst hai
      rw [Function.update_eq_self, div_self h_step_8173] at h
      rw [ite_eq_left rfl]
      exact (div_eq_one_iff_eq (h_step_31128 a)).1 h
    · have hz : aux_sym_7846 (D ∘ B₀) (Function.update h_step_44369 a (h_step_44369 i)) = 0 := by
        simp only [aux_sym_7846]
        exact Matrix.det_zero_of_column_eq hai fun k => by simp [Function.update_apply]
      rw [hz, zero_div, div_eq_zero_iff] at h
      rw [ite_eq_right hai]
      exact h.resolve_right (h_step_31128 i)
  choose aux_sym_9049 h_step_48837 using fun a => lift X.K (aux_sym_5977 a)
  let M := AlgebraicClosure X.K
  let c' : X.γ ⊕ Fin b → M := fun o => algebraMap X.K M (Sum.elim X.c t o)
  have h_step_36576 : gen c' = (intermediateFieldDef_48 X.κ t).map (IsScalarTower.toAlgHom ℚ X.K M) := by
    rw [intermediateFieldDef_48, aux_sym_2965.base, ← IntermediateField.adjoin_union, ← Set.Sum.elim_range,
      IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have h_step_48565 : ∀ y ∈ intermediateFieldDef_48 X.κ t, algebraMap X.K M y ∈ gen c' := fun y hy => by
    rw [h_step_36576]
    exact (IntermediateField.mem_map _).2 ⟨y, hy, rfl⟩
  have h_step_34837 : ∀ f ∈ gen c', ∃ f' ∈ intermediateFieldDef_48 X.κ t, algebraMap X.K M f' = f := fun f hf => by
    rw [h_step_36576] at hf
    exact (IntermediateField.mem_map _).1 hf
  let aux_sym_5237 : AuxNs1828 :=
    { K := M, τ := Fin X.m ⊕ Fin X.s, y := algebraMap X.K M ∘ X.y,
      indep := aux_sym_2965.indep.map' (f := IsScalarTower.toAlgHom ℚ X.K M) (algebraMap X.K M).injective }
  have : IsAlgClosed aux_sym_5237.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure X.K))
  have h_step_17703 : ∀ {k : ℕ} {x : X.K}, aux_sym_9536 k aux_sym_5237.y (algebraMap X.K M x) ↔ aux_sym_9536 k X.y x :=
    iff_of_ring_hom_lem_31 (algebraMap X.K M) (algebraMap X.K M).injective
  have aux_sym_10797 : aux_sym_5237.AuxStruct302 g c' := ⟨hyg, by rw [Fintype.card_sum, Fintype.card_fin]; omega, fun o => h_step_17703.2 (by
    cases o with
    | inl k => exact aux_sym_2965.size.1 k
    | inr k => exact ht' k)⟩
  have h_step_20283 : ∀ O : ValuationSubring M, (∀ q : ℚ, (q : M) ∈ O) → ∀ S : Fin b → Prop,
      (∀ a (f : h_step_31312), O.valuation (algebraMap X.K M (r a f)) ≤ 1 ∧
        (S a → O.valuation (algebraMap X.K M f) = 1 → O.valuation (algebraMap X.K M (r a f)) < 1)) →
      (∃ B : Fin b → Fin X.s, 1 ≤ O.valuation (algebraMap X.K M (aux_sym_7846 (D ∘ B) h_step_44369))) ∧
        ∀ a₀, S a₀ → (∀ j, O.valuation (algebraMap X.K M (ξ j)) = 1) →
          ∃ B : Fin b → Fin X.s, 1 < O.valuation (algebraMap X.K M (aux_sym_7846 (D ∘ B) h_step_44369)) := by
    intro O hQ S hr
    have hbound : ∀ a, derivationDef_5 aux_sym_5237 O (S a) (aux_sym_9049 a) (gen c') (G g) := by
      intro a f hf aux_sym_6822
      obtain ⟨f', hf', rfl⟩ := h_step_34837 f hf
      by_cases h0 : f' = 0
      · subst h0
        refine ⟨?_, fun _ h => ?_⟩
        · rw [map_zero, div_zero, map_zero]
          exact zero_le
        · rw [map_zero, map_zero] at h
          exact absurd h zero_ne_one
      · have h_step_8507 : f' ∈ h_step_31312 := (h_step_39905 f').2 ⟨hf', h0, h_step_17703.1 aux_sym_6822⟩
        have heq : aux_sym_9049 a (algebraMap X.K M f') / algebraMap X.K M f' = algebraMap X.K M (r a ⟨f', h_step_8507⟩) := by
          rw [h_step_48837, ← map_div₀, h_step_41128]
        refine ⟨?_, fun hs hu => ?_⟩
        · rw [heq]
          exact (hr a ⟨f', h_step_8507⟩).1
        · rw [heq]
          exact (hr a ⟨f', h_step_8507⟩).2 hs hu
    choose D'' h_step_43093 aux_sym_7917 using fun a => hE aux_sym_5237 O g (X.γ ⊕ Fin b) c' hQ aux_sym_10797 (S a) (aux_sym_9049 a) (hbound a)
    refine aux_lem_18910 X.κ ext h_step_29888 h_step_13483 O h_step_44369 h_step_31128 S D'' (fun a x hx => ?_) (fun a i => ?_) fun a j => ?_
    · rw [h_step_43093 a _ (h_step_48565 x ((le_sup_left : X.κ ≤ intermediateFieldDef_48 X.κ t) hx)), h_step_48837, h_step_1905 a x hx, map_zero]
    · rw [h_step_43093 a _ (h_step_48565 _ ((h_step_39905 _).1 (h_step_45023 i)).1), h_step_48837, h_step_11265]
      split_ifs <;> simp
    · exact aux_sym_7917 a _ (Set.mem_univ _) (h_step_17703.2 (hξ j))
  have h_step_2416 : ∀ {α : Type} [Fintype α] (a : α → X.K), Fintype.card α ≤ G^[7] g →
      (∀ i, aux_sym_9536 (G^[7] g) X.y (a i)) → E₀.AuxStruct302 (G^[7] g) a := fun _ hc hs =>
    ⟨hyg.trans (hG.aux_sym_582 7 g), hc, hs⟩
  have h_step_32069 : Fintype.card (Fin b × h_step_31312) ≤ G^[3] g := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact hG.aux_sym_351 (hbs.trans (hsg.trans (hG.aux_sym_582 2 g))) h_step_34264
  have h_step_7409 : Fintype.card (Fin b → Fin X.s) ≤ G^[1] g := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hG.aux_sym_32 (i := 0) hsg (hbs.trans hsg)
  have h_step_21276 : ∀ B : Fin b → Fin X.s, aux_sym_9536 (G^[7] g) X.y (aux_sym_7846 (D ∘ B) h_step_44369) := fun B =>
    hmono (by norm_num) (h_step_4656 h_step_44369 B fun k => ((h_step_39905 _).1 (h_step_45023 k)).2.2)
  have h_step_19078 : auxDef_12161 (G (G^[7] g)) E₀.y X.z := fun f hf => h_step_15700 (k := 8) (by norm_num) (by rwa [aux_sym_6565] at hf)
  obtain ⟨N, h_step_41110, h_step_7190, B₁, hB₁⟩ := hV E₀ (G^[7] g) (Fin b × h_step_31312) (Fin b → Fin X.s) (fun p => r p.1 p.2)
    (fun B => aux_sym_7846 (D ∘ B) h_step_44369) (h_step_2416 _ (h_step_32069.trans (h_step_21305 (by norm_num))) fun p => h_step_52135 p.1 p.2)
    (h_step_2416 _ (h_step_7409.trans (h_step_21305 (by norm_num))) h_step_21276)
    (fun O hQ hO => (h_step_20283 O hQ (fun _ => False) fun a f =>
      ⟨(O.valuation_le_one_iff _).2 (hO (a, f)), fun h => h.elim⟩).1)
    ℚ X.z (optionDef_6 w) h_step_19078 fun p => h_step_48368 p.1 p.2
  simp only [eq_of_option_lem_17] at hB₁
  have h_step_41258 : (1 : ℝ) ≤ G' g := by
    have h := (hG.aux_le_lem_9459 99 g).trans (hL.2 g)
    exact_mod_cast (show 1 ≤ G' g by omega)
  have h_step_48827 : 1 ≤ (G' g : ℝ) * aux_sym_5179 w (X.z.val (aux_sym_7846 (D ∘ B₁) h_step_44369)) := by
    have aux_sym_8119 : aux_decl_754 (optionDef_6 w) (G (G^[7] g) : ℝ) ≤ G (G^[7] g) ∧ 0 ≤ aux_decl_754 (optionDef_6 w) (G (G^[7] g) : ℝ) := by
      have h1 : (1 : ℝ) ≤ G (G^[7] g) := by
        have := hG.aux_le_lem_2123 (G^[7] g)
        exact_mod_cast (show 1 ≤ G (G^[7] g) by omega)
      unfold aux_decl_754
      split_ifs <;> constructor <;> linarith
    have aux_sym_8200 : (N : ℝ) * aux_decl_754 (optionDef_6 w) (G (G^[7] g) : ℝ) ≤ G' g := by
      have h := hG.aux_sym_351 (i := 8) (aux_sym_6565 7 ▸ h_step_41110) (le_refl (G^[8] g))
      have h' : ((N * G^[8] g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hL.le h (by norm_num)
      push_cast at h'
      have h_step_21241 : (G (G^[7] g) : ℝ) = G^[8] g := by rw [aux_sym_6565]
      calc (N : ℝ) * aux_decl_754 (optionDef_6 w) (G (G^[7] g) : ℝ) ≤ N * G (G^[7] g) :=
            mul_le_mul_of_nonneg_left aux_sym_8119.1 (Nat.cast_nonneg N)
        _ = N * G^[8] g := by rw [h_step_21241]
        _ ≤ G' g := h'
    have h1 := le_of_option_lem_6 h_step_7190 w
    have hj0 := aux_sym_4397 w (X.z.val (aux_sym_7846 (D ∘ B₁) h_step_44369))
    calc (1 : ℝ) ≤ N * aux_sym_5179 w N := h1
      _ ≤ N * (aux_decl_754 (optionDef_6 w) (G (G^[7] g) : ℝ) * aux_sym_5179 w (X.z.val (aux_sym_7846 (D ∘ B₁) h_step_44369))) :=
        mul_le_mul_of_nonneg_left hB₁ (Nat.cast_nonneg N)
      _ = N * aux_decl_754 (optionDef_6 w) (G (G^[7] g) : ℝ) * aux_sym_5179 w (X.z.val (aux_sym_7846 (D ∘ B₁) h_step_44369)) := by ring
      _ ≤ G' g * aux_sym_5179 w (X.z.val (aux_sym_7846 (D ∘ B₁) h_step_44369)) := mul_le_mul_of_nonneg_right aux_sym_8200 hj0
  have h_step_55683 : ∀ q : Nat.Primes, w = some q → G' g < q → 1 ≤ aux_sym_5179 w (X.z.val (aux_sym_7846 (D ∘ B₁) h_step_44369)) := by
    intro q hw hq
    subst hw
    have h_step_48168 : N < q := lt_of_le_of_lt (by rw [aux_sym_6565] at h_step_41110; exact hL.le h_step_41110 (by norm_num)) hq
    rw [show aux_decl_754 (optionDef_6 (some q)) (G (G^[7] g) : ℝ) = 1 by simp [aux_decl_754, aux_lem_28280 q], one_mul,
      aux_eq_lem_14596 h_step_7190 h_step_48168] at hB₁
    exact hB₁
  have hstrict : ∀ q : Nat.Primes, w = some q → G' g < q → (∀ i, aux_sym_5179 w (X.z.val (ξ i)) = 1) →
      (∀ B : Fin b → Fin X.s, aux_sym_5179 w (X.z.val (aux_sym_7846 (D ∘ B) h_step_44369)) ≤ 1) →
      ∀ a₀, aux_sym_5179 w (X.z.val (h_step_44369 a₀)) ≠ 1 → False := by
    intro q hw hq h_step_53878 h_step_45885 a₀ ha₀
    have h_step_50307 : ∀ j, ξ j ∈ X.z.A ∧ (ξ j)⁻¹ ∈ X.z.A := fun j =>
      ⟨h_step_15700 (k := 0) (by norm_num) (hξ j), h_step_15700 (k := 1) (by norm_num) (hinv (k := 0) (hξ j))⟩
    have h_step_50242 : ∀ f : h_step_31312, (f : X.K) ∈ X.z.A ∧ (f : X.K)⁻¹ ∈ X.z.A := fun f =>
      have h := ((h_step_39905 _).1 f.2).2.2
      ⟨h_step_15700 (by norm_num) h, h_step_15700 (k := 2) (by norm_num) (hinv h)⟩
    let a₂ : (Fin b × h_step_31312) ⊕ ((Fin X.s ⊕ Fin X.s) ⊕ (Fin b → Fin X.s)) → X.K :=
      Sum.elim (fun p => r p.1 p.2) (Sum.elim (Sum.elim ξ fun j => (ξ j)⁻¹) fun B => aux_sym_7846 (D ∘ B) h_step_44369)
    let b₂ : (Fin b × h_step_31312) ⊕ h_step_31312 → X.K :=
      Sum.elim (fun p => if aux_sym_5179 w (X.z.val (h_step_44369 p.1)) ≠ 1 ∧ aux_sym_5179 w (X.z.val (p.2 : X.K)) = 1 then r p.1 p.2 else 0)
        fun f => if aux_sym_5179 w (X.z.val (f : X.K)) < 1 then (f : X.K)
          else if 1 < aux_sym_5179 w (X.z.val (f : X.K)) then (f : X.K)⁻¹ else 0
    have h_step_54585 : Fintype.card ((Fin b × h_step_31312) ⊕ ((Fin X.s ⊕ Fin X.s) ⊕ (Fin b → Fin X.s))) ≤ G^[7] g := by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
      have h_step_49251 : X.s ≤ G^[3] g := hsg.trans (hG.aux_sym_582 3 g)
      exact (hG.aux_sym_266 (h_step_32069.trans (h_step_21305 (by norm_num))) (hG.aux_sym_266 (hG.aux_sym_266 h_step_49251 h_step_49251)
        (h_step_7409.trans (h_step_21305 (by norm_num))))).trans (h_step_21305 (by norm_num))
    have h_step_30259 : Fintype.card ((Fin b × h_step_31312) ⊕ h_step_31312) ≤ G^[7] g := by
      rw [Fintype.card_sum]
      exact (hG.aux_sym_266 h_step_32069 (h_step_34264.trans (h_step_21305 (by norm_num)))).trans (h_step_21305 (by norm_num))
    have hsA : ∀ i, aux_sym_9536 (G^[7] g) X.y (a₂ i) := by
      rintro ((⟨a, f⟩) | ((j | j) | B))
      · exact h_step_52135 a f
      · exact hmono (k := 0) (by norm_num) (hξ j)
      · exact hmono (by norm_num) (hinv (k := 0) (hξ j))
      · exact h_step_21276 B
    have hsB : ∀ i, aux_sym_9536 (G^[7] g) X.y (b₂ i) := by
      rintro (⟨a, f⟩ | f)
      · change aux_sym_9536 _ _ (ite _ _ _)
        split_ifs
        · exact h_step_52135 a f
        · exact aux_sym_6647 (by norm_num)
      · have h := ((h_step_39905 _).1 f.2).2.2
        change aux_sym_9536 _ _ (ite _ _ _)
        split_ifs
        · exact hmono (by norm_num) h
        · exact hmono (by norm_num) (hinv h)
        · exact aux_sym_6647 (by norm_num)
    have h_step_53871 : ∀ i, optionDef_6 w (X.z.val (a₂ i)) ≤ 1 := by
      rintro ((⟨a, f⟩) | ((j | j) | B))
      · exact h_step_48368 a f
      · exact (h_step_53878 j).le
      · change aux_sym_5179 w (X.z.val (ξ j)⁻¹) ≤ 1
        rw [aux_sym_63 X.z (h_step_50307 j).1 (h_step_50307 j).2, ← eq_of_option_lem_17, map_inv₀, eq_of_option_lem_17, h_step_53878 j, inv_one]
      · exact h_step_45885 B
    have aux_sym_1515 : ∀ O : ValuationSubring (AlgebraicClosure E₀.K), (∀ q : ℚ, (q : AlgebraicClosure E₀.K) ∈ O) →
        (∀ i, algebraMap E₀.K _ (a₂ i) ∈ O) → ∃ k, 1 ≤ O.valuation (algebraMap E₀.K _ (b₂ k)) := by
      intro O hQ hO
      by_contra hno
      push Not at hno
      have hunit : ∀ f : h_step_31312, O.valuation (algebraMap X.K M f) = 1 → aux_sym_5179 w (X.z.val (f : X.K)) = 1 := by
        intro f hf
        by_contra aux_sym_8036
        have h := hno (Sum.inr f)
        rcases lt_or_gt_of_ne aux_sym_8036 with hlt | hgt
        · simp only [b₂, Sum.elim_inr, hlt, ↓reduceIte] at h
          rw [hf] at h
          exact lt_irrefl _ h
        · simp only [b₂, Sum.elim_inr, not_lt.2 hgt.le, hgt, ↓reduceIte, map_inv₀] at h
          rw [hf, inv_one] at h
          exact lt_irrefl _ h
      have h_step_28739 : ∀ j, O.valuation (algebraMap X.K M (ξ j)) = 1 := by
        intro j
        have h1 := (O.valuation_le_one_iff _).2 (hO (Sum.inr (Sum.inl (Sum.inl j))))
        have h2 := (O.valuation_le_one_iff _).2 (hO (Sum.inr (Sum.inl (Sum.inr j))))
        change O.valuation (algebraMap X.K M (ξ j)⁻¹) ≤ 1 at h2
        have hx0 : algebraMap X.K M (ξ j) ≠ 0 := (map_ne_zero _).2 (h_step_29888.1.ne_zero j)
        have hm : O.valuation (algebraMap X.K M (ξ j)) * O.valuation (algebraMap X.K M (ξ j)⁻¹) = 1 := by
          rw [← map_mul, ← map_mul, mul_inv_cancel₀ (h_step_29888.1.ne_zero j), map_one, map_one]
        refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
        have h3 := (mul_le_of_le_one_right' h2).trans_lt hlt
        rw [hm] at h3
        exact lt_irrefl _ h3
      obtain ⟨B, hB⟩ := (h_step_20283 O hQ (fun a => aux_sym_5179 w (X.z.val (h_step_44369 a)) ≠ 1) fun a f =>
        ⟨(O.valuation_le_one_iff _).2 (hO (Sum.inl (a, f))), fun hs hu => by
          have h := hno (Sum.inl (a, f))
          simpa [b₂, hs, hunit f hu] using h⟩).2 a₀ ha₀ h_step_28739
      exact not_le.2 hB ((O.valuation_le_one_iff _).2 (hO (Sum.inr (Sum.inr B))))
    obtain ⟨N₂, h_step_55229, h_step_44982, k, hk⟩ := hV E₀ (G^[7] g) _ _ a₂ b₂ (h_step_2416 _ h_step_54585 hsA) (h_step_2416 _ h_step_30259 hsB) aux_sym_1515
      ℚ X.z (optionDef_6 w) h_step_19078 h_step_53871
    subst hw
    have h_step_48168 : N₂ < q := lt_of_le_of_lt (by rw [aux_sym_6565] at h_step_55229; exact hL.le h_step_55229 (by norm_num)) hq
    rw [show aux_decl_754 (optionDef_6 (some q)) (G (G^[7] g) : ℝ) = 1 by simp [aux_decl_754, aux_lem_28280 q], one_mul,
      eq_of_option_lem_17, aux_eq_lem_14596 h_step_44982 h_step_48168, eq_of_option_lem_17] at hk
    have h_step_41736 : aux_sym_5179 (some q) (X.z.val (b₂ k)) < 1 := by
      rcases k with ⟨a, f⟩ | f
      · change aux_sym_5179 _ (X.z.val (ite _ _ _)) < 1
        split_ifs with hc
        · exact h_step_32803 a f hc.2 hc.1
        · rw [aux_sym_290]
          simp [aux_sym_5179]
      · change aux_sym_5179 _ (X.z.val (ite _ _ _)) < 1
        split_ifs with h1 h2
        · exact h1
        · rw [aux_sym_63 X.z (h_step_50242 f).1 (h_step_50242 f).2, ← eq_of_option_lem_17, map_inv₀, eq_of_option_lem_17]
          exact inv_lt_one_of_one_lt₀ h2
        · rw [aux_sym_290]
          simp [aux_sym_5179]
    exact not_le.2 h_step_41736 hk
  have h_step_48269 : ∀ k, h_step_44369 k ∈ intermediateFieldDef_48 X.κ t ∧ aux_sym_9536 (G' g) X.y (h_step_44369 k) := fun k =>
    ⟨((h_step_39905 _).1 (h_step_45023 k)).1, aux_sym_10705 (hL.le le_rfl (by norm_num)) ((h_step_39905 _).1 (h_step_45023 k)).2.2⟩
  by_cases h_step_49023 : ∃ q : Nat.Primes, w = some q ∧ G' g < q ∧ (∀ i, aux_sym_5179 w (X.z.val (ξ i)) = 1) ∧
      ∃ B : Fin b → Fin X.s, 1 < aux_sym_5179 w (X.z.val (aux_sym_7846 (D ∘ B) h_step_44369))
  · obtain ⟨q, hw, hq, h_step_53878, B, hB⟩ := h_step_49023
    exact ⟨h_step_44369, B, h_step_48269, by nlinarith, fun _ _ _ => ⟨hB.le, fun _ => Or.inl hB⟩⟩
  · refine ⟨h_step_44369, B₁, h_step_48269, h_step_48827, fun q hw hq => ⟨h_step_55683 q hw hq, fun h_step_53878 => Or.inr ?_⟩⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨a₀, ha₀⟩ := hnot
    exact hstrict q hw hq h_step_53878 (fun B => not_lt.1 fun h => h_step_49023 ⟨q, hw, hq, h_step_53878, B, h⟩) a₀ ha₀

end aux_sym_5167.V.AuxNs1934.AuxNs228
