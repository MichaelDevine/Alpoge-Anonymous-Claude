module
public import Proofs.MvPolynomial.MvpolyFinsetCardLe5
public import Proofs.Derivation.DerivationMatrixDet22

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.AuxNs1303.AuxNs2285 aux_sym_5167.V.AuxNs1303.DerivationMvpolyNs44 Submodule
open Fintype (card)

theorem aux_sym_906 : AuxNs2285 := by
  intro h_step_46061 hCS hR hL 𝒢 a X L κ μ _ _ f g v
  dsimp only
  intro h_step_14730 hU hg aux_sym_6589 hinv hg1 hsurj hinj
  classical
  set W := Submodule.span 𝒢.K (Set.range v) with h_step_33335
  have hsa : 𝒢.s ≤ a := h_step_14730.1
  have h_step_4123 : a ≤ L := h_step_14730.2.1
  have hX : 2 ≤ X := h_step_14730.2.2.1
  have hX1 : 1 ≤ X := by omega
  obtain ⟨i₀, hi₀⟩ := hg1
  have aux_sym_4153 : 1 ≤ a := by
    have := Fintype.card_pos_iff.2 ⟨i₀⟩
    have := hU.1
    omega
  have h_step_41701 : 20 ≤ aux_sym_4185 a 2 := by
    unfold aux_sym_4185
    exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 1000 ≤ 1000 * (a + 1)) 2)
  have h_step_8279 : 20 * aux_sym_4185 a 2 ≤ aux_sym_4185 a 4 := by
    rw [show 4 = 2 + 2 from rfl, aux_eq_lem_10379]
    exact Nat.mul_le_mul_right _ h_step_41701
  have h_step_19645 : aux_sym_4185 a 1 ≤ aux_sym_4185 a 2 := aux_le_lem_2441 a (by norm_num)
  have h_step_1045 : aux_sym_4185 a 0 ≤ aux_sym_4185 a 2 := aux_le_lem_2441 a (by norm_num)
  have mono : ∀ {L₁ L₂ : ℕ} {x : 𝒢.K}, L₁ ≤ L₂ → 𝒢.aux_sym_8954 X L₁ x → 𝒢.aux_sym_8954 X L₂ x :=
    fun h hx => aux_sym_8761 hX1 le_rfl h hx
  have hmul : ∀ {L₁ : ℕ} {x y : 𝒢.K}, a ≤ L₁ → 𝒢.aux_sym_8954 X L₁ x → 𝒢.aux_sym_8954 X L₁ y →
      𝒢.aux_sym_8954 X (L₁ + aux_sym_4185 a 1) (x * y) := fun h => aux_lem_30819 hR hsa h hX aux_sym_4153
  have hsub : ∀ {L₁ : ℕ} {x y : 𝒢.K}, a ≤ L₁ → 𝒢.aux_sym_8954 X L₁ x → 𝒢.aux_sym_8954 X L₁ y →
      𝒢.aux_sym_8954 X (L₁ + aux_sym_4185 a 1) (x - y) := fun h => aux_lem_24050 hR hsa h hX aux_sym_4153
  have hsum : ∀ {L₁ : ℕ} (t : κ → 𝒢.K), a ≤ L₁ → (∀ i, 𝒢.aux_sym_8954 X L₁ (t i)) →
      𝒢.aux_sym_8954 X (L₁ + aux_sym_4185 a 1) (∑ i, t i) := fun t h ht => sum_of_card_lem_6 hR hsa h hX hU.1 t ht
  have aux_sym_2511 : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) {x : 𝒢.K}, (∀ j, 𝒢.aux_sym_8954 X L (d (𝒢.T j))) → 𝒢.aux_sym_8954 X L x →
      𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) (d x) := fun d x hd hx =>
    (hR ℚ 𝒢 a X L).2.2.2.2.2.1 x d (aux_lem_20275 h_step_14730 le_rfl (by omega)) hx hd
  have h_step_27853 : ∀ i, 𝒢.aux_sym_8954 X (L + 1) (f i)⁻¹ := fun i =>
    ((hR ℚ 𝒢 a X L).2.2.2.2.1 (f i) (aux_lem_20275 h_step_14730 le_rfl (by omega)) (hU.2 i).1).2
  have expand : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ j, d (𝒢.T j) • 𝒢.D j := (hR ℚ 𝒢 a X L).2.2.1
  have h_step_39949 : 𝒢.aux_sym_311 X L 𝒢.D := aux_lem_28120 hR 𝒢 hX
  have hq : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) i, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) (d (f i)) →
      𝒢.aux_sym_8954 X (L + 2 * aux_sym_4185 a 2) (d (f i) / f i) := fun d i h => by
    rw [div_eq_mul_inv]
    exact mono (by omega) (hmul (by omega) h (mono (by omega) (h_step_27853 i)))
  have h_step_45824 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ i, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) (d (f i))) →
      𝒢.aux_sym_8954 X (L + 4 * aux_sym_4185 a 2) (aux_sym_6468 f g d) := fun d h =>
    mono (by omega) (hsum (L₁ := L + 3 * aux_sym_4185 a 2) _ (by omega) fun i =>
      mono (by omega) (hmul (L₁ := L + 2 * aux_sym_4185 a 2) (by omega) (mono (by omega) (hg i)) (hq d i (h i))))
  have h_step_12861 : ∀ d d' : Derivation ℚ 𝒢.K 𝒢.K, (∀ i, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) (d (f i))) →
      (∀ i, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) (d (g i))) → (∀ i, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) (d' (f i))) →
      (∀ i, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) (d' (g i))) → 𝒢.aux_sym_8954 X (L + 5 * aux_sym_4185 a 2) (derivationSumDef_16 f g d d') :=
    fun d d' aux_sym_7270 aux_sym_4448 h_step_36738 h_step_13757 =>
    mono (by omega) (hsum (L₁ := L + 4 * aux_sym_4185 a 2) _ (by omega) fun i =>
      mono (by omega) (hsub (L₁ := L + 3 * aux_sym_4185 a 2) (by omega)
        (mono (by omega) (hmul (L₁ := L + 2 * aux_sym_4185 a 2) (by omega) (mono (by omega) (h_step_13757 i)) (hq d i (aux_sym_7270 i))))
        (mono (by omega) (hmul (L₁ := L + 2 * aux_sym_4185 a 2) (by omega) (mono (by omega) (aux_sym_4448 i)) (hq d' i (h_step_36738 i))))))
  have hDf : ∀ j i, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) (𝒢.D j (f i)) := fun j i => aux_sym_2511 _ (h_step_39949.2 j) (hU.2 i).1
  have h_step_5815 : ∀ j i, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) (𝒢.D j (g i)) := fun j i => aux_sym_2511 _ (h_step_39949.2 j) (hg i)
  have hvf : ∀ b i, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) (v b (f i)) := fun b i => aux_sym_2511 _ (aux_sym_6589.2 b) (hU.2 i).1
  have h_step_9735 : ∀ b i, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) (v b (g i)) := fun b i => aux_sym_2511 _ (aux_sym_6589.2 b) (hg i)
  obtain ⟨nu, u, h_step_43005, h_step_52801⟩ := ((hL ℚ 𝒢 a X L (aux_lem_20275 h_step_14730 le_rfl (by omega))).2.2 μ v aux_sym_6589).2.2 Empty
    (fun m => m.elim) (fun m => m.elim) (fun m => m.elim)
  set V := Sum.elim v u with h_step_49860
  have h_step_54662 : ∀ j, 𝒢.D j ∈ Submodule.span 𝒢.K (Set.range V) := fun j => (h_step_52801 (𝒢.D j)).2 fun m => m.elim
  choose cf hcf using fun j => (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 (h_step_54662 j)
  have h_step_42749 : ∀ j x, 𝒢.aux_sym_8954 X (L + 2 * aux_sym_4185 a 2) (cf j x) := fun j x => by
    have h := ((hL ℚ 𝒢 a X (L + aux_sym_4185 a 2) (aux_lem_20275 h_step_14730 (by omega) (by omega))).2.2 _ V h_step_43005).2.1 (cf j)
      (fun i => by rw [hcf j]; exact mono (by omega) (h_step_39949.2 j i)) x
    exact mono (by omega) h
  obtain ⟨aux_sym_10117, hBD⟩ : ∃ aux_sym_10117 : Fin 𝒢.s → μ → 𝒢.K, ∀ j b, aux_sym_10117 j b = derivationSumDef_16 f g (𝒢.D j) (v b) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨h_step_37637, h_step_34061⟩ : ∃ h_step_37637 : Fin nu → Fin 𝒢.s → 𝒢.K, ∀ k j, h_step_37637 k j = cf j (.inr k) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨h_step_13156, h_step_55728⟩ : ∃ h_step_13156 : Fin 𝒢.s → 𝒢.K, ∀ j, h_step_13156 j = aux_sym_6468 f g (𝒢.D j) := ⟨_, fun _ => rfl⟩
  obtain ⟨h_step_54265, h_step_54471⟩ : ∃ h_step_54265 : μ × μ → Fin 𝒢.s → 𝒢.K, ∀ p j,
      h_step_54265 p j = aux_sym_10117 j p.1 * aux_sym_6468 f g (v p.2) - aux_sym_10117 j p.2 * aux_sym_6468 f g (v p.1) := ⟨_, fun _ _ => rfl⟩
  have h_step_25723 : ∀ k j, 𝒢.aux_sym_8954 X (L + 7 * aux_sym_4185 a 2) (h_step_37637 k j) := fun k j => by
    rw [h_step_34061]; exact mono (by omega) (h_step_42749 j _)
  have h_step_24941 : ∀ j, 𝒢.aux_sym_8954 X (L + 7 * aux_sym_4185 a 2) (h_step_13156 j) := fun j => by
    rw [h_step_55728]; exact mono (by omega) (h_step_45824 _ (hDf j))
  have h_step_25218 : ∀ p j, 𝒢.aux_sym_8954 X (L + 7 * aux_sym_4185 a 2) (h_step_54265 p j) := fun p j => by
    have hB : ∀ b, 𝒢.aux_sym_8954 X (L + 5 * aux_sym_4185 a 2) (aux_sym_10117 j b) := fun b => by
      rw [hBD]; exact h_step_12861 _ _ (hDf j) (h_step_5815 j) (hvf b) (h_step_9735 b)
    rw [h_step_54471]
    exact mono (by omega) (hsub (L₁ := L + 6 * aux_sym_4185 a 2) (by omega)
      (mono (by omega) (hmul (L₁ := L + 5 * aux_sym_4185 a 2) (by omega) (hB _) (mono (by omega) (h_step_45824 _ (hvf p.2)))))
      (mono (by omega) (hmul (L₁ := L + 5 * aux_sym_4185 a 2) (by omega) (hB _) (mono (by omega) (h_step_45824 _ (hvf p.1))))))
  have h_step_19731 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ x, (∑ j, cf j x * d (𝒢.T j)) • V x := fun d => by
    conv_lhs => rw [expand d]
    simp_rw [← hcf, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have h_step_29719 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d ∈ W ↔ ∀ k, ∑ j, h_step_37637 k j * d (𝒢.T j) = 0 := by
    intro d
    simp only [h_step_34061]
    constructor
    · intro hW k
      obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 hW
      have h0 : ∑ x, ((∑ j, cf j x * d (𝒢.T j)) - Sum.elim e 0 x) • V x = 0 := by
        simp_rw [sub_smul]
        rw [Finset.sum_sub_distrib, ← h_step_19731 d, Fintype.sum_sum_type]
        simp [h_step_49860, he]
      have := Fintype.linearIndependent_iff.1 h_step_43005.1 _ h0 (.inr k)
      simpa [sub_eq_zero] using this
    · intro h
      rw [h_step_19731 d, Fintype.sum_sum_type]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun b _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)) ?_
      simp [h]
  have h_step_44417 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, aux_sym_6468 f g d = ∑ j, h_step_13156 j * d (𝒢.T j) := by
    intro d
    conv_lhs => rw [expand d]
    rw [← eq_of_derivation_lem_357, map_sum]
    simp only [map_smul, eq_of_derivation_lem_357, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [h_step_55728, mul_comm]
  have h_step_7464 : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) b, derivationLinearMapFinsetDef f g d (v b) = ∑ j, aux_sym_10117 j b * d (𝒢.T j) := by
    intro d b
    conv_lhs => rw [expand d]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, eq_of_derivation_lem_172, hBD, mul_comm]
  have h_step_35110 : ∀ e : μ → 𝒢.K, aux_sym_6468 f g (∑ b, e b • v b) = ∑ b, e b * aux_sym_6468 f g (v b) := fun e => by
    rw [← eq_of_derivation_lem_357, map_sum]
    simp only [map_smul, eq_of_derivation_lem_357, smul_eq_mul]
  obtain ⟨w₀, h_step_1029, hw₀⟩ := hsurj (Pi.single i₀ 1)
  have h_step_53262 : aux_sym_6468 f g w₀ = 1 := by
    simp only [aux_sym_6468, hw₀]
    simp [Pi.single_apply, hi₀]
  obtain ⟨a₀, ha₀⟩ : ∃ b, aux_sym_6468 f g (v b) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 h_step_1029
    rw [← he, h_step_35110] at h_step_53262
    simp [hcon] at h_step_53262
  have ha₀' : derivationLinearMapDef_2 f g (v a₀) ≠ 0 := by rwa [eq_of_derivation_lem_357]
  obtain ⟨H, hH⟩ : ∃ H, H = W ⊓ LinearMap.ker (derivationLinearMapDef_2 f g) := ⟨_, rfl⟩
  have h_step_49496 : H = span 𝒢.K (Set.range v) ⊓ LinearMap.ker (derivationLinearMapDef_2 f g) := hH
  have h_step_5819 : ∀ d ∈ H, aux_sym_6468 f g d = 0 := fun d hd => by
    rw [hH] at hd
    simpa using LinearMap.mem_ker.1 (Submodule.mem_inf.1 hd).2
  have h_step_41025 : ∀ d, d ∈ H ↔ (∀ k, ∑ j, h_step_37637 k j * d (𝒢.T j) = 0) ∧ ∑ j, h_step_13156 j * d (𝒢.T j) = 0 := fun d => by
    rw [hH, Submodule.mem_inf, LinearMap.mem_ker, eq_of_derivation_lem_357, h_step_29719, h_step_44417]
  have h_step_10114 : ∀ d b b', ∑ j, h_step_54265 (b, b') j * d (𝒢.T j) =
      derivationLinearMapFinsetDef f g d (v b) * aux_sym_6468 f g (v b') - derivationLinearMapFinsetDef f g d (v b') * aux_sym_6468 f g (v b) := by
    intro d b b'
    rw [h_step_7464 d b, h_step_7464 d b', Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [h_step_54471]; ring
  have aux_sym_1768 : ∀ d, (d ∈ H ∧ ∀ x ∈ H, derivationLinearMapFinsetDef f g d x = 0) ↔
      ((∀ k, ∑ j, h_step_37637 k j * d (𝒢.T j) = 0) ∧ ∑ j, h_step_13156 j * d (𝒢.T j) = 0) ∧
        ∀ p, ∑ j, h_step_54265 p j * d (𝒢.T j) = 0 := by
    intro d
    have hk := linear_map_iff_lem_14 (derivationLinearMapFinsetDef f g) (derivationLinearMapDef_2 f g) v ha₀' d
    rw [← h_step_49496] at hk
    simp only [eq_of_derivation_lem_357] at hk
    constructor
    · rintro ⟨hd, h⟩
      exact ⟨(h_step_41025 d).1 hd, fun p => by rw [h_step_10114]; exact hk.1 h p.1 p.2⟩
    · rintro ⟨hd, h⟩
      exact ⟨(h_step_41025 d).2 hd, hk.2 fun b b' => by rw [← h_step_10114]; exact h (b, b')⟩
  obtain ⟨nR, aux_sym_7431, h_step_40740, h_step_30586⟩ := ((hL ℚ 𝒢 a X (L + 7 * aux_sym_4185 a 2)
    (aux_lem_20275 h_step_14730 (by omega) (by omega))).2.2 (Fin 0) (fun x => x.elim0)
    ⟨linearIndependent_empty_type, fun x => x.elim0⟩).2.2 ((Fin nu ⊕ Unit) ⊕ (μ × μ))
    (Sum.elim (Sum.elim h_step_37637 fun _ => h_step_13156) h_step_54265)
    (by rintro ((k | _) | p) i; exacts [h_step_25723 k i, h_step_24941 i, h_step_25218 p i]) (fun _ x => x.elim0)
  have h_step_34383 : ∀ d, d ∈ span 𝒢.K (Set.range aux_sym_7431) ↔ d ∈ H ∧ ∀ x ∈ H, derivationLinearMapFinsetDef f g d x = 0 := by
    have hr : Set.range (Sum.elim (fun x : Fin 0 => x.elim0) aux_sym_7431) = Set.range aux_sym_7431 := by
      rw [Set.Sum.elim_range]
      simp
    intro d
    rw [← hr, h_step_30586, aux_sym_1768]
    constructor
    · intro h
      exact ⟨⟨fun k => h (.inl (.inl k)), h (.inl (.inr ()))⟩, fun p => h (.inr p)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩ ((k | _) | p)
      exacts [h1 k, h2, h3 p]
  have h_step_1129 : 𝒢.aux_sym_311 X (L + 8 * aux_sym_4185 a 2) aux_sym_7431 := by
    have := aux_lem_24913 h_step_40740 Sum.inr Sum.inr_injective
    exact ⟨this.1, fun x i => mono (by omega) (this.2 x i)⟩
  have h_step_29806 : ∀ x, aux_sym_7431 x ∈ H := fun x => ((h_step_34383 _).1 (subset_span ⟨x, rfl⟩)).1
  obtain ⟨aux_sym_10119, w, h_step_19268, h_step_48716⟩ := ((hL ℚ 𝒢 a X (L + 8 * aux_sym_4185 a 2)
    (aux_lem_20275 h_step_14730 (by omega) (by omega))).2.2 _ aux_sym_7431 h_step_1129).2.2 (Fin nu ⊕ Unit) (Sum.elim h_step_37637 fun _ => h_step_13156)
    (by rintro (k | _) i; exacts [mono (by omega) (h_step_25723 k i), mono (by omega) (h_step_24941 i)])
    (by
      intro m x
      have := (h_step_41025 (aux_sym_7431 x)).1 (h_step_29806 x)
      rcases m with k | _
      exacts [this.1 k, this.2])
  have h_step_42296 : span 𝒢.K (Set.range (Sum.elim aux_sym_7431 w)) = H := by
    ext d
    rw [h_step_48716, h_step_41025]
    constructor
    · intro hm
      exact ⟨fun k => hm (.inl k), hm (.inr ())⟩
    · rintro ⟨h1, h2⟩ (k | _)
      exacts [h1 k, h2]
  have h_step_41291 : ∀ x, Sum.elim aux_sym_7431 w x ∈ H := fun x => h_step_42296 ▸ subset_span ⟨x, rfl⟩
  have aux_sym_5181 : ∀ x, derivationLinearMapDef_2 f g (Sum.elim aux_sym_7431 w x) = 0 := fun x => by
    rw [eq_of_derivation_lem_357]; exact h_step_5819 _ (h_step_41291 x)
  have h_step_8315 := lin_indep_of_linear_map_lem (derivationLinearMapDef_2 f g) (Sum.elim (Sum.elim aux_sym_7431 w) fun _ : Unit => v a₀)
    h_step_19268.1 aux_sym_5181 ha₀'
  have h_step_47815 := eq_of_submodule_linear_map_lem_4 (derivationLinearMapDef_2 f g) W (Sum.elim (Sum.elim aux_sym_7431 w) fun _ : Unit => v a₀)
    (h_step_42296.trans hH) (subset_span ⟨a₀, rfl⟩ : v a₀ ∈ span 𝒢.K (Set.range v)) ha₀'
  obtain ⟨r₀, c₀, b₀, hr₀, hc₀, h_step_24485, h_step_6792, h_step_21270, h_step_40502, h_step_24418, h_step_51198, h_step_16151⟩ :=
    hCS 𝒢.K κ W f g hinv ⟨i₀, hi₀⟩ hsurj hinj
  have h_step_265 : span 𝒢.K (Set.range (b₀ ∘ Sum.inl)) = H := by
    rw [linear_map_eq_lem_17 (derivationLinearMapDef_2 f g) b₀ (fun x => by rw [eq_of_derivation_lem_357]; exact h_step_40502 x)
      (by rwa [eq_of_derivation_lem_357]), h_step_6792, hH]
  have h_step_48243 : ∀ x y, x ∈ H → y ∈ H → aux_sym_6468 f g ⁅x, y⁆ = derivationLinearMapFinsetDef f g x y := fun x y hx hy => by
    rw [eq_of_derivation_lem_172]
    exact h_step_46061 𝒢.K κ f g x y (h_step_5819 x hx) (h_step_5819 y hy)
  have h_step_23247 : ∀ y, b₀ (.inl y) ∈ H := fun y => h_step_265 ▸ subset_span ⟨y, rfl⟩
  have h_step_48289 : ∀ x y, derivationLinearMapFinsetDef f g (b₀ (.inl (.inl x))) (b₀ (.inl y)) = 0 := fun x y =>
    (h_step_48243 _ _ (h_step_23247 _) (h_step_23247 _)).symm.trans (h_step_51198 x y)
  have h_step_45134 : (Matrix.of fun c c' => derivationLinearMapFinsetDef f g (b₀ (.inl (.inr c))) (b₀ (.inl (.inr c')))).det ≠ 0 := by
    convert h_step_16151 using 2
    ext c c'
    exact (h_step_48243 _ _ (h_step_23247 _) (h_step_23247 _)).symm
  have h_step_48158 : span 𝒢.K (Set.range aux_sym_7431) = span 𝒢.K (Set.range ((b₀ ∘ Sum.inl) ∘ Sum.inl)) := by
    ext d
    rw [iff_of_matrix_det_lem_2 (derivationLinearMapFinsetDef f g) (b₀ ∘ Sum.inl) h_step_48289 h_step_45134 d, h_step_265, h_step_34383]
  have h_step_20035 : LinearIndependent 𝒢.K (b₀ ∘ Sum.inl) := h_step_24485.comp _ Sum.inl_injective
  have h_step_12263 : LinearIndependent 𝒢.K ((b₀ ∘ Sum.inl) ∘ Sum.inl) := h_step_20035.comp _ Sum.inl_injective
  have hnR : nR = r₀ := by
    have h1 := finrank_span_eq_card h_step_1129.1
    rw [h_step_48158, finrank_span_eq_card h_step_12263] at h1
    simpa using h1.symm
  have aux_sym_10309 : nR + aux_sym_10119 = r₀ + c₀ := by
    have h1 := finrank_span_eq_card h_step_19268.1
    rw [h_step_42296, ← h_step_265, finrank_span_eq_card h_step_20035] at h1
    simpa using h1.symm
  refine ⟨nR, aux_sym_10119, Sum.elim (Sum.elim aux_sym_7431 w) fun _ => v a₀, ⟨h_step_8315, ?_⟩, h_step_47815,
    ⟨⟨by omega, by omega⟩, ?_, ?_, ?_, ha₀, ?_, ?_⟩⟩
  · rintro ((x | x) | _) i
    · exact mono (by omega) (h_step_19268.2 (.inl x) i)
    · exact mono (by omega) (h_step_19268.2 (.inr x) i)
    · exact mono (by omega) (aux_sym_6589.2 a₀ i)
  · rw [h_step_47815]
    exact hinv
  · show derivationSubmoduleDef (span 𝒢.K (Set.range aux_sym_7431))
    rw [h_step_48158]
    exact h_step_21270
  · intro x
    exact h_step_5819 _ (h_step_41291 x)
  · intro x y
    show aux_sym_6468 f g ⁅aux_sym_7431 x, Sum.elim aux_sym_7431 w y⁆ = 0
    rw [h_step_48243 _ _ (h_step_29806 x) (h_step_41291 y)]
    exact ((h_step_34383 _).1 (subset_span ⟨x, rfl⟩)).2 _ (h_step_41291 y)
  · have key := det_ne_zero_lem (derivationLinearMapFinsetDef f g) (Sum.elim aux_sym_7431 w) h_step_19268.1
      (fun d => by rw [Sum.elim_comp_inl, h_step_42296, h_step_34383]) fun x _ y _ => eq_of_derivation_lem_530 f g x y
    convert key using 2
    ext c c'
    exact h_step_48243 _ _ (h_step_41291 (.inr c)) (h_step_41291 (.inr c'))

end aux_sym_5167.V.AuxNs1303
