import Proofs.General.AuxLemmas957

noncomputable section

open Set Filter Topology Polynomial Equiv

namespace aux_sym_5167.aux_sym_7962.AuxNs5779
open _root_.aux_sym_5167.aux_sym_7962.Order

variable {d : ℕ}

private def auxDef_11129 (z : ℂ) : ℝ ×ₗ ℝ := toLex (z.re, z.im)

private theorem aux_injective_lem_103 : Function.Injective auxDef_11129 := by
  intro z w h
  simp only [auxDef_11129, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact Complex.ext h.1 h.2

private def complexDef_584 (b : Fin d → ℂ) (i : Fin d) : ℂ := (aux_decl_332 b).roots.toList.getD i 0

private theorem eq_of_complex_lem_230 (hR : polyComplexEventuallyDef_2) (b : Fin d → ℂ) : (aux_decl_332 b).roots.toList.length = d := by
  obtain ⟨-, aux_sym_8921, -⟩ := hR d b
  rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, aux_sym_8921]

private theorem prod_eq_of_complex_lem_22 (hR : polyComplexEventuallyDef_2) (b : Fin d → ℂ) :
    aux_decl_332 b = ∏ i, (X - C (complexDef_584 b i)) := by
  obtain ⟨h_step_16576, aux_sym_8921, -⟩ := hR d b
  have hl := eq_of_complex_lem_230 hR b
  have hcard : (aux_decl_332 b).roots.card = (aux_decl_332 b).natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree]
  calc aux_decl_332 b = ((aux_decl_332 b).roots.map fun a => X - C a).prod :=
        (prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_step_16576 hcard).symm
    _ = (((aux_decl_332 b).roots.toList.map fun a => X - C a)).prod := by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    _ = ∏ i, (X - C (complexDef_584 b i)) := by
        rw [← Fin.prod_univ_getElem]
        refine Fintype.prod_equiv (finCongr (by simp [hl])) _ _ fun i => ?_
        have hi : (i : ℕ) < (aux_decl_332 b).roots.toList.length := by simpa using i.2
        simp [complexDef_584, List.getElem?_eq_getElem hi]

private theorem aux_injective_lem_217 (hR : polyComplexEventuallyDef_2) (b : AuxNs46 d) : Function.Injective (complexDef_584 b.1) := by
  intro i j h
  have hl := eq_of_complex_lem_230 hR b.1
  have hn : ((aux_decl_332 b.1).roots.toList).Nodup := by
    rw [← Multiset.coe_nodup, Multiset.coe_toList]
    exact nodup_roots b.2
  have hi : (i : ℕ) < (aux_decl_332 b.1).roots.toList.length := by rw [hl]; exact i.2
  have hj : (j : ℕ) < (aux_decl_332 b.1).roots.toList.length := by rw [hl]; exact j.2
  simp only [complexDef_584, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some] at h
  exact Fin.ext (hn.getElem_inj_iff.mp h)

private def complexDef_95 (b : AuxNs46 d) (i : Fin d) : ℂ :=
  complexDef_584 b.1 (Tuple.sort (fun j => auxDef_11129 (complexDef_584 b.1 j)) i)

private theorem prod_eq_lem_141 (hR : polyComplexEventuallyDef_2) (b : AuxNs46 d) : aux_decl_332 b.1 = ∏ i, (X - C (complexDef_95 b i)) := by
  rw [prod_eq_of_complex_lem_22 hR b.1]
  exact (Equiv.prod_comp _ fun i => X - C (complexDef_584 b.1 i)).symm

private theorem aux_lem_25720 (hR : polyComplexEventuallyDef_2) (b : AuxNs46 d) :
    StrictMono fun i => toLex ((complexDef_95 b i).re, (complexDef_95 b i).im) := by
  have hm := Tuple.monotone_sort fun j => auxDef_11129 (complexDef_584 b.1 j)
  exact hm.strictMono_of_injective
    (aux_injective_lem_103.comp ((aux_injective_lem_217 hR b).comp (Tuple.sort _).injective))

private theorem aux_injective_lem_256 (hR : polyComplexEventuallyDef_2) (b : AuxNs46 d) : Function.Injective (complexDef_95 b) :=
  (aux_injective_lem_217 hR b).comp (Tuple.sort _).injective

private theorem eq_of_complex_prod_lem (hR : polyComplexEventuallyDef_2) (b : AuxNs46 d) (a : Fin d → ℂ)
    (h : aux_decl_332 b.1 = ∏ i, (X - C (a i))) : ∃ σ : Perm (Fin d), ∀ i, complexDef_95 b (σ i) = a i := by
  have key : ∀ c : Fin d → ℂ, (∏ i, (X - C (c i))).roots = Finset.univ.val.map c := by
    intro c
    rw [Finset.prod_eq_multiset_prod, show (fun i => X - C (c i)) = (fun a => X - C a) ∘ c from rfl,
      ← Multiset.map_map, roots_multiset_prod_X_sub_C]
  have hroots : Finset.univ.val.map a = Finset.univ.val.map (complexDef_95 b) := by
    rw [← key, ← key, ← h, ← prod_eq_lem_141 hR b]
  have hmem : ∀ i, ∃ j, complexDef_95 b j = a i := fun i => by
    have : a i ∈ Finset.univ.val.map a := Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
    rw [hroots, Multiset.mem_map] at this
    obtain ⟨j, -, hj⟩ := this
    exact ⟨j, hj⟩
  choose τ hτ using hmem
  have hsurj : Function.Surjective τ := fun j => by
    have : complexDef_95 b j ∈ Finset.univ.val.map a := by
      rw [hroots]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp this
    exact ⟨i, aux_injective_lem_256 hR b (by rw [hτ, hi])⟩
  exact ⟨Equiv.ofBijective τ ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩, hτ⟩

open Classical in
private def complexNormDef_26 (z : Fin d → ℂ) : ℝ :=
  if h : ∃ δ : ℝ, 0 < δ ∧ ∀ p r, p ≠ r → δ ≤ ‖z p - z r‖ then h.choose else 1

private theorem norm_le_of_complex_lem_89 {z : Fin d → ℂ} (hz : Function.Injective z) :
    0 < complexNormDef_26 z ∧ ∀ p r, p ≠ r → complexNormDef_26 z ≤ ‖z p - z r‖ := by
  have h : ∃ δ : ℝ, 0 < δ ∧ ∀ p r, p ≠ r → δ ≤ ‖z p - z r‖ := by
    have aux_sym_398 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ ∀ p r, p ≠ r → δ ≤ ‖z p - z r‖ := by
      have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := eventually_mem_nhdsWithin
      refine hδ.and ?_
      simp only [eventually_all]
      intro p r hpr
      have hpos : 0 < ‖z p - z r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz.ne hpr))
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hpos)] with δ hδ using hδ.le
    exact aux_sym_398.exists
  simp only [complexNormDef_26, h, ↓reduceDIte]
  exact h.choose_spec

private def complexNormDef_30 (z z' : Fin d → ℂ) (ε : ℝ) (σ : Perm (Fin d)) : Prop := ∀ p, ‖z' (σ p) - z p‖ < ε

private theorem eq_of_complex_lem_911 {z z' : Fin d → ℂ} (hz : Function.Injective z) {σ τ : Perm (Fin d)}
    (hσ : complexNormDef_30 z z' (complexNormDef_26 z / 3) σ) (hτ : complexNormDef_30 z z' (complexNormDef_26 z / 3) τ) : σ = τ := by
  ext p
  by_contra aux_sym_8036
  set r := σ.symm (τ p)
  have hr : σ r = τ p := σ.apply_symm_apply _
  have hrp : p ≠ r := fun h => aux_sym_8036 (by rw [← hr, ← h])
  obtain ⟨hpos, hle⟩ := norm_le_of_complex_lem_89 hz
  have h₁ := hσ r
  have h₂ := hτ p
  rw [hr] at h₁
  have := hle p r hrp
  have h₃ : ‖z p - z r‖ ≤ ‖z' (τ p) - z r‖ + ‖z' (τ p) - z p‖ := by
    calc ‖z p - z r‖ = ‖(z' (τ p) - z r) - (z' (τ p) - z p)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  linarith

open Classical in
private def aux_sym_1958 (z z' : Fin d → ℂ) : Perm (Fin d) :=
  if h : ∃ σ, complexNormDef_30 z z' (complexNormDef_26 z / 3) σ then h.choose else 1

private theorem eq_of_complex_lem_757 {z z' : Fin d → ℂ} (hz : Function.Injective z) {σ : Perm (Fin d)}
    (hσ : complexNormDef_30 z z' (complexNormDef_26 z / 3) σ) : aux_sym_1958 z z' = σ := by
  have h : ∃ σ, complexNormDef_30 z z' (complexNormDef_26 z / 3) σ := ⟨σ, hσ⟩
  simp only [aux_sym_1958, h, ↓reduceDIte]
  exact eq_of_complex_lem_911 hz h.choose_spec hσ

private theorem tendsto_nhds_lem_73 (hR : polyComplexEventuallyDef_2) (b : AuxNs46 d) (p : Fin d) :
    Tendsto (fun b' => complexDef_95 b' (aux_sym_1958 (complexDef_95 b) (complexDef_95 b') p)) (𝓝 b) (𝓝 (complexDef_95 b p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨hpos, -⟩ := norm_le_of_complex_lem_89 (aux_injective_lem_256 hR b)
  have hδ : 0 < min ε (complexNormDef_26 (complexDef_95 b) / 3) := lt_min hε (by linarith)
  have aux_sym_398 := ((hR d b.1).2.2.2.2 (complexDef_95 b) (prod_eq_lem_141 hR b) _ hδ)
  filter_upwards [(continuous_subtype_val.tendsto b).eventually aux_sym_398] with b' ⟨a, ha, hna⟩
  obtain ⟨σ, hσ⟩ := eq_of_complex_prod_lem hR b' a ha
  have h_step_18966 : ∀ q, ‖complexDef_95 b' (σ q) - complexDef_95 b q‖ < min ε (complexNormDef_26 (complexDef_95 b) / 3) := fun q => by
    rw [hσ]
    exact lt_of_le_of_lt (norm_le_pi_norm (a - complexDef_95 b) q) hna
  have hm : aux_sym_1958 (complexDef_95 b) (complexDef_95 b') = σ :=
    eq_of_complex_lem_757 (aux_injective_lem_256 hR b) fun q => (h_step_18966 q).trans_le (min_le_right _ _)
  rw [hm, dist_eq_norm]
  exact (h_step_18966 p).trans_le (min_le_left _ _)

private def AuxNs5301 (z w : Fin d → ℂ) : Prop :=
  ∀ p q, ((z p).re < (z q).re → (w p).re < (w q).re) ∧ ((z p).im < (z q).im → (w p).im < (w q).im)

private theorem eventually_nhds_lem (hR : polyComplexEventuallyDef_2) (b : AuxNs46 d) :
    ∀ᶠ b' in 𝓝 b, AuxNs5301 (complexDef_95 b) fun p => complexDef_95 b' (aux_sym_1958 (complexDef_95 b) (complexDef_95 b') p) := by
  have ht := tendsto_nhds_lem_73 hR b
  have aux_sym_8919 : ∀ p, Tendsto (fun b' => (complexDef_95 b' (aux_sym_1958 (complexDef_95 b) (complexDef_95 b') p)).re) (𝓝 b)
      (𝓝 (complexDef_95 b p).re) := fun p => (Complex.continuous_re.tendsto _).comp (ht p)
  have aux_sym_6739 : ∀ p, Tendsto (fun b' => (complexDef_95 b' (aux_sym_1958 (complexDef_95 b) (complexDef_95 b') p)).im) (𝓝 b)
      (𝓝 (complexDef_95 b p).im) := fun p => (Complex.continuous_im.tendsto _).comp (ht p)
  unfold AuxNs5301
  simp only [eventually_all]
  intro p q
  refine Eventually.and ?_ ?_
  · by_cases h : (complexDef_95 b p).re < (complexDef_95 b q).re
    · filter_upwards [(aux_sym_8919 p).eventually_lt (aux_sym_8919 q) h] with b' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  · by_cases h : (complexDef_95 b p).im < (complexDef_95 b q).im
    · filter_upwards [(aux_sym_6739 p).eventually_lt (aux_sym_6739 q) h] with b' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h

private theorem eventually_nhds_lem_8 (hR : polyComplexEventuallyDef_2) (b : AuxNs46 d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b' in 𝓝 b, complexNormDef_30 (complexDef_95 b) (complexDef_95 b') ε (aux_sym_1958 (complexDef_95 b) (complexDef_95 b')) := by
  unfold complexNormDef_30
  simp only [eventually_all]
  intro p
  have := (Metric.tendsto_nhds.mp (tendsto_nhds_lem_73 hR b p)) ε hε
  simpa only [dist_eq_norm] using this

private theorem aux_lem_3596 (hR : polyComplexEventuallyDef_2) {b b' b'' : AuxNs46 d}
    (h₁ : AuxNs5301 (complexDef_95 b) fun p => complexDef_95 b' (aux_sym_1958 (complexDef_95 b) (complexDef_95 b') p))
    (h₂ : AuxNs5301 (complexDef_95 b') fun p => complexDef_95 b'' (aux_sym_1958 (complexDef_95 b') (complexDef_95 b'') p)) :
    auxDef_8143 (aux_sym_1958 (complexDef_95 b) (complexDef_95 b')) (aux_sym_1958 (complexDef_95 b') (complexDef_95 b'')) := by
  intro p q hpq hqp
  have key : ∀ (c : AuxNs46 d) (i j : Fin d), i < j ↔
      (complexDef_95 c i).re < (complexDef_95 c j).re ∨ (complexDef_95 c i).re = (complexDef_95 c j).re ∧ (complexDef_95 c i).im < (complexDef_95 c j).im :=
    fun c i j => ((aux_lem_25720 hR c).lt_iff_lt).symm.trans Prod.Lex.toLex_lt_toLex
  rw [key b] at hpq
  rw [key b'] at hqp
  rw [key b'']
  rcases hpq with h | ⟨-, h⟩
  · have := (h₁ p q).1 h
    rcases hqp with h' | ⟨h', -⟩ <;> linarith
  · have := (h₁ p q).2 h
    rcases hqp with h' | ⟨-, h'⟩
    · exact Or.inl ((h₂ _ _).1 h')
    · linarith

private theorem aux_eq_lem_16484 {lift : Perm (Fin d) → MulAut (Order.aux_sym_348 d)}
    (hmul : ∀ π π', auxDef_8143 π π' → lift (π' * π) = lift π' * lift π) : lift 1 = 1 := by
  have h := hmul 1 1 fun p q hpq hqp => absurd hqp (by simpa using hpq.le)
  rw [mul_one] at h
  exact left_eq_mul.mp h

theorem aux_lem_12315 : auxDef_1932 := by
  intro hL hR d
  obtain ⟨lift, hlift, hmul, aux_sym_446⟩ := hL d
  refine ⟨⟨complexDef_95, fun b b' => aux_sym_1958 (complexDef_95 b) (complexDef_95 b'),
    fun b b' => lift (aux_sym_1958 (complexDef_95 b) (complexDef_95 b')), prod_eq_lem_141 hR, aux_lem_25720 hR,
    tendsto_nhds_lem_73 hR, ⟨fun b => ?_, fun b => ?_⟩, fun b b' => hlift _, fun b b' P hP => aux_sym_446 _ P hP⟩⟩
  · have h1 : aux_sym_1958 (complexDef_95 b) (complexDef_95 b) = 1 :=
      eq_of_complex_lem_757 (aux_injective_lem_256 hR b) fun p => by simpa using (norm_le_of_complex_lem_89 (aux_injective_lem_256 hR b)).1
    simp only [h1, aux_eq_lem_16484 hmul]
  · have hε : 0 < complexNormDef_26 (complexDef_95 b) / 6 := by linarith [(norm_le_of_complex_lem_89 (aux_injective_lem_256 hR b)).1]
    filter_upwards [eventually_nhds_lem_8 hR b hε, eventually_nhds_lem     hR b] with b' m₁ k₁
    filter_upwards [eventually_nhds_lem_8 hR b' hε,            eventually_nhds_lem hR b'] with b'' m₂ k₂
    have hm : aux_sym_1958 (complexDef_95 b) (complexDef_95 b'')  =
        aux_sym_1958 (complexDef_95 b') (complexDef_95 b'') * aux_sym_1958 (complexDef_95 b) (complexDef_95 b') := by
      refine eq_of_complex_lem_757 (aux_injective_lem_256 hR b)              fun p => ?_
      have e₁ := m₁ p
      have e₂ := m₂ (aux_sym_1958 (complexDef_95 b) (complexDef_95 b') p)
      have := norm_sub_le_of_le e₂.le e₁.le
      simp only [Perm.mul_apply]
      calc _ = ‖(complexDef_95 b'' (aux_sym_1958 (complexDef_95   b') (complexDef_95 b'') (aux_sym_1958 (complexDef_95 b) (complexDef_95 b') p)) -
              complexDef_95 b' (aux_sym_1958 (complexDef_95 b)    (complexDef_95 b') p)) +
            (complexDef_95 b' (aux_sym_1958 (complexDef_95 b) (complexDef_95 b') p) - complexDef_95 b p)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
        _ < complexNormDef_26 (complexDef_95 b) / 6 + complexNormDef_26 (complexDef_95 b) / 6 := add_lt_add e₂ e₁
        _ = _ := by ring
    simp only [hm, hmul _ _ (aux_lem_3596 hR k₁       k₂)]

end aux_sym_5167.aux_sym_7962.AuxNs5779
