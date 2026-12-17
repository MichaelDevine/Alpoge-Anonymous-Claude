import Proofs.MvPolynomial.MvpolyMatrixFinrank16

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace aux_sym_918

theorem aux_sym_10046 (h2 : AuxNs459) (h12 : aux_sym_11004) (aux_sym_3939 : compactDef_3) (a2 : aux_sym_10) (h4 : ringHomComplexDef_24) (t0 : complexSumDef_75) (alg : auxDef_11124) (c1 : AuxNs335)
    (tr : F.aux_sym_10769) : aux_sym_8862 := by
  intro g M ρ x' x u 𝔩 τ₀ B ⟨hM, aux_sym_8248⟩ mk hn hx' aux_sym_4779 hB
  have hX := aux_subset_lem_81 𝔩 τ₀
  have hBs : B ⊆ aux_sym_5808 g := fun τ' h => let ⟨_, _, _, m, _⟩ := hB τ' h; m.src
  obtain ⟨𝒯, l⟩ := aux_sym_8248 M hM dvd_rfl
  have p0 : 0 < 2 * M ^ 2 := by positivity
  have aux_sym_7579 := tr _ _ _ _ (tr _ _ _ _ (c1 g ρ x' x u M _ mk p0 dvd_rfl)).1
  have aux_sym_8455 := (aux_sym_7579.2 _ ((alg g M 𝒯 l).1 𝔩 τ₀ hn).1.1).2.1
  have aux_sym_2577 : ∀ n, 0 < n → ∃ Y ∈ {Y | ∃ γ ∈ aux_sym_472 g M, Y = aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ₀ ∧ x ∈ Y},
      ∀ τ' ∈ B, ∃ τ ∈ Y, aux_sym_2561 ρ u n τ' τ := by
    intro n aux_sym_1930
    have hM' : 0 < M * n := Nat.mul_pos hM aux_sym_1930
    obtain ⟨h_step_53088, l'⟩ := aux_sym_8248 (M * n) hM' (Dvd.intro n rfl)
    have p1 : 0 < 2 * (M * n) ^ 2 := by positivity
    have co := c1 g ρ x' x u (M * n) _ mk p1 dvd_rfl
    have aux_sym_6736 := tr _ _ _ _ (tr _ _ _ _ co).1
    have cl : ∀ γ : aux_sym_5458 g, aux_sym_223 (complexDef_327 (M * n)) (aux_sym_1032 (aux_sym_472 g (M * n)) (aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ₀)) := fun γ => by
      obtain ⟨h_step_24355, -, -, h⟩ := move h2 h12 γ 𝔩
      rw [(h τ₀ hn.1).2.2.1]
      exact ((alg g _ h_step_53088 l').1 h_step_24355 _ ((h τ₀ hn.1).1 hn)).1.1
    have fin : {Z | ∃ γ ∈ aux_sym_472 g M, Z = aux_sym_1032 (aux_sym_472 g (M * n)) (aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ₀)}.Finite :=
      (aux_eq_lem_14989 h2 _ (a2 g _ h_step_53088 l').2.2.1 hX).subset fun Z ⟨γ, _, e⟩ => ⟨γ, e⟩
    obtain ⟨_, ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩, hsub⟩ := mem_of_i_union_lem_5 hBs ⟨x', hx'⟩ (aux_sym_4779 _ hM' (Dvd.intro n rfl))
      (fin.image (F.aux_sym_4418 (flip (aux_sym_2561 ρ u (2 * (M * n) ^ 2)))))
      (by rintro _ ⟨_, ⟨γ, -, rfl⟩, rfl⟩; exact (aux_sym_6736.2 _ (cl γ)).1)
      (by
        intro τ' hτ'
        obtain ⟨τ, hτ, r⟩ := hB τ' hτ'
        obtain ⟨τ₂, r₂⟩ := co.left τ' (hBs hτ')
        have r₃ : aux_sym_2561 ρ u (2 * M ^ 2) τ' τ₂ := aux_lem_5228 mk p1 ⟨n ^ 2, by ring⟩ r₂
        obtain ⟨γ, hγ, y, hy, e⟩ := (aux_sym_8455 τ₂ τ' r₃).2 ((aux_sym_8455 τ τ' r).1 hτ)
        exact ⟨_, ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩, τ₂, subset_of_subgroup_lem_4 h2 _ _ ⟨y, hy, e.symm⟩, r₂⟩)
    obtain ⟨δ, hδ, y, hy, e⟩ := ((aux_sym_6736.2 _ (cl γ)).2.1 x x' (of_ring_hom_complex_lem_11 mk _)).2 (hsub hx')
    have le := ((t0 g).2 M (M * n) hM' (Dvd.intro n rfl)).2
    refine ⟨_, ⟨δ * γ, Subgroup.mul_mem _ (le hδ) hγ, rfl, ?_⟩, fun τ' hτ' => ?_⟩
    · rw [aux_eq_lem_5628 h2 _ _ hX]; exact ⟨y, hy, e.symm⟩
    · obtain ⟨τ₂, h₂, aux_sym_2424, m₂, c₂⟩ := hsub hτ'
      rw [← aux_eq_lem_8051 h2 hδ (aux_subset_lem_140 h2 γ hX), ← aux_eq_lem_5628 h2 _ _ hX] at h₂
      obtain ⟨δ₂, hδ₂, τ, hτ, rfl⟩ := h₂
      obtain ⟨ε, e1, e2⟩ := aux_eq_lem_12459 h2 δ₂⁻¹ (of_finset_lem_242 l' (Subgroup.inv_mem _ hδ₂))
      have m₃ := of_ring_hom_complex_lem_66 h4 m₂ ε (Or.inl (aux_sym_7137 (l'.2.1.mul_left 2) e1))
      rw [e2 _ m₂.tgt, aux_eq_lem_2164 h2 _ (aux_subset_lem_140 h2 _ hX hτ)] at m₃
      obtain ⟨_, -, c₃⟩ : ∃ v, v = aux_sym_2424 ∧ AuxNs1940 n (aux_sym_2424 n) (u n) :=
        ⟨_, rfl, aux_sym_10467 (m₂.aux_sym_6375 n _ p1 ⟨2 * M ^ 2 * n, by ring⟩)
          (aux_sym_10467 (aux_sym_7137 ⟨2 * M ^ 2 * n, by ring⟩ c₂) (aux_lem_27892 (mk.aux_sym_6375 n _ p1 ⟨2 * M ^ 2 * n, by ring⟩)))⟩
      refine ⟨τ, hτ, _, m₃, ?_⟩
      have := aux_sym_10034 (aux_sym_7137 (N := n) ⟨2 * M, by ring⟩ e1) c₃
      rwa [one_mul] at this
  have fin : {Y | ∃ γ ∈ aux_sym_472 g M, Y = aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ₀ ∧ x ∈ Y}.Finite :=
    ((aux_sym_3939 g 𝔩 τ₀ hn).1 {x} (Set.singleton_subset_iff.2 mk.tgt) isCompact_singleton).subset
      fun Y ⟨γ, _, e, h⟩ => ⟨⟨γ, e⟩, x, h, rfl⟩
  obtain ⟨_, ⟨γ, hγ, rfl, hx⟩, h⟩ := aux_sym_10126 fin (fun Y n => ∀ τ' ∈ B, ∃ τ ∈ Y, aux_sym_2561 ρ u n τ' τ)
    (fun Y n n' a b c τ' hτ' => let ⟨τ, d, e⟩ := c τ' hτ'; ⟨τ, d, aux_lem_5228 mk a b e⟩) aux_sym_2577
  exact ⟨γ, hγ, hx, h⟩

theorem aux_sym_6327 (h2 : AuxNs459) (h_step_256 : aux_sym_10759) (h_step_42554 : AuxNs5713) (aux_sym_6762 : auxDef_1449) (a2 : aux_sym_10) (h4 : ringHomComplexDef_24) (alg : auxDef_11124) (c1 : AuxNs335)
    (aux_sym_10046 : aux_sym_8862) (aux_sym_4544 : aux_sym_11020) (tr : F.aux_sym_10769) : aux_sym_10324 := by
  intro g M ρ y' y u₀ 𝔩 τ₀ aux_sym_8248 aux_sym_6313 mk ht
  have hX := aux_subset_lem_81 𝔩 τ₀
  obtain ⟨𝒯, l⟩ := aux_sym_8248.2 M aux_sym_8248.1 dvd_rfl
  have p0 : 0 < 2 * M ^ 2 := by have := aux_sym_8248.1; positivity
  have co := c1 g ρ y' y u₀ M _ mk p0 dvd_rfl
  have aux_sym_5944 := ((alg g M 𝒯 l).1 𝔩 τ₀ ht.1).1
  obtain ⟨aux_sym_5425, aux_sym_3730, -, aux_sym_10804, -⟩ := (tr _ _ _ _ (tr _ _ _ _ co).1).2 _ aux_sym_5944.1
  obtain ⟨B, h, h_step_24355, h_step_41714, hh, ⟨w, hw, hw0⟩, aux_sym_5928, aux_sym_4779, aux_sym_10867, mono⟩ := aux_sym_6313 _ (aux_sym_10804 aux_sym_5944)
  obtain ⟨f, hf, e⟩ := co.fwd h hh
  have st := (a2 g M 𝒯 l).2.2.2.2.2.1
  obtain ⟨_, ⟨γ, hγ, z, hz, rfl⟩, r⟩ := hw
  have aux_sym_403 : f z ≠ 0 := fun h0 => hw0 ((e _ _ r).2 (by
    have : aux_sym_47 γ.1 z ∈ aux_sym_1032 (aux_sym_472 g M) {τ ∈ aux_sym_5808 g | f τ = 0} := ⟨γ, hγ, z, ⟨hX hz, h0⟩, rfl⟩
    rw [st _ (aux_sym_7182 hf)] at this
    exact this.2))
  have aux_sym_3081 : ContinuousOn f (aux_sym_5808 g) := by
    obtain ⟨k, P, hP, -, rfl⟩ := hf
    exact ((a2 g M 𝒯 l).2.2.2.2.2.2.2 k P hP).aux_sym_5811.continuousOn
  obtain ⟨O, hO, aux_sym_2833⟩ := continuousOn_iff'.1 aux_sym_3081 {0}ᶜ isOpen_compl_singleton
  have h_step_53953 : ∀ τ ∈ aux_sym_5808 g, (f τ ≠ 0 ↔ τ ∈ O) := fun τ hτ =>
    ⟨fun a => (aux_sym_2833.subset ⟨a, hτ⟩).1, fun a => (aux_sym_2833.symm.subset ⟨a, hτ⟩).1⟩
  obtain ⟨O', h_step_27837, -, ⟨x, hx⟩, gen⟩ := aux_sym_6762 g 𝔩 τ₀ O ht.1 hO ⟨z, (h_step_53953 z (hX hz)).1 aux_sym_403, hz⟩
  have hg : AuxStruct27 (aux_sym_179 𝔩 τ₀) x := ⟨hx.2, gen x hx⟩
  obtain ⟨x'', r''⟩ := co.right x (hX hx.2)
  obtain ⟨ε, hε, x', hx', rfl⟩ := aux_sym_5928 x'' ((aux_sym_3730 x x'' r'').1 (subset_of_subgroup_lem_4 h2 _ _ hx.2))
    fun h0 => (h_step_53953 x (hX hx.2)).2 (h_step_27837 hx.1) ((e _ _ r'').1 h0)
  obtain ⟨u₁, m₁, c₁⟩ := r''
  have hBs : B ⊆ aux_sym_5808 g := h_step_41714.trans (aux_subset_lem_201 aux_sym_5425)
  have m := of_ring_hom_complex_lem_80 h4 (hBs hx') ε (of_finset_lem_387 l hε) m₁
  obtain ⟨δ, -, hδ, aux_sym_10976⟩ := aux_sym_10046 g M ρ x' x _ 𝔩 τ₀ B aux_sym_8248 m ht.1 hx' (fun M' _ _ => aux_sym_4779 M') fun τ' hτ' => by
    have : aux_sym_47 ε.1 τ' ∈ aux_sym_1032 (aux_sym_472 g M) _ := ⟨ε, hε, τ', h_step_41714 hτ', rfl⟩
    rw [st _ aux_sym_5425] at this
    obtain ⟨τ, hτ, aux_sym_2424, m₂, c₂⟩ := this
    exact ⟨τ, hτ, _, of_ring_hom_complex_lem_80 h4 (hBs hτ') ε (of_finset_lem_387 l hε) m₂,
      aux_sym_10034 (aux_sym_10467 c₂ (aux_lem_27892 c₁)) (aux_sym_7878 _ _)⟩
  have h_step_18751 : aux_sym_47 δ.1 '' aux_sym_179 𝔩 τ₀ = aux_sym_179 𝔩 τ₀ := by
    obtain ⟨t, ht', aux_sym_4369⟩ := hδ
    have := aux_eq_lem_12731 h2 hX (hg.2 δ⁻¹ (by rw [← aux_sym_4369, aux_eq_lem_2164 h2 _ (hX ht')]; exact ht'))
    rwa [inv_inv] at this
  have ex : aux_sym_179 𝔩 x = aux_sym_179 𝔩 τ₀ := ((h_step_256 g 𝔩 τ₀ ht.1).2.1 x hx.2).2.1
  refine ⟨h_step_24355, x', x, _, (aux_sym_10867 x' hx').1, hg, m, ?_, ?_⟩
  · exact aux_sym_4544 g M 𝒯 ρ x' x _ 𝔩 h_step_24355 B l m (((h_step_42554 g 𝔩 τ₀).2 ht).1 x hx.2) (ex ▸ hg) hx' (by rw [ex, ← h_step_18751]; exact aux_sym_10976)
      (aux_sym_10867 x' hx').1 mono
  · refine ((aux_sym_10804 aux_sym_5944).2.2 _ _ ((alg g M 𝒯 l).1 h_step_24355 x' (aux_sym_10867 x' hx').1.1).1.1 (aux_sym_7182 hh) fun τ hτ => ?_).resolve_right
      fun hs => hw0 (hs ⟨_, ⟨γ, hγ, z, hz, rfl⟩, r⟩).2
    by_cases h0 : h τ = 0
    · exact Or.inr ⟨aux_subset_lem_201 aux_sym_5425 hτ, h0⟩
    · exact Or.inl (aux_subset_lem_64 _ (aux_sym_10867 x' hx').2 (aux_sym_5928 τ hτ h0))

end aux_sym_918
end aux_sym_9078
