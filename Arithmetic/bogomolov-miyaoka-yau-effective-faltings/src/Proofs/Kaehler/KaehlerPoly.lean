import Proofs.Scheme.SchemeDerivationKaehlerMem

noncomputable section
namespace aux_sym_5167.AuxNs99
open aux_sym_6463.V Polynomial AuxNs2369 CategoryTheory AlgebraicGeometry KaehlerDifferential AuxNs1587

theorem aux_lem_1659 (h : AuxStruct106) : auxDef_7648 := by
  intro K L _ _ _ _ _ _ m Q d k A S _ pos
  let w : AuxStruct121 K L m → L := fun c => d c.φ / c.val (derivative c.G)
  have good : ∀ j ∈ A.J, ∀ b, ∀ c ∈ (A.Δ j).aux_sym_10633 b, c.aux_sym_8606 (aux_sym_172 A.ρ j) Q ∧ d c.φ ≠ 0 ∧ w c ≠ 0 ∧
      ∀ y, c.ring (aux_sym_172 A.ρ j) ≤ S.X.AuxStruct4 y → AuxNs3834 (c.ring (aux_sym_172 A.ρ j)) (S.X.AuxStruct4 y) := fun j hj b c hc => by
    obtain ⟨e, g, -, i, u⟩ := (A.good j hj).aux_sym_7565 b c hc
    have n : d c.φ ≠ 0 := fun z => u.1 (by simp [AuxStruct121.aux_decl_95, z, pos.ne'])
    refine ⟨g, n, div_ne_zero n (h.aux_sym_452 K L m Q _ c g).2.1, fun y le => ?_⟩
    have le' : (A.Δ j).ring (aux_sym_172 A.ρ j) b ≤ c.ring (aux_sym_172 A.ρ j) :=
      aux_lem_7105.2 ⟨fun _ => alg_hom_mem_of_subring_lem, Set.range_subset_iff.2 i⟩
    have hU := (S.aux_sym_7565 j hj).2.1 b
    exact (aux_lem_15291 hU ((hU.2.2.2 y).2 (le'.trans le))).mono le' le
  have cmp : ∀ j ∈ A.J, ∀ b, ∀ c ∈ (A.Δ j).aux_sym_10633 b, ∀ j' ∈ A.J, ∀ b', ∀ c' ∈ (A.Δ j').aux_sym_10633 b', ∀ y,
      c.ring (aux_sym_172 A.ρ j) ≤ S.X.AuxStruct4 y → c'.ring (aux_sym_172 A.ρ j') ≤ S.X.AuxStruct4 y → subringDef_37 (S.X.AuxStruct4 y) (w c / w c') :=
    fun j hj b c hc j' hj' b' c' hc' y le le' => by
      obtain ⟨g, n, z, l⟩ := good j hj b c hc
      obtain ⟨g', n', z', l'⟩ := good j' hj' b' c' hc'
      exact ⟨div_ne_zero z z', aux_lem_461 h.aux_sym_452 h.aux_sym_9361 g g' (l y le) (l' y le') d n',
        inv_div (w c) (w c') ▸ aux_lem_461 h.aux_sym_452 h.aux_sym_9361 g' g (l' y le') (l y le) d n⟩
  choose j hj b c hc O mem le aux_sym_7565 using S.aux_sym_2433
  have on : ∀ y, ∀ z ∈ O y, (c y).ring (aux_sym_172 A.ρ (j y)) ≤ S.X.AuxStruct4 z := fun y z => ((aux_sym_7565 y).2.2.2 z).1
  obtain ⟨f, -, aux_sym_2110⟩ := on (genericPoint _) _ (mem _) (aux_sym_6336 (.inl rfl))
  have ne : d (S.X.ι f) ≠ 0 := aux_sym_2110 ▸ (good _ (hj _) _ _ (hc _)).2.1
  have ex : ∀ y, ∃ e, IsNodalChart2 S.π (O y) (e • D _ _ f) ∧
      subringDef_37 ((c y).ring (aux_sym_172 A.ρ (j y))) (d (S.X.ι f) * S.X.ι e / w (c y)) := fun y => by
    obtain ⟨g, n, -⟩ := good _ (hj y) _ _ (hc y)
    obtain ⟨⟨δ, h₁, h₂, u⟩, -⟩ := h.aux_sym_9361 K L m Q _ _ g
    have u' := u ⟨_, aux_sym_6336 (.inl rfl)⟩ rfl
    obtain ⟨hV, -, sup⟩ := S.aux_sym_7565 _ (hj y)
    obtain ⟨e, e₁, e₂⟩ := eq_of_derivation_subring_lem S hV (aux_sym_7565 y) ((le y).trans (by rw [sup]; cases b y <;> simp)) h₁ h₂ _
      (div_ne_zero_iff.1 u'.1).1 f ne
    refine ⟨e, e₁, ?_⟩
    convert aux_lem_15727 u' using 1
    rw [e₂]
    simp only [w]
    field_simp
  choose e nodal unit using ex
  have mat : S.AuxNs6 (d (S.X.ι f)) e w := fun j' hj' b' c' hc' y le' => by
    convert aux_lem_133 (aux_lem_17327 (unit y) (on y y (mem y)))
      (cmp _ (hj y) _ _ (hc y) j' hj' b' c' hc' y (on y y (mem y)) le') using 1
    rw [div_mul_div_cancel₀ (good _ (hj y) _ _ (hc y)).2.2.1]
  refine ⟨D _ _ f, e, d (S.X.ι f), fun z => ne ?_, fun y => ⟨O y, e y, mem y, nodal y, fun z hz => ?_⟩, mat⟩
  · obtain ⟨l, l₁, l₂⟩ := aux_lem_477 S
    rw [← l₂, z, ← zero_smul S.X.X.functionField (0 : Ω[S.X.X.functionField⁄Base S.π]), l₁, map_zero, zero_mul]
  · rw [← aux_iff_lem_1376, map_div₀]
    convert aux_lem_133 (aux_lem_17327 (unit y) (on y z hz)) (aux_lem_15727 (mat _ (hj y) _ _ (hc y) z (on y z hz))) using 1
    have := (good _ (hj y) _ _ (hc y)).2.2.1
    field_simp

end aux_sym_5167.AuxNs99
