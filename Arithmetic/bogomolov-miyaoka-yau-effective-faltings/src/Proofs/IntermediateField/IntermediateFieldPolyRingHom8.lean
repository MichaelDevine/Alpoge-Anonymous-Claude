import Proofs.IntermediateField.IntermediateFieldPolyFinrank10

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs395

open Module IntermediateField Polynomial aux_sym_5167.AuxNs6291 IntermediateFieldPolyNs8

theorem aux_lem_13636 : auxDef_8297 := by
  intro aux_sym_6199 form canon g hg Ω F _ _ _ _ hG n K _ _ hP
  obtain ⟨i, p, hip, hgen, h_step_25375⟩ := hP
  obtain ⟨hMU, -, hind⟩ := form g hg Ω F hG
  obtain ⟨t₀, ht₀, aux_sym_6778, aux_sym_8921⟩ := canon g hg Ω F hG
  have := hG.aux_sym_5632
  have : FiniteDimensional Ω⟮t₀⟯ F :=
    (aux_sym_6199.aux_sym_5632.aux_sym_5160 Ω F t₀ fun c hc => aux_sym_6778 (hc ▸ isAlgebraic_algebraMap c)).1
  have hU : ∀ μ : aux_sym_3255 Ω F, algebraMap Ω F μ ∈ aux_sym_10631 Ω F := fun μ => (hMU μ).2 μ.2
  have hpi : ∀ l, (p l).comp (aux_sym_8145 hU) = i.toRingHom := fun l => RingHom.ext fun μ => hip l μ _ rfl
  let L : IntermediateField ℂ K := adjoin ℂ (Set.range i ∪ ⋃ l : Fin n, Set.range (p l.castSucc))
  have h_step_52682 : ∀ μ, i μ ∈ L := fun μ => subset_adjoin _ _ (Or.inl ⟨μ, rfl⟩)
  have h_step_41060 : adjoin ℂ ((L : Set K) ∪ Set.range (p (Fin.last n))) = ⊤ := by
    rw [eq_top_iff, ← hgen, adjoin_le_iff]
    rintro x (⟨μ, rfl⟩ | hx)
    · exact subset_adjoin _ _ (Or.inl (h_step_52682 μ))
    · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hx
      induction l using Fin.lastCases with
      | last => exact subset_adjoin _ _ (Or.inr hl)
      | cast l =>
        exact subset_adjoin _ _ (Or.inl (subset_adjoin _ _ (Or.inr (Set.mem_iUnion.mpr ⟨l, hl⟩))))
  obtain ⟨hfd, hle⟩ := finrank_le_lem hU hind ht₀ aux_sym_6778 L (p (Fin.last n)) i.toRingHom (hpi _) h_step_52682 h_step_41060
  refine ⟨L, p (Fin.last n) ⟨t₀, ht₀⟩, ?_, Module.finrank_pos, hle.trans aux_sym_8921⟩
  intro halg
  let : Algebra (aux_sym_3255 Ω F) K := i.toRingHom.toAlgebra
  have : IsScalarTower ℂ (aux_sym_3255 Ω F) K := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  let s : Set K := Set.range fun l : Fin n => p l.castSucc ⟨t₀, ht₀⟩
  let R := Algebra.adjoin (aux_sym_3255 Ω F) s
  have hR : ∀ x ∈ R, IsAlgebraic R x := fun x hx => isAlgebraic_algebraMap (⟨x, hx⟩ : R)
  have h_step_21673 : ∀ μ, i μ ∈ R := fun μ => R.algebraMap_mem μ
  let aux_sym_2554 := intermediateFieldDef_79 ℂ R K fun c => by rw [← i.commutes]; exact hR _ (h_step_21673 _)
  have aux_sym_2572 : ∀ μ, i μ ∈ aux_sym_2554 := fun μ => hR _ (h_step_21673 μ)
  have h_step_31441 : ∀ l, p l ⟨t₀, ht₀⟩ ∈ aux_sym_2554 → ∀ u, p l u ∈ aux_sym_2554 := fun l ht u =>
    aux_lem_19532 hU hind ht₀ aux_sym_6778 aux_sym_2554.toSubfield (fun _ hx => hx) (p l) i.toRingHom (hpi l) aux_sym_2572 ht u
  have hcast : ∀ (l : Fin n) u, p l.castSucc u ∈ aux_sym_2554 := fun l =>
    h_step_31441 _ (hR _ (Algebra.subset_adjoin ⟨l, rfl⟩))
  have h_step_15425 : L ≤ aux_sym_2554 := by
    rw [adjoin_le_iff]
    rintro _ (⟨μ, rfl⟩ | hx)
    · exact aux_sym_2572 μ
    · obtain ⟨l, u, rfl⟩ := Set.mem_iUnion.mp hx
      exact hcast l u
  have ht : p (Fin.last n) ⟨t₀, ht₀⟩ ∈ aux_sym_2554 := by
    obtain ⟨Q, h_step_17208, hQ⟩ := halg
    refine of_poly_eval_lem_2 (Q.map (algebraMap L K))
      ((Polynomial.map_ne_zero_iff (algebraMap L K).injective).mpr h_step_17208) (fun m => ?_)
      (by rw [eval_map, ← aeval_def, hQ])
    rw [coeff_map]
    exact h_step_15425 (Q.coeff m).2
  have h_step_15748 : aux_sym_2554 = ⊤ := by
    rw [eq_top_iff, ← hgen, adjoin_le_iff]
    rintro _ (⟨μ, rfl⟩ | hx)
    · exact aux_sym_2572 μ
    · obtain ⟨l, u, rfl⟩ := Set.mem_iUnion.mp hx
      induction l using Fin.lastCases with
      | last => exact h_step_31441 _ ht u
      | cast l => exact hcast l u
  have : Algebra.IsAlgebraic R K := ⟨fun x => (h_step_15748 ▸ IntermediateField.mem_top : x ∈ aux_sym_2554)⟩
  have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk (aux_sym_3255 Ω F) s
  have h2 : Cardinal.mk s ≤ n := Cardinal.mk_range_le.trans (by simp)
  have h3 : Algebra.trdeg ℂ (aux_sym_3255 Ω F) ≤ Algebra.trdeg ℂ Ω :=
    trdeg_le_of_injective (aux_sym_3255 Ω F).val Subtype.val_injective
  have : FaithfulSMul ℂ (aux_sym_3255 Ω F) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap ℂ (aux_sym_3255 Ω F)).injective
  have : FaithfulSMul (aux_sym_3255 Ω F) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap (aux_sym_3255 Ω F) K).injective
  have h4 := trdeg_add_eq ℂ (aux_sym_3255 Ω F) (A := K)
  rw [h_step_25375] at h4
  rw [hG.dim] at h3
  have h5 : ((3 * g - 3 + (n + 1) : ℕ) : Cardinal) ≤ ((3 * g - 3 + n : ℕ) : Cardinal) := by
    rw [← h4, Nat.cast_add]
    exact add_le_add h3 (h1.trans h2)
  norm_cast at h5
  omega

end aux_sym_5167.AuxNs6291.AuxNs395
