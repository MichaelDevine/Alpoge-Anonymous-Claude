import Proofs.Scheme.SchemeNumberFieldPlaceEqZero
noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
open Module NumberField KaehlerDifferential AuxNs2369
open Scheme (aux_sym_8954)
open scoped ENNReal NNReal
open AuxNs4791 AuxNs5863
theorem AuxNs5863 : auxDef_12248 := by
  intro hB h_step_27805 h_step_46249 h_step_23585 hG aux_sym_10283 hU E K _ _ _ _ hK d t m ht d1 hd hm L K' _ _ _ _ _ _ _ _ _ d' ha hd' hD' hA M n s hM
    hs h_step_35520
  obtain ⟨⟨hK', ht'⟩, -, aux_sym_10764⟩ := hU E K hK d t m ht d1 hd hm L K' d' ha hd' hD'
  obtain ⟨hs', hint⟩ := aux_sym_10764 n s
  replace hs' := hs' hs
  have h_step_15848 : d' (algebraMap K K' t) = 1 := by rw [hd', d1, map_one]
  obtain ⟨M', hM', hFG, -⟩ := h_step_27805 E K hK d t m ht d1 hd hm hA
  obtain rfl : M' = M := SetLike.coe_injective (hM'.trans hM.symm)
  obtain ⟨-, β, hβ, h_step_23073, h_step_42946⟩ := h_step_23585 E K M' n s hFG hs.1 h_step_35520 fun φ hφ => (hs.2 φ).1 (hM ▸ hφ : φ ∈ aux_decl_422 d m).1
  obtain ⟨f, hf, hsum⟩ := aux_sym_277 hB E L
  obtain ⟨hfin, hsum⟩ := hsum _ h_step_23073
  rw [h_step_42946] at hsum
  have aux_sym_3303 := fun σ => hG E K hK d t m ht d1 hd hm σ n s
  have aux_sym_8722 := fun τ => hG L K' hK' d' _ m ht' h_step_15848 hD' hm τ n fun j => algebraMap K K' (s j)
  have h_step_38355 := fun σ => aux_sym_10283 m n _ hm ((aux_sym_3303 σ).2.2 hs)
  have hloc : ∀ (w : FinitePlace L) (c : Fin n → L), AuxNs376 d' (aux_decl_65 w) m (∑ j, c j • algebraMap K K' (s j)) ↔
      ∑ j, c j • algebraMap K K' (s j) ∈ Submodule.span (aux_decl_65 w) (.range fun i =>
        ∑ j, (β (f w)).map (algebraMap E L) i j • algebraMap K K' (s j)) := fun w c => by
    rw [h_step_46249 E K hK d t m ht d1 hd hm L K' d' ha hd' hD' hA _ (((hB L).2 _).2 ⟨w, rfl⟩) _
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s j, hM ▸ h_step_35520 j, rfl⟩)), ← hM]
    have h := (hβ (f w)).2
    rw [← hf w] at h
    simp only [Matrix.map_apply, aux_eq_lem_10932]
    refine SetLike.ext_iff.1 (le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)) _
    · rintro _ ⟨x, hx, rfl⟩
      have h1 := aux_lem_2677 (K' := K') (aux_decl_65 w) (h ▸ Submodule.subset_span hx)
      rwa [← Set.range_comp] at h1
    · rintro _ ⟨i, rfl⟩
      exact aux_lem_2677 (aux_decl_65 w) (h.le (Submodule.subset_span ⟨i, rfl⟩))
  set g : (E →+* ℂ) → ℝ := fun σ => Real.log (matrixDetComplexDef_13 m (integralRingHomComplexDef_2 σ m s t)).toReal with hg
  have gc : ∀ σ, g (InfinitePlace.mk σ).embedding = g σ := fun σ => by
    rcases InfinitePlace.embedding_mk_eq σ with h | h
    · rw [h]
    · have e : integralRingHomComplexDef_2 (ComplexEmbedding.conjugate σ) m s t = fun c => integralRingHomComplexDef_2 σ m s t (star c) :=
        funext fun c => by rw [← (aux_sym_3303 σ).2.1, star_star]
      simp only [hg, h, e, (h_step_38355 σ).2.2.2.1]
  have hgs : ∑ w : InfinitePlace L, w.mult * g (w.embedding.comp (algebraMap E L)) = finrank E L * ∑ σ, g σ := by
    have e := AuxNs9.AuxNs1644 E L fun v => g v.embedding
    rw [AuxNs9.AuxNs1644.place_sum_lem_2 E] at e
    simp only [gc] at e
    rw [← e]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← gc, ← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
  have aux_sym_8921 : finrank E L * auxDef_13243 M' m s t =
      ∑ w : InfinitePlace L, w.mult * -g (w.embedding.comp (algebraMap E L)) +
        ∑ᶠ w : FinitePlace L, Real.log (w (algebraMap E L (β (f w)).det)) := by
    simp only [mul_neg, Finset.sum_neg_distrib]
    rw [hgs, hsum, auxDef_13243]
    ring
  rw [aux_sym_8921]
  refine ⟨of_number_field_place_lem_15 hs' fun γ γ' h1 h2 h3 => add_le_add (Finset.sum_le_sum fun w _ => ?_)
    (finsum_le_finsum (aux_decl_382 h3) (aux_decl_382 hfin) fun w => ?_), fun hi h hV => ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h := (h_step_38355 (w.embedding.comp (algebraMap E L))).2.2.2.2.1 ((γ w).map w.embedding)
      (by rw [det_eq_lem_6]; exact (_root_.map_ne_zero _).2 (h1 w).1) fun i => by
        rw [← hint]
        exact ((aux_sym_8722 w.embedding).1 (γ w i)).trans_le ((h1 w).2 i _ w.mk_embedding)
    rwa [det_eq_lem_6, InfinitePlace.norm_embedding_eq] at h
  · obtain ⟨c, hc, e⟩ := det_lem_55 (aux_decl_65 w) hs'.1 fun i => (hloc w _).1 ((h2 w).2 i)
    refine Real.log_le_log (FinitePlace.pos_iff.2 (h2 w).1) ?_
    rw [e, map_mul, det_eq_lem_6]
    exact mul_le_of_le_one_left (apply_nonneg _ _) (((hB L).1 w c).1 hc)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
    choose γ h0 h1 h2 using fun w : InfinitePlace L =>
      (h_step_38355 (w.embedding.comp (algebraMap E L))).2.2.2.2.2 L w.embedding hi _ (div_pos hε hpos)
    have key := hV n _ γ (fun w => (β (f w)).map (algebraMap E L)) hs'
      (fun w => ⟨h0 w, fun i τ hτ => by
        have h := h1 w i
        rw [← hint] at h
        rw [← (aux_sym_8722 τ).1]
        rcases InfinitePlace.mk_eq_iff.1 (w.mk_embedding.trans hτ.symm) with rfl | rfl
        · exact h
        · exact ((aux_sym_8722 w.embedding).2.1 fun j => w.embedding (γ w i j)).trans_le h⟩)
      (fun w => ⟨by rw [det_eq_lem_6]; exact (_root_.map_ne_zero _).2 (hβ _).1, fun i =>
        (hloc w _).2 (Submodule.subset_span ⟨i, rfl⟩)⟩) (by simpa only [det_eq_lem_6] using hfin)
    simp only [det_eq_lem_6] at key
    have h3 : ∑ w : InfinitePlace L, w.mult * -g (w.embedding.comp (algebraMap E L)) ≤
        ∑ w : InfinitePlace L, w.mult * (Real.log (w (γ w).det) + ε / finrank ℚ L) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (by simpa only [InfinitePlace.norm_embedding_eq] using h2 w) (Nat.cast_nonneg _)
    simp only [mul_add, Finset.sum_add_distrib] at h3
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, mul_div_cancel₀ _ hpos.ne'] at h3
    linarith
end aux_sym_5167.AuxNs6225.aux_sym_956
