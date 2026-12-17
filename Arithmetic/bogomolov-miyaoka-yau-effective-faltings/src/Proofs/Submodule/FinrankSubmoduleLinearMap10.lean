import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Valuation.ValuationRingHomAlgHomEq

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

theorem aux_lem_12020 : auxDef_8668 := by
  intro hS hE hX hB hPa hC hL hK hR h_step_52087 L _ S G e ζ lam D
  obtain ⟨hd, -, -, h_step_54295, h_step_20114, -, -⟩ := hS L S
  obtain ⟨h_step_49344, h_step_10992, -, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, -⟩ := hK L S G e ζ lam D
  obtain ⟨r1, -, aux_sym_1252, aux_sym_8663, aux_sym_1726⟩ := hR L S G e ζ lam D
  obtain ⟨f, f1, f2, aux_sym_2616, aux_sym_9157⟩ := h_step_52087 L S D.aux_sym_1380
  have nn : ∀ {V : Type} [AddCommGroup V] [Module L V] (T : End L V) (W : Submodule L V), 0 ≤ submoduleSumDef e ζ T W :=
    fun T W => by unfold submoduleSumDef; positivity
  obtain ⟨x1, -, aux_sym_9616⟩ := hX L _ _ e ζ G.T (LinearMap.funLeft L L G.π.symm) _ f r1 fun q hq => by
    funext β
    obtain ⟨β, rfl⟩ := G.π.surjective β
    rw [LinearMap.funLeft_apply, Equiv.symm_apply_apply, f1 _ (r1.map q hq), f1 q hq]
    by_cases h : β ∈ S.aux_sym_1207
    · rw [if_pos h, if_pos ((aux_sym_5555 β).2.2 h), aux_sym_1726 q hq β (mem_filter.1 h).1]
    · rw [if_neg h, if_neg fun h' => h ((aux_sym_5555 β).2.1 h')]
  rw [f2] at x1
  rw [f2, aux_sym_2616] at aux_sym_9616
  have hA : G.A e ζ =
      submoduleSumDef e ζ G.T (⨆ i, aux_decl_365 S i) + submoduleSumDef e ζ (LinearMap.funLeft L L G.π.symm) (aux_sym_1882 L S.aux_sym_1207 S.aux_sym_3399) := by
    simp only [AuxNs120.A, submoduleSumDef, aux_sym_9616, Nat.cast_add, add_mul, sum_add_distrib]
  have hM : aux_sym_8472 e ζ G.T (S.aux_sym_4509 2 0) =
      aux_sym_8472 e ζ G.T (⨆ i, aux_decl_365 S i) + aux_sym_8472 e ζ (LinearMap.funLeft L L G.π.symm) (aux_sym_1882 L S.aux_sym_1207 S.aux_sym_3399) := by
    simp only [aux_sym_8472, aux_sym_9616, Nat.cast_add, sum_add_distrib]
  obtain ⟨p1, p2⟩ := hPa L _ e ζ S.aux_sym_1207 S.aux_sym_3399 G.π D.pos D.prim h_step_10992 fun β hβ =>
    have hn := (mem_filter.1 hβ).1
    have h := (h_step_20114 D.aux_sym_1380 β hn).2 hβ
    ⟨(aux_sym_5555 β).2.2 hβ, h.2, (h_step_54295 β hn h.1).2.1, (h_step_54295 β hn h.1).2.2.1, aux_sym_3657 β hβ⟩
  have ind : iSupIndep (aux_decl_365 S) := fun i => by
    refine Submodule.disjoint_def.2 ?_
    rintro _ ⟨y, -, rfl⟩ h
    have : (⨆ j, ⨆ (_ : j ≠ i), aux_decl_365 S j) ≤ LinearMap.ker (LinearMap.proj i) := iSup₂_le fun j hj => by
      rintro _ ⟨z, -, rfl⟩
      simp [Pi.single_eq_of_ne hj.symm]
    have h0 : y = 0 := by simpa using this h
    rw [h0, map_zero]
  obtain ⟨B, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := hB L _ _ e ζ G.T (aux_decl_365 S) G.σ x1 h_step_49344 ind aux_sym_1252
  have hB0 : 0 ≤ 4 * B := le_trans (sum_nonneg fun i _ => Nat.cast_nonneg _) aux_sym_5404
  have tr : ∀ i φ, G.aux_sym_6738 1 i φ → 0 < S.d i →
      submoduleSumDef e ζ G.T (aux_decl_365 S i) = submoduleSumDef e ζ (pull (S.X i) φ) ((S.X i).R 2 (S.aux_sym_5043 i)) ∧
      aux_sym_8472 e ζ G.T (aux_decl_365 S i) = aux_sym_8472 e ζ (pull (S.X i) φ) ((S.X i).R 2 (S.aux_sym_5043 i)) := fun i φ h hi => by
    have := (hX L _ _ e ζ _ G.T _ (LinearMap.single L S.K i) (hC L _ _ _ φ e ζ _ _ ((aux_sym_4183 1 i φ h).2.2 hi)).1
      fun v _ => (aux_sym_8663 i φ h v).symm).2.2
    simp only [LinearMap.ker_single, inf_bot_eq, show ∀ j, aux_sym_199 ζ (pull (S.X i) φ) ⊥ j = 0 by simp [aux_sym_199],
      zero_add] at this
    simp only [submoduleSumDef, aux_sym_8472, this, aux_decl_365, and_self]
  have aux_sym_4613 : ∀ i, G.σ i = i → submoduleSumDef e ζ G.T (aux_decl_365 S i) ≤ G.A e ζ := fun i hi => by
    have := single_le_sum (s := univ.filter fun i => G.σ i = i) (fun i _ => nn G.T (aux_decl_365 S i))
      (mem_filter.2 ⟨mem_univ i, hi⟩)
    have := nn (LinearMap.funLeft L L G.π.symm) (aux_sym_1882 L S.aux_sym_1207 S.aux_sym_3399)
    linarith
  have s0 : 0 ≤ ∑ i with G.σ i = i, submoduleSumDef e ζ G.T (aux_decl_365 S i) := sum_nonneg fun i _ => nn _ _
  have aux_sym_6544 := nn (LinearMap.funLeft L L G.π.symm) (aux_sym_1882 L S.aux_sym_1207 S.aux_sym_3399)
  refine ⟨?_, fun i φ h hi => (tr i φ h hi).1 ▸ aux_sym_4613 i h.1, fun i h hi => ?_, ?_⟩
  · have : ∑ i with G.σ i = i, aux_sym_8472 e ζ G.T (aux_decl_365 S i) ≤ 2000 * ∑ i with G.σ i = i, submoduleSumDef e ζ G.T (aux_decl_365 S i) := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rcases (D.aux_sym_1380.1 i).1.eq_or_lt with h | h
      · rw [aux_sym_9157 i h.symm]
        simp [aux_sym_8472, submoduleSumDef, show ∀ j, aux_sym_199 ζ G.T ⊥ j = 0 by simp [aux_sym_199]]
      · obtain ⟨φ, hφ⟩ := aux_sym_9236 1 i (mem_filter.1 hi).2
        rw [(tr i φ hφ h).1, (tr i φ hφ h).2]
        exact (hL L _ _ _ φ e ζ _ _ ((aux_sym_4183 1 i φ hφ).2.2 h)).1
    linarith
  · have h0 : 0 < S.d i := by omega
    by_cases hσ : G.σ i = i
    · obtain ⟨φ, hφ⟩ := aux_sym_9236 1 i hσ
      refine le_trans ?_ (aux_sym_4613 i hσ)
      rw [(tr i φ hφ h0).1]
      exact (hL L _ _ _ φ e ζ _ _ ((aux_sym_4183 1 i φ hφ).2.2 h0)).2 (fun h' => h (by rwa [h'] at hφ)) (by omega)
    · obtain ⟨φ, hφ⟩ := aux_sym_9236 0 i rfl
      have c2 := (hC L _ _ _ φ e ζ _ _ ((aux_sym_4183 0 i φ hφ).2.2 h0)).2.1
      have aux_sym_10146 : finrank L (aux_decl_365 S i) = finrank L ((S.X i).R 2 (S.aux_sym_5043 i)) :=
        (Submodule.equivMapOfInjective _ (Pi.single_injective i) _).finrank_eq.symm
      have aux_sym_10046 : (8 : ℝ) ≤ finrank L (aux_decl_365 S i) := by exact_mod_cast (by omega : 8 ≤ finrank L (aux_decl_365 S i))
      have := single_le_sum (s := univ.filter fun i => G.σ i ≠ i) (f := fun i => (finrank L (aux_decl_365 S i) : ℝ))
        (fun i _ => Nat.cast_nonneg _) (mem_filter.2 ⟨mem_univ i, hσ⟩)
      linarith
  · have : (G.aux_sym_864.card : ℝ) ≤ 8 * submoduleSumDef e ζ (LinearMap.funLeft L L G.π.symm) (aux_sym_1882 L S.aux_sym_1207 S.aux_sym_3399) := by
      unfold AuxNs120.aux_sym_864
      convert p2
    linarith

end aux_sym_5167.AuxNs6291.AuxNs3879
