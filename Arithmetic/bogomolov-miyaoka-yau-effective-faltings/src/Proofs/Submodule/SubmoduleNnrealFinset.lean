import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Valuation.ValuationRingHomAlgHomEq
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

theorem aux_lem_3685 : auxDef_11540 := by
  intro hE hT hF hR L Ω F _ _ _ _ _ _ t hb hg C b S M hm h_step_20114 _ N' e u ζ γ G r q c ht h_step_23599 hrep hq hc
  have hc0 : ∀ j, c j ≠ 0 := fun j h => hq.on.lin_indep_lem.ne_zero j (by rw [h, zero_smul])
  have aux_sym_2720 : Submodule.span Ω (Set.range fun j => c j • q j) = C.X.R 2 0 := by
    rw [← hq.span]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;> rintro _ ⟨j, rfl⟩
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · exact (Submodule.smul_mem_iff _ (hc0 j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨aux_sym_6589, hli, hs⟩ := hR L Ω F t hb hg C.X b S M hm h_step_20114 r _ aux_sym_2720 hq.on
  obtain ⟨f1, f2⟩ := hF L Ω F t hb hg C.X b S M hm
  have hn : ∀ j, ∃ n : ℕ, n < e ∧ aux_sym_6360 (b.1 (c j)) = n * aux_sym_6360 (b.1 u) := fun j => by
    obtain ⟨n, h⟩ := ht.int _ (hc j)
    obtain ⟨h1, h2⟩ := hq.size j
    rw [h] at h1 h2
    rw [← ht.size.2] at h2
    have h3 : (0 : ℝ) ≤ n := nonneg_of_mul_nonneg_left h1 ht.size.1
    have h4 : (n : ℝ) < e := lt_of_mul_lt_mul_right h2 ht.size.1.le
    lift n to ℕ using by exact_mod_cast h3
    exact ⟨n, by exact_mod_cast h4, by exact_mod_cast h⟩
  choose n aux_sym_8036 hn using hn
  have h_step_1233 : ∀ j, G.T (M.aux_sym_8801 C.X 2 (c j • q j)) = ζ ^ n j • M.aux_sym_8801 C.X 2 (c j • q j) := fun j => by
    have h1 := (hT L Ω t hb C.N N' b).2 e u ζ γ ht 1 (n j) (c j) (hc0 j) (hn j)
    rw [pow_one, one_mul] at h1
    rw [← f1 (aux_sym_369 C γ) G h_step_23599 (C.fix γ) _ (aux_sym_6589 j), ← f2 _ _ _ (aux_sym_6589 j) h1]
    congr 1
    change C.ρ γ _ = _
    rw [smul_smul, div_mul_cancel₀ _ (hc0 j), Algebra.smul_def, map_mul, C.aux_sym_1933, hq.inv, Algebra.smul_def]
  obtain ⟨a1, a2⟩ := ((hE L _ e ζ _ _ hrep).2.2 _ _ n hli
    (fun j => hs ▸ Submodule.subset_span ⟨j, rfl⟩) h_step_1233).2 hs
  have he : (e : ℝ) ≠ 0 := by exact_mod_cast ht.pos.ne'
  refine ⟨?_, ?_⟩
  · rw [AuxNs120.A, a1, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.mod_eq_of_lt (aux_sym_8036 j), hn, ← ht.size.2]
    field_simp
  · rw [a2]
    congr 2
    ext j
    simp [Nat.mod_eq_of_lt (aux_sym_8036 j), hn j, ht.size.1.ne']

end aux_sym_5167.AuxNs6291.AuxNs3879
