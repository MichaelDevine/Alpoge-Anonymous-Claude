import Proofs.WittSubspace.FixedDegreeDefsCoreArithmetic724

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Matrix
open Arithmetic2.AllDegreesForm (finrankLogDef_14 WittSubspaceNs136)
open AbcStatement (ht)

namespace WittSubspaceNs998

variable {F : Type} [Field F] [NumberField F]

theorem fin_place_ideal_le_lem (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one (K := F) (v := FinitePlace.maximalIdeal w) x

theorem sum_le_of_fin_place_lem_14 (w : FinitePlace F) {α : Type} (s : Finset α) (f : α → F)
    (hf : ∀ a ∈ s, w (f a) ≤ 1) : w (∑ a ∈ s, f a) ≤ 1 :=
  Finset.sum_induction f (fun x => w x ≤ 1)
    (fun x y hx hy => (FinitePlace.add_le w x y).trans (max_le hx hy)) (by simp) hf

theorem artin_galois_le_of_inf_place_lem_2 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem finrank_exp_le_lem_14 (x : 𝓞 F) : house (x : F) ≤ Real.exp (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x) := by
  rw [Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

end WittSubspaceNs998

theorem witt_subspace_eq_lem_1814 : WittSubspaceNs998 := by
  intro hB F ι _ _ _ _ s V Φ S hS C hC k
  obtain ⟨m, y, hm, -, hy⟩ := hB F (ι × Fin s) Finset.univ (fun p => V p.1 p.2)
  have hm' : (m : F) ≠ 0 := by exact_mod_cast hm
  have hsum : ∑ p ∈ (Finset.univ : Finset (ι × Fin s)), ht (V p.1 p.2) =
      ∑ l, ∑ a, ht (V l a) := Fintype.sum_prod_type _
  have hmul : ∀ i, V *ᵥ Pi.single i (m : F) = fun l => (y (l, i) : F) := by
    intro i
    ext l
    rw [(hy (l, i) (Finset.mem_univ _)).1, mulVec_single]
    simp [mul_comm]
  have hint : ∀ i, Pi.single i (m : F) ∈ coreArithmeticDef_724 V Φ := by
    intro i w l
    rw [← mulVec_mulVec, hmul i]
    simp only [mulVec, dotProduct]
    refine WittSubspaceNs998.sum_le_of_fin_place_lem_14 w _ _ (fun j _ => ?_)
    rw [map_mul]
    calc w (Φ w l j) * w (y (j, i) : F) ≤ 1 * 1 :=
          mul_le_mul ((hS.2 w).2.1 l j) (WittSubspaceNs998.fin_place_ideal_le_lem w _)
            (apply_nonneg _ _) zero_le_one
      _ = 1 := one_mul 1
  have hsize : ∀ i, infPlaceFinPlaceMatrixDef V (Pi.single i (m : F)) ≤
      Real.exp (∑ l, ∑ a, ht (V l a) + 2 * finrankLogDef_14 F) := by
    intro i
    rw [infPlaceFinPlaceMatrixDef, hmul i]
    refine Real.iSup_le (fun w => Real.iSup_le (fun l => ?_) (Real.exp_pos _).le) (Real.exp_pos _).le
    refine (WittSubspaceNs998.artin_galois_le_of_inf_place_lem_2 w _).trans
      ((WittSubspaceNs998.finrank_exp_le_lem_14 _).trans (Real.exp_le_exp.2 ?_))
    have h := (hy (l, i) (Finset.mem_univ _)).2
    rwa [hsum] at h
  obtain ⟨i, hi⟩ : ∃ i, Pi.single i (m : F) ∉
      Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) := by
    classical
    by_contra coeff_ne_zero_of_val_lem
    have h : ∀ i, Pi.single i (m : F) ∈
        Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) :=
      fun i => by_contra fun hi => coeff_ne_zero_of_val_lem ⟨i, hi⟩
    set W := Submodule.span F ((fun k' i => C i k') '' {k' | k' < k})
    have htop : W = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun F (Fin s)).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have e : Pi.basisFun F (Fin s) j = (m : F)⁻¹ • Pi.single j (m : F) := by
        ext l
        by_cases hl : l = j <;> simp [hl, hm']
      rw [e]
      exact W.smul_mem _ (h j)
    have hle : finrank F W ≤ k := by
      have h1 := finrank_span_finset_le_card (R := F)
        ((Finset.Iio k).image (fun k' (i : Fin s) => C i k'))
      have h2 : (((Finset.Iio k).image (fun k' (i : Fin s) => C i k') : Finset (Fin s → F)) :
          Set (Fin s → F)) = (fun k' i => C i k') '' {k' | k' < k} := by
        rw [Finset.coe_image, Finset.coe_Iio]
        rfl
      rw [h2] at h1
      exact h1.trans (Finset.card_image_le.trans (Fin.card_Iio k).le)
    rw [htop, finrank_top, Module.finrank_fin_fun] at hle
    exact absurd k.isLt (not_lt.2 hle)
  exact ((hC.2 k).2 _ (hint i) hi).trans (hsize i)

end Arithmetic2.FixedDegree
