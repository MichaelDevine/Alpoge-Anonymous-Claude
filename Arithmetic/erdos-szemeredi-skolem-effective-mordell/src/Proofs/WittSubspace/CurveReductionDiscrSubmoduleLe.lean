module
public import Proofs.WittSubspace.CurveReductionInfPlaceDiscrPart2
public import Proofs.MatrixLinear.CurveReductionLinIndepSubmodulePart2
import all Proofs.MatrixLinear.CurveReductionLinIndepSubmodulePart2

@[expose] public section

noncomputable section

open NumberField Module AbcStatement
open Arithmetic2.V.EffectiveForm

namespace Arithmetic2.CurveReduction

theorem discr_submodule_le_of_finrank_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b d n N : ℕ} {F K : Type} [Field F]
    [NumberField F] [Field K] [Algebra F K] (hd : finrank ℚ F = d) (hdb : d ≤ G^[i] b) {f : Fin n → K}
    {Λ : Submodule (𝓞 F) K} (h_mem_hyp_3854 : ∀ a, f a ∈ Λ) (hN : 0 < N)
    (hΛ : ∀ s ∈ Λ, ∃ c : Fin n → 𝓞 F, (N : F) • s = ∑ a, (c a : F) • f a) :
    ∃ P : Fin ((d + 1) * n) → Fin n → F,
      (∀ j a, ht (P j a) ≤ (G^[i + 10] b : ℕ) * (1 + Real.log N + Real.log |(discr F : ℝ)|)) ∧
      Submodule.span (𝓞 F) (Set.range fun j => ∑ a, P j a • f a) = Λ ∧
      Submodule.span F (Set.range fun j => ∑ a, P j a • f a) = Submodule.span F (Set.range f) := by
  set C₀ : ℝ := ((G^[i + 8] b : ℕ) : ℝ)
  have hC₀ : 0 ≤ C₀ := Nat.cast_nonneg _
  have hC : C₀ + 2 ≤ ((G^[i + 10] b : ℕ) : ℝ) := by
    have h2 : G^[i + 8] b + 1 + 1 ≤ G^[i + 8 + 1 + 1] b := hG.combinatorics_graph_le_lem_26 (hG.combinatorics_graph_le_lem_26 le_rfl)
    have h3 : ((G^[i + 8] b + 1 + 1 : ℕ) : ℝ) ≤ ((G^[i + 10] b : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    linarith
  have h_le_hyp_7622 : finrank ℚ F ≤ G^[i] b := hd ▸ hdb
  have h_step_hyp_47996 : ∀ c : F, ∃ z : 𝓞 F, ∀ v : InfinitePlace F,
      v (c - z) ≤ Real.exp (C₀ * (1 + Real.log |(discr F : ℝ)|)) :=
    fun c => inf_place_discr_le_of_finrank_lem_2 hG h_le_hyp_7622 c
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ (x : 𝓞 F) (y : K), x • y = (x : F) • y := fun x y => (algebraMap_smul F x y).symm
  have val_fld_4070 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  choose B hB using h_step_hyp_47996
  let φ : (Fin n → 𝓞 F) →ₗ[𝓞 F] K := Fintype.linearCombination (𝓞 F) fun a => (N : F)⁻¹ • f a
  have hφ : ∀ c, φ c = ∑ a, ((c a : F) / N) • f a := by
    intro c
    simp [φ, Fintype.linearCombination_apply, polynomial_rings_eq_of_mvpoly_poly_lem_560, smul_smul, div_eq_mul_inv]
  have hrank : finrank ℤ (Fin n → 𝓞 F) ≤ d * n := by
    rw [Module.finrank_pi_fintype]
    simp [RingOfIntegers.rank, hd, mul_comm]
  obtain ⟨u, hu⟩ := lin_indep_submodule_eq_of_finrank_lem ((Λ.comap φ).restrictScalars ℤ) hrank
  have h_step_hyp_33580 : ∀ j, φ (u j) ∈ Λ := fun j =>
    (hu ▸ Submodule.subset_span ⟨j, rfl⟩ : u j ∈ (Λ.comap φ).restrictScalars ℤ)
  let Q : Fin n ⊕ Fin (d * n) → Fin n → F := Sum.elim (fun i a => if i = a then 1 else 0)
    fun j a => (u j a : F) / N - (B ((u j a : F) / N) : F)
  let e : Fin ((d + 1) * n) ≃ Fin n ⊕ Fin (d * n) := (finCongr (by ring)).trans finSumFinEquiv.symm
  have h_step_hyp_9322 : ∀ i, ∑ a, Q (Sum.inl i) a • f a = f i := by simp [Q, ite_smul]
  have h_le_hyp_5894 : ∀ j, ∑ a, Q (Sum.inr j) a • f a = φ (u j) - ∑ a, B ((u j a : F) / N) • f a := by
    intro j
    rw [hφ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, ← sub_smul]
    rfl
  have hrange : (Set.range fun i => ∑ a, Q (e i) a • f a) = Set.range fun x => ∑ a, Q x a • f a :=
    EquivLike.range_comp (fun x => ∑ a, Q x a • f a) e
  refine ⟨fun j => Q (e j), fun i a => ?_, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (by linarith))
    show ht (Q (e i) a) ≤ _
    generalize e i = y
    rcases y with i | j
    · simp only [Q, Sum.elim_inl]
      have : 0 ≤ (C₀ + 2) * (1 + Real.log N + Real.log |(discr F : ℝ)|) := by
        apply mul_nonneg <;> linarith
      split_ifs <;> simpa
    · simp only [Q, Sum.elim_inr]
      set x := (u j a : F) / N
      set E := Real.exp (C₀ * (1 + Real.log |(discr F : ℝ)|))
      have hE : 1 ≤ E := Real.one_le_exp (by positivity)
      have hα : ((u j a - (N : 𝓞 F) * B x : 𝓞 F) : F) = N * (x - B x) := by
        have hx : (N : F) * x = u j a := by simp only [x]; field_simp
        push_cast
        rw [mul_sub, hx]
      have h1 := log_le_of_inf_place_lem_14 (u j a - (N : 𝓞 F) * B x) (c := N * E)
        (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN) hE) fun v => by
          rw [hα, map_mul, InfinitePlace.map_natCast]
          exact mul_le_mul_of_nonneg_left (hB x v) (Nat.cast_nonneg N)
      have h2 := log_height_le_lem_150 ((u j a - (N : 𝓞 F) * B x : 𝓞 F) : F) (N : F)
      rw [hα, mul_div_cancel_left₀ _ val_fld_4070] at h2
      rw [hα] at h1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at h1
      have h3 := log_le_lem_392 (F := F) N
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C₀) hL]
  · rw [hrange]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i | j, rfl⟩
      · simpa [h_step_hyp_9322] using h_mem_hyp_3854 i
      · show ∑ a, Q (Sum.inr j) a • f a ∈ Λ
        rw [h_le_hyp_5894]
        exact Λ.sub_mem (h_step_hyp_33580 j) (Λ.sum_mem fun a _ => Λ.smul_mem _ (h_mem_hyp_3854 a))
    · intro s hs
      obtain ⟨c, hc⟩ := hΛ s hs
      have hs' : φ c = s := by
        rw [hφ]
        simp_rw [div_eq_mul_inv, mul_comm _ (N : F)⁻¹, ← smul_smul, ← Finset.smul_sum, ← hc, smul_smul,
          inv_mul_cancel₀ val_fld_4070, one_smul]
      set S := Submodule.span (𝓞 F) (Set.range fun x => ∑ a, Q x a • f a)
      have hf : ∀ a, f a ∈ S := fun a => Submodule.subset_span ⟨Sum.inl a, h_step_hyp_9322 a⟩
      have hle : (Λ.comap φ).restrictScalars ℤ ≤ (S.comap φ).restrictScalars ℤ := by
        rw [← hu, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        have h := S.add_mem (Submodule.subset_span ⟨Sum.inr j, rfl⟩ : ∑ a, Q (Sum.inr j) a • f a ∈ S)
          (S.sum_mem (t := Finset.univ) fun a _ => S.smul_mem (B ((u j a : F) / N)) (hf a))
        simp only [h_le_hyp_5894, polynomial_rings_eq_of_mvpoly_poly_lem_560, sub_add_cancel] at h
        exact h
      rw [← hs']
      exact hle (show φ c ∈ Λ from hs' ▸ hs)
  · rw [hrange]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span ⟨Sum.inl a, h_step_hyp_9322 a⟩


end Arithmetic2.CurveReduction
