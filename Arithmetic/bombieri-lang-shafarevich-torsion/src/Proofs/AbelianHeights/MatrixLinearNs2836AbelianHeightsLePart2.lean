module
public import Proofs.MatrixLinear.MatrixLinearNs2836MatrixLinearNe
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MvPolynomial Arithmetic2.V.EffectiveForm NumberField Height Module Fintype Matrix

namespace AbelianHeightsNs126

private lemma abelian_heights_le_lem_666 {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (n : ℤ) :
    v (n : K) ≤ n.natAbs := by
  obtain ⟨a, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simpa using v.apply_nat_le_self a

private lemma abelian_heights_le_of_mvpoly_poly_lem_12 {K : Type*} [Field K] [CharZero K] [AdmissibleAbsValues K]
    {ι ι' : Type*} [Finite ι'] [Nonempty ι'] {e : ℕ} (p : ι' → MvPolynomial ι ℤ)
    (hp : ∀ j, ∑ s ∈ (p j).support, ((p j).coeff s).natAbs ≤ 2 ^ e) :
    mulHeightBound (fun j ↦ map (Int.castRingHom K) (p j)) ≤ (2 ^ e : ℝ) ^ totalWeight K := by
  have hsupp (j : ι') : (map (Int.castRingHom K) (p j)).support = (p j).support :=
    support_map_of_injective _ Int.cast_injective
  have hnon (v : AdmissibleAbsValues.nonarchAbsVal (K := K)) :
      ⨆ j, max (⨆ s : (map (Int.castRingHom K) (p j)).support,
        v.val ((map (Int.castRingHom K) (p j)).coeff s)) 1 = 1 := by
    refine (iSup_congr fun j ↦ max_eq_right <| Real.iSup_le (fun s ↦ ?_) zero_le_one).trans
      ciSup_const
    simpa [coeff_map] using (AdmissibleAbsValues.isNonarchimedean _ v.prop).apply_intCast_le_one
      (by simp) v.val.map_one v.val.map_neg (n := (p j).coeff s)
  rw [mulHeightBound_eq, finprod_congr hnon, finprod_one, mul_one]
  calc _ ≤ (AdmissibleAbsValues.archAbsVal.map fun _ ↦ (2 ^ e : ℝ)).prod := by
        refine Multiset.prod_map_le_prod_map₀ _ _
          (fun v _ ↦ Real.iSup_nonneg fun _ ↦ Finsupp.sum_nonneg fun _ _ ↦ by positivity)
          fun v _ ↦ Real.iSup_le (fun j ↦ ?_) (by positivity)
        change ∑ s ∈ (map (Int.castRingHom K) (p j)).support,
          v ((map (Int.castRingHom K) (p j)).coeff s) ≤ _
        rw [hsupp]
        calc _ ≤ ∑ s ∈ (p j).support, (((p j).coeff s).natAbs : ℝ) :=
              Finset.sum_le_sum fun s _ ↦ by simpa [coeff_map] using abelian_heights_le_lem_666 v _
          _ ≤ 2 ^ e := by exact_mod_cast hp j
    _ = _ := by simp [totalWeight]

theorem mvpoly_poly_sum_ne_zero_lem_4 {g n : ℕ} {E F : Type} [Fintype E] [Field F] (H : E → Fin g → F)
    (h_mem_hyp_2074 : Submodule.span F (Set.range H) = ⊤) {Ψ : MvPolynomial (Fin n × Fin g) F} (hΨ : Ψ ≠ 0) :
    (aeval (fun q => ∑ e, C (H e q.2) * X (q.1, e)) Ψ : MvPolynomial (Fin n × E) F) ≠ 0 := by
  have hS (j : Fin g) : ∃ c : E → F, ∑ e, c e • H e = Pi.single j 1 :=
    (Submodule.mem_span_range_iff_exists_fun F).1 (h_mem_hyp_2074 ▸ Submodule.mem_top)
  choose S hS using hS
  have h_sum_hyp_218 (i j : Fin g) : ∑ e, H e i * S j e = if i = j then 1 else 0 := by
    have := congrFun (hS j) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _
  have key : (fun q : Fin n × Fin g => aeval (fun p : Fin n × E => ∑ j, C (S j p.2) * X (p.1, j))
      (∑ e, C (H e q.2) * X (q.1, e) : MvPolynomial (Fin n × E) F)) = X := by
    funext q
    rw [map_sum]
    simp only [map_mul, aeval_C, aeval_X, algebraMap_eq]
    calc _ = ∑ j, C (∑ e, H e q.2 * S j e) * X (q.1, j) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [C_mul]
          ring
      _ = X q := by
          simp only [h_sum_hyp_218]
          rw [Finset.sum_eq_single q.2 (fun j _ hj => by rw [if_neg (Ne.symm hj), map_zero, zero_mul]) (by simp),
            if_pos rfl, map_one, one_mul]
  intro h0
  apply hΨ
  have := congrArg (aeval (fun p : Fin n × E => ∑ j, C (S j p.2) * X (p.1, j))) h0
  rw [map_zero, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, key, aeval_X_left_apply] at this
  exact this

theorem log_le_lem_1616 {G G' : ℕ → ℕ} (h : Lift G G') (s d : ℕ) :
    Real.log (2 ^ (G s * d)) ≤ G' s * d := by
  rw [Real.log_pow]
  have diff_on_diff_exists_lem_8 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]
  have h_le_hyp_6126 : (G s : ℝ) ≤ G' s := by exact_mod_cast h.le (i := 1) (by simp) (by norm_num)
  push_cast
  calc (G s : ℝ) * d * Real.log 2 ≤ (G s * d) * 1 := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)
    _ ≤ G' s * d := by rw [mul_one]; exact mul_le_mul_of_nonneg_right h_le_hyp_6126 (by positivity)

end AbelianHeightsNs126

open AbelianHeightsNs126 in
public theorem abelian_heights_eq_lem_1924 : AbelianHeightsNs126 := by
  intro G G' hG hCF s g k E τ F _ _ _ _ _ _ H B col A hcard hsym hind h_mem_hyp_2074 N hrank hpos
  obtain ⟨hk, Ψ, hΨ, hhom, hQ⟩ := hCF s g k E τ F H B col hcard hsym hind h_mem_hyp_2074 hrank
  set P : MvPolynomial (Fin (4 * g ^ 4) × E) F := aeval (fun q => ∑ e, C (H e q.2) * X (q.1, e)) Ψ
  have hP0 : P ≠ 0 := mvpoly_poly_sum_ne_zero_lem_4 H h_mem_hyp_2074 hΨ
  have hA : A ≤ coeffHeight P := hpos Ψ hΨ hhom
  set π := IsSubmoduleMatrixDetExistsPred2 N col
  have hπ : π ≠ 0 := hrank.1
  set c : P.support → F := fun m => P.coeff m
  obtain ⟨m₀, hm₀⟩ := ne_zero_iff.1 hP0
  have hc : c ≠ 0 := Function.ne_iff.2 ⟨⟨m₀, mem_support_iff.2 hm₀⟩, hm₀⟩
  obtain ⟨I₀, hI₀⟩ := Function.ne_iff.1 hπ
  choose Q h_eq_hyp_6266 hQb h_step_hyp_59266 using hQ
  have hvol : combinatorics_graph_le_lem_16 B H ≠ 0 := by
    intro h0
    have h1 := h_step_hyp_59266 I₀ I₀ m₀
    have hz : aeval (0 : (τ → E × E) → F) (Q I₀ I₀ m₀) = 0 := by
      rw [show (0 : (τ → E × E) → F) = fun _ => 0 from rfl, aeval_zero', constantCoeff_eq,
        (h_eq_hyp_6266 I₀ I₀ m₀).coeff_eq_zero (by simp; omega), map_zero]
    rw [h0, hz] at h1
    exact mul_ne_zero (mul_ne_zero hI₀ hI₀) hm₀ h1
  refine ⟨hvol, ?_⟩
  have h_ne_zero_hyp_1086 : (fun a : (Fin k → E) × (Fin k → E) => π a.1 * π a.2) ≠ 0 :=
    Function.ne_iff.2 ⟨(I₀, I₀), mul_ne_zero hI₀ hI₀⟩
  have hw : logHeight (fun j : ((Fin k → E) × (Fin k → E)) × P.support => π j.1.1 * π j.1.2 * c j.2) =
      2 * logHeight π + logHeight c := by
    rw [logHeight_fun_mul_eq h_ne_zero_hyp_1086 hc, logHeight_fun_mul_eq hπ hπ, two_mul]
  set q : ((Fin k → E) × (Fin k → E)) × P.support → MvPolynomial (τ → E × E) F :=
    fun j => map (Int.castRingHom F) (Q j.1.1 j.1.2 j.2) with h_step_hyp_4582
  have h_le_hyp_5456 : ∀ j, (q j).IsHomogeneous k := fun j => (h_eq_hyp_6266 _ _ _).map _
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := logHeight_eval_le h_le_hyp_5456 (combinatorics_graph_le_lem_16 B H)
  have h_eq_hyp_9176 : (fun j => (q j).eval (combinatorics_graph_le_lem_16 B H)) =
      fun j : ((Fin k → E) × (Fin k → E)) × P.support => π j.1.1 * π j.1.2 * c j.2 := by
    funext j
    rw [show π j.1.1 * π j.1.2 * c j.2 = aeval (combinatorics_graph_le_lem_16 B H) (Q j.1.1 j.1.2 j.2) from h_step_hyp_59266 _ _ _]
    rw [h_step_hyp_4582, eval_map, aeval_def, algebraMap_int_eq]
  rw [h_eq_hyp_9176, hw] at matrix_linear_eq_of_mvpoly_poly_lem_12
  have : Nonempty (((Fin k → E) × (Fin k → E)) × P.support) := ⟨((I₀, I₀), ⟨m₀, mem_support_iff.2 hm₀⟩)⟩
  have hB := abelian_heights_le_of_mvpoly_poly_lem_12 (K := F) (fun j : ((Fin k → E) × (Fin k → E)) × P.support => Q j.1.1 j.1.2 j.2)
    fun j => (hQb _ _ _).2
  have hbound : Real.log (max (mulHeightBound q) 1) ≤ G' s * finrank ℚ F := by
    rw [← totalWeight_eq_finrank F]
    refine (Real.log_le_log (by positivity) (max_le ?_ (one_le_pow₀ one_le_two))).trans
      (log_le_lem_1616 hG s (totalWeight F))
    simpa [← pow_mul] using hB
  have h_step_hyp_61688 : A ≤ logHeight c := hA
  linarith
