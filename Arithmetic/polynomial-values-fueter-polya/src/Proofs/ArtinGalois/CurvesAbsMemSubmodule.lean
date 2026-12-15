module
public import Proofs.ArtinGalois.CurvesDefsSubmoduleCoeffWitt
import Proofs.WittSubspace.CorollariesFinrankLt70
import Proofs.MatrixLinear.ArtinGaloisAlgebraNs2LogCardSum
import Proofs.ArtinGalois.ArtinGaloisAlgebraNs2AlgebraNatDegEq

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128
open Corollaries.Curves.ArtinGaloisAlgebraNs2

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

set_option maxHeartbeats 1600000 in
private theorem abs_mem_of_submodule_matrix_lem {P : F[X][X]} {t y : K} {e g : ℕ} {H : ℝ} {ι : Type} [Fintype ι]
    {f : ι → K} (hM : IsModel P t y) (h_step_hyp_1450 : P.Monic) (h_tot_deg_le_hyp_60 : DegreeLe P g)
    (h_step_hyp_35220 : height_2 P ≤ H) (hι : Fintype.card ι ≤ g)
    (hw : IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e))
    (hinf : ∀ x : K, IsIntegral (Algebra.adjoin F {t⁻¹}) x → ∃ (q : F[X]) (c : ℕ → F[X]),
      q.eval 0 ≠ 0 ∧
      aeval t⁻¹ q * x = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j)
    (hf : ∀ i, IsIntegral (Algebra.adjoin F {t}) (f i) ∧ CoreArithmeticNs42 F t y g H (f i))
    (h_mem_hyp_2074 : ∀ x : K, IsIntegral (Algebra.adjoin F {t}) x → ∃ (A : F[X][X]) (c : ι → F),
      x = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y + ∑ i, algebraMap F K (c i) * f i)
    (d : ℕ) :
    ∃ s : Finset K, s.card ≤ g * (d + (g * g + (g + 1) ^ 2) + 1) + g ∧
      (∀ b ∈ s, b ∈ IsSubmoduleCoeffWittLtPred F t d ∧
        CoreArithmeticNs42 F t y (d + g * g + 2 * (g * g + (g + 1) ^ 2) + 1 + g)
          ((g * (d + (g * g + (g + 1) ^ 2) + 1) + g : ℕ) *
            (4 * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) +
              (g * (d + (g * g + (g + 1) ^ 2) + 1) + g).factorial *
                ((g * (d + (g * g + (g + 1) ^ 2) + 1) + g : ℕ) *
                  (4 * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2)) + 1) + 1) *
            (1 + H)) b) ∧
      ∀ x ∈ IsSubmoduleCoeffWittLtPred F t d, x ∈ Submodule.span F (s : Set K) := by
  classical
  set IsCoreArithmeticExistsPred84 := g * g + (g + 1) ^ 2 with hDN
  set CoreArithmeticNs1070 := g * (d + IsCoreArithmeticExistsPred84 + 1) + g with h_le_hyp_4398
  set C0 : ℝ := 4 * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) with val_fld_5594
  have hH : 0 ≤ H := le_trans (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => log_height_le_lem_88 _) h_step_hyp_35220
  set n := P.natDegree with hn
  have core_arithmetic_le_lem_1142 : 0 < n := hM.natDegree_pos
  have hng : n ≤ g := h_tot_deg_le_hyp_60.1
  have h_step_hyp_38010 : P.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y = 0 := hM.root
  have h_le_hyp_11368 : (1 : ℝ) ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) := one_le_pow₀ (by linarith)
  have h_le_hyp_4462 : ((g : ℝ) + 2) ^ (g + 1) ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) :=
    pow_le_pow_right₀ (by linarith) (by nlinarith)
  have h_le_hyp_5596 : 0 ≤ C0 := by positivity
  choose A B hB0 h_mem_hyp_2284 h_step_hyp_20692 h_step_hyp_50856 h_step_hyp_24202 hAB using fun i => (hf i).2
  choose Q R h_step_hyp_10536 h_le_hyp_3060 h_deg_hyp_20 h_le_hyp_12994 using fun i => mvpoly_poly_submodule_exists_lem_10 h_step_hyp_1450 h_tot_deg_le_hyp_60 h_step_hyp_35220 (h_mem_hyp_2284 i) (h_step_hyp_50856 i) hH hH
  set MatrixLinearNs2072 : F[X] := ∏ i, B i with hBc
  have h_le_hyp_12690 : MatrixLinearNs2072 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hB0 i
  obtain ⟨h_step_hyp_23592, h_step_hyp_54834⟩ := sum_prod_mem_of_prime_lem Finset.univ B hH h_step_hyp_20692 h_step_hyp_24202
  have h_nat_deg_le_hyp_106 : MatrixLinearNs2072.natDegree ≤ g * g := h_step_hyp_23592.trans (Nat.mul_le_mul_right _ hι)
  have h_step_hyp_29068 : ∀ m, ht (MatrixLinearNs2072.coeff m) ≤ C0 * (1 + H) := by
    intro m
    refine (h_step_hyp_54834 m).trans ?_
    have : ((g : ℝ) + 2) ^ (Finset.univ.card + 1) ≤ ((g : ℝ) + 2) ^ (g + 1) :=
      pow_le_pow_right₀ (by linarith) (by simpa using Nat.succ_le_succ hι)
    have h4 : (1 : ℝ) ≤ 4 * ((g : ℝ) + 2) ^ 2 := by
      have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      nlinarith
    calc _ ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (H + 1) :=
          mul_le_mul_of_nonneg_right (this.trans h_le_hyp_4462) (by linarith)
      _ = 1 * (((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (1 + H)) := by ring
      _ ≤ 4 * ((g : ℝ) + 2) ^ 2 * (((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (1 + H)) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by rw [val_fld_5594]; ring
  set IsCoreArithmeticPropPred2 : ι → F[X] := fun i => ∏ k ∈ Finset.univ.erase i, B k with h_step_hyp_1302
  have hsplit : ∀ i, MatrixLinearNs2072 = B i * IsCoreArithmeticPropPred2 i := fun i =>
    (Finset.mul_prod_erase Finset.univ B (Finset.mem_univ i)).symm
  set h_step_hyp_18704 : ι → Fin n → F[X] := fun i j => IsCoreArithmeticPropPred2 i * (R i).coeff j with h_step_hyp_41092
  have hBf : ∀ i, aeval t MatrixLinearNs2072 * f i = ∑ j : Fin n, aeval t (h_step_hyp_18704 i j) * y ^ (j : ℕ) := by
    intro i
    have hr : (A i).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y =
        (R i).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      rw [h_step_hyp_10536 i, eval₂_add, eval₂_mul, h_step_hyp_38010, zero_mul, zero_add]
    rw [hsplit i, map_mul, mul_comm (aeval t (B i)), mul_assoc, hAB i, hr,
      eval₂_eq_sum core_arithmetic_le_lem_1142 (h_le_hyp_3060 i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [h_step_hyp_41092, map_mul]
    ring
  have h_nat_deg_le_hyp_108 : ∀ i j, (h_step_hyp_18704 i j).natDegree ≤ IsCoreArithmeticExistsPred84 := by
    intro i j
    obtain ⟨hd, -⟩ := sum_prod_mem_of_prime_lem (Finset.univ.erase i) B hH h_step_hyp_20692 h_step_hyp_24202
    have hc : (Finset.univ.erase i).card ≤ g :=
      (Finset.card_le_univ _).trans hι
    calc _ ≤ (IsCoreArithmeticPropPred2 i).natDegree + ((R i).coeff j).natDegree := natDegree_mul_le
      _ ≤ g * g + (g + 1) ^ 2 := add_le_add (hd.trans (Nat.mul_le_mul_right _ hc)) (h_deg_hyp_20 i j)
  have h_step_hyp_2820 : ∀ i j m, ht ((h_step_hyp_18704 i j).coeff m) ≤ C0 * (1 + H) := by
    intro i j m
    obtain ⟨hd, hh⟩ := sum_prod_mem_of_prime_lem (Finset.univ.erase i) B hH h_step_hyp_20692 h_step_hyp_24202
    have hc : (Finset.univ.erase i).card ≤ g :=
      (Finset.card_le_univ _).trans hι
    have h_step_hyp_34134 : ∀ k, ht ((IsCoreArithmeticPropPred2 i).coeff k) ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (1 + H) := by
      intro k
      refine (hh k).trans ?_
      have : ((g : ℝ) + 2) ^ ((Finset.univ.erase i).card + 1) ≤ ((g : ℝ) + 2) ^ (g + 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      calc _ ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (H + 1) :=
            mul_le_mul_of_nonneg_right (this.trans h_le_hyp_4462) (by linarith)
        _ = _ := by ring
    have h1 := coeff_le_of_nat_deg_lem_18 (D := g * g) (hd.trans (Nat.mul_le_mul_right _ hc)) h_step_hyp_34134
      (fun k => h_le_hyp_12994 i j k) (by positivity) m
    refine h1.trans ?_
    have hgg : ((g * g : ℕ) : ℝ) + 1 ≤ ((g : ℝ) + 2) ^ 2 := by push_cast; nlinarith
    set Y := ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2)
    have hS : Y * (1 + H) + Y * (1 + H + H) + 1 ≤ 4 * Y * (1 + H) := by nlinarith
    calc _ ≤ ((g : ℝ) + 2) ^ 2 * (4 * Y * (1 + H)) :=
          mul_le_mul hgg hS (by positivity) (by positivity)
      _ = _ := by rw [val_fld_5594]; ring
  set CombinatoricsGraphNs884 := d + IsCoreArithmeticExistsPred84 with h_eq_hyp_8248
  let E : ((Fin n × Fin (CombinatoricsGraphNs884 + 1)) ⊕ ι) → K := Sum.elim (fun p => t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ)) f
  let CombinatoricsGraphNs820 : (((Fin n × Fin (CombinatoricsGraphNs884 + 1)) ⊕ ι) → F) → Fin n → F[X] := fun v j =>
    (∑ p : Fin n × Fin (CombinatoricsGraphNs884 + 1),
      if p.1 = j then C (v (Sum.inl p)) * (MatrixLinearNs2072 * X ^ (p.2 : ℕ)) else 0) +
      ∑ i, C (v (Sum.inr i)) * h_step_hyp_18704 i j
  let entry : Fin n → ℕ → ((Fin n × Fin (CombinatoricsGraphNs884 + 1)) ⊕ ι) → F := fun j m => Sum.elim
    (fun p => if p.1 = j then (MatrixLinearNs2072 * X ^ (p.2 : ℕ)).coeff m else 0) (fun i => (h_step_hyp_18704 i j).coeff m)
  have hcoeff : ∀ v j m, (CombinatoricsGraphNs820 v j).coeff m = ∑ c, entry j m c * v c := by
    intro v j m
    simp only [CombinatoricsGraphNs820, entry, coeff_add, finsetSum_coeff, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => ?_)
      (Finset.sum_congr rfl fun i _ => ?_)
    · split_ifs
      · rw [coeff_C_mul, mul_comm]
      · simp
    · rw [coeff_C_mul, mul_comm]
  have h_step_hyp_5058 : ∀ i, aeval t MatrixLinearNs2072 * f i = ∑ j : Fin n, aeval t (h_step_hyp_18704 i j) * y ^ (j : ℕ) := hBf
  have hident : ∀ v : ((Fin n × Fin (CombinatoricsGraphNs884 + 1)) ⊕ ι) → F, aeval t MatrixLinearNs2072 * ∑ c, v c • E c =
      ∑ j : Fin n, aeval t (CombinatoricsGraphNs820 v j) * y ^ (j : ℕ) := by
    intro v
    have h1 : ∑ j : Fin n, ∑ p : Fin n × Fin (CombinatoricsGraphNs884 + 1),
        aeval t (if p.1 = j then C (v (Sum.inl p)) * (MatrixLinearNs2072 * X ^ (p.2 : ℕ)) else 0) * y ^ (j : ℕ) =
        ∑ p : Fin n × Fin (CombinatoricsGraphNs884 + 1), aeval t MatrixLinearNs2072 * (v (Sum.inl p) • E (Sum.inl p)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p.1 (fun j _ hj => by
        rw [ite_eq_right (fun h => hj h.symm), map_zero,
        zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def, E,
        Sum.elim_inl]
      ring
    have h2 : ∑ j : Fin n, ∑ i, aeval t (C (v (Sum.inr i)) * h_step_hyp_18704 i j) * y ^ (j : ℕ) =
        ∑ i, aeval t MatrixLinearNs2072 * (v (Sum.inr i) • E (Sum.inr i)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [E, Sum.elim_inr]
      rw [Algebra.smul_def, mul_left_comm, h_step_hyp_5058 i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, aeval_C]
      ring
    rw [Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum, ← h1, ← h2,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [CombinatoricsGraphNs820, map_add, add_mul, map_sum, Finset.sum_mul]
  set h_step_hyp_62826 := CombinatoricsGraphNs884 + g * g + IsCoreArithmeticExistsPred84 + 1 with h_ideal_hyp_4
  have h_step_hyp_58798 : ∀ v j, (CombinatoricsGraphNs820 v j).natDegree ≤ CombinatoricsGraphNs884 + g * g + IsCoreArithmeticExistsPred84 := by
    intro v j
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_sum_le_of_forall_le _ _ fun p _ => ?_
      split_ifs
      · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
        have h1 := p.2.isLt
        have h2 := natDegree_X_pow_le (R := F) (p.2 : ℕ)
        linarith
      · simp
    · refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine (natDegree_C_mul_le _ _).trans ((h_nat_deg_le_hyp_108 i j).trans ?_)
      linarith
  have h_step_hyp_1538 : ∀ j m c, ht (entry j m c) ≤ C0 * (1 + H) := by
    intro j m c
    cases c with
    | inl p =>
      simp only [entry, Sum.elim_inl]
      split_ifs
      · rw [coeff_mul_X_pow']
        split_ifs
        · exact h_step_hyp_29068 _
        · rw [mvpoly_poly_sum_ne_zero_lem_2]; positivity
      · rw [mvpoly_poly_sum_ne_zero_lem_2]; positivity
    | inr i => exact h_step_hyp_2820 i j m
  have det_exists_lem_30 : ∀ v : ((Fin n × Fin (CombinatoricsGraphNs884 + 1)) ⊕ ι) → F,
      Matrix.mulVec (fun (r : {r : Fin n × Fin h_step_hyp_62826 //
        d + MatrixLinearNs2072.natDegree < (r.2 : ℕ) + e * (r.1 : ℕ)}) c => entry r.1.1 r.1.2 c) v = 0 ↔
      ∀ j : Fin n, ∀ m, d + MatrixLinearNs2072.natDegree < m + e * (j : ℕ) → (CombinatoricsGraphNs820 v j).coeff m = 0 := by
    intro v
    constructor
    · intro h j m hm
      by_cases hmM : m < h_step_hyp_62826
      · have := congrFun h ⟨(j, ⟨m, hmM⟩), hm⟩
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
        rw [hcoeff]
        exact this
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h_step_hyp_58798 v j) (by omega))
    · intro h
      funext r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← hcoeff]
      exact h _ _ r.2
  obtain ⟨w, hw0, h_eq_hyp_8874, h_step_hyp_12546⟩ := submodule_card_eq_zero_of_matrix_lem
    (fun (r : {r : Fin n × Fin h_step_hyp_62826 // d + MatrixLinearNs2072.natDegree < (r.2 : ℕ) + e * (r.1 : ℕ)}) c =>
      entry r.1.1 r.1.2 c) (C0 * (1 + H)) (by positivity) (fun r c => h_step_hyp_1538 _ _ _)
  have h_step_hyp_13588 : IsIntegral (Algebra.adjoin F {t}) t := by
    have : t = algebraMap (Algebra.adjoin F {t}) K ⟨t, Algebra.subset_adjoin rfl⟩ := rfl
    rw [this]
    exact isIntegral_algebraMap
  have h_step_hyp_7018 := separable_nat_deg_lt_lem_2 hM h_step_hyp_1450
  have h_log_norm_eq_hyp_4 : ∀ v : ((Fin n × Fin (CombinatoricsGraphNs884 + 1)) ⊕ ι) → F,
      IsIntegral (Algebra.adjoin F {t}) (∑ c, v c • E c) := by
    intro v
    refine Subalgebra.sum_mem (integralClosure (Algebra.adjoin F {t}) K) fun c _ => ?_
    change IsIntegral _ _
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply F (Algebra.adjoin F {t}) K]
    refine isIntegral_algebraMap.mul ?_
    cases c with
    | inl p => exact (h_step_hyp_13588.pow _).mul (h_step_hyp_7018.pow _)
    | inr i => exact (hf i).1
  have coreArithmeticDef_2274 : ∀ v : ((Fin n × Fin (CombinatoricsGraphNs884 + 1)) ⊕ ι) → F, aeval t MatrixLinearNs2072 * ∑ c, v c • E c =
      ∑ j ∈ Finset.range n, aeval t (if h : j < n then CombinatoricsGraphNs820 v ⟨j, h⟩ else 0) * y ^ j := by
    intro v
    rw [hident, ← Fin.sum_univ_eq_sum_range
      (fun j => aeval t (if h : j < n then CombinatoricsGraphNs820 v ⟨j, h⟩ else 0) * y ^ j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dite_eq_left j.isLt]
  have hmem : ∀ v : ((Fin n × Fin (CombinatoricsGraphNs884 + 1)) ⊕ ι) → F,
      (∀ j : Fin n, ∀ m, d + MatrixLinearNs2072.natDegree < m + e * (j : ℕ) → (CombinatoricsGraphNs820 v j).coeff m = 0) →
      ∑ c, v c • E c ∈ IsSubmoduleCoeffWittLtPred F t d := by
    intro v core_arithmetic_eq_lem_15176
    refine ⟨h_log_norm_eq_hyp_4 v, (sum_eq_lem_158 hM e d hw hinf MatrixLinearNs2072 h_le_hyp_12690 _ _ (h_log_norm_eq_hyp_4 v) (coreArithmeticDef_2274 v)).mpr ?_⟩
    intro j hj m hm
    rw [dite_eq_left hj]
    exact core_arithmetic_eq_lem_15176 ⟨j, hj⟩ m hm
  have hcard : Fintype.card ((Fin n × Fin (CombinatoricsGraphNs884 + 1)) ⊕ ι) ≤ CoreArithmeticNs1070 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [h_le_hyp_4398]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hng) hι
  have h_step_hyp_5824 : ∀ k j m, ht ((CombinatoricsGraphNs820 (w k) j).coeff m) ≤
      (CoreArithmeticNs1070 : ℝ) * (C0 + CoreArithmeticNs1070.factorial * (CoreArithmeticNs1070 * C0 + 1) + 1) * (1 + H) := by
    intro k j m
    rw [hcoeff]
    refine (log_sum_le_lem_100 _ _).trans ?_
    set N := Fintype.card ((Fin n × Fin (CombinatoricsGraphNs884 + 1)) ⊕ ι)
    have h_abs_hyp_36 : ∀ c, ht (entry j m c * w k c) ≤
        C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1) :=
      fun c => (log_height_le_lem_132 _ _).trans (add_le_add (h_step_hyp_1538 j m c) (h_step_hyp_12546 k c))
    calc _ ≤ ∑ c : ((Fin n × Fin (CombinatoricsGraphNs884 + 1)) ⊕ ι),
          (C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1)) +
            ((Finset.univ : Finset ((Fin n × Fin (CombinatoricsGraphNs884 + 1)) ⊕ ι)).card : ℝ) :=
          add_le_add (Finset.sum_le_sum fun c _ => h_abs_hyp_36 c) le_rfl
      _ = N * (C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1)) + N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := matrix_linear_le_lem_1000 hcard h_le_hyp_5596 hH
  have h_le_hyp_12162 : 1 ≤ CoreArithmeticNs1070 := by rw [h_le_hyp_4398]; nlinarith
  refine ⟨Finset.univ.image (fun k => ∑ c, w k c • E c), ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simpa using hcard)
  · intro b hb
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hb
    have hk := (det_exists_lem_30 (w k)).mp (hw0 k)
    refine ⟨hmem _ hk, ?_⟩
    have h_step_hyp_34548 : ∀ i, (∑ j : Fin n, C (CombinatoricsGraphNs820 (w k) j) * (X : F[X][X]) ^ (j : ℕ)).coeff i = 0 ∨
        ∃ j, (∑ j : Fin n, C (CombinatoricsGraphNs820 (w k) j) * (X : F[X][X]) ^ (j : ℕ)).coeff i = CombinatoricsGraphNs820 (w k) j := by
      intro i
      simp only [finsetSum_coeff, coeff_C_mul_X_pow]
      by_cases hi : i < n
      · right
        refine ⟨⟨i, hi⟩, ?_⟩
        rw [Finset.sum_eq_single ⟨i, hi⟩ (fun b _ hb => ite_eq_right fun h => hb (Fin.ext h.symm))
          (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
      · left
        exact Finset.sum_eq_zero fun j _ => ite_eq_right fun (h : i = (j : ℕ)) => hi (h ▸ j.isLt)
    have h_eq_hyp_6070 : C0 * (1 + H) ≤ (CoreArithmeticNs1070 : ℝ) * (C0 + CoreArithmeticNs1070.factorial * (CoreArithmeticNs1070 * C0 + 1) + 1) * (1 + H) := by
      have h1 : (1 : ℝ) ≤ CoreArithmeticNs1070 := by exact_mod_cast h_le_hyp_12162
      have h2 : C0 ≤ (CoreArithmeticNs1070 : ℝ) * (C0 + CoreArithmeticNs1070.factorial * (CoreArithmeticNs1070 * C0 + 1) + 1) := by
        have : C0 ≤ C0 + CoreArithmeticNs1070.factorial * (CoreArithmeticNs1070 * C0 + 1) + 1 := by
          have : (0 : ℝ) ≤ CoreArithmeticNs1070.factorial * (CoreArithmeticNs1070 * C0 + 1) := by positivity
          linarith
        nlinarith
      exact mul_le_mul_of_nonneg_right h2 (by linarith)
    refine ⟨∑ j : Fin n, C (CombinatoricsGraphNs820 (w k) j) * (X : F[X][X]) ^ (j : ℕ), MatrixLinearNs2072, h_le_hyp_12690, ⟨?_, fun i => ?_⟩,
      ?_, fun i m => ?_, fun m => (h_step_hyp_29068 m).trans h_eq_hyp_6070, ?_⟩
    · refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
      have := j.isLt
      linarith
    · rcases h_step_hyp_34548 i with h | ⟨j, h⟩
      · rw [h]; simp
      · rw [h]; refine (h_step_hyp_58798 _ _).trans ?_; linarith
    · linarith
    · rcases h_step_hyp_34548 i with h | ⟨j, h⟩
      · rw [h, coeff_zero, mvpoly_poly_sum_ne_zero_lem_2]; positivity
      · rw [h]; exact h_step_hyp_5824 k j m
    · rw [hident]
      simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
      rfl
  · intro x hx
    obtain ⟨PolynomialRingsNs498, c, hx0⟩ := h_mem_hyp_2074 x hx.1
    set MatrixLinearNs1918 := PolynomialRingsNs498 %ₘ P with h_step_hyp_14068
    have h_coeff_le_hyp_2 : ∀ j, n ≤ j → MatrixLinearNs1918.coeff j = 0 := by
      intro j hj
      apply coeff_eq_zero_of_degree_lt
      calc MatrixLinearNs1918.degree < P.degree := degree_modByMonic_lt _ h_step_hyp_1450
        _ = n := degree_eq_natDegree h_step_hyp_1450.ne_zero
        _ ≤ j := by exact_mod_cast hj
    have h_ne_zero_hyp_1368 : PolynomialRingsNs498.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y =
        MatrixLinearNs1918.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      conv_lhs => rw [← modByMonic_add_div PolynomialRingsNs498 P]
      rw [eval₂_add, eval₂_mul, h_step_hyp_38010, zero_mul, add_zero]
    let M' : Fin n → F[X] := fun j => MatrixLinearNs2072 * MatrixLinearNs1918.coeff j + ∑ i, C (c i) * h_step_hyp_18704 i j
    have h_step_hyp_26320 : aeval t MatrixLinearNs2072 * x = ∑ j : Fin n, aeval t (M' j) * y ^ (j : ℕ) := by
      have h2 : ∑ i, aeval t MatrixLinearNs2072 * (algebraMap F K (c i) * f i) =
          ∑ j : Fin n, ∑ i, aeval t (C (c i) * h_step_hyp_18704 i j) * y ^ (j : ℕ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, h_step_hyp_5058 i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_mul, aeval_C]
        ring
      rw [hx0, h_ne_zero_hyp_1368, eval₂_eq_sum core_arithmetic_le_lem_1142 h_coeff_le_hyp_2, mul_add, Finset.mul_sum, Finset.mul_sum, h2,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [M', map_add, map_mul, map_sum, add_mul, Finset.sum_mul]
      ring
    have h_step_hyp_48178 : aeval t MatrixLinearNs2072 * x = ∑ j ∈ Finset.range n,
        aeval t (if h : j < n then M' ⟨j, h⟩ else 0) * y ^ j := by
      rw [h_step_hyp_26320, ← Fin.sum_univ_eq_sum_range
        (fun j => aeval t (if h : j < n then M' ⟨j, h⟩ else 0) * y ^ j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dite_eq_left j.isLt]
    have h_diff_on_diff_eventually_hyp := (sum_eq_lem_158 hM e d hw hinf MatrixLinearNs2072 h_le_hyp_12690 _ x hx.1 h_step_hyp_48178).mp hx.2
    have h_eq_hyp_2532 : ∀ j : Fin n, ∀ m, d + MatrixLinearNs2072.natDegree < m + e * (j : ℕ) → (M' j).coeff m = 0 := by
      intro j m hm
      have := h_diff_on_diff_eventually_hyp j j.isLt m hm
      rwa [dite_eq_left j.isLt] at this
    have h_step_hyp_38320 : ∀ j : Fin n, (MatrixLinearNs1918.coeff j).natDegree < CombinatoricsGraphNs884 + 1 := by
      intro j
      have h_nat_deg_le_hyp_112 : (M' j).natDegree ≤ d + MatrixLinearNs2072.natDegree :=
        natDegree_le_iff_coeff_eq_zero.mpr fun m hm => h_eq_hyp_2532 j m (by
          have : d + MatrixLinearNs2072.natDegree < m := by exact_mod_cast hm
          omega)
      have hS : (∑ i, C (c i) * h_step_hyp_18704 i j).natDegree ≤ IsCoreArithmeticExistsPred84 :=
        natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (h_nat_deg_le_hyp_108 i j)
      by_cases h0 : MatrixLinearNs1918.coeff j = 0
      · rw [h0, natDegree_zero]; omega
      have heq : MatrixLinearNs2072 * MatrixLinearNs1918.coeff j = M' j - ∑ i, C (c i) * h_step_hyp_18704 i j := by
        simp only [M', add_sub_cancel_right]
      have h1 : (MatrixLinearNs2072 * MatrixLinearNs1918.coeff j).natDegree = MatrixLinearNs2072.natDegree + (MatrixLinearNs1918.coeff j).natDegree :=
        natDegree_mul h_le_hyp_12690 h0
      have h2 : (MatrixLinearNs2072 * MatrixLinearNs1918.coeff j).natDegree ≤ d + MatrixLinearNs2072.natDegree + IsCoreArithmeticExistsPred84 := by
        rw [heq]
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact h_nat_deg_le_hyp_112.trans (Nat.le_add_right _ _)
        · exact hS.trans (Nat.le_add_left _ _)
      rw [h1] at h2
      linarith only [h2, h_eq_hyp_8248]
    obtain ⟨v, h_step_hyp_52626⟩ : ∃ v : ((Fin n × Fin (CombinatoricsGraphNs884 + 1)) ⊕ ι) → F,
        v = Sum.elim (fun p => (MatrixLinearNs1918.coeff p.1).coeff p.2) c := ⟨_, rfl⟩
    have hsum : ∀ a : F[X], a.natDegree < CombinatoricsGraphNs884 + 1 →
        ∑ k : Fin (CombinatoricsGraphNs884 + 1), C (a.coeff k) * X ^ (k : ℕ) = a := by
      intro a ha
      rw [Fin.sum_univ_eq_sum_range (fun k => C (a.coeff k) * X ^ k)]
      conv_rhs => rw [as_sum_range' a (CombinatoricsGraphNs884 + 1) ha]
      simp only [C_mul_X_pow_eq_monomial]
    have h_step_hyp_61964 : ∀ j, CombinatoricsGraphNs820 v j = M' j := by
      intro j
      simp only [CombinatoricsGraphNs820, M', h_step_hyp_52626, Sum.elim_inl, Sum.elim_inr]
      congr 1
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j
        (fun b _ hb => Finset.sum_eq_zero fun k _ => ite_eq_right hb)
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte]
      conv_rhs => rw [← hsum (MatrixLinearNs1918.coeff j) (h_step_hyp_38320 j)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have h_eq_hyp_3104 := (det_exists_lem_30 v).mpr fun j m hm => by rw [h_step_hyp_61964]; exact h_eq_hyp_2532 j m hm
    have h_submodule_mem_hyp_70 := h_eq_hyp_8874 v h_eq_hyp_3104
    have h_step_hyp_6570 : ∑ c', v c' • E c' = x := by
      rw [Fintype.sum_sum_type, hx0, h_ne_zero_hyp_1368, eval₂_eq_sum core_arithmetic_le_lem_1142 h_coeff_le_hyp_2]
      congr 1
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [aeval_eq_sum_range' (h_step_hyp_38320 j), Finset.sum_mul,
          ← Fin.sum_univ_eq_sum_range (fun k => (MatrixLinearNs1918.coeff j).coeff k • t ^ k * y ^ (j : ℕ))]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [h_step_hyp_52626, E, Sum.elim_inl, smul_mul_assoc]
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [h_step_hyp_52626, E, Sum.elim_inr, Algebra.smul_def]
    let L : (((Fin n × Fin (CombinatoricsGraphNs884 + 1)) ⊕ ι) → F) →ₗ[F] K :=
      { toFun := fun u => ∑ c', u c' • E c'
        map_add' := fun a b => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
    have := Submodule.apply_mem_span_image_of_mem_span L h_submodule_mem_hyp_70
    rw [← h_step_hyp_6570]
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)

theorem artin_galois_eq_lem_4606 : IsArtinGaloisEqPred1566 := by
  intro G G' hGG' F K _ _ _ _ P t y e g H ι _ f _ hM h_step_hyp_1450 h_tot_deg_le_hyp_60 h_step_hyp_35220 _ hι hw hinf hf h_mem_hyp_2074 d
  obtain ⟨s, hs, polynomial_rings_eq_of_mvpoly_poly_lem_560, mvpoly_poly_submodule_exists_lem_6⟩ := abs_mem_of_submodule_matrix_lem hM h_step_hyp_1450 h_tot_deg_le_hyp_60 h_step_hyp_35220 hι hw hinf hf h_mem_hyp_2074 d
  have hH : 0 ≤ H := le_trans (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => log_height_le_lem_88 _) h_step_hyp_35220
  have hg : 1 ≤ g := hM.natDegree_pos.trans_le h_tot_deg_le_hyp_60.1
  obtain ⟨h1, h2, h3⟩ := polynomial_rings_le_lem_1022 hGG'.1 (d := d) hg
  have val_fld_5570 : G^[6] (g + d) ≤ G' (g + d) :=
    (mono_eq_lem hGG'.1 (by norm_num : 6 ≤ 99) le_rfl).trans (hGG'.2 _)
  refine ⟨s, hs.trans (h1.trans val_fld_5570), fun b hb => ⟨(polynomial_rings_eq_of_mvpoly_poly_lem_560 b hb).1, artin_galois_prop_lem_2054 (polynomial_rings_eq_of_mvpoly_poly_lem_560 b hb).2
    (h2.trans val_fld_5570) ?_⟩, mvpoly_poly_submodule_exists_lem_6⟩
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  have h_eq_hyp_9622 := h3.trans val_fld_5570
  have : (((g * (d + (g * g + (g + 1) ^ 2) + 1) + g) *
      (4 * (g + 2) ^ 2 * (g + 2) ^ (4 * (g + 2) ^ 2) +
        (g * (d + (g * g + (g + 1) ^ 2) + 1) + g).factorial *
          ((g * (d + (g * g + (g + 1) ^ 2) + 1) + g) *
            (4 * (g + 2) ^ 2 * (g + 2) ^ (4 * (g + 2) ^ 2)) + 1) + 1) : ℕ) : ℝ) ≤ G' (g + d) := by
    exact_mod_cast h_eq_hyp_9622
  refine le_trans (le_of_eq ?_) this
  push_cast
  ring

end Corollaries.Curves
