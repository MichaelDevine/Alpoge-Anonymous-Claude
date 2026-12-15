module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3446Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3170CoreArithmeticLe
public import Proofs.WittSubspace.CurveReductionWittSubspaceLe
public import Proofs.WittSubspace.CurveReductionWittSubspace912
public import Proofs.CoreArithmetic.CurveReductionCardLe828
import all Proofs.WittSubspace.CurveReductionWittSubspaceLe

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {G : ℕ → ℕ} {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d b : ℕ} {Ω : Type} {V : ArtinGaloisNs388 hT s d Ω}
  {pivot : Fin (coreArithmeticDef_1262 s.σ.g 4)} {A : ℕ} {c δ : ℝ} {Λ : Set (ArtinGaloisNs1850 s)} {o : Ω}
  {h : ArtinGaloisNs2524 V pivot A c δ o} {D : CoreArithmeticNs970 s Λ (V.X o).F}

theorem ArtinGaloisNs2524.ArtinGaloisNs138.exp_le_of_inf_place_lem_14 (hG : CoreArithmeticNs3170 G) (hs : s.CoreArithmeticNs3446 b) (hc : c ≤ b) (hD : h.ArtinGaloisNs138 D)
    {v : InfinitePlace (V.X o).F} (core_arithmetic_eq_lem_15176 : h.inf_place_fld_4 v ∈ Λ) :
    ∀ z ∈ D.core_arithmetic_le_lem_12 (ArtinGaloisNs1850.combinatoricsGraphDef Λ A pivot) ⟨_, core_arithmetic_eq_lem_15176⟩, v z ≤ Real.exp ((jump^[5] G b : ℕ) * (V.X o).size) := by
  set K := max s.cardDef_106 2
  have hK : 2 ≤ K := le_max_right _ _
  have h_step_hyp_26226 : IsCoeffNormSumLePred s.logSumDef_4 * 2 ^ (s.σ.coreArithmeticDef_362 * s.β.d) *
      (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.coreArithmeticDef_362 * s.β.d + Fintype.card (CoreArithmeticStruct444 s.σ.g) * s.coreArithmeticDef_822) ≤ K :=
    (le_add_of_nonneg_right (by positivity)).trans (le_max_left _ _)
  have hM : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith [(s.β.r.cast_nonneg : (0 : ℝ) ≤ s.β.r)])
  have hinf := h.prop_fld_1232 v
  have he : (h.inf_place_fld_4 v).combinatoricsGraphDef_18 = 1 := by simp [ArtinGaloisNs1850.combinatoricsGraphDef_18, hinf.infinite]
  have log_height_finrank_log_le_lem_8 := (V.X o).polynomial_rings_le_lem_1932
  have h_exp_le_hyp_98 : K ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    have h1 : max c 0 + K + 2 ≤ (max c 0 + K + 2) * (V.X o).size :=
      le_mul_of_one_le_right (by linarith [le_max_right c 0]) log_height_finrank_log_le_lem_8
    have h2 := Real.add_one_le_exp ((max c 0 + K + 2) * (V.X o).size)
    linarith [le_max_right c 0]
  have h_exp_hyp_170 : Real.exp (c * (V.X o).size) ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    gcongr
    linarith [le_max_left c 0, le_max_right c 0]
  have hf : ∀ i, V.f o i ∈ (V.X o).SchemesCurvesStruct118 i.1.1 := fun i =>
    (V.reduced o i.1).span_eq ▸ Submodule.subset_span ⟨i.2, rfl⟩
  have key : ∀ z ∈ D.core_arithmetic_le_lem_12 (ArtinGaloisNs1850.combinatoricsGraphDef Λ A pivot) ⟨_, core_arithmetic_eq_lem_15176⟩, v z ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    intro z hz
    rcases hz with ((hz | ⟨a, rfl⟩) | ⟨j, rfl⟩)
    · rcases Set.mem_insert_iff.1 hz with rfl | hz
      · show v (D.base.abs_eq_lem_636 ^ (h.inf_place_fld_4 v).combinatoricsGraphDef_18) ≤ _
        rw [he, pow_one, hD.abs_eq_lem_636]
        linarith [witt_subspace_le_of_inf_place_lem_22 v h.q_pos]
      · obtain ⟨η, hη, hz⟩ := Set.mem_iUnion₂.1 hz
        have hz' := (hD.table ⟨_, core_arithmetic_eq_lem_15176⟩ η).card_le_of_inf_place_lem_2 (B := s.logSumDef_4)
          (D := (8 * s.σ.coreArithmeticDef_362 + 2) * s.wittSubspaceDef_754)
          (fun c => ((V.C o).witt_subspace_prop_lem_222 hf η c).smul _) ((V.C o).nat_deg_abs_le_lem_26 η)
          s.artin_galois_le_lem_612.2.2 le_rfl hM (fun c => hinf.norm_le η hη c) z hz
        linarith
    · rw [hD.θ]
      show v (if (h.inf_place_fld_4 v).infinite then _ else 1) ≤ _
      simp only [hinf.infinite, ↓reduceIte]
      linarith [h.matrix_linear_le_lem_1096 v a]
    · obtain ⟨N, hN, h_eq_hyp_3440⟩ := hinf.inverse
      rw [hD.M ⟨_, core_arithmetic_eq_lem_15176⟩ N hN j]
      show v (h.U * (h.q : (V.X o).F) ^ (8 * (h.inf_place_fld_4 v).combinatoricsGraphDef_18) * _ * N pivot j) ≤ _
      rw [he, mul_one]
      exact (h_eq_hyp_3440 j).trans h_exp_hyp_170
  have hb : (max c 0 + K + 2 : ℝ) ≤ (G^[42] b : ℕ) := by
    have h0 : max c 0 ≤ (G^[40] b : ℕ) := hG.combinatorics_graph_le_lem_2032 (i := 0) (max_le hc (Nat.cast_nonneg _)) (by omega)
    have h1 : K ≤ (G^[40] b : ℕ) := max_le (hs.core_arithmetic_le_lem_4852 (i := 0) hG) (hG.combinatorics_graph_le_lem_20 (hG.combinatorics_graph_le_lem_30 (i := 38) (by norm_num)))
    have h2 : (2 : ℝ) ≤ (G^[41] b : ℕ) := hG.combinatorics_graph_le_lem_20 (hG.combinatorics_graph_le_lem_30 (i := 39) (by norm_num))
    exact hG.combinatorics_graph_le_lem_586 (hG.combinatorics_graph_le_lem_586 h0 h1) h2
  have hj : (G^[42] b : ℝ) ≤ (jump^[5] G b : ℕ) :=
    Nat.cast_le.2 (hG.core_arithmetic_le_lem_5392 (k := 1) (hG.core_arithmetic_le_lem_386 (n := 42) (by norm_num) le_rfl) (by norm_num))
  exact fun z hz => (key z hz).trans (Real.exp_le_exp.2 (by nlinarith))

end Arithmetic2.CurveReduction
