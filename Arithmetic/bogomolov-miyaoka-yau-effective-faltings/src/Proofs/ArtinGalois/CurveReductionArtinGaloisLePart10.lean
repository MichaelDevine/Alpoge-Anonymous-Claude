module
public import Proofs.ArtinGalois.CurveReductionMvpolyPolyNat
public import Proofs.CoreArithmetic.CurveReductionMapCoreArithmetic2662
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart3
import all Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart3

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {G : ℕ → ℕ} {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d b : ℕ} {Ω : Type} {ψ φ : Type}

private theorem CoreArithmeticNs2900.artin_galois_le_lem_2468 (hG : CoreArithmeticNs3170 G) {R : Type} [Field R] {ν : IsSubadditiveTensorNorm R} {c : CoreArithmeticNs2900 s ψ φ}
    (hs : s.CoreArithmeticNs3446 b) (hc : c.CoreArithmeticNs3446 b) {q : R} (hq : ν.size q ≤ b) (h_ideal_mem_hyp_54 : ν.size q⁻¹ ≤ b) (f : φ)
    (j : CoreArithmeticStruct444 s.σ.g) : ν.size (c.tensorLiouvilleDef_6 q q⁻¹ f j) ≤ G^[5] b := by
  rcases j with j | (_ | _)
  · have h_dvd_hyp_98 : 8 * (8 * s.σ.g - 8) ≤ G^[4] b :=
      hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := 1) (by norm_num)) (core_arithmetic_le_lem_3288 hG (i := 0) hs.model.genus)
    have he : 8 * (8 * s.σ.g - 8) * c.ε f ≤ G^[4] b :=
      (Nat.mul_le_mul_left _ (c.card_le_lem_534 f)).trans (by rw [mul_one]; exact h_dvd_hyp_98)
    have hA : c.A * c.ε f ≤ G^[4] b :=
      (Nat.mul_le_mul_left _ (c.card_le_lem_534 f)).trans (by rw [mul_one]; exact hG.core_arithmetic_le_lem_78 4 hc.matrixLinearDef_136)
    simp only [CoreArithmeticNs2900.tensorLiouvilleDef_6]
    exact ν.combinatorics_graph_le_lem_2024 hG (ν.artin_galois_le_of_nat_deg_lem hG (hG.core_arithmetic_le_lem_78 4 hq) he) (ν.artin_galois_le_of_nat_deg_lem hG (hG.core_arithmetic_le_lem_78 4 h_ideal_mem_hyp_54) hA)
  · exact ν.convex_measure_le_lem_52 hG
  · exact ν.matrix_linear_le_lem_14 hG

private theorem CoreArithmeticNs704.artin_galois_le_lem_294 (hG : CoreArithmeticNs3170 G) {R : Type} [CommRing R] {ν : IsSubadditiveTensorNorm R} {κ : Type}
    {N i : ℕ} {t : CoreArithmeticNs704 κ N R} (ht : t.CoreArithmeticNs3446 ν (G^[i] b)) {z : R} (hz : z ∈ t.coeffDef_2) :
    ν.size z ≤ G^[i + 2] b := by
  rcases hz with hz | hz
  · obtain ⟨c, ⟨k, l⟩, rfl⟩ := Set.mem_iUnion.1 hz
    exact ν.coeff_abs_le_of_finrank_lem hG (ν.witt_subspace_eq_of_mvpoly_poly_lem.coeff_abs_le_of_finrank_lem hG (ht.eqn c) l) k
  · obtain ⟨γ, k, rfl⟩ := Set.mem_iUnion.1 hz
    exact hG.up (ν.coeff_abs_le_of_finrank_lem hG (ht.trace γ) k) (by omega)

theorem ArtinGaloisNs1470.ArtinGaloisNs3190.matrix_linear_le_lem_2 {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d}
    {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} {C : ArtinGaloisNs1470 la X e} {c : CoreArithmeticNs2900 s ψ φ} {lam : CoreArithmeticStruct508 s.σ.g → ℝ}
    {B J : ℝ} (F : C.ArtinGaloisNs3190 c lam B) (hB : 0 ≤ B) (matrix_eq_zero_lem_168 : B ≤ J) :
    (coreArithmeticDef_1356 X.F J).size (F.U : X.F) ≤ 1 ∧ (coreArithmeticDef_1356 X.F J).size (F.q : X.F) ≤ 1 := by
  have h_le_hyp_8136 : B ≤ ((1 : ℕ) : ℝ) * max 1 J := by rw [Nat.cast_one, one_mul]; exact matrix_eq_zero_lem_168.trans (le_max_right _ _)
  exact ⟨core_arithmetic_le_of_log_lem ((F.log_le_lem_702 hB).trans h_le_hyp_8136), core_arithmetic_le_of_log_lem (F.log_eventually_lem_2.trans h_le_hyp_8136)⟩

theorem ArtinGaloisNs1470.WittSubspaceNs.matrix_linear_le_lem_2 (hG : CoreArithmeticNs3170 G) (hs : s.CoreArithmeticNs3446 b) (hd : d ≤ b) {V : ArtinGaloisNs388 hT s d Ω}
    (hV : V.CoreArithmeticNs3446 b) {c : CoreArithmeticNs2900 s ψ φ} (hc : c.CoreArithmeticNs3446 b) {o : Ω} {U q : ℕ} {t : CoreArithmeticNs2456 s ψ φ (V.X o).F}
    (ht : (V.C o).WittSubspaceNs c (V.f o) U q t) (hU : (coreArithmeticDef_1356 (V.X o).F (V.J o)).size (U : (V.X o).F) ≤ b)
    (hq : (coreArithmeticDef_1356 (V.X o).F (V.J o)).size (q : (V.X o).F) ≤ b) :
    t.classes.CoreArithmeticNs3446 (coreArithmeticDef_2662 _) (jump^[7] G b) ∧
      (∀ f, ∀ z ∈ t.core_arithmetic_le_lem_12 c (.inr f), (coreArithmeticDef_1356 (V.X o).F (V.J o)).size z ≤ jump^[7] G b) ∧
      ∀ f, (coreArithmeticDef_1356 (V.X o).F (V.J o)).size (t.sumDef_10 c f) ≤ jump^[7] G b := by
  set ν := coreArithmeticDef_1356 (V.X o).F (V.J o) with hν
  have hH : CoreArithmeticNs3170 (jump^[6] G) := hG.abs_le_lem_2052 6
  have h_ideal_mem_hyp_54 : ν.size (q : (V.X o).F)⁻¹ ≤ b := by rw [hν, core_arithmetic_le_lem_1478]; exact hq
  have h_le_hyp_14844 : b ≤ (jump^[6] G)^[5] b := hH.core_arithmetic_le_lem_78 5 le_rfl
  have h_exists_hyp_210 : ∀ f η, (t.classes.table f η).CoreArithmeticNs3446 ν ((jump^[6] G)^[6] b) := fun f η =>
    (ArtinGaloisNs388.CoreArithmeticNs3446.mvpoly_poly_nat_deg_le_lem hG (hs.mono h_le_hyp_14844) (hd.trans h_le_hyp_14844) (hV.mono h_le_hyp_14844) o η
      (fun j => CoreArithmeticNs2900.artin_galois_le_lem_2468 hH hs hc hq h_ideal_mem_hyp_54 f j) (ht.canonical f η)).mono
      (hG.core_arithmetic_le_lem_6656 le_rfl le_rfl)
  have h_step_hyp_47216 : ∀ f, ν.size (t.small c f) ≤ (jump^[6] G)^[0] b := fun f => by
    rw [CoreArithmeticNs2456.small]
    split_ifs
    · rw [ht.U_eq]; exact hU
    · rw [ht.prop_fld_1044, hν, core_arithmetic_le_lem_1478]; exact hU
  have h_step_hyp_19328 : ∀ f, ν.size (t.coreArithmeticDef_1140 c f) ≤ (jump^[6] G)^[0] b := fun f => by
    rw [CoreArithmeticNs2456.coreArithmeticDef_1140]
    split_ifs
    · rw [ht.prop_fld_1044, hν, core_arithmetic_le_lem_1478]; exact hU
    · rw [ht.U_eq]; exact hU
  have h_scheme_hyp_16 : ∀ f, ν.size (t.base.abs_eq_lem_636 ^ c.ε f) ≤ (jump^[6] G)^[2] b := fun f => by
    rw [ht.prop_fld_1574]
    exact ν.artin_galois_le_of_nat_deg_lem hH (hH.core_arithmetic_le_lem_78 1 h_ideal_mem_hyp_54) ((c.card_le_lem_534 f).trans (hH.matrix_linear_le_lem_14 (i := 0)))
  have ha : ∀ k, ν.size ((V.C o).a k) ≤ (jump^[6] G)^[0] b := fun k => hV.val_fld_2044.value o k
  have core_arithmetic_le_lem_6836 : ∀ f j k, ν.size (t.part f j k) ≤ (jump^[6] G)^[3] b := fun f j k => by
    rw [ht.core_arithmetic_eq_lem_1154, wittSubspaceDef_912]
    refine (core_arithmetic_le_lem_986 _ _).trans (hH.log_le_lem_14 ?_ ?_)
    · exact ν.tensor_liouville_le_lem_8 hH (ν.combinatorics_graph_le_lem_32 hH (ha k) (ha j)) (ν.artin_galois_le_of_nat_deg_lem hH (h_step_hyp_47216 f) (hc.raise f j k))
    · exact hH.up (ν.artin_galois_le_of_nat_deg_lem hH (h_step_hyp_47216 f) (hc.lower f j k)) (by omega)
  refine ⟨⟨fun f j => nat_deg_le_lem_276 _, fun f η => (h_exists_hyp_210 f η).degree_2.mono (hG.core_arithmetic_le_lem_1664 (by norm_num) le_rfl)⟩,
    fun f z hz => hG.core_arithmetic_le_lem_1664 (n := 8) (by norm_num) ?_, fun f => hG.core_arithmetic_le_lem_1664 (n := 8) (by norm_num) ?_⟩
  · rcases hz with rfl | ((((rfl | hz) | ⟨r, hr, rfl⟩) | ⟨⟨j, k⟩, rfl⟩) | ⟨⟨j, k⟩, rfl⟩)
    · exact hH.up (h_step_hyp_47216 f) (by omega)
    · exact hH.up (h_scheme_hyp_16 f) (by omega)
    · obtain ⟨η, hz⟩ := Set.mem_iUnion.1 hz
      obtain ⟨-, hz⟩ := Set.mem_iUnion.1 hz
      exact CoreArithmeticNs704.artin_galois_le_lem_294 hH (h_exists_hyp_210 f η) hz
    · have hinv := eq_inv_of_mul_eq_one_right (ht.schemes_curves_eq_lem_1610.artin_galois_prop_lem_1308.branch.inverse _ _ (c.ne_of_mem f r hr))
      have core_arithmetic_eq_lem_15176 : ∀ k, ν.size (t.base.value_2 k) ≤ (jump^[6] G)^[0] b := fun k => by
        rw [ht.schemes_curves_eq_lem_1610.value]; exact ha k
      rw [CoreArithmeticNs1012.artin_galois_eq_lem_56, hinv]
      refine hH.up (ν.tensor_liouville_le_lem_8 hH (ν.combinatorics_graph_le_lem_32 hH (core_arithmetic_eq_lem_15176 _) (core_arithmetic_eq_lem_15176 _)) ?_) (by omega)
      rw [hν, core_arithmetic_le_lem_1478]
      exact ν.combinatorics_graph_le_lem_32 hH (core_arithmetic_eq_lem_15176 _) (core_arithmetic_eq_lem_15176 _)
    · exact hH.up (core_arithmetic_le_lem_6836 f j k) (by omega)
    · show ν.size (t.prop_fld_1516 f j k) ≤ _
      rw [ht.prop_fld_1514]
      exact hH.up ((core_arithmetic_le_lem_986 _ _).trans (hH.log_le_lem_14 (hH.up (h_step_hyp_47216 f) (by omega)) (core_arithmetic_le_lem_6836 f j k)))
        (by omega)
  · rcases f with p | f
    · show ν.size t.base.prop_fld_1488 ≤ _
      rw [ht.prop_fld_1044, hν, core_arithmetic_le_lem_1478]
      exact hH.core_arithmetic_le_lem_78 8 hU
    · exact hH.up (ν.tensor_liouville_le_lem_8 hH (hH.up (h_step_hyp_19328 f) (by omega)) (h_scheme_hyp_16 f)) (by omega)

end Arithmetic2.CurveReduction
