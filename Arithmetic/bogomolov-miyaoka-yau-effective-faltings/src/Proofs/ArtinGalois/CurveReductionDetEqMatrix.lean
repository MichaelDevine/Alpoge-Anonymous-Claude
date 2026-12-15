module
public import Proofs.ArtinGalois.CurveReductionMvpolyPolyNat
public import Proofs.CoreArithmetic.CurveReductionMapCoreArithmetic2662
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs1850

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {G : ℕ → ℕ} {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d b : ℕ} {Ω : Type} {V : ArtinGaloisNs388 hT s d Ω}
  {pivot : Fin (coreArithmeticDef_1262 s.σ.g 4)} {A : ℕ} {c δ : ℝ} {Λ : Set (ArtinGaloisNs1850 s)} {o : Ω}
  {h : ArtinGaloisNs2524 V pivot A c δ o} {D : CoreArithmeticNs970 s Λ (V.X o).F}

private theorem det_eq_of_matrix_lem_190 {α K : Type*} [Fintype α] [DecidableEq α] [Field K] {N B : Matrix α α K}
    (hN : N * B = 1) : N = B.det⁻¹ • B.adjugate := by
  rw [← Matrix.inv_eq_left_inv hN, Matrix.inv_def, Ring.inverse_eq_inv']

private theorem ArtinGaloisNs1850.artin_galois_le_lem_2468 {R : Type} [CommRing R] (ν : IsSubadditiveTensorNorm R) (hG : CoreArithmeticNs3170 G) (t : ArtinGaloisNs1850 s)
    {tendsto_eq_lem_514 : CoreArithmeticStruct508 s.σ.g → R} {abs_eq_lem_636 : R} (ht : ∀ i, ν.size (tendsto_eq_lem_514 i) ≤ b) (hq : ν.size abs_eq_lem_636 ≤ b) (hA : A ≤ b)
    (c : CoreArithmeticStruct444 s.σ.g) : ν.size (t.tensorLiouvilleDef_6 A tendsto_eq_lem_514 abs_eq_lem_636 c) ≤ G^[1] b := by
  rcases c with i | _ | _
  · exact ν.combinatorics_graph_le_lem_2024 hG (ν.combinatorics_graph_le_lem_2024 hG (hG.up (i := 0) (ht i) (Nat.zero_le 1)) (ν.artin_galois_le_of_nat_deg_lem hG (i := 0) hq hA)) (ν.matrix_linear_le_lem_14 hG)
  · exact ν.combinatorics_graph_le_lem_2024 hG (ν.matrix_linear_le_lem_14 hG) (ν.convex_measure_le_lem_52 hG)
  · exact ν.matrix_linear_le_lem_14 hG

theorem ArtinGaloisNs2524.ArtinGaloisNs138.matrix_linear_le_lem_2 (hG : CoreArithmeticNs3170 G) (hs : s.CoreArithmeticNs3446 b) (hd : d ≤ b) (hV : V.CoreArithmeticNs3446 b) (hA : A ≤ b)
    (hc : c ≤ b) (hD : h.ArtinGaloisNs138 D) (hΛ : h.IsConvexMeasureExistsPred58 = Λ) :
    D.classes.CoreArithmeticNs3446 (coreArithmeticDef_2662 _) (jump^[7] G b) ∧
      (∀ f, ∀ z ∈ D.core_arithmetic_le_lem_12 (ArtinGaloisNs1850.combinatoricsGraphDef Λ A pivot) f,
        (coreArithmeticDef_1356 (V.X o).F (V.J o)).size z ≤ jump^[7] G b) ∧
      ∀ f, (coreArithmeticDef_1356 (V.X o).F (V.J o)).size (D.sumDef_10 (ArtinGaloisNs1850.combinatoricsGraphDef Λ A pivot) f) ≤ jump^[7] G b := by
  classical
  set ν := coreArithmeticDef_1356 (V.X o).F (V.J o)
  have hinv : ∀ x : (V.X o).F, ν.size x⁻¹ = ν.size x := fun x => core_arithmetic_le_lem_1478 x
  have h_step_hyp_17692 : c * V.J o ≤ b * max 1 (V.J o) := by
    have matrix_eq_zero_lem_168 : 1 ≤ V.J o := (V.X o).polynomial_rings_le_lem_1932.trans (V.size_le o)
    rw [max_eq_right matrix_eq_zero_lem_168]
    exact mul_le_mul_of_nonneg_right hc (by linarith)
  have hq : ν.size (h.q : (V.X o).F) ≤ b := core_arithmetic_le_of_log_lem (h.log_eventually_lem_2.trans h_step_hyp_17692)
  have hU : ν.size (h.U : (V.X o).F) ≤ b := core_arithmetic_le_of_log_lem (h.log_le_lem_702.trans h_step_hyp_17692)
  have h_lt_hyp_1826 : ν.size (h.q : (V.X o).F)⁻¹ ≤ b := (hinv _).trans_le hq
  have mvpoly_poly_supp_mem_lem_114 : ∀ l c, ν.size (h.tensorLiouvilleDef_6 l c) ≤ G^[1] b := fun l =>
    l.artin_galois_le_lem_2468 ν hG (fun i => (hinv _).trans_le (core_arithmetic_iff_lem_228.mpr ((h.prop_fld_1630 i).trans h_step_hyp_17692))) h_lt_hyp_1826 hA
  have hε : ∀ f, (ArtinGaloisNs1850.combinatoricsGraphDef Λ A pivot).ε f ≤ G^[1] b := fun f =>
    ((ArtinGaloisNs1850.combinatoricsGraphDef Λ A pivot).card_le_lem_534 f).trans hG.matrix_linear_le_lem_14
  have hH : CoreArithmeticNs3170 (jump^[6] G) := hG.abs_le_lem_2052 6
  have up : ∀ {x n l : ℕ}, n ≤ 10 ^ 9 → x ≤ G^[n] b → 1 ≤ l → x ≤ jump^[l] G b := fun hn hx hl =>
    hG.core_arithmetic_le_lem_5392 (k := 1) (by rw [Function.iterate_one]; exact hG.core_arithmetic_le_lem_386 hn hx) hl
  have val_fld_2938 : G^[1] b ≤ (jump^[6] G)^[1] b := by
    rw [Function.iterate_one (f := jump^[6] G)]
    exact up (n := 1) (by norm_num) le_rfl (by norm_num)
  have low : ∀ {x n : ℕ}, n ≤ 10 ^ 9 → x ≤ G^[n] b → x ≤ jump^[7] G b := fun hn hx => up hn hx (by norm_num)
  have top : ∀ {x n : ℕ}, n ≤ 10 ^ 9 → x ≤ (jump^[6] G)^[n] b → x ≤ jump^[7] G b := fun hn hx =>
    hG.core_arithmetic_le_lem_1664 hn hx
  have h_exists_hyp_210 : ∀ f η, (D.classes.table f η).CoreArithmeticNs3446 ν ((jump^[6] G)^[2] b) := fun f η => by
    have hb : b ≤ (jump^[6] G)^[1] b := hH.core_arithmetic_le_lem_262 1 b
    have := ArtinGaloisNs388.CoreArithmeticNs3446.mvpoly_poly_nat_deg_le_lem hG (hs.mono hb) (hd.trans hb) (hV.mono hb) o η
      (fun c => (mvpoly_poly_supp_mem_lem_114 f.1 c).trans val_fld_2938) (hD.table f η)
    exact ⟨fun c => hG.core_arithmetic_le_lem_6656 le_rfl (this.eqn c), fun γ => hG.core_arithmetic_le_lem_6656 le_rfl (this.trace γ)⟩
  refine ⟨⟨fun _ _ => nat_deg_le_lem_276 _, fun f η => (h_exists_hyp_210 f η).degree_2.mono (top (n := 2) (by norm_num) le_rfl)⟩,
    fun f z hz => ?_, fun f => ?_⟩
  · simp only [CoreArithmeticNs970.core_arithmetic_le_lem_12, CoreArithmeticNs3828.core_arithmetic_le_lem_12, CoreArithmeticNs704.coeffDef_2, coeffDef_48, mvpolyPolyDef_422, Set.mem_union,
      Set.mem_insert_iff, Set.mem_iUnion, Set.mem_range] at hz
    rcases hz with ((rfl | ⟨η, -, (⟨c', mvpolyPolyAbsDef_78, rfl⟩ | ⟨γ, k, rfl⟩)⟩) | ⟨a, rfl⟩) | ⟨j, rfl⟩
    · rw [hD.abs_eq_lem_636]
      exact low (n := 2) (by norm_num) (ν.artin_galois_le_of_nat_deg_lem hG (hG.up (i := 0) h_lt_hyp_1826 (Nat.zero_le 1)) (hε f))
    · exact top (n := 4) (by norm_num) (ν.coeff_abs_le_of_finrank_lem hH (ν.witt_subspace_eq_of_mvpoly_poly_lem.coeff_abs_le_of_finrank_lem hH ((h_exists_hyp_210 f η).eqn c') _) _)
    · exact top (n := 3) (by norm_num) (ν.coeff_abs_le_of_finrank_lem hH ((h_exists_hyp_210 f η).trace γ) _)
    · rw [hD.θ]
      have ht : ν.size (h.t ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩) ≤ b :=
        core_arithmetic_iff_lem_228.mpr ((h.prop_fld_1630 _).trans h_step_hyp_17692)
      exact low (n := 4) (by norm_num) (ν.combinatorics_graph_le_lem_2024 hG (ν.tensor_liouville_le_lem_8 hG (hG.up (i := 0) ht (by norm_num))
        (ν.artin_galois_le_of_nat_deg_lem hG (hG.up (i := 0) h_lt_hyp_1826 (by norm_num)) (hG.combinatorics_graph_le_lem_30 (i := 0) (by norm_num)))) (ν.matrix_linear_le_lem_14 hG))
    · obtain ⟨N, hN⟩ : ∃ N, N * (V.C o).primeSpectrumMatrixCoeffDef (V.f o) f.1 (h.tensorLiouvilleDef_6 f.1) = 1 := by
        rcases (hΛ.symm ▸ f.2 : f.1 ∈ h.IsConvexMeasureExistsPred58) with ⟨l, hl⟩ | ⟨v, core_arithmetic_eq_lem_15176⟩
        · obtain ⟨N, hN, -⟩ := (h.prop_fld_998 l).inverse
          exact ⟨N, by rw [← hl]; exact hN⟩
        · obtain ⟨N, hN, -⟩ := (h.prop_fld_1232 v).inverse
          exact ⟨N, by rw [← core_arithmetic_eq_lem_15176]; exact hN⟩
      rw [hD.M f N hN j, det_eq_of_matrix_lem_190 hN, Matrix.smul_apply, smul_eq_mul]
      have hB : ∀ l a, ν.size ((V.C o).primeSpectrumMatrixCoeffDef (V.f o) f.1 (h.tensorLiouvilleDef_6 f.1) l a) ≤ (jump^[6] G)^[7] b := by
        intro l a
        rw [ArtinGaloisNs1470.primeSpectrumMatrixCoeffDef, Matrix.of_apply, ← (hD.table f (f.1.line l)).trace]
        exact hH.up (ν.coeff_abs_le_of_finrank_lem hH ((h_exists_hyp_210 f _).trace _) _) (by norm_num)
      have hcard : Nat.card (Fin (coreArithmeticDef_1262 s.σ.g 4)) ≤ (jump^[6] G)^[7] b :=
        hH.card_le_lem_784 (core_arithmetic_le_lem_6530 hH (hH.core_arithmetic_le_lem_78 3 hs.model.genus) (hH.combinatorics_graph_le_lem_30 (i := 1) (by norm_num)))
      have h_eq_hyp_3440 := ν.tensor_liouville_le_lem_8 hH (by rw [hinv]; exact ν.det_card_le_of_matrix_lem hH hcard hB) (ν.combinatorics_graph_le_of_matrix_card_lem_2 hH hcard hB pivot j)
      have he : f.1.combinatoricsGraphDef_18 ≤ 1 := (ArtinGaloisNs1850.combinatoricsGraphDef Λ A pivot).card_le_lem_534 f
      have h_step_hyp_3952 := ν.tensor_liouville_le_lem_8 hH (hH.core_arithmetic_le_lem_78 12 hU)
        (ν.artin_galois_le_of_nat_deg_lem hH (hH.core_arithmetic_le_lem_78 11 hq) (hH.combinatorics_graph_le_lem_30 (x := 8 * f.1.combinatoricsGraphDef_18) (i := 9) (by omega)))
      exact top (n := 15) (by norm_num) (ν.tensor_liouville_le_lem_8 hH (ν.tensor_liouville_le_lem_8 hH h_step_hyp_3952 (hH.up ((mvpoly_poly_supp_mem_lem_114 _ _).trans val_fld_2938) (by norm_num)))
        (hH.up h_eq_hyp_3440 (by norm_num)))
  · rw [CoreArithmeticNs970.sumDef_10, hD.prop_fld_1488, hD.abs_eq_lem_636]
    exact low (n := 3) (by norm_num) (ν.tensor_liouville_le_lem_8 hG (hG.up (i := 0) ((hinv _).trans_le hU) (by norm_num))
      (ν.artin_galois_le_of_nat_deg_lem hG (hG.up (i := 0) h_lt_hyp_1826 (Nat.zero_le 1)) (hε f)))

end Arithmetic2.CurveReduction
