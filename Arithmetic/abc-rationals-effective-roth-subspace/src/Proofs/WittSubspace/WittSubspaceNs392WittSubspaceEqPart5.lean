import Proofs.WittSubspace.WittSubspaceNs392WittSubspaceEqPart4
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54

open MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs404

namespace Arithmetic2.WittSubspaceNs392

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

private theorem witt_subspace_eq_of_supp_lem_2 {P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))} {N : ℕ}
    (hPN : P ∈ submoduleAbsDef_16 p _ K 1 N) {a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))} (ha : a ∈ P.support) :
    (N : ℝ) = deg_ne_lem p (wittSubspaceDef_564 {0}) a + deg_ne_lem p (wittSubspaceDef_564 {1}) a := by
  rw [← supp_iff_lem_32.1 hPN a ha]
  simp [sum_eq_lem_1924, wittSubspaceDef_564, Fin.sum_univ_two]

private theorem witt_eq_lem_60 (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) :
    wittMatrixDef_20 p K m (matrixDef_228 (WittVector p K) 0) P = P := by
  rw [wittMatrixDef_20, show matrixDef_228 (WittVector p K) 0 = 1 from rfl, WittJetPolynomials.core_arithmetic_eq_lem_248, witt_subspace_eq_lem_1172]

private theorem witt_eq_lem_126 (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) :
    wittMatrixDef_20 p K m (matrixDef_228 (WittVector p K) 1) P =
      rename (WittSubspaceNs372.IsPrimeEqPred54 (dep := primeDef_54 2 (m + 1)) Fin.rev fun _ => rfl) P := by
  have huni : threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K =
      ![threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 0, threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 1] := by
    funext l; fin_cases l <;> rfl
  have hact : WittJetPolynomials.arithmeticAction (matrixDef_228 (WittVector p K) 1) (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K) =
      fun k => threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K (Fin.rev k) := by
    rw [huni, witt_eq_lem_52]
    funext k; fin_cases k <;> rfl
  rw [wittMatrixDef_20, hact, WittSubspaceNs372.witt_subspace_eq_lem_720]

private theorem witt_subspace_le_of_witt_supp_lem_6 {P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))} {γ : ℝ}
    (hP : wittMatrixDef_20 p K m (matrixDef_228 (WittVector p K) 1) P ∈ IsSubmoduleAbsLePred4 p _ K (wittSubspaceDef_564 {0}) γ)
    {a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))} (ha : a ∈ P.support) : γ ≤ deg_ne_lem p (wittSubspaceDef_564 {1}) a := by
  have hinj :
      Function.Injective (WittSubspaceNs372.IsPrimeEqPred54 (dep := primeDef_54 2 (m + 1)) Fin.rev fun _ => rfl) := by
    intro v w hvw
    have h1 := congrArg (fun x : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) => x.1) hvw
    simp only [WittSubspaceNs372.IsPrimeEqPred54, Prod.mk.injEq] at h1
    exact Subtype.ext (Prod.ext (Fin.rev_injective h1.1) h1.2)
  rw [witt_eq_lem_126] at hP
  have hmem := supp_iff_lem_72.1 hP _
    (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
  rw [WittSubspaceNs372.matrix_linear_eq_lem_11036] at hmem
  have hω : (fun k => wittSubspaceDef_564 {(0 : Fin 2)} (Fin.rev k)) = wittSubspaceDef_564 {1} := by
    funext k; fin_cases k <;> simp [wittSubspaceDef_564]
  rwa [hω] at hmem

private theorem witt_subspace_eq_of_witt_matrix_lem_12 (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (e : ℕ)
    (Q : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) :
    ev K _ (abelianHeightsDef_224 p K m e) (wittMatrixDef_20 p K m B' Q) = ev K _ (WittJetPolynomials.arithmeticAction B' (abelianHeightsDef_224 p K m e)) Q := by
  rw [wittMatrixDef_20, witt_eq_lem_238 (ev K _ (abelianHeightsDef_224 p K m e))]
  refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => ?_) Q
  rw [ArtinGaloisNs1088.map, WittJetPolynomials.matrix_linear_eq_lem_50]
  exact WittJetPolynomials.witt_eq_of_matrix_lem B' (fun i => witt_eq_lem_228 (abelianHeightsDef_224 p K m e) i) l

private theorem witt_eq_lem_110 (v : Fin 3) (e : ℕ) :
    wittSubspaceDef_382 p K m v e = WittJetPolynomials.arithmeticAction (matrixDef_228 (WittVector p K) v) (abelianHeightsDef_224 p K m e) := by
  have coreArithmeticDef_2274 : ∀ {ι : Type} (z : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K (primeDef_54 3 (m + 1)))), ArtinGaloisNs1088.map (RingHom.id _) z = z :=
    fun z => by funext l; simp [ArtinGaloisNs1088.map, WittVector.map_id]
  have h := witt_eq_lem_192 (p := p) (K := K) (m := m) (RingHom.id _) v e
  rwa [coreArithmeticDef_2274, coreArithmeticDef_2274] at h

private theorem witt_subspace_le_of_mvpoly_poly_lem_50 {σ : Type} {R : MvPolynomial σ K} {u : σ} {g k : ℕ}
    (hdvd : X u ^ g ∣ X u ^ k * R) {b : σ →₀ ℕ} (hb : b ∈ R.support) : g ≤ k + b u := by
  obtain ⟨S, hS⟩ := hdvd
  have hc : (X u ^ k * R).coeff (Finsupp.single u k + b) = R.coeff b := by
    rw [X_pow_eq_monomial, coeff_monomial_mul', ite_eq_left le_self_add, add_tsub_cancel_left,
      one_mul]
  rw [hS, X_pow_eq_monomial, coeff_monomial_mul'] at hc
  split_ifs at hc with hle
  · simpa using Finsupp.single_le_iff.1 hle
  · exact absurd hc.symm (mem_support_iff.1 hb)

theorem witt_subspace_eq_lem_944 : IsWittSubspaceEqPred466 := by
  intro hex hloc diff_deriv_eq_lem_12 p _ K _ _ m D i N T hT hm hi h_card_lt_hyp
  obtain ⟨P, hP0, hPN, h_step_hyp_25710⟩ :=
    hex p K m 3 D i N T (matrixDef_228 (WittVector p K)) (by norm_num) hT hm hi h_card_lt_hyp
  refine ⟨P, hP0, hPN, Fin.forall_fin_two.2 ⟨supp_iff_lem_50.2 fun a ha => ?_, supp_iff_lem_50.2 fun a ha => ?_⟩,
    fun v e hpe => ?_⟩
  · linarith [witt_subspace_eq_of_supp_lem_2 hPN ha, witt_subspace_le_of_witt_supp_lem_6 (h_step_hyp_25710 1).1 ha]
  · linarith [witt_subspace_eq_of_supp_lem_2 hPN ha,
      supp_iff_lem_72.1 (h_step_hyp_25710 0).1 a (by rwa [witt_eq_lem_60])]
  ·
    have he : 1 ≤ e := Nat.one_le_iff_ne_zero.2 fun h => hpe (h ▸ dvd_zero p)
    have h_eq_hyp_8360 := hloc p K m e _ _ hpe ((h_step_hyp_25710 v).2 e he)
    rw [witt_subspace_eq_of_witt_matrix_lem_12] at h_eq_hyp_8360
    refine witt_subspace_iff_lem_34.2 fun I b hb => ?_
    have hd := diff_deriv_eq_lem_12 p K m (matrixDef_10 (WittVector p K) v) (matrixDef_228 (WittVector p K) v) e _ P I
      (witt_lt_lem _ v) h_eq_hyp_8360
    rw [witt_eq_lem_110] at hb
    have hle := (Nat.cast_le (α := ℝ)).2 (witt_subspace_le_of_mvpoly_poly_lem_50 hd hb)
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
    have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 I = ((absDef_436 p I 0 : ℝ) + absDef_436 p I 1) / (p : ℝ) ^ m := by
      rw [witt_subspace_eq_lem_3048, ← witt_subspace_eq_lem_2200, Nat.cast_add]
    rw [Set.mem_ofPred_eq]
    show ((e : ℝ) - 1) * D - (e + m + 1) * deg_ne_lem p 1 I ≤ (b (submoduleDef_8 m) : ℝ) / (p : ℝ) ^ m
    rw [le_div_iff₀ hq, sub_mul, IsPolyCoeffNatDegLePred6, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast [Nat.cast_sub he] at hle
    nlinarith

end Arithmetic2.WittSubspaceNs392
