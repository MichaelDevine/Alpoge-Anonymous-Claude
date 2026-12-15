import Proofs.CoreArithmetic.Data2Done
import Proofs.MatrixLinear.ArtinGaloisNs1314CoeffTotDeg
import Proofs.ArtinGalois.ArtinGaloisNs1314ArtinGaloisEqPart7
import Proofs.ArtinGalois.ArtinGaloisNs1314ConvexMeasure16
import Proofs.ArtinGalois.ArtinGaloisNs1314PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs1314Abs
import Proofs.ArtinGalois.ArtinGaloisNs1314ArtinGaloisNs44

noncomputable section

namespace Arithmetic2.Parshin.Data2.ArtinGaloisNs1314

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem artin_galois_prop_lem_2746 (hN : IsCoreArithmeticExistsPred244) (g : ℕ) :
    ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℕ, IsArtinGaloisLePred116 g n₀ n₁ A := by
  obtain ⟨n₀, n₁, h0, h1, h2, A, hA⟩ := hN g
  refine ⟨n₀, n₁, h0, h1, h2, ⌈A⌉₊, ?_⟩
  intro L Ω F _ _ _ _ _ _ t ht X β hg2 s b hb hg r J κ u ξ G q δ θ hδ hθ hξ hc hc' ε hε
  obtain ⟨S, M, P, w, h3, h_eq_hyp_9622, h4⟩ := hA L Ω F t ht X β hg2 s b hb hg r κ.ν κ.m u ξ G q κ.α δ θ κ.core_arithmetic_le_lem_3252 κ.matrix_linear_lt_lem_4
    κ.witt_subspace_le_lem_100 κ.witt_subspace_le_lem_304 hδ hθ hξ hc hc' ε hε
  refine ⟨S, M, P, w, h3, h_eq_hyp_9622, h4.trans ?_⟩
  rw [WittSubspaceNs18.z]
  have : A * δ ≤ (⌈A⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.le_ceil A) hδ
  linarith

theorem matrix_det_prod_exists_lem (hN : IsCoreArithmeticExistsPred244) (hL : CoreArithmeticNs172) (hS : IsMatrixLinearExistsPred472) (hF : CoreArithmeticNs94) : IsMvpolyPolyExistsPred52 := by
  intro g n hg
  obtain ⟨n₀, n₁, h0, h1, h2, A', hA'⟩ := artin_galois_prop_lem_2746 hN g
  obtain ⟨N, A₀, hA₀, hSt⟩ := hS g n n₀ n₁ hg h0 h1
  have cardDef_78 := fun (J m s n' : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (ε : ℝ) (hm : 2 ≤ m) (hε : 0 < ε) =>
    hF g n n₀ n₁ A' N ((N + 1) ^ 2) J m s n' A₀ ε p hA₀ hA' hm hε
  refine ⟨n₀, n₁, N, A₀, h0, h1, h2,
    fun J m s n' p ε => if h : 2 ≤ m ∧ 0 < ε then Classical.choose (cardDef_78 J m s n' p ε h.1 h.2) else 0, ?_⟩
  intro F K _ _ _ _ _ _ C h_step_hyp_21130
  obtain ⟨L, X, s, b, e, hX, h_step_hyp_57186⟩ := hSt F K C h_step_hyp_21130
  have h_step_hyp_23306 : ConvexMeasureNs1206 X s 1 ((N + 1) ^ 2) := (artin_galois_le_lem_2206 hX.card 1).2 _ le_rfl
  obtain ⟨f, hf⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch h_step_hyp_23306).1 h_step_hyp_21130 hg
  obtain ⟨Z, V, hV⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch h_step_hyp_23306).2 f hf
  refine ⟨X, s, b, e, V, h_step_hyp_57186, ⟨f, Z, hf.1, hf.2, fun E _ _ _ T IsConvexMeasureExistsPred82 => (hV.2 E T IsConvexMeasureExistsPred82).2.ge⟩, ?_⟩
  intro J m hm r n' p u hu ε hε
  have key := Classical.choose_spec (cardDef_78 J m s n' p ε hm hε) F K C L X b e r u f Z V hX le_rfl hV h_step_hyp_57186.height hu
  beta_reduce
  rw [dif_pos ⟨hm, hε⟩]
  exact key

theorem done (k : ArtinGaloisNs206) (n : IsCoreArithmeticEqPred2592) (v : Val.CoreArithmeticNs134) (p : WittSubspaceNs2.WittSubspaceNs188) (t : LinearRecurrenceNs8.CoreArithmeticNs134) (s : CoreArithmeticNs48.CoreArithmeticNs134)
    (l : IsCoreArithmeticEqPred1098) (f : IsCoreArithmeticEqZeroPred14) : IsMvpolyPolyExistsPred52 :=
  have re := polynomial_rings_eq_lem_5158 k.polynomial_rings_mem_of_has_deriv_deriv_lem v.coreArithmeticDef_992
  have core_arithmetic_eq_lem_16174 := artin_galois_eq_lem_6378 k.polynomial_rings_mem_of_has_deriv_deriv_lem v.val_fld_5240 re (artin_galois_eq_lem_1516 k.polynomial_rings_mem_of_has_deriv_deriv_lem v re) (artin_galois_eq_lem_7402 k.polynomial_rings_mem_of_has_deriv_deriv_lem v v.val_fld_5476 (artin_galois_lt_lem_44 v.poly) re)
  have en := artin_galois_eq_lem_3558 k.polynomial_rings_mem_of_has_deriv_deriv_lem v.coreArithmeticDef_992
  have no := convex_measure_eq_lem_5998 t.polynomial_rings_eq_lem_4394 core_arithmetic_eq_lem_16174
  have ce := artin_galois_eq_lem_5304 l.1 t core_arithmetic_eq_lem_16174 (matrix_linear_eq_lem_4740 k.polynomial_rings_mem_of_has_deriv_deriv_lem t re)
  have mvpolyPolyDef_720 := matrix_linear_eq_lem_1806 k.polynomial_rings_mem_of_has_deriv_deriv_lem re
  have matrix_linear_le_lem_368 := artin_galois_eq_lem_212 t (artin_galois_eq_lem_3088 t)
  have ta := artin_galois_prop_lem_2020 t.polynomial_rings_eq_lem_4394
  have mvpoly_poly_ideal_mem_lem_34 := witt_subspace_eq_lem_3100 v.val_fld_5240 p
  have matrixLinearDef_1624 := artin_galois_le_lem_1310 k.polynomial_rings_mem_of_has_deriv_deriv_lem v.coreArithmeticDef_992 t.polynomial_rings_eq_lem_4394
  have mvpolyPolyDef_182 := sum_eq_lem_1562 t.polynomial_rings_eq_lem_4394 (artin_galois_eq_lem_8478 k.polynomial_rings_mem_of_has_deriv_deriv_lem v.coreArithmeticDef_992 re) (artin_galois_eq_lem_7600 k.polynomial_rings_mem_of_has_deriv_deriv_lem v v.val_fld_5476 re)
  have deriv_norm_integral_le_lem_2 := artin_galois_eq_lem_9398 s
  matrix_det_prod_exists_lem l.2.2.2 (coreArithmeticDef_2498 t s en matrix_linear_le_lem_368 matrixLinearDef_1624)
    (matrix_linear_le_lem_1594 p t s (artin_galois_eq_lem_6656 s (artin_galois_eq_lem_9016 k.polynomial_rings_mem_of_has_deriv_deriv_lem k.val_fld_4818) mvpolyPolyDef_182) deriv_norm_integral_le_lem_2 (combinatorics_graph_le_lem_2680 s mvpolyPolyDef_182 deriv_norm_integral_le_lem_2) (artin_galois_eq_lem_4488 t s core_arithmetic_eq_lem_16174 en matrix_linear_le_lem_368 deriv_norm_integral_le_lem_2))
    (finish p s ta (artin_galois_le_lem_1144 s) (tot_deg_ne_zero_lem_2 k.val_fld_1726 t s mvpoly_poly_ideal_mem_lem_34 (artin_galois_eq_lem_3738 t (artin_galois_eq_lem_3088 t) matrix_linear_le_lem_368) ta
      (polynomial_rings_eq_lem_2166 k n l.1 l.2.2.1 f ce mvpolyPolyDef_720 ta (artin_galois_eq_lem_8956 k.polynomial_rings_mem_of_has_deriv_deriv_lem) (artin_galois_eq_lem_5374 k.val_fld_1726 l.2.1 t core_arithmetic_eq_lem_16174)) (artin_galois_le_lem_1144 s)) (artin_galois_eq_lem_3102 p mvpoly_poly_ideal_mem_lem_34)
      (IsAbsPropPred t.polynomial_rings_eq_lem_4394 core_arithmetic_eq_lem_16174 no ce mvpolyPolyDef_720 mvpoly_poly_ideal_mem_lem_34 matrixLinearDef_1624) (artin_galois_eq_lem_10554 k.polynomial_rings_mem_of_has_deriv_deriv_lem s mvpolyPolyDef_182) (artin_galois_eq_lem_994 s en no) (artin_galois_eq_lem_6730 l.1 s core_arithmetic_eq_lem_16174 en no))

end Arithmetic2.Parshin.Data2.ArtinGaloisNs1314
