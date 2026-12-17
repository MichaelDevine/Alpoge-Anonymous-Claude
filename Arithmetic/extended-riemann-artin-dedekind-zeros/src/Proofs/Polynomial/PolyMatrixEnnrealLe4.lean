module
public import Proofs.Polynomial.PolyMatrixEnnreal2
public import Proofs.Polynomial.PolyMatrixEnnrealLe2

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs1905.PolyMatrixNs30
open aux_sym_4249 aux_sym_4249.aux_sym_10033 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs1905
open aux_sym_10207.AuxNs869

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {F G : K[X]} {𝔟 : AuxNs4727 M}

theorem nnreal_le_of_poly_lem
    (H : ∀ (F G : K[X]) (𝔟 : AuxNs4727 M), IsCoprime F G → 1 ≤ aux_sym_6382 F G → 𝔟.AuxNs586 →
      polyCoeffEvalDef_11 F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) → ∀ z : M.F,
        (aux_sym_7900 ((0 : K) : OnePoint K) (aux_sym_6382 F G) (aux_sym_5435 (polyCoeffEvalDef_11 F G ((0 : K) : OnePoint K)) F G) : ℝ) * 𝔟.aux_sym_281 (aux_sym_439 (polyCoeffEvalDef_11 F G ((0 : K) : OnePoint K))) z ≤
          (polyDef_86 F G (aux_sym_6382 F G) 𝔟).aux_sym_281 (aux_sym_439 ((0 : K) : OnePoint K)) ((aux_sym_7900 ((0 : K) : OnePoint K) (aux_sym_6382 F G) (aux_sym_5435 (polyCoeffEvalDef_11 F G ((0 : K) : OnePoint K)) F G) : ℝ≥0) • z))
    (hFG : IsCoprime F G) (hδ : 1 ≤ aux_sym_6382 F G) (h_step_1602 : 𝔟.AuxNs586) (s : OnePoint K) (z : M.F) :
    (aux_sym_7900 s (aux_sym_6382 F G) (aux_sym_5435 (polyCoeffEvalDef_11 F G s) F G) : ℝ) * 𝔟.aux_sym_281 (aux_sym_439 (polyCoeffEvalDef_11 F G s)) z ≤
      (polyDef_86 F G (aux_sym_6382 F G) 𝔟).aux_sym_281 (aux_sym_439 s) ((aux_sym_7900 s (aux_sym_6382 F G) (aux_sym_5435 (polyCoeffEvalDef_11 F G s) F G) : ℝ≥0) • z) := by
  classical
  have hF : F.natDegree ≤ aux_sym_6382 F G := le_max_left _ _
  have hG : G.natDegree ≤ aux_sym_6382 F G := le_max_right _ _
  obtain ⟨β, hβ⟩ := aux_eq_lem_11587 s
  obtain ⟨α, hα⟩ := aux_eq_lem_11587 (polyCoeffEvalDef_11 F G s)
  have base := fun (N : Finset Unit) (A : ℕ) => of_poly_finset_lem β (fun _ : Unit => A) N
    (fun _ => ((0 : K) : OnePoint K)) (fun _ => polyCoeffEvalDef_11 F G s) hFG
  have h_step_50276 := (base ∅ 0).1
  have fibre := fun (N : Finset Unit) (A : ℕ) => of_poly_finset_lem_6 α⁻¹ (fun _ : Unit => A) N
    (fun _ => ((0 : K) : OnePoint K)) (fun _ => polyCoeffEvalDef_11 F G s) h_step_50276
  set aux_sym_5369 := polyFinsetCoeffDef_14 β (aux_sym_6382 F G) F with aux_sym_2568
  set aux_sym_10825 := polyFinsetCoeffDef_14 β (aux_sym_6382 F G) G with aux_sym_4939
  set aux_sym_4354 := C ((α⁻¹ : GL (Fin 2) K) 1 0) * aux_sym_10825 + C ((α⁻¹ : GL (Fin 2) K) 1 1) * aux_sym_5369 with aux_sym_4641
  set G2 := C ((α⁻¹ : GL (Fin 2) K) 0 0) * aux_sym_10825 + C ((α⁻¹ : GL (Fin 2) K) 0 1) * aux_sym_5369 with aux_sym_7803
  have h_step_53324 : IsCoprime aux_sym_4354 G2 := (fibre ∅ 0).1
  have aux_sym_6647 : (α⁻¹ : GL (Fin 2) K) • polyCoeffEvalDef_11 F G s = ((0 : K) : OnePoint K) := by
    rw [← hα, inv_smul_smul]
  have aux_sym_1515 : polyCoeffEvalDef_11 aux_sym_4354 G2 ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) := by
    rw [(fibre ∅ 0).2.2, (base ∅ 0).2.2, hβ, aux_sym_6647]
  have h_step_40436 : aux_sym_6382 aux_sym_5369 aux_sym_10825 = aux_sym_6382 F G := by
    have := (base ∅ 0).2.1
    rw [eq_of_poly_lem_121, eq_of_poly_lem_121] at this
    omega
  have h_step_23302 : aux_sym_6382 aux_sym_4354 G2 = aux_sym_6382 F G := by
    have := (fibre ∅ 0).2.1
    rw [eq_of_poly_lem_121, eq_of_poly_lem_121] at this
    omega
  have hδ2 : 1 ≤ aux_sym_6382 aux_sym_4354 G2 := h_step_23302 ▸ hδ
  have h_step_26621 : aux_sym_7900 s (aux_sym_6382 F G) (aux_sym_5435 (polyCoeffEvalDef_11 F G s) F G) =
      aux_sym_7900 ((0 : K) : OnePoint K) (aux_sym_6382 aux_sym_4354 G2) (aux_sym_5435 ((0 : K) : OnePoint K) aux_sym_4354 G2) := by
    apply eq_of_poly_lem_144 (ne_zero_of_poly_lem_9 hFG hδ _) (ne_zero_of_poly_lem_9 h_step_53324 hδ2 _)
    have h1 := (base Finset.univ (aux_sym_7900 s (aux_sym_6382 F G) (aux_sym_5435 (polyCoeffEvalDef_11 F G s) F G) +
      aux_sym_7900 ((0 : K) : OnePoint K) (aux_sym_6382 aux_sym_4354 G2) (aux_sym_5435 ((0 : K) : OnePoint K) aux_sym_4354 G2))).2.1
    have h2 := (fibre Finset.univ (aux_sym_7900 s (aux_sym_6382 F G) (aux_sym_5435 (polyCoeffEvalDef_11 F G s) F G) +
      aux_sym_7900 ((0 : K) : OnePoint K) (aux_sym_6382 aux_sym_4354 G2) (aux_sym_5435 ((0 : K) : OnePoint K) aux_sym_4354 G2))).2.1
    rw [finset_eq_of_poly_lem_3, finset_eq_of_poly_lem_3] at h1 h2
    simp only [hβ, aux_sym_6647] at h1 h2
    omega
  have hB : polyDef_86 aux_sym_4354 G2 (aux_sym_6382 F G) (𝔟.aux_sym_1354 α) = (polyDef_86 F G (aux_sym_6382 F G) 𝔟).aux_sym_1354 β := by
    apply AuxNs4727.ext
    funext e
    show AuxStruct302.iSupProdDef (polyISupDef_2 aux_sym_4354 G2 (aux_sym_6382 F G) (𝔟.aux_sym_1354 α).b) e =
      ((polyISupDef_2 F G (aux_sym_6382 F G) 𝔟.b).iSupProdDef e).map (matrixDef_277 (β : Matrix (Fin 2) (Fin 2) K) e)
    rw [matrix_lem_35]
    congr 1
    funext e'
    exact (matrix_of_poly_lem_4 α β hF hG rfl rfl 𝔟.b e').symm
  have hfin : (𝔟.aux_sym_1354 α).AuxNs586 := (AuxNs4727.aux_iff_lem_93 𝔟 α).2.1.2 h_step_1602
  have hH := H aux_sym_4354 G2 (𝔟.aux_sym_1354 α) h_step_53324 hδ2 hfin aux_sym_1515 z
  rw [aux_sym_1515, ← h_step_26621, h_step_23302, hB, MatrixDetNs23.aux_eq_lem_10948, MatrixDetNs23.aux_eq_lem_10948, hβ, hα] at hH
  exact hH

end aux_sym_10207.AuxNs1905.PolyMatrixNs30
