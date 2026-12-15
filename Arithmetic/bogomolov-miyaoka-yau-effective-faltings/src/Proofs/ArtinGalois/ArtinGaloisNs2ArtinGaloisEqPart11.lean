import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred16
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

theorem artin_galois_eq_lem_138 : IsMatrixLinearEqPred924 := by
  intro k abs_exists_lem_148 convexMeasureDef_662 hT hB hN hG L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076 h B z hI hn ε e M hε he hM
  have := hK.closed
  have mvpolyPolySumDef_62 := k.artin_galois_eq_lem_4804 hb
  obtain ⟨⟨m, hm⟩, -, hm'⟩ := hT L Ω t hb _ ν h.val_fld_1726 ε hε
  have hg := hG L Ω K t x hb hK A A' hA r κ ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076 h ε e m M he hm hM
  have hf : IsMatrixLinearLePred8 L Ω B (convex_measure_eq_lem_120 K t) := by
    rw [convex_measure_eq_lem_120, IsSubmoduleIffPred, dif_pos ⟨1, by simp, one_ne_zero⟩]
    exact hI.core_arithmetic_eq_lem_8186 _
  have top : ∀ N, B N (M (.last _) - D) = B N (PolynomialRingsNs2010 - PolynomialRingsNs1076) := fun N =>
    (abs_exists_lem_148.statement_type_bridge L Ω K t x hb hK B hI N _).1 _ 1 one_ne_zero fun V hV => by
      obtain ⟨b, hV⟩ := (abs_exists_lem_148.under L Ω t hb K V).1.1 hV
      obtain ⟨u, hu⟩ := (convexMeasureDef_662 K V).1 (PolynomialRingsNs2010 - PolynomialRingsNs1076)
      exact ⟨u, ((hg b V hV).1 u).2 hu, by rwa [one_mul]⟩
  have two : ∀ (i : Fin (r + 1)) N, IsMatrixLinearLePred8 L Ω B N → matrix_linear_eq_lem_192 (Ω := Ω) ν ε i * B N (convex_measure_eq_lem_120 K t) ≤ B N (M i.castSucc - D) ∧
      B N (M i.castSucc - D) ≤ matrix_linear_eq_lem_192 (Ω := Ω) ν ε i * B N (convex_measure_eq_lem_120 K t) + B N PolynomialRingsNs1076 := fun i N hN => by
    obtain ⟨h0, h1, h2⟩ := hm' m hm i
    have e1 : (fun b => -matrixLinearDef_900 (b.1 (m b i i)⁻¹)) = (-1 : ℝ) • fun b : ArtinGaloisDefsNs6 L t => -matrixLinearDef_900 (b.1 (m b i i)) :=
      funext fun b => by simp [log_le_lem_40]
    have p1 := hB L Ω K t x hb hK B N _ (fun b => m b i i) hN h0 h1 fun b V hV u hu => ((hg b V hV).2.1 i u).1 hu
    have p2 := hB L Ω K t x hb hK B N _ (fun b => (m b i i)⁻¹) hN (fun b => inv_ne_zero (h0 b))
      (e1 ▸ mvpolyPolySumDef_62.map₂ (fun u _ => (-1 : ℝ) * u) _ _ (by simp) h1 h1) fun b V hV u hu => ((hg b V hV).2.1 i u).2 hu
    rw [e1, mvpolyPolySumDef_62.val_fld_2324.smul _ _ h1, map_sub] at p2
    rw [h2] at p1 p2
    exact ⟨p1, by linarith⟩
  have artinGaloisDef_670 : ∀ i : Fin (r + 1), B (convex_measure_eq_lem_120 K t) (M i.castSucc - D) = 0 := fun i => by
    have := two i _ hf
    rw [hn.artin_galois_prop_of_ideal_lem_22, hn.IsArtinGaloisExistsPred252] at this
    linarith [this.1, this.2]
  refine ⟨by rw [top, map_sub, hn.MatrixLinearNs1342, sub_zero], by rw [top, map_sub, hn.IsArtinGaloisExistsPred252, sub_zero], fun i => ⟨?_, artinGaloisDef_670 i⟩,
    fun a ha ha' => ?_⟩
  · have := two i _ hn.val_fld_2798
    rw [hn.MatrixLinearNs1342, hI.symm PolynomialRingsNs2010 (convex_measure_eq_lem_120 K t)] at this
    linarith [this.1, this.2]
  have low : ∀ i : Fin r, B (M i.castSucc.castSucc - D) (M i.castSucc.castSucc - D) = 0 := fun i => by
    rw [(abs_exists_lem_148.statement_type_bridge L Ω K t x hb hK B hI _ _).2 _ (hm' m hm i.castSucc).2.1 fun b =>
      ⟨_, (neg_neg _).symm, fun V hV => (hg b V hV).2.2 a ha (fun e => ha' b e V hV) i⟩, hI.symm, artinGaloisDef_670, mul_zero]
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := hN L Ω K t x hb hK B hI _ r G e M hM
  have t1 : B (M (.last _) - D) (M (.last _) - D) = B PolynomialRingsNs2010 PolynomialRingsNs2010 + B PolynomialRingsNs1076 PolynomialRingsNs1076 := by
    rw [top, hI.symm, top]
    simp only [map_sub, LinearMap.sub_apply, hn.MatrixLinearNs1342, hI.symm PolynomialRingsNs1076 PolynomialRingsNs2010]
    ring
  have t2 : B (M (.last _)) PolynomialRingsNs1076 = -B PolynomialRingsNs1076 PolynomialRingsNs1076 := by
    have := top PolynomialRingsNs1076
    rw [map_sub, map_sub, hI.symm PolynomialRingsNs1076 D, hI.symm PolynomialRingsNs1076 PolynomialRingsNs2010, hn.PolynomialRingsNs1028, hn.MatrixLinearNs1342, hI.symm PolynomialRingsNs1076 (M _)] at this
    linarith
  have a2 := (two (.last r) _ polynomial_rings_not_lem_24).1
  have a1 := (two (.last r) _ n1).2
  have a0 := (two (.last r) _ hn.val_fld_5248).2
  have a3 := artinGaloisDef_670 (.last r)
  rw [hI.symm, LinearMap.map_sub₂] at a3
  rw [LinearMap.map_add₂, LinearMap.map_add₂] at a2
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ => low i, t1, LinearMap.map_sub₂]
  rw [hn.PolynomialRingsNs1028, ← sub_eq_zero.1 a3] at a0
  linarith [hn.coreArithmeticDef_2528]

end Arithmetic2.Parshin.ArtinGaloisNs2
