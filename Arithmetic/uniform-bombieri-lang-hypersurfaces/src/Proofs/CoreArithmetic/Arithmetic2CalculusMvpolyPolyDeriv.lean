module
public import Proofs.CoreArithmetic.Arithmetic2Mono

@[expose] public section

noncomputable section
namespace Arithmetic2
open WittSubspaceNs70

section Calculus
variable {α : Type} [Primcodable α] {f g : α → ℕ}
theorem mvpoly_poly_deriv_exists_lem_52 (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg
theorem matrix_det_eq_zero_lem_2 (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem computable_eq_lem (hf : Computable f) (hg : Computable g) : Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem computable_eq_lem_58 (c : ℕ) : Computable fun _ : α => c := Computable.const c

theorem computable_eq_lem_1102 {d t : α → ℕ} (hd : Computable d) (ht : Computable t) : Computable fun a => matrixLinearDef_1332 (d a) (t a) :=
  matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 22) (mvpoly_poly_deriv_exists_lem_52 ht (computable_eq_lem_58 2))) (computable_eq_lem (computable_eq_lem_58 2) (mvpoly_poly_deriv_exists_lem_52 hd (computable_eq_lem_58 2)))
theorem computable_eq_lem_800 (s : ℕ) {d t : α → ℕ} (hd : Computable d) (ht : Computable t) : Computable fun a => idealNormIdealDiscrDef_2 s (d a) (t a) :=
  matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 (40 * (s + 1))) (mvpoly_poly_deriv_exists_lem_52 ht (computable_eq_lem_58 2))) (computable_eq_lem (computable_eq_lem_58 2) (mvpoly_poly_deriv_exists_lem_52 hd (computable_eq_lem_58 2)))
theorem computable_eq_lem_136 (s : ℕ) {d r l m κ : α → ℕ} (hd : Computable d) (hr : Computable r) (hl : Computable l)
    (hm : Computable m) (hκ : Computable κ) : Computable fun a => polynomial_rings_eq_lem_3802 (d a) (r a) s (l a) (m a) (κ a) :=
  matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 100) hd) (computable_eq_lem hr (computable_eq_lem_58 4)))
    (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 8) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 hm (computable_eq_lem_58 1)) (computable_eq_lem_58 2))) (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hl (computable_eq_lem_58 s)) (computable_eq_lem_58 1)))
      (matrix_det_eq_zero_lem_2 (computable_eq_lem (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 8) hd) (mvpoly_poly_deriv_exists_lem_52 hd (computable_eq_lem_58 1))) (mvpoly_poly_deriv_exists_lem_52 hκ (computable_eq_lem_58 1))))
theorem computable_eq_lem_372 {cF : ℕ → ℕ → ℕ} (hc : Computable₂ cF) {d t J Q : α → ℕ} (hd : Computable d) (ht : Computable t)
    (matrix_eq_zero_lem_168 : Computable J) (hQ : Computable Q) : Computable fun a => coreArithmeticDef_1432 cF (d a) (t a) (J a) (Q a) :=
  mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_1102 hd ht) (hc.comp hd (computable_eq_lem_1102 hd ht))) matrix_eq_zero_lem_168) hQ) (computable_eq_lem_58 1)
end Calculus

theorem core_arithmetic_prop_of_computable_lem_12 {constantSizeC blockSize : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (mvpoly_poly_coeff_le_lem_92 : Computable constantSizeC) (h_mem_hyp_3274 : Computable blockSize)
    (cc : Computable₂ cF) (hM : IsSubmodulePrimeComputableExistsPred) (hE : IsComputableExistsPred222) (hC : IsCardExistsPred90 constantSizeC) (hO : IsCardLePred122 blockSize)
    (hF : IsFinrankLePred54 cF) (hA : MvpolyPolyPrimeStruct16) (hG : ArtinGaloisNs760) : AbcStatement.IsComputableExistsPred148 := by
  obtain ⟨B, artinGaloisDef_92, coreArithmeticDef_2210, hB⟩ := hM
  obtain ⟨s, supp_coeff_eq_lem_2, kf, cm, coreArithmeticDef_926, hs⟩ := hE
  let k : ℕ → ℕ → ℕ := fun d t => polynomial_rings_eq_lem_3802 d (matrixLinearDef_1332 d t) s (idealNormIdealDiscrDef_2 s d t) (supp_coeff_eq_lem_2 (idealNormIdealDiscrDef_2 s d t)) (kf (idealNormIdealDiscrDef_2 s d t))
  have cl := computable_eq_lem_800 s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  have hk : Computable fun a : ℕ × ℕ => k a.1 a.2 :=
    computable_eq_lem_136 s Computable.fst (computable_eq_lem_1102 Computable.fst Computable.snd) cl (cm.comp cl) (coreArithmeticDef_926.comp cl)
  have h1 : Computable fun a : ℕ × ℕ => blockSize (k a.1 a.2) := h_mem_hyp_3274.comp hk
  have h2 : Computable fun a : ℕ × ℕ => constantSizeC (blockSize (k a.1 a.2)) := mvpoly_poly_coeff_le_lem_92.comp h1
  have h3 : Computable fun a : ℕ × ℕ => B (constantSizeC (blockSize (k a.1 a.2))) := artinGaloisDef_92.comp h2
  refine ⟨fun d t => coreArithmeticDef_1432 cF d t ((B (constantSizeC (blockSize (k d t))) + B (constantSizeC (blockSize (k d t))) + 1) * constantSizeC (blockSize (k d t)))
    (((B (constantSizeC (blockSize (k d t))) + 1) * constantSizeC (blockSize (k d t)) + 1) * blockSize (k d t)),
    computable_eq_lem_372 cc Computable.fst Computable.snd (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 h3 h3) (computable_eq_lem_58 1)) h2)
      (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 h3 (computable_eq_lem_58 1)) h2) (computable_eq_lem_58 1)) h1), fun d t => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact core_arithmetic_eq_zero_lem_680 _ _
  obtain ⟨𝒯, hT, h⟩ := core_arithmetic_mem_lem_326 hC hO hF hA hG hd (hs (idealNormIdealDiscrDef_2 s d t))
  exact h _ _ fun T hT' => (hB T (hT T hT').1).mono (coreArithmeticDef_2210 (hT T hT').2) (coreArithmeticDef_2210 (hT T hT').2)

end Arithmetic2
