import Proofs.CoreArithmetic.DComputableEqPred84

namespace Arithmetic2.D

theorem core_arithmetic_prop_of_computable_lem_36 {B blockSize : ℕ → ℕ} {cont_deriv_norm_eq_lem_4 : ℕ → ℕ → ℕ → ℕ} (hE : IsComputableEqPred84) (artinGaloisDef_92 : Computable B)
    (h_mem_hyp_3274 : Computable blockSize) (cc : Computable fun q : ℕ × ℕ × ℕ => cont_deriv_norm_eq_lem_4 q.1 q.2.1 q.2.2) (hB : IsCardLePred14 B)
    (hO : IsCardLePred122 blockSize) (hF : IsMvpolyPolyDiscrExistsPred8 cont_deriv_norm_eq_lem_4) (hA : IsWittMvpolyPolyLtPred18) (hP : IsWittMvpolyPolyExistsPred28) : IsComputableExistsPred124 :=
  ⟨ComplexAnalyticNs58 B blockSize cont_deriv_norm_eq_lem_4, hE B blockSize cont_deriv_norm_eq_lem_4 artinGaloisDef_92 h_mem_hyp_3274 cc, polynomial_rings_prop_lem_1460 hB hO hF hA hP⟩

end Arithmetic2.D
