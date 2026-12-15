import Proofs.PolynomialRings.DMvpolyPolyMvpoly
import Proofs.PolynomialRings.Arithmetic2PolynomialRings1122

noncomputable section
namespace Arithmetic2.D
open NumberField Polynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

theorem polynomial_rings_le_lem_272 (a N : ℕ) : 5 ≤ polynomialRingsDef_192 a N := Nat.le_add_left 5 _

theorem polynomial_rings_le_lem_1336 (a N : ℕ) : polynomial_rings_ne_zero_lem_12 a N + 1 ≤ polynomialRingsDef_192 a N := by
  unfold polynomialRingsDef_192
  generalize 100 * a ^ 2 * N ^ 4 = X
  omega

theorem polynomial_rings_le_lem_242 (a N d : ℕ) : polynomialRingsDef_192 a N ≤ polynomialRingsDef_92 a N d := by
  unfold polynomialRingsDef_92
  nlinarith [Nat.zero_le (polynomialRingsDef_192 a N)]

theorem polynomial_rings_le_lem_148 (a N d : ℕ) : 2 * d * polynomialRingsDef_192 a N ≤ polynomialRingsDef_92 a N d := by
  unfold polynomialRingsDef_92
  nlinarith [Nat.zero_le (polynomialRingsDef_192 a N)]

theorem polynomial_rings_le_lem_822 (a N d : ℕ) : 5 * d ≤ polynomialRingsDef_92 a N d := by
  have := polynomial_rings_le_lem_272 a N
  unfold polynomialRingsDef_92
  nlinarith

theorem polynomial_rings_le_lem_652 (a N d : ℕ) : 5 ≤ polynomialRingsDef_92 a N d := le_trans (polynomial_rings_le_lem_272 a N) (polynomial_rings_le_lem_242 a N d)

theorem polynomial_rings_eq_lem_874 {cont_deriv_norm_eq_lem_4 : ℕ → ℕ → ℕ → ℕ} (hF : IsMvpolyPolyDiscrExistsPred8 cont_deriv_norm_eq_lem_4) (hA : IsWittMvpolyPolyLtPred18) (hP : IsWittMvpolyPolyExistsPred28) {a N d J₀ Q : ℕ}
    (hO : MvpolyPolyDiscrStruct4 d (Fin 5) (Fin 2) 2 1 (polynomialRingsDef_92 a N d) J₀ Q) :
    CoreArithmeticNs3096 a N d ((cont_deriv_norm_eq_lem_4 a N d * (J₀ + Q + 1) : ℕ) : ℝ) := by
  intro F _ _ hd G α β lam hD s t hst
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  obtain ⟨J, ArtinGaloisNs1534, m0, z, h_step_hyp_50668, M, h_lt_hyp_1466, h_le_hyp_6572, h_le_hyp_8702, hz, hρ, hnx, hγ, prop_fld_1538, hMk, hp⟩ :=
    hF a N d J₀ Q F hd G α β lam hD s t hst hlt'
  obtain ⟨p, hpp, σ, h_not_hyp_164, hkp, -, core_arithmetic_eq_lem_15176⟩ := hO F hd J z (rho ArtinGaloisNs1534 m0) (fun _ => 0) (fun _ => polynomial_rings_ne_zero_lem_12 a N + 1)
    (fun l => h_step_hyp_50668 * wt a l) (fun _ => d * polynomial_rings_ne_zero_lem_12 a N * h_step_hyp_50668) M h_lt_hyp_1466 h_le_hyp_6572 hz hρ
    (fun j _ => ⟨le_trans (polynomial_rings_le_lem_1336 a N) (polynomial_rings_le_lem_242 a N d), hnx, by positivity, hγ⟩)
    prop_fld_1538 hMk
  have hk : polynomialRingsDef_192 a N < p := lt_of_le_of_lt (polynomial_rings_le_lem_242 a N d) hkp
  obtain ⟨ArtinGaloisNs636, h_eq_hyp_7670, coeff_ne_zero_of_val_lem⟩ := hP a N d (polynomialRingsDef_92 a N d) p σ ArtinGaloisNs1534 m0 z h_step_hyp_50668 h_le_hyp_8702 (polynomial_rings_le_lem_148 a N d) fun i => by
    obtain ⟨α', β', h_step_hyp_60558, h_step_hyp_46990, h_ne_zero_hyp_1494, matrix_linear_le_lem_662, hxz, hx, hm, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hp p (σ i) h_not_hyp_164 hkp
    exact hA a N p hk (ArtinGaloisNs1534.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β' h_step_hyp_60558 h_step_hyp_46990 h_ne_zero_hyp_1494 matrix_linear_le_lem_662 hxz hx hm matrix_linear_eq_of_mvpoly_poly_lem_12
  exact coeff_ne_zero_of_val_lem (core_arithmetic_eq_lem_15176 ArtinGaloisNs636 h_eq_hyp_7670)

theorem polynomial_rings_mem_lem_536 {constantSizeC blockSize : ℕ → ℕ} (hC : IsCardExistsPred90 constantSizeC) (hO : IsCardLePred122 blockSize) (d k : ℕ) (hk : 5 * d ≤ k) (core_arithmetic_eq_lem_1694 : 5 ≤ k) :
    ∃ 𝒯 : List WittSubspaceNs848, (∀ T ∈ 𝒯, T.MatrixLinearNs126 ∧ T.k ≤ constantSizeC (blockSize k)) ∧ ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.MatrixLinearNs622 J₀ Q) →
      MvpolyPolyDiscrStruct4 d (Fin 5) (Fin 2) 2 1 k ((J₀ + Q + 1) * constantSizeC (blockSize k)) (((Q + 1) * constantSizeC (blockSize k) + 1) * blockSize k) := by
  have hs := hO.1 k
  have h_le_hyp_916 : k ≤ blockSize k := le_trans (by nlinarith) hs
  obtain ⟨𝒯, hT, h⟩ := hC (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1 (blockSize k)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega)
  refine ⟨𝒯, hT, fun J₀ Q hH => ?_⟩
  exact hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    (by omega) (by norm_num) (by omega) (by omega) (h J₀ Q hH)

theorem polynomial_rings_prop_lem_1608 {constantSizeC blockSize : ℕ → ℕ} {cont_deriv_norm_eq_lem_4 : ℕ → ℕ → ℕ → ℕ} (hM : IsWittSubspaceExistsPred10) (hC : IsCardExistsPred90 constantSizeC) (hO : IsCardLePred122 blockSize)
    (hF : IsMvpolyPolyDiscrExistsPred8 cont_deriv_norm_eq_lem_4) (hA : IsWittMvpolyPolyLtPred18) (hP : IsWittMvpolyPolyExistsPred28) : IsPolynomialRingsExistsPred120 := by
  intro a N d
  obtain ⟨𝒯, hT, h⟩ := polynomial_rings_mem_lem_536 hC hO d (polynomialRingsDef_92 a N d) (polynomial_rings_le_lem_822 a N d) (polynomial_rings_le_lem_652 a N d)
  obtain ⟨J₀, Q, hH⟩ := abs_exists_lem_18 hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, polynomial_rings_eq_lem_874 hF hA hP (h J₀ Q hH)⟩

end Arithmetic2.D

namespace Arithmetic2.D

def ComplexAnalyticNs58 (B blockSize : ℕ → ℕ) (cont_deriv_norm_eq_lem_4 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cont_deriv_norm_eq_lem_4 a N d * (B (blockSize (polynomialRingsDef_92 a N d)) + (B (blockSize (polynomialRingsDef_92 a N d)) + 1) * blockSize (polynomialRingsDef_92 a N d) + 1)

theorem polynomial_rings_prop_lem_1460 {B blockSize : ℕ → ℕ} {cont_deriv_norm_eq_lem_4 : ℕ → ℕ → ℕ → ℕ} (hB : IsCardLePred14 B) (hO : IsCardLePred122 blockSize)
    (hF : IsMvpolyPolyDiscrExistsPred8 cont_deriv_norm_eq_lem_4) (hA : IsWittMvpolyPolyLtPred18) (hP : IsWittMvpolyPolyExistsPred28) : IsPolynomialRingsEqPred228 (ComplexAnalyticNs58 B blockSize cont_deriv_norm_eq_lem_4) := by
  intro a N d
  have h5 := polynomial_rings_le_lem_652 a N d
  have h_step_hyp_24122 := polynomial_rings_le_lem_822 a N d
  generalize hk : polynomialRingsDef_92 a N d = k at h5 h_step_hyp_24122
  have hs := hO.1 k
  have h_le_hyp_916 : k ≤ blockSize k := le_trans (by nlinarith) hs
  have hc : MvpolyPolyDiscrStruct4 d (Fin 5) (Fin 2) 2 1 k (B (blockSize k)) ((B (blockSize k) + 1) * blockSize k) :=
    hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
      (by omega) (by norm_num) (by omega) (by omega)
      (hB _ _ _ _ _ _ (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega))
  subst hk
  exact polynomial_rings_eq_lem_874 hF hA hP hc

end Arithmetic2.D
