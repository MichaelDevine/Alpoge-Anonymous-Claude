module
public import Proofs.PolynomialRings.WittSubspaceNs66MatrixLinearNs598
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySupp
public import Proofs.PolynomialRings.PolynomialRingsNs12ArtinGalois1126
public import Proofs.WittSubspace.WittSubspaceNs804SumEqMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.AbelianHeightsNs502
open MvPolynomial NumberField AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.MatrixLinearNs1664 (padicNormAbsPrimeDef)
open Fintype (card)
open Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.AbelianHeightsNs502.PolynomialRingsNs12 Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.AbelianHeightsNs502.WittSubspaceNs804

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}

theorem abelian_heights_le_lem_496 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) : (a + b + 2) ^ 100 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold coreArithmeticDef_1626
  refine Nat.pow_le_pow_right (by omega) ?_
  calc 100 = 10 ^ 2 := by norm_num
    _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2

theorem witt_subspace_le_lem_236 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) : b + 2 ≤ G b := by
  have h1 := abelian_heights_le_lem_496 hG b
  have h2 : a + b + 2 ≤ (a + b + 2) ^ 100 := Nat.le_self_pow (by norm_num) _
  omega

theorem core_arithmetic_le_lem_2840 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) : 1000 ≤ G b := by
  have h1 := abelian_heights_le_lem_496 hG b
  have h2 : 2 ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) 100
  have h3 : 1000 ≤ 2 ^ 100 := by norm_num
  omega

theorem core_arithmetic_le_lem_262 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) : ∀ (k b : ℕ), b ≤ G^[k] b
  | 0, _ => le_rfl
  | k + 1, b => by
    rw [Function.iterate_succ_apply]
    exact (show b ≤ G b by have := witt_subspace_le_lem_236 hG b; omega).trans (core_arithmetic_le_lem_262 hG k (G b))

theorem abelian_heights_le_lem_1136 {a : ℕ} {G G' : ℕ → ℕ} (h : CoreArithmeticNs24 a G G') {i : ℕ} (hi : i ≤ 9) (b : ℕ) :
    G^[i] b ≤ G' b := by
  have e : G^[9] b = G^[i] (G^[9 - i] b) := by
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  calc G^[i] b ≤ G^[i] (G^[9 - i] b) := (h.1.1.iterate i) (core_arithmetic_le_lem_262 h.1 _ _)
    _ = G^[9] b := e.symm
    _ ≤ G' b := h.2 b

theorem polynomial_rings_le_lem_1680 {a : ℕ} {G G' : ℕ → ℕ} (h : CoreArithmeticNs24 a G G') (b : ℕ) : G b ≤ G' b :=
  abelian_heights_le_lem_1136 h (i := 1) (by norm_num) b

theorem abelian_heights_le_lem_58 (b k : ℕ) : b ^ k ≤ 2 ^ (b * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le k

theorem abelian_heights_le_lem_812 (v : ℕ) : v + 4 ≤ (v + 2) ^ 2 := by nlinarith

theorem abelian_heights_le_lem_304 {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) : x + y ≤ x * y := by nlinarith

theorem abelian_heights_le_lem_286 {a : ℕ} {G G' : ℕ → ℕ} (h : CoreArithmeticNs24 a G G') (g : ℕ) :
    (a + G (G (G g)) + 4) ^ 8 ≤ G' g := by
  have h3 : a + G (G (G g)) + 4 ≤ (a + G (G (G g)) + 2) ^ 2 := abelian_heights_le_lem_812 _
  have h1 := abelian_heights_le_lem_496 h.1 (G (G (G g)))
  have h2 : G (G (G (G g))) ≤ G' g := abelian_heights_le_lem_1136 h (i := 4) (by norm_num) g
  calc (a + G (G (G g)) + 4) ^ 8 ≤ ((a + G (G (G g)) + 2) ^ 2) ^ 8 := Nat.pow_le_pow_left h3 8
    _ = (a + G (G (G g)) + 2) ^ 16 := by ring
    _ ≤ (a + G (G (G g)) + 2) ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ G' g := h1.trans h2

theorem abelian_heights_le_lem_932 (M Q : ℕ) (hQ : M + 4 ≤ Q) :
    PolynomialRingsNs86.matrixLinearDef_702 M M ≤ 2 ^ (8 * Q ^ 4) := by
  unfold PolynomialRingsNs86.matrixLinearDef_702
  refine (abelian_heights_le_lem_58 _ _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have := Nat.pow_le_pow_left (show M + 2 ≤ Q by omega) 3
  calc (M + M + 3) * (4 * (M + 2) ^ 3) ≤ (2 * Q) * (4 * Q ^ 3) := Nat.mul_le_mul (by omega) (by omega)
    _ = 8 * Q ^ 4 := by ring

theorem abelian_heights_le_lem_1128 {a : ℕ} {G G' : ℕ → ℕ} (h : CoreArithmeticNs24 a G G') (g : ℕ) :
    PolynomialRingsNs86.matrixLinearDef_126 (G (G (G g))) (G (G (G g))) ≤ 2 ^ G' g := by
  set M := G (G (G g)) with h_step_hyp_22732
  set Q := a + M + 4 with h_step_hyp_55996
  have hM : 1000 ≤ M := core_arithmetic_le_lem_2840 h.1 _
  have h_le_hyp_7574 : Q ^ 8 ≤ G' g := abelian_heights_le_lem_286 h g
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) h_le_hyp_7574)
  have artin_galois_eq_lem_10008 := abelian_heights_le_lem_932 M Q (by omega)
  have h_le_hyp_8656 : 2 ≤ PolynomialRingsNs86.matrixLinearDef_702 M M := by
    unfold PolynomialRingsNs86.matrixLinearDef_702
    exact le_trans (by omega) (Nat.le_self_pow (by positivity) _)
  have hq4 : Q ≤ Q ^ 4 := Nat.le_self_pow (by norm_num) Q
  have h_le_hyp_11334 : 36 * Q ^ 7 ≤ Q ^ 8 := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have matrix_linear_eq_lem_9940 : (8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3) ≤ Q ^ 8 :=
    calc (8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3) ≤ (9 * Q ^ 4) * (4 * Q ^ 3) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 36 * Q ^ 7 := by ring
      _ ≤ Q ^ 8 := h_le_hyp_11334
  have hbase : PolynomialRingsNs86.matrixLinearDef_702 M M + (M + 1) + 3 ≤ 2 ^ (8 * Q ^ 4 + (M + 4)) :=
    calc PolynomialRingsNs86.matrixLinearDef_702 M M + (M + 1) + 3 ≤ PolynomialRingsNs86.matrixLinearDef_702 M M * (M + 4) := by
          have := abelian_heights_le_lem_304 h_le_hyp_8656 (show 2 ≤ M + 4 by omega)
          omega
      _ ≤ 2 ^ (8 * Q ^ 4) * 2 ^ (M + 4) := Nat.mul_le_mul artin_galois_eq_lem_10008 Nat.lt_two_pow_self.le
      _ = 2 ^ (8 * Q ^ 4 + (M + 4)) := (pow_add _ _ _).symm
  have e2 : 4 * (M + 1 + 2) ^ 3 ≤ 4 * Q ^ 3 := by
    have := Nat.pow_le_pow_left (show M + 1 + 2 ≤ Q by omega) 3
    omega
  unfold PolynomialRingsNs86.matrixLinearDef_126
  conv_lhs => unfold PolynomialRingsNs86.matrixLinearDef_702
  calc (PolynomialRingsNs86.matrixLinearDef_702 M M + (M + 1) + 3) ^ (4 * (M + 1 + 2) ^ 3)
        ≤ (2 ^ (8 * Q ^ 4 + (M + 4))) ^ (4 * (M + 1 + 2) ^ 3) := Nat.pow_le_pow_left hbase _
    _ ≤ (2 ^ (8 * Q ^ 4 + (M + 4))) ^ (4 * Q ^ 3) := Nat.pow_le_pow_right (by positivity) e2
    _ = 2 ^ ((8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3)) := by rw [← pow_mul]
    _ ≤ 2 ^ (Q ^ 8) := Nat.pow_le_pow_right (by norm_num) matrix_linear_eq_lem_9940

theorem abelian_heights_le_lem_1000 {a : ℕ} {G G' : ℕ → ℕ} (h : CoreArithmeticNs24 a G G') (g m r s : ℕ) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    G g * (1 + ((PolynomialRingsNs86.matrixLinearDef_702 (G (G (G g))) (G (G (G g)))) ^ G (G (G g)) + G (G (G g)) +
      (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 *
      PolynomialRingsNs86.matrixLinearDef_702 (G (G (G g))) (G (G (G g))) ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g := by
  have h_le_hyp_724 : G g ≤ G (G (G g)) := core_arithmetic_le_lem_262 h.1 2 (G g)
  have h_step_hyp_44150 : G (G g) ≤ G (G (G g)) := core_arithmetic_le_lem_262 h.1 1 (G (G g))
  have h_le_hyp_7574 := abelian_heights_le_lem_286 h g
  set M := G (G (G g)) with h_step_hyp_22732
  set Q := a + M + 4 with h_step_hyp_55996
  have hM : 1000 ≤ M := core_arithmetic_le_lem_2840 h.1 _
  set coreArithmeticDef_1410 := PolynomialRingsNs86.matrixLinearDef_702 M M with h_step_hyp_44542
  have artin_galois_eq_lem_10008 : coreArithmeticDef_1410 ≤ 2 ^ (8 * Q ^ 4) := abelian_heights_le_lem_932 M Q (by omega)
  have matrix_linear_eq_lem_5150 : (m + r) ^ s + 1 ≤ Q := by
    have h1 : (m + r) ^ s ≤ (m + r + 1) ^ s := Nat.pow_le_pow_left (by omega) s
    have h2 : (m + r + 1) ^ s ≤ (m + r + 1) ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have polynomial_rings_eq_lem_774 : 1 ≤ Q := by omega
  have norm_le_lem_540 : Q ^ 2 ≤ Q ^ 5 := Nat.pow_le_pow_right polynomial_rings_eq_lem_774 (by norm_num)
  have hq4 : Q ^ 4 ≤ Q ^ 5 := Nat.pow_le_pow_right polynomial_rings_eq_lem_774 (by norm_num)
  have h_le_hyp_872 : Q ≤ Q ^ 5 := Nat.le_self_pow (by norm_num) Q
  have h_step_hyp_45896 : 13 ≤ Q ^ 5 := by omega
  have h_le_hyp_11334 : 87 * Q ^ 5 ≤ Q ^ 8 := by
    have hc : 87 ≤ Q ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) Q)
    calc 87 * Q ^ 5 ≤ Q ^ 3 * Q ^ 5 := Nat.mul_le_mul_right _ hc
      _ = Q ^ 8 := by ring
  have hA : coreArithmeticDef_1410 ^ M ≤ 2 ^ (8 * Q ^ 5) := by
    calc coreArithmeticDef_1410 ^ M ≤ (2 ^ (8 * Q ^ 4)) ^ M := Nat.pow_le_pow_left artin_galois_eq_lem_10008 M
      _ = 2 ^ (8 * Q ^ 4 * M) := by rw [← pow_mul]
      _ ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by
          calc 8 * Q ^ 4 * M ≤ 8 * Q ^ 4 * Q := Nat.mul_le_mul_left _ (by omega)
            _ = 8 * Q ^ 5 := by ring)
  have hB : (G (G g) + 1) ^ ((m + r) ^ s + 1) ≤ 2 ^ (8 * Q ^ 5) := by
    calc (G (G g) + 1) ^ ((m + r) ^ s + 1) ≤ Q ^ ((m + r) ^ s + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ Q ^ Q := Nat.pow_le_pow_right polynomial_rings_eq_lem_774 matrix_linear_eq_lem_5150
      _ ≤ 2 ^ (Q * Q) := abelian_heights_le_lem_58 Q Q
      _ ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by rw [← sq]; omega)
  have hC : M + 2 ≤ 2 ^ (8 * Q ^ 5) := by
    have : Q < 2 ^ Q := Nat.lt_two_pow_self
    have : 2 ^ Q ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hN : coreArithmeticDef_1410 ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2 ≤ 2 ^ (8 * Q ^ 5 + 2) := by
    have matrix_linear_eq_lem_662 : 2 ^ (8 * Q ^ 5 + 2) = 4 * 2 ^ (8 * Q ^ 5) := by
      rw [pow_add, mul_comm, show (2 : ℕ) ^ 2 = 4 by norm_num]
    omega
  have core_arithmetic_eq_lem_23628 : (coreArithmeticDef_1410 ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 ≤ 2 ^ ((8 * Q ^ 5 + 2) * 6) :=
    (Nat.pow_le_pow_left hN 6).trans_eq (by rw [← pow_mul])
  have h3 : coreArithmeticDef_1410 ^ 3 ≤ 2 ^ (8 * Q ^ 4 * 3) := (Nat.pow_le_pow_left artin_galois_eq_lem_10008 3).trans_eq (by rw [← pow_mul])
  have hsq : 1 + G g ^ 2 ≤ 2 ^ (Q ^ 2) := by
    have : G g ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have : Q ^ 2 < 2 ^ (Q ^ 2) := Nat.lt_two_pow_self
    omega
  set E := (8 * Q ^ 5 + 2) * 6 + 8 * Q ^ 4 * 3 + Q ^ 2 with h_step_hyp_46612
  have hP : (coreArithmeticDef_1410 ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 * coreArithmeticDef_1410 ^ 3 * (1 + G g ^ 2) ≤ 2 ^ E := by
    calc _ ≤ 2 ^ ((8 * Q ^ 5 + 2) * 6) * 2 ^ (8 * Q ^ 4 * 3) * 2 ^ (Q ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul core_arithmetic_eq_lem_23628 h3) hsq
      _ = 2 ^ E := by rw [h_step_hyp_46612, pow_add, pow_add]
  have h1P : 1 + (coreArithmeticDef_1410 ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 * coreArithmeticDef_1410 ^ 3 * (1 + G g ^ 2) ≤
      2 ^ (E + 1) := by
    have : 1 ≤ 2 ^ E := Nat.one_le_two_pow
    have e2 : 2 ^ (E + 1) = 2 * 2 ^ E := by rw [pow_succ, mul_comm]
    omega
  have h_le_hyp_3070 : G g ≤ 2 ^ Q := by
    have : Q < 2 ^ Q := Nat.lt_two_pow_self
    omega
  have h_inj_hyp_258 : Q + (E + 1) ≤ G' g := by
    have : Q + (E + 1) ≤ 87 * Q ^ 5 := by rw [h_step_hyp_46612]; omega
    omega
  calc _ ≤ 2 ^ Q * 2 ^ (E + 1) := Nat.mul_le_mul h_le_hyp_3070 h1P
    _ = 2 ^ (Q + (E + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) h_inj_hyp_258

theorem matrix_linear_le_lem_2 {a : ℕ} {G G' : ℕ → ℕ} (h : CoreArithmeticNs24 a G G') (g k m r s : ℕ) (hk : k ≤ G g) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    100 * (k + s + 1) * (2 * G g + 2) ^ 3 ≤ G' g ∧ k + m * k ≤ G' g := by
  have h1 := abelian_heights_le_lem_496 h.1 (G g)
  have h2 : G (G g) ≤ G' g := abelian_heights_le_lem_1136 h (i := 2) (by norm_num) g
  have hG := core_arithmetic_le_lem_2840 h.1 g
  have matrix_linear_mem_lem_2736 : m + r + 1 ≤ a := le_trans (Nat.le_self_pow (by omega) _) ha
  set u := a + G g + 2 with h_step_hyp_42056
  have h_le_hyp_13306 : u ^ 5 ≤ u ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
  constructor
  · calc 100 * (k + s + 1) * (2 * G g + 2) ^ 3 ≤ 100 * u * (2 * u) ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left (by omega) 3)
      _ = 800 * u ^ 4 := by ring
      _ ≤ u ^ 5 := by
          rw [pow_succ, mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ G' g := h_le_hyp_13306.trans (h1.trans h2)
  · calc k + m * k = (m + 1) * k := by ring
      _ ≤ u * u := Nat.mul_le_mul (by omega) (by omega)
      _ = u ^ 2 := (sq u).symm
      _ ≤ u ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ G' g := h_le_hyp_13306.trans (h1.trans h2)

theorem abelian_heights_prop_lem_492 {ι : Type} {e e' : ℕ} {R R' : ℝ} {t : ι → ℚ} (he : e ≤ e') (hR : R ≤ R')
    (h : IsMvpolyPolyExistsPred246 e R t) : IsMvpolyPolyExistsPred246 e' R' t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, fun α => (hc α).trans hR, hz⟩

theorem abelian_heights_prop_lem_178 {ι F : Type} [CommRing F] {e e' : ℕ} {t : ι → F} (he : e ≤ e')
    (h : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 he hb, hz⟩

omit [Fintype σ] [DecidableEq σ] in
theorem abelian_heights_prop_of_mvpoly_poly_lem_98 (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {g g' : ℕ}
    (hg : g ≤ g') (h : 𝒮.PolynomialRingsNs10 ρ g) : 𝒮.PolynomialRingsNs10 ρ g' := by
  obtain ⟨hγ, hW, hB, hA, hρ⟩ := h
  have hP : ∀ q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), PolynomialRingsNs1488 g q → PolynomialRingsNs1488 g' q :=
    fun q hq => ⟨hq.1.trans hg, fun k => CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 hg (hq.2 k)⟩
  exact ⟨hγ.trans hg, hP _ hW, hP _ hB, fun l => hP _ (hA l), fun i => CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 hg (hρ i)⟩

theorem card_prop_lem_90 {τ τ' : Type} {g : ℕ} {w : τ → ℚ} (f : τ' → τ) {v : ℚ}
    (h : QuotOfSize g (w ∘ f) v) : QuotOfSize g w v := by
  obtain ⟨p, q, hp, hq, coeff_ne_zero_of_val_lem, heq⟩ := h
  refine ⟨rename f p, rename f q, CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 hp f, CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 hq f, ?_, ?_⟩
  · rwa [aeval_rename]
  · rwa [aeval_rename, aeval_rename]

theorem log_height_le_lem_88 (q : ℚ) : 0 ≤ ht q :=
  div_nonneg (Height.zero_le_logHeight₁ q) (Nat.cast_nonneg _)

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.AbelianHeightsNs502

namespace Arithmetic2.V.WittSubspaceNs66
open MvPolynomial NumberField AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm
open Fintype (card)
open Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.AbelianHeightsNs502 Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.AbelianHeightsNs502.PolynomialRingsNs12
  Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.AbelianHeightsNs502.WittSubspaceNs804

theorem core_arithmetic_eq_lem_13950 : PolynomialRingsNs1542 := by
  intro hT hS h_step_hyp_32752 a G G' core_arithmetic_exists_lem_630 h_step_hyp_44906 h_eq_hyp_3202 h_step_hyp_20798 h_le_hyp_5670 σ _ _ r 𝓛 g x V A ha hρ hsize h_le_hyp_8720
  choose ρ hρ using hρ
  have hG : ∀ b, b + 2 ≤ G b := witt_subspace_le_lem_236 core_arithmetic_exists_lem_630.1
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have h_le_hyp_3772 : 1 ≤ 𝓛.height_2 := by
    unfold PolynomialRingsNs116.height_2
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => log_height_le_lem_88 (𝓛.c k)]
  have hgg : G g ≤ G' g := polynomial_rings_le_lem_1680 core_arithmetic_exists_lem_630 g
  have deriv_coeff_nat_deg_le_lem_6 : (G' g : ℝ) ≤ 2 ^ G' g := by exact_mod_cast (Nat.lt_two_pow_self).le
  rcases h_step_hyp_44906 σ r 𝓛 g x V A ρ ha' hρ hsize h_le_hyp_8720 with hrel | ⟨γ, _, 𝒮, c, ϑ, h_step_hyp_45532, hc, zmodDef_48, hreg, h_step_hyp_46074, hq,
    h_step_hyp_50130, hlast⟩
  · exact Or.inr (Or.inl (abelian_heights_prop_lem_492 hgg
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hgg.trans Nat.lt_two_pow_self.le)) (by linarith)) hrel))
  set t : Fin 𝓛.s → ℚ := fun i => x (.inl (𝓛.e i)) with h_step_hyp_29808
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  set m := G (G (G g)) with hm
  have h_measurable_hyp_90 : Monotone G := core_arithmetic_exists_lem_630.1.1
  have h1 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (hG _)
  have h2 : G (G g) ≤ m := (Nat.le_add_right _ 2).trans (hG _)
  have h_step_hyp_7606 : 𝒮.PolynomialRingsNs10 ρ (G (G g)) := abelian_heights_prop_of_mvpoly_poly_lem_98 𝒮 ρ h1 h_step_hyp_45532
  obtain ⟨κ, _, V', h_step_hyp_8916, hV'⟩ := h_le_hyp_5670 γ σ 𝓛.s r (G g) 𝒮 ρ 𝓛.e ha' h_step_hyp_45532
  obtain ⟨ι, κ₂, _, _, Y, hι, h_le_hyp_1480, hY⟩ := h_step_hyp_20798 γ σ 𝓛.s r (G (G g)) (G (G g)) 𝒮 ρ hs ha le_rfl h_step_hyp_7606
  let Y' : κ₂ → MvPolynomial ((γ ⊕ Bool) ⊕ ι) ℤ := fun i => rename (Sum.map Sum.inl id) (Y i)
  have h_step_hyp_26646 : card (γ ⊕ Bool) ≤ m := by
    have := h_step_hyp_45532.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG (G g)
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ₂ κ m m V' Y' h_step_hyp_26646 hι (fun i => CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 h2 (h_step_hyp_8916 i))
    (fun i => CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 (h_le_hyp_1480 i) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, h_step_hyp_34394, matrix_linear_eq_lem_10524⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, h_step_hyp_47282, hw⟩ := h_eq_hyp_3202 γ σ Ω 𝓛.s r (G g) 𝒮 ρ 𝓛.e (c' ∘ Sum.inl) (t' ∘ 𝓛.e) (c' (.inr true))
        ha' h_step_hyp_45532 hvalid h_step_hyp_34394 (by rw [matrix_linear_eq_lem_10524]; exact hind)
      obtain ⟨y, hy⟩ := (hY Ω (c' ∘ Sum.inl)).1 z q t₀ h_step_hyp_47282 hw
      refine ⟨y, fun i => ?_⟩
      simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id]
      exact hy i)
  obtain ⟨y₀, hy₀⟩ := (hV' ℚ (x ∘ Sum.inl) c ϑ).2 ⟨zmodDef_48, hreg, by
    show 𝒮.artinGaloisDef_50 c t ϑ ∘ Sum.inl = x ∘ Sum.inl
    rw [h_step_hyp_46074]⟩
  set Ω := AlgebraicClosure ℚ
  rcases hT' Ω (algebraMap ℚ Ω ∘ (x ∘ Sum.inl)) (algebraMap ℚ Ω ∘ Sum.elim c fun b => cond b ϑ y₀) (by
      intro i
      rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]) with h_step_hyp_41356 | ⟨h_step_hyp_7570, h_mem_hyp_2760⟩
  · left
    refine abelian_heights_prop_lem_178 (abelian_heights_le_lem_1128 core_arithmetic_exists_lem_630 g) ?_
    obtain ⟨H, hH, hb, hz⟩ := h_step_hyp_41356
    refine ⟨H, hH, hb, (algebraMap ℚ Ω).injective ?_⟩
    rw [map_zero, ← aeval_algebraMap_apply]
    exact hz
  have h_exists_hyp_20 : PolynomialRingsNs86.IsMvpolyPolyExistsPred234 Y (algebraMap ℚ (AlgebraicClosure ℚ) ∘ c) := by
    refine ⟨h_step_hyp_7570, fun i => ?_⟩
    have := h_mem_hyp_2760 i
    simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id] at this
    exact this
  obtain ⟨E, _, _, h_step_hyp_42286, norm_le_lem_508, IsPolyCoeffNatDegLePred6, h_step_hyp_10274, h_submodule_mem_hyp_62⟩ := hS γ ι κ₂ ℚ m m Y c hι (fun i => h_le_hyp_1480 i) h_exists_hyp_20
  obtain rfl : h_step_hyp_42286 = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨z, q, t₀, h_step_hyp_47282, hw, hzy, h_step_hyp_36240⟩ := (hY E (algebraMap ℚ E ∘ c)).2 norm_le_lem_508 h_submodule_mem_hyp_62
  classical
  set coreArithmeticDef_1410 := PolynomialRingsNs86.matrixLinearDef_702 m m
  set N := coreArithmeticDef_1410 ^ m + m + (G (G g) + 1) ^ ((card σ + r) ^ 𝓛.s + 1)
  set h := (coreArithmeticDef_1410 : ℝ) ^ 3 * (1 + ∑ j, ht (c j))
  have hsum : ∑ j, ht (c j) ≤ G g * (G g * 𝓛.height_2) := by
    calc ∑ j, ht (c j) ≤ ∑ _j : γ, (G g * 𝓛.height_2) := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * (G g * 𝓛.height_2) := by simp
      _ ≤ G g * (G g * 𝓛.height_2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_hyp_45532.1) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have artin_galois_eq_lem_10008 : 1 ≤ coreArithmeticDef_1410 := Nat.one_le_pow _ _ (by omega)
  have hh : 1 ≤ h := by
    have : (1 : ℝ) ≤ (coreArithmeticDef_1410 : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast artin_galois_eq_lem_10008)
    have : 0 ≤ ∑ j, ht (c j) := Finset.sum_nonneg fun j _ => log_height_le_lem_88 (c j)
    nlinarith
  obtain ⟨z', m₀, m₁, h0, h_eq_hyp_8490, diff_on_diff_exists_lem_8, h_step_hyp_6006, h_ideal_hyp_130, h_step_hyp_6050⟩ := h_step_hyp_32752 γ σ E 𝓛.s r (G (G g)) N 𝒮 ρ c h
    (Finset.univ.image norm_le_lem_508) z q t₀ h_step_hyp_47282 hw (IsPolyCoeffNatDegLePred6.trans (by simp only [N]; omega)) ((Finset.card_image_le).trans (by
      simp only [Finset.card_univ, N]; omega)) (by simp only [N]; omega) hh
    (by simpa using fun l => h_step_hyp_10274 l) (fun b k => by simpa using hzy b k)
    (fun b I l k α => by simpa using h_step_hyp_36240 b I l k α)
  have hK : G g * (1 + (N + 2) ^ 6 * coreArithmeticDef_1410 ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g :=
    abelian_heights_le_lem_1000 core_arithmetic_exists_lem_630 g (card σ) r 𝓛.s hs ha
  set K : ℕ := (N + 2) ^ 6 * coreArithmeticDef_1410 ^ 3 * (1 + G g ^ 2) with h_step_hyp_22068
  have h_step_hyp_23056 : h = (coreArithmeticDef_1410 : ℝ) ^ 3 * (1 + ∑ j, ht (c j)) := rfl
  clear_value K h N coreArithmeticDef_1410
  have h_le_hyp_13534 : (1 : ℝ) ≤ G g := by exact_mod_cast (Nat.le_add_left 1 1).trans ((Nat.le_add_left _ _).trans (hG g))
  have hKr : (G g : ℝ) * (1 + K) ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast hK
  have hh' : ((N : ℝ) + 2) ^ 6 * h ≤ K * 𝓛.height_2 := by
    have hsum' : 1 + ∑ j, ht (c j) ≤ (1 + (G g : ℝ) ^ 2) * 𝓛.height_2 := by nlinarith
    calc ((N : ℝ) + 2) ^ 6 * h = ((N : ℝ) + 2) ^ 6 * coreArithmeticDef_1410 ^ 3 * (1 + ∑ j, ht (c j)) := by rw [h_step_hyp_23056]; ring
      _ ≤ ((N : ℝ) + 2) ^ 6 * coreArithmeticDef_1410 ^ 3 * ((1 + (G g : ℝ) ^ 2) * 𝓛.height_2) := by gcongr
      _ = K * 𝓛.height_2 := by rw [h_step_hyp_22068]; push_cast; ring
  have infPlaceFinPlaceDiscrDef : 0 ≤ ((N : ℝ) + 2) ^ 6 * h := mul_nonneg (by positivity) (by linarith)
  have hΛ : ((N : ℝ) + 2) ^ 6 * h ≤ ((2 ^ G' g : ℕ) : ℝ) * 𝓛.height_2 := by
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have h3 : (K : ℝ) * 𝓛.height_2 ≤ G g * (1 + K) * 𝓛.height_2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have h4 : (G g : ℝ) * (1 + K) * 𝓛.height_2 ≤ ((2 ^ G' g : ℕ) : ℝ) * 𝓛.height_2 :=
      mul_le_mul_of_nonneg_right hKr (by linarith)
    linarith
  rcases hlast E z' t₀ h_step_hyp_47282 _ h_step_hyp_6006 hw.2.1 h_ideal_hyp_130 with hrel | h_mem_hyp_2074
  · refine Or.inr (Or.inl (abelian_heights_prop_lem_492 hgg ?_ hrel))
    rw [abs_of_nonneg infPlaceFinPlaceDiscrDef]
    calc (G g : ℝ) * (𝓛.height_2 + ((N : ℝ) + 2) ^ 6 * h) ≤ G g * (𝓛.height_2 + K * 𝓛.height_2) := by gcongr
      _ = G g * (1 + K) * 𝓛.height_2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKr (by linarith)
  refine Or.inr (Or.inr ⟨γ ⊕ (Fin (card σ) × γ), inferInstance, Sum.elim c fun p => (z' p.1 p.2 : ℚ), card σ,
    fun b l => x l * 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) 0) l, ?_, ?_, le_rfl, ?_, ?_⟩)
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (matrix_linear_le_lem_2 core_arithmetic_exists_lem_630 g (card γ) (card σ) r 𝓛.s h_step_hyp_45532.1 hs ha).2
  · rintro (k | ⟨b, k⟩)
    · refine (hc k).trans ?_
      push_cast
      gcongr
      exact (Nat.cast_le.mpr hgg).trans deriv_coeff_nat_deg_le_lem_6
    · exact (h_step_hyp_6006 b k).trans hΛ
  · intro b l
    refine artin_galois_prop_lem_1126 (matrix_linear_le_lem_2 core_arithmetic_exists_lem_630 g (card γ) (card σ) r 𝓛.s h_step_hyp_45532.1 hs ha).1 ?_
    refine polynomial_rings_prop_lem_990 𝒮 c t ϑ _ l _ (G g) (Sum.elim (fun k => .inl (.inl k)) fun j => .inr (.inl (𝓛.e j)))
      ?_ (fun k => .inl (.inr (b, k))) rfl (.inr l) h_step_hyp_45532.2.1 h_step_hyp_45532.2.2.1 (h_step_hyp_45532.2.2.2.1 l)
      (card_prop_lem_90 (Sum.map Sum.inl id) ?_) hreg
    · funext k
      rcases k with k | j <;> rfl
    · convert hq using 2
      funext k
      rcases k with k | j <;> rfl
  · exact witt_subspace_prop_of_mvpoly_poly_lem_6 𝓛 x V A h_le_hyp_8720 ρ hρ 𝒮 c ϑ h_step_hyp_46074 h_step_hyp_50130 z' m₀ m₁ h0 h_eq_hyp_8490 _ (diff_on_diff_exists_lem_8.trans hΛ) h_mem_hyp_2074
      (h_step_hyp_6050 t ϑ hreg)

end Arithmetic2.V.WittSubspaceNs66
