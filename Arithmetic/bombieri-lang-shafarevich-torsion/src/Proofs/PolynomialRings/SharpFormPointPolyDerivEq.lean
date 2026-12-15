import Proofs.WittSubspace.SharpFormCombinatoricsGraphNs10
import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe
import Proofs.MatrixLinear.PolynomialRingsNs74MatrixDetProd

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CombinatoricsGraphNs518
open AbcStatement (ht)
open Fintype (card)

namespace PolynomialRingsPointNs

theorem poly_deriv_eq_of_mvpoly_lem_32 {R R' γ ι : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (c : γ → R) (x : ι → R) (Θ : R)
    (f : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : φ (mvpolyPolyDef_1352 c x Θ f) = mvpolyPolyDef_1352 (φ ∘ c) (φ ∘ x) (φ Θ) f := by
  unfold mvpolyPolyDef_1352
  rw [Polynomial.hom_eval₂]
  congr 1
  refine MvPolynomial.ringHom_ext (fun m => by simp [abelianHeightsDef_36]) fun i => ?_
  cases i <;> simp [abelianHeightsDef_36]

section Point
variable {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F)

theorem polynomial_rings_mem_lem_446 (hz : Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs82 z) {y : K} (hy : y ∈ z.A) (h : z.val y ≠ 0) :
    y⁻¹ ∈ z.A ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have hi := hz y hy h
  have hy0 : y ≠ 0 := fun h0 => h (by rw [h0]; exact artin_galois_eq_zero_lem_6 z)
  have e := artin_galois_mem_lem_24 z hy hi
  rw [mul_inv_cancel₀ hy0, tensor_liouville_eq_zero_lem_2] at e
  exact ⟨hi, (inv_eq_of_mul_eq_one_right e.symm).symm⟩

theorem polynomial_rings_mem_lem_6 (hz : Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs82 z) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (h : z.val y ≠ 0) :
    x / y ∈ z.A ∧ z.val (x / y) = z.val x / z.val y := by
  obtain ⟨hi, core_arithmetic_eq_lem_15176⟩ := polynomial_rings_mem_lem_446 z hz hy h
  rw [div_eq_mul_inv, div_eq_mul_inv, artin_galois_mem_lem_24 z hx hi, core_arithmetic_eq_lem_15176]
  exact ⟨z.A.mul_mem hx hi, rfl⟩

theorem polynomial_rings_mem_lem [CharZero K] [CharZero F] (hz : Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs82 z) (q : ℚ) :
    algebraMap ℚ K q ∈ z.A ∧ z.val (algebraMap ℚ K q) = algebraMap ℚ F q := by
  have hd : ((q.den : ℕ) : K) ∈ z.A := natCast_mem z.A _
  have h_step_hyp_42908 : z.val ((q.den : ℕ) : K) ≠ 0 := by rw [sum_mem_lem]; exact Nat.cast_ne_zero.2 q.den_nz
  have hn : ((q.num : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have e : algebraMap ℚ K q = (q.num : K) / (q.den : K) := by rw [← Rat.cast_def]; exact eq_ratCast _ q
  obtain ⟨h1, h2⟩ := polynomial_rings_mem_lem_6 z hz hn hd h_step_hyp_42908
  rw [e, h2, artin_galois_eq_lem_28, sum_mem_lem, eq_ratCast (algebraMap ℚ F) q, Rat.cast_def]
  exact ⟨h1, rfl⟩

end Point

theorem witt_subspace_mem_of_mvpoly_poly_lem_58 {K F γ ι : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) (c : γ → K) (x : ι → K) (Θ : K)
    (hc : ∀ k, c k ∈ z.A) (hx : ∀ i, x i ∈ z.A) (hΘ : Θ ∈ z.A) (f : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyDef_1352 c x Θ f ∈ z.A ∧ z.val (mvpolyPolyDef_1352 c x Θ f) = mvpolyPolyDef_1352 (z.val ∘ c) (z.val ∘ x) (z.val Θ) f := by
  have e : ((mvpolyPolyDef_1352 (fun k => (⟨c k, hc k⟩ : z.A)) (fun i => ⟨x i, hx i⟩) ⟨Θ, hΘ⟩ f : z.A) : K) =
      mvpolyPolyDef_1352 c x Θ f := poly_deriv_eq_of_mvpoly_lem_32 z.A.subtype _ _ _ f
  refine ⟨by rw [← e]; exact Subtype.coe_prop _, ?_⟩
  rw [← e, matrix_linear_eq_lem_10, poly_deriv_eq_of_mvpoly_lem_32]
  congr 1
  · funext k; exact (matrix_linear_eq_lem_10 z ⟨c k, hc k⟩).symm
  · funext i; exact (matrix_linear_eq_lem_10 z ⟨x i, hx i⟩).symm
  · exact (matrix_linear_eq_lem_10 z ⟨Θ, hΘ⟩).symm

def mvpolyPolyDef_150 {γ : Type} {s : ℕ} : Option (γ ⊕ Fin s) → γ ⊕ Option (Fin s) :=
  fun o => o.elim (.inr none) (Sum.map id some)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_596 {γ S : Type} {s : ℕ} [CommRing S] (c : γ → S) (t : Fin s → S) (Θ : S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : mvpolyPolyDef_1352 c t Θ f =
      abelianHeightsDef_36 c (fun o : Option (Fin s) => o.elim Θ t) (rename mvpolyPolyDef_150 ((optionEquivLeft ℤ (γ ⊕ Fin s)).symm f)) := by
  have core_arithmetic_eq_lem_15176 : Sum.elim c (fun o : Option (Fin s) => o.elim Θ t) ∘ mvpolyPolyDef_150 = fun o => o.elim Θ (Sum.elim c t) := by
    funext o
    rcases o with _ | k | i <;> rfl
  rw [Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128.PolynomialRingsNs726.polynomial_rings_eq_of_mvpoly_poly_lem_1348, aeval_rename, core_arithmetic_eq_lem_15176,
    Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128.PolynomialRingsNs726.polynomial_rings_eq_of_mvpoly_poly_lem_356]

theorem polynomial_rings_le_lem_710 (L : ℕ) : size (L + 3) = size L ^ 8 := by
  unfold size
  rw [pow_add, pow_mul]
  norm_num

theorem polynomial_rings_le_lem_1190 {L m : ℕ} (h : m ≤ 64 * size L ^ 2) : m ≤ size (L + 3) := by
  rw [polynomial_rings_le_lem_710]
  have core_arithmetic_eq_lem_23628 : 64 ≤ size L ^ 6 := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ size L ^ 6 := Nat.pow_le_pow_left (polynomial_rings_le_lem_734 L) 6
  calc m ≤ 64 * size L ^ 2 := h
    _ ≤ size L ^ 6 * size L ^ 2 := Nat.mul_le_mul_right _ core_arithmetic_eq_lem_23628
    _ = size L ^ 8 := by ring

theorem abelian_heights_prop_lem_288 {F : Type} [Field F] (𝒢 : Germ F) {a X L L' k k' : ℕ} (h : 𝒢.SchemesCurvesNs180 a X L k) (ha : a ≤ L')
    (hL : L' + sumDef_256 a k' ≤ L + sumDef_256 a k) : 𝒢.SchemesCurvesNs180 a X L' k' :=
  ⟨h.1, ha, h.2.2.1, fun H hH hs => h.2.2.2 H hH (core_arithmetic_le_lem_6308 (by have := h.2.2.1; omega) le_rfl (polynomial_rings_le_lem_1326 hL) hs)⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_44 {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) (h_step_hyp_21180 : MvpolyPolySumStruct8) (h_step_hyp_37434 : MvpolyPolyLogStruct2)
    {γ : Type} [Fintype γ] {a X L s N : ℕ} (j : Fin s ≃ Fin 𝒢.s) (c : γ → ℚ) (ϑ : 𝒢.K) (hr : 𝒢.SchemesCurvesNs180 a X L 3)
    (hγ : card γ ≤ size (L + 3)) (hc : ∀ k, ht (c k) ≤ size L * Real.log X) (val_fld_2606 : 𝒢.MatrixLinearNs2330 X L ϑ)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (hf : PolynomialRingsNs1488 N f) (hN : 2 * N + 1 ≤ size (L + 3))
    (h0 : mvpolyPolyDef_1352 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f ≠ 0) :
    𝒢.z.val (mvpolyPolyDef_1352 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f) ≠ 0 := by
  have hX : 2 ≤ X := hr.2.2.1
  have hX1 : 1 ≤ X := by omega
  have h_lt_hyp_154 : a ≤ L := hr.2.1
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
  have hsj : s = 𝒢.s := by simpa using Fintype.card_congr j
  have hT := ((h_step_hyp_21180 F 𝒢 a X L).2.1 hX).2
  have hP := h_step_hyp_37434 F γ (Option (Fin s)) 𝒢 a X (L + 3) c (fun o => o.elim ϑ (𝒢.T ∘ j))
    (rename mvpolyPolyDef_150 ((optionEquivLeft ℤ (γ ⊕ Fin s)).symm f)) hr.1 (by omega) hX
    (by rw [Fintype.card_option, Fintype.card_fin]; have := hr.1; omega) hγ
    (fun k => (hc k).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast polynomial_rings_le_lem_1326 (by omega)) diff_on_diff_exists_lem_8))
    (fun o => by
      rcases o with _ | i
      · exact 𝒢.polynomial_rings_le_lem_1544 hX1 le_rfl (by omega) val_fld_2606
      · exact 𝒢.polynomial_rings_le_lem_1544 hX1 le_rfl (by omega) (hT (j i)))
    (witt_subspace_prop_of_mvpoly_poly_lem_190 hN (polynomial_rings_prop_of_mvpoly_poly_lem_1020
      (Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128.PolynomialRingsNs726.polynomial_rings_prop_of_mvpoly_poly_lem_1116 hf) _))
  rw [← polynomial_rings_eq_of_mvpoly_poly_lem_596] at hP
  have h_le_hyp_4028 : 𝒢.SchemesCurvesNs180 a X (L + 3 + sumDef_256 a 2) 0 := by
    refine abelian_heights_prop_lem_288 𝒢 hr (by omega) ?_
    have h3 : sumDef_256 a 3 = 1000 * (a + 1) * sumDef_256 a 2 := polynomial_rings_le_lem_880 a 2
    have h1 := abelian_heights_le_lem_298 a 2
    have h2 : sumDef_256 a 2 ≤ (a + 1) * sumDef_256 a 2 := Nat.le_mul_of_pos_left _ (by omega)
    rw [polynomial_rings_eq_lem_1754, h3, mul_assoc]
    generalize (a + 1) * sumDef_256 a 2 = Q at h2 ⊢
    omega
  exact ((h_step_hyp_21180 F 𝒢 a X (L + 3 + sumDef_256 a 2)).2.2.2.2.1 _ h_le_hyp_4028 hP).1 h0

theorem polynomial_rings_eq_lem_6026 (h_mem_hyp_3828 : Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs1412) {γ σ S : Type} [Fintype γ] [Fintype σ]
    [DecidableEq σ] [Field S] {s r : ℕ} (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (D : Derivation ℤ S S) (c : γ → S) (t : Fin s → S)
    (ϑ : S) (h : 𝒮.Regular2 c t ϑ) (l : σ ⊕ Fin r) :
    D (𝒮.artinGaloisDef_50 c t ϑ l) / 𝒮.artinGaloisDef_50 c t ϑ l = 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (D ∘ c) (D ∘ t)) l := by
  obtain ⟨hW, hW', hx⟩ := h
  have hB : mvpolyPolyDef_1352 c t ϑ 𝒮.B ≠ 0 := fun h0 => hx l (by simp [MatrixLinearNs598.artinGaloisDef_50, h0])
  have hA : mvpolyPolyDef_1352 c t ϑ (𝒮.A l) ≠ 0 := fun h0 => hx l (by simp [MatrixLinearNs598.artinGaloisDef_50, h0])
  have hxl := hx l
  have key : 𝒮.artinGaloisDef_50 c t ϑ l * mvpolyPolyDef_1352 c t ϑ 𝒮.B = mvpolyPolyDef_1352 c t ϑ (𝒮.A l) := by
    simp [MatrixLinearNs598.artinGaloisDef_50, div_mul_cancel₀ _ hB]
  have hD := congrArg D key
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hD
  simp only [MatrixLinearNs598.polynomialRingsDef_630, ← h_mem_hyp_3828 γ σ S s r 𝒮 D c t ϑ _ hW hW']
  field_simp
  rw [← hD, ← key]
  ring

theorem polynomial_rings_eq_lem_4742 {K F γ σ : Type} [Field K] [Field F] [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}
    (z : Arithmetic2.V.CoreArithmeticNs62 K F) (hz : Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs82 z) (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K)
    (ϑ : K) (hc : ∀ k, c k ∈ z.A) (ht : ∀ i, t i ∈ z.A) (val_fld_2606 : ϑ ∈ z.A) (hK : 𝒮.Regular2 c t ϑ)
    (hF : 𝒮.Regular2 (z.val ∘ c) (z.val ∘ t) (z.val ϑ)) (w : γ ⊕ Fin s → K) (hw : ∀ k, w k ∈ z.A) (l : σ ⊕ Fin r) :
    z.val (𝒮.polynomialRingsDef_630 c t ϑ w l) = 𝒮.polynomialRingsDef_630 (z.val ∘ c) (z.val ∘ t) (z.val ϑ) (z.val ∘ w) l := by
  have core_arithmetic_eq_lem_15176 := witt_subspace_mem_of_mvpoly_poly_lem_58 z c t ϑ hc ht val_fld_2606
  rw [Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.MatrixLinearNs1430.sum_eq_lem_988 𝒮 hK,
    Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.MatrixLinearNs1430.sum_eq_lem_988 𝒮 hF]
  have hN := sum_mem_lem_4 z Finset.univ
    (fun k => w k * mvpolyPolyDef_1352 c t ϑ (Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.MatrixLinearNs1430.coreArithmeticDef_472 𝒮 k l))
    fun k _ => z.A.mul_mem (hw k) (core_arithmetic_eq_lem_15176 _).1
  have hm := z.A.mul_mem (core_arithmetic_eq_lem_15176 (𝒮.A l)).1 (core_arithmetic_eq_lem_15176 𝒮.B).1
  have h_eq_hyp_8532 : Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.MatrixLinearNs1430.mvpolyPolyDerivDef 𝒮 c t ϑ l ∈ z.A ∧
      z.val (Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.MatrixLinearNs1430.mvpolyPolyDerivDef 𝒮 c t ϑ l) =
        Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.MatrixLinearNs1430.mvpolyPolyDerivDef 𝒮 (z.val ∘ c) (z.val ∘ t) (z.val ϑ) l := by
    unfold Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.MatrixLinearNs1430.mvpolyPolyDerivDef
    refine ⟨z.A.mul_mem hm (core_arithmetic_eq_lem_15176 _).1, ?_⟩
    rw [artin_galois_mem_lem_24 z hm (core_arithmetic_eq_lem_15176 _).1, artin_galois_mem_lem_24 z (core_arithmetic_eq_lem_15176 _).1 (core_arithmetic_eq_lem_15176 _).1, (core_arithmetic_eq_lem_15176 _).2, (core_arithmetic_eq_lem_15176 _).2, (core_arithmetic_eq_lem_15176 _).2]
  have hD0 : z.val (Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.MatrixLinearNs1430.mvpolyPolyDerivDef 𝒮 c t ϑ l) ≠ 0 := by
    rw [h_eq_hyp_8532.2]
    exact Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.MatrixLinearNs1430.convex_measure_ne_zero_of_norm_lem 𝒮 hF l
  rw [(polynomial_rings_mem_lem_6 z hz hN.1 h_eq_hyp_8532.1 hD0).2, hN.2, h_eq_hyp_8532.2]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [artin_galois_mem_lem_24 z (hw k) (core_arithmetic_eq_lem_15176 _).1, (core_arithmetic_eq_lem_15176 _).2]; rfl

section Values
variable {F γ σ : Type} [Field F] [CharZero F] [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) {a X L s r : ℕ}
  (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K)

theorem polynomial_rings_mem_of_mvpoly_poly_lem_30 (val_fld_2606 : ϑ ∈ 𝒢.z.A) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    mvpolyPolyDef_1352 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f ∈ 𝒢.z.A ∧
      𝒢.z.val (mvpolyPolyDef_1352 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f) =
      mvpolyPolyDef_1352 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) f := by
  have hq := fun q : ℚ => polynomial_rings_mem_lem (K := 𝒢.K) 𝒢.z 𝒢.isLocal q
  have h := witt_subspace_mem_of_mvpoly_poly_lem_58 𝒢.z (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ (fun k => (hq (c k)).1) (fun i => 𝒢.mem (j i)) val_fld_2606 f
  have h_exp_le_hyp_16 : 𝒢.z.val ∘ (algebraMap ℚ 𝒢.K ∘ c) = algebraMap ℚ F ∘ c := funext fun k => (hq (c k)).2
  rwa [h_exp_le_hyp_16] at h

theorem polynomial_rings_eq_of_log_lem_2 (h_step_hyp_21180 : MvpolyPolySumStruct8) (h_step_hyp_37434 : MvpolyPolyLogStruct2) (hr : 𝒢.SchemesCurvesNs180 a X L 3) (hu : 𝒢.WittSubspaceNs36 a X L ξ)
    (hS : 𝒮.PolynomialRingsNs10 0 (size L)) (hc : ∀ k, ht (c k) ≤ size L * Real.log X) (val_fld_2606 : 𝒢.MatrixLinearNs2330 X L ϑ)
    (hgen : IsMvpolyPolyEqPred138 𝒮 c (𝒢.T ∘ j) ϑ ξ) :
    𝒮.Regular2 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) ∧
      𝒮.artinGaloisDef_50 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) = 𝒢.z.val ∘ ξ := by
  obtain ⟨-, -, hreg, h_step_hyp_46074⟩ := hgen
  have core_arithmetic_eq_lem_15176 := polynomial_rings_mem_of_mvpoly_poly_lem_30 𝒢 j c ϑ val_fld_2606.1
  have hγ : card γ ≤ size (L + 3) := hS.1.trans (polynomial_rings_le_lem_1326 (by omega))
  have hg := polynomial_rings_le_lem_734 L
  have h_mem_hyp_2136 : ∀ l, 𝒮.artinGaloisDef_50 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) l = 𝒢.z.val (ξ l) := by
    intro l
    have hx := hreg.2.2 l
    have hB : mvpolyPolyDef_1352 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ 𝒮.B ≠ 0 := fun h0 => hx (by simp [MatrixLinearNs598.artinGaloisDef_50, h0])
    have h_step_hyp_31994 := polynomial_rings_prop_of_mvpoly_poly_lem_44 𝒢 h_step_hyp_21180 h_step_hyp_37434 j c ϑ hr hγ hc val_fld_2606 _ hS.2.2.1
      (polynomial_rings_le_lem_1190 (by nlinarith)) hB
    rw [← h_step_hyp_46074]
    simp only [MatrixLinearNs598.artinGaloisDef_50]
    rw [(polynomial_rings_mem_lem_6 𝒢.z 𝒢.isLocal (core_arithmetic_eq_lem_15176 (𝒮.A l)).1 (core_arithmetic_eq_lem_15176 𝒮.B).1 h_step_hyp_31994).2, (core_arithmetic_eq_lem_15176 (𝒮.A l)).2, (core_arithmetic_eq_lem_15176 𝒮.B).2]
  refine ⟨⟨?_, ?_, fun l => ?_⟩, funext h_mem_hyp_2136⟩
  · rw [← (core_arithmetic_eq_lem_15176 𝒮.W).2, hreg.1, artin_galois_eq_zero_lem_6]
  · rw [← (core_arithmetic_eq_lem_15176 _).2]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_44 𝒢 h_step_hyp_21180 h_step_hyp_37434 j c ϑ hr hγ hc val_fld_2606 _
      (Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128.PolynomialRingsNs726.poly_deriv_prop_of_mvpoly_lem hS.2.1) (polynomial_rings_le_lem_1190 (by nlinarith))
      hreg.2.1
  · rw [h_mem_hyp_2136]
    exact (hu.2 l).2

end Values

section PolynomialRingsLinearNs
variable {F γ σ : Type} [Field F] [CharZero F] [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) {a X L s r : ℕ}
  (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K)

theorem polynomial_rings_eq_lem_7104 (h_mem_hyp_3828 : Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs1412) (hgen : IsMvpolyPolyEqPred138 𝒮 c (𝒢.T ∘ j) ϑ ξ)
    (i : Fin s) (l : σ ⊕ Fin r) :
    𝒮.polynomialRingsDef_630 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ (Sum.elim 0 (Pi.single i 1)) l = 𝒢.D (j i) (ξ l) / ξ l := by
  obtain ⟨-, -, hreg, h_step_hyp_46074⟩ := hgen
  have h := polynomial_rings_eq_lem_6026 h_mem_hyp_3828 𝒮 ((𝒢.D (j i)).restrictScalars ℤ) _ _ _ hreg l
  have hw : Sum.elim (((𝒢.D (j i)).restrictScalars ℤ) ∘ (algebraMap ℚ 𝒢.K ∘ c))
      (((𝒢.D (j i)).restrictScalars ℤ) ∘ (𝒢.T ∘ j)) = (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) := by
    funext k
    rcases k with k | i'
    · exact (𝒢.D (j i)).map_algebraMap (c k)
    · change 𝒢.D (j i) (𝒢.T (j i')) = (Pi.single i 1 : Fin s → 𝒢.K) i'
      rw [𝒢.dual, Pi.single_apply]
      by_cases h' : i' = i
      · subst h'
        simp
      · have coeff_ne_zero_of_val_lem : j i ≠ j i' := fun e => h' (j.injective e).symm
        simp [h', coeff_ne_zero_of_val_lem]
  rw [hw, h_step_hyp_46074] at h
  exact h.symm

theorem polynomial_rings_eq_of_log_lem (h_mem_hyp_3828 : Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs1412) (h_step_hyp_21180 : MvpolyPolySumStruct8) (h_step_hyp_37434 : MvpolyPolyLogStruct2)
    (hr : 𝒢.SchemesCurvesNs180 a X L 3) (hu : 𝒢.WittSubspaceNs36 a X L ξ) (hS : 𝒮.PolynomialRingsNs10 0 (size L)) (hc : ∀ k, ht (c k) ≤ size L * Real.log X)
    (val_fld_2606 : 𝒢.MatrixLinearNs2330 X L ϑ) (hgen : IsMvpolyPolyEqPred138 𝒮 c (𝒢.T ∘ j) ϑ ξ) (i : Fin s) (l : σ ⊕ Fin r) :
    𝒮.polynomialRingsDef_630 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) (Sum.elim 0 (Pi.single i 1)) l =
      𝒢.polynomial_rings_eq_lem_4394 𝒢.D ξ (j i) l / 𝒢.z.val (ξ l) := by
  have hX : 2 ≤ X := hr.2.2.1
  have hq := fun q : ℚ => polynomial_rings_mem_lem (K := 𝒢.K) 𝒢.z 𝒢.isLocal q
  have h_exp_le_hyp_16 : 𝒢.z.val ∘ (algebraMap ℚ 𝒢.K ∘ c) = algebraMap ℚ F ∘ c := funext fun k => (hq (c k)).2
  have h_eq_hyp_9064 := (polynomial_rings_eq_of_log_lem_2 𝒢 j ξ 𝒮 c ϑ h_step_hyp_21180 h_step_hyp_37434 hr hu hS hc val_fld_2606 hgen).1
  have h_step_hyp_3576 : ∀ k, (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) k ∈ 𝒢.z.A ∧
      𝒢.z.val ((Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) k) =
        (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → F) k := by
    intro k
    rcases k with k | i'
    · exact ⟨𝒢.z.A.zero_mem, artin_galois_eq_zero_lem_6 𝒢.z⟩
    · by_cases h : i' = i
      · subst h
        simp [tensor_liouville_eq_zero_lem_2 𝒢.z]
      · simp [Pi.single_apply, h, artin_galois_eq_zero_lem_6 𝒢.z]
  have hwv : 𝒢.z.val ∘ (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) =
      (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → F) := funext fun k => (h_step_hyp_3576 k).2
  have h_supp_mem_hyp_54 := (h_step_hyp_21180 F 𝒢 a X L).2.1 hX
  have hD := (h_step_hyp_21180 F 𝒢 a X L).2.2.2.2.2.1 (ξ l) (𝒢.D (j i)) (𝒢.matrix_linear_prop_lem_1478 (by norm_num) hr) (hu.2 l).1
    fun i' => h_supp_mem_hyp_54.1.2 (j i) i'
  rw [← hwv, ← h_exp_le_hyp_16, ← polynomial_rings_eq_lem_4742 𝒢.z 𝒢.isLocal 𝒮 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ (fun k => (hq (c k)).1)
    (fun i' => 𝒢.mem (j i')) val_fld_2606.1 hgen.2.2.1 (by rw [h_exp_le_hyp_16]; exact h_eq_hyp_9064) (Sum.elim 0 (Pi.single i 1))
    (fun k => (h_step_hyp_3576 k).1) l, polynomial_rings_eq_lem_7104 𝒢 j ξ 𝒮 c ϑ h_mem_hyp_3828 hgen,
    (polynomial_rings_mem_lem_6 𝒢.z 𝒢.isLocal hD.1 (hu.2 l).1.1 (hu.2 l).2).2]
  rfl

end PolynomialRingsLinearNs

open Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.MatrixLinearNs1430 in
theorem log_le_lem_358 (hR : MvpolyPolySumStruct8) (hP : MvpolyPolyLogStruct2) {F γ σ : Type} [Field F] [CharZero F]
    [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) (a X L s r : ℕ) (j : Fin s ≃ Fin 𝒢.s)
    (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K) :
    𝒢.SchemesCurvesNs180 a X L 3 → 𝒢.WittSubspaceNs36 a X L ξ → 𝒮.PolynomialRingsNs10 0 (size L) → (∀ k, ht (c k) ≤ size L * Real.log X) →
      𝒢.MatrixLinearNs2330 X L ϑ → IsMvpolyPolyEqPred138 𝒮 c (𝒢.T ∘ j) ϑ ξ →
        ∀ z : Fin (card σ) → γ → ℤ, (∀ b k, ht (z b k : ℚ) ≤ size L * Real.log X) →
          (𝒮.IsMvpolyPolySumExistsPred (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ fun b k => (z b k : 𝒢.K)) →
            𝒮.IsMvpolyPolySumExistsPred (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) fun b k => (z b k : F) := by
  intro hr hu hS hc val_fld_2606 hgen z hz h_mem_hyp_2074
  have h_eq_hyp_9064 := (polynomial_rings_eq_of_log_lem_2 𝒢 j ξ 𝒮 c ϑ hR hP hr hu hS hc val_fld_2606 hgen).1
  set IsZmodLePred10 : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with h_eq_hyp_6320
  have mvpoly_poly_coeff_eq_lem_106 : ∀ (E : Type) [Field E] [CharZero E], algebraMap ℚ E ∘ IsZmodLePred10 =
      Sum.elim (algebraMap ℚ E ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : E) := by
    intro E _ _
    rw [h_eq_hyp_6320, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := (matrix_exists_lem_172 𝒮 hgen.2.2.1 _).1 h_mem_hyp_2074
  have hK : mvpolyPolyDef_1352 (algebraMap ℚ 𝒢.K ∘ IsZmodLePred10) (𝒢.T ∘ j) ϑ (mvpolyPolyDef_1414 𝒮 J) ≠ 0 := by
    rw [mvpoly_poly_coeff_eq_lem_106 𝒢.K]
    exact (det_eq_lem_76 𝒮 _ (fun b k => (z b k : 𝒢.K)) _ ϑ J).trans_ne matrix_eq_zero_lem_168
  have hg := polynomial_rings_le_lem_734 L
  have hσ : card σ ≤ size L := by
    have h1 := hu.1
    have h2 := hr.2.1
    have h3 := abelian_heights_le_lem_18 L
    rw [Fintype.card_sum] at h1
    omega
  have hγ : card γ ≤ size L := hS.1
  have h_eq_hyp_4834 := Nat.mul_le_mul hσ hγ
  have hσ2 := Nat.mul_le_mul_left (card σ) hσ
  have h_card_hyp_24 : card (γ ⊕ (Fin (card σ) × γ)) ≤ size (L + 3) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact polynomial_rings_le_lem_1190 (by nlinarith)
  have hN : 2 * (card σ * (13 * size L + 6 + card σ)) + 1 ≤ size (L + 3) :=
    polynomial_rings_le_lem_1190 (by nlinarith)
  have h_step_hyp_42834 : ∀ k, ht (IsZmodLePred10 k) ≤ size L * Real.log X := by
    rintro (k | p)
    · exact hc k
    · exact hz p.1 p.2
  have core_arithmetic_eq_lem_15176 := polynomial_rings_prop_of_mvpoly_poly_lem_44 𝒢 hR hP j IsZmodLePred10 ϑ hr h_card_hyp_24 h_step_hyp_42834 val_fld_2606 _
    (matrix_linear_prop_of_mvpoly_poly_lem_52 𝒮 hS J) hN hK
  rw [(polynomial_rings_mem_of_mvpoly_poly_lem_30 𝒢 j IsZmodLePred10 ϑ val_fld_2606.1 _).2, mvpoly_poly_coeff_eq_lem_106 F] at core_arithmetic_eq_lem_15176
  exact (matrix_exists_lem_172 𝒮 h_eq_hyp_9064 _).2 ⟨J, (det_eq_lem_76 𝒮 _ (fun b k => (z b k : F)) _ _ J).symm.trans_ne core_arithmetic_eq_lem_15176⟩


end PolynomialRingsPointNs

theorem polynomial_rings_eq_lem_3384 : PolynomialRingsPointNs := by
  intro h_mem_hyp_3828 h_step_hyp_21180 _ h_step_hyp_37434 F γ σ _ _ _ _ _ 𝒢 a X L s r j ξ 𝒮 c ϑ hr hu hS hc val_fld_2606 hgen c' t
  obtain ⟨hreg, h_step_hyp_46074⟩ := PolynomialRingsPointNs.polynomial_rings_eq_of_log_lem_2 𝒢 j ξ 𝒮 c ϑ h_step_hyp_21180 h_step_hyp_37434 hr hu hS hc val_fld_2606 hgen
  exact ⟨hreg, h_step_hyp_46074, fun i l => PolynomialRingsPointNs.polynomial_rings_eq_of_log_lem 𝒢 j ξ 𝒮 c ϑ h_mem_hyp_3828 h_step_hyp_21180 h_step_hyp_37434 hr hu hS hc val_fld_2606 hgen i l,
    PolynomialRingsPointNs.log_le_lem_358 h_step_hyp_21180 h_step_hyp_37434 𝒢 a X L s r j ξ 𝒮 c ϑ hr hu hS hc val_fld_2606 hgen⟩

end Arithmetic2.V.SharpForm
