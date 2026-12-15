module
public import Proofs.PolynomialRings.WittSubspaceNs66MatrixLinearNs598
public import Proofs.PolynomialRings.WittSubspaceNs66PolynomialRingsEqPart2
public import Proofs.PolynomialRings.WittSubspaceNs66MvpolyPoly368
public import Proofs.AbelianHeights.PolynomialRingsNs14MvpolyPolyMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open MvPolynomial NumberField AbcStatement Arithmetic2.V.EffectiveForm
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst IsMvpolyPolyExistsPred24)
open Fintype (card)
open PolynomialRingsNs1728 PolynomialRingsNs1376
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (AbelianHeightsNs124.log_height_le_lem_88)

namespace PolynomialRingsNs792

theorem polynomial_rings_le_lem_862 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) : (b + 2) ^ 2 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold coreArithmeticDef_1626
  calc (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))

theorem polynomial_rings_le_lem_1310 {a : ℕ} {G G' : ℕ → ℕ} (h : CoreArithmeticNs24 a G G') (g : ℕ) :
    G (G (G (G g))) * (1 + G g * G g) ≤ G' g ∧ G (G (G g)) ≤ G' g ∧ G g ≤ G' g := by
  have hsq := polynomial_rings_le_lem_862 h.1
  have hle : ∀ b, b ≤ G b := fun b => le_trans (by nlinarith) (hsq b)
  have hmono := h.1.1
  have h_eq_hyp_32 := h.2 g
  have core_arithmetic_le_lem_4728 : G g ≤ G (G g) := hle _
  have core_arithmetic_le_lem_2850 : G (G g) ≤ G (G (G g)) := hle _
  have core_arithmetic_le_lem_3792 : G (G (G g)) ≤ G (G (G (G g))) := hle _
  have core_arithmetic_le_lem_3670 : G (G (G (G g))) * (1 + G g * G g) ≤ G (G (G (G (G g)))) := by
    refine le_trans ?_ (hsq _)
    have : 1 + G g * G g ≤ G (G (G (G g))) + 2 := by nlinarith [hsq (G g)]
    nlinarith
  have chain : ∀ n, G (G (G (G (G g)))) ≤ G^[n + 5] g := by
    intro n
    induction n with
    | zero => simp [Function.iterate_succ_apply']
    | succ n ih =>
      rw [show n + 1 + 5 = (n + 5) + 1 by omega, Function.iterate_succ_apply']
      exact ih.trans (hle _)
  have h4 := chain 4
  refine ⟨le_trans core_arithmetic_le_lem_3670 (h4.trans h_eq_hyp_32), le_trans (core_arithmetic_le_lem_3792.trans (le_trans ?_ core_arithmetic_le_lem_3670)) (h4.trans h_eq_hyp_32),
    le_trans core_arithmetic_le_lem_4728 (le_trans core_arithmetic_le_lem_2850 (le_trans ?_ core_arithmetic_le_lem_3670) |>.trans (h4.trans h_eq_hyp_32))⟩
  · nlinarith
  · nlinarith

theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {γ : Type} {n n' : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (h : PolynomialRingsNs1488 n P) (hn : n ≤ n') :
    PolynomialRingsNs1488 n' P :=
  ⟨h.1.trans hn, fun k => CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 hn (h.2 k)⟩

theorem poly_deriv_prop_of_mvpoly_lem {γ : Type} {n : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (h : PolynomialRingsNs1488 n P) :
    PolynomialRingsNs1488 (2 * n) (Polynomial.derivative P) := by
  refine ⟨(Polynomial.natDegree_derivative_le P).trans (by have := h.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ n
  · have hC : Bounded2 n (MvPolynomial.C ((k : ℤ) + 1) : MvPolynomial γ ℤ) :=
      CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60 (by
        have : k + 1 < 2 ^ n := Nat.lt_two_pow_self.trans_le' hk |>.trans_le le_rfl
        omega)
    have := CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 (h.2 (k + 1)) hC
    rw [two_mul]
    convert this using 1
    simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := h.1; omega), zero_mul]
    exact CombinatoricsGraphNs518.mvpoly_poly_le_lem_90 _

theorem poly_deriv_ne_zero_of_mvpoly_lem {γ ι K : Type} [Field K] [CharZero K] (c : γ → K) (T : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h_step_hyp_18768 : W.Monic) (h_prod_ne_zero_hyp_6 : mvpolyPolyDef_1352 c T ϑ W = 0)
    (artin_galois_exists_of_submodule_matrix_lem : Arithmetic2.V.ArtinGaloisNs3096.IsMvpolyPolyPropPred4 c T ϑ W) : mvpolyPolyDef_1352 c T ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : 1 ≤ W.natDegree := by
    by_contra h0
    have val_fld_3716 : W = 1 := h_step_hyp_18768.natDegree_eq_zero.1 (by omega)
    subst val_fld_3716
    simp [mvpolyPolyDef_1352] at h_prod_ne_zero_hyp_6
  have := artin_galois_exists_of_submodule_matrix_lem _ (Polynomial.degree_derivative_lt h_step_hyp_18768.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn, h_step_hyp_18768.coeff_natDegree, one_mul] at this
  simp only [abelianHeightsDef_36, map_add, map_natCast, map_one] at this
  norm_cast at this

theorem polynomial_rings_prop_of_mvpoly_poly_lem_306 {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {Q : MvPolynomial σ ℤ}
    (h : Bounded2 g (rename f Q)) : Bounded2 g Q :=
  CombinatoricsGraphNs518.combinatorics_graph_prop_of_mvpoly_poly_lem_6 (Finsupp.mapDomain f) (Finsupp.mapDomain_injective hf)
    (fun b => (coeff_rename_mapDomain f hf Q b).symm) (fun b => by rw [Finsupp.degree_mapDomain]) h

theorem tot_deg_eq_of_mvpoly_poly_lem_24 {γ ι S : Type} {s : ℕ} [CommRing S] (c : γ → S) (t : Fin s → S) (θ : S)
    (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (f : MvPolynomial ι ℤ) (hB : IsUnit (mvpolyPolyDef_1352 c t θ B)) :
    mvpolyPolyDef_1352 c t θ (IsMvpolyPolySuppNeZeroPred B A f) = mvpolyPolyDef_1352 c t θ B ^ f.totalDegree *
      aeval (fun l => mvpolyPolyDef_1352 c t θ (A l) * Ring.inverse (mvpolyPolyDef_1352 c t θ B)) f := by
  set b := mvpolyPolyDef_1352 c t θ B
  have hbv : b * Ring.inverse b = 1 := Ring.mul_inverse_cancel _ hB
  simp only [IsMvpolyPolySuppNeZeroPred, mvpolyPolyDef_1352, Polynomial.eval₂_finsetSum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hle : α.degree ≤ f.totalDegree := le_totalDegree hα
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_finsetProd,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  simp only [abelianHeightsDef_36, coe_eval₂Hom, eval₂_C]
  simp only [algebraMap_int_eq, eq_intCast]
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ α.support, α i = α.degree := rfl
  rw [IsPolyCoeffNatDegLePred6]
  have key : b ^ f.totalDegree * Ring.inverse b ^ α.degree = b ^ (f.totalDegree - α.degree) := by
    conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, ← mul_pow, hbv, one_pow, mul_one]
  change _ * b ^ (f.totalDegree - α.degree) = _
  rw [← key]
  ring

theorem polynomial_rings_eq_lem_2588 (matrix_eq_zero_lem_168 : PolynomialRingsStruct142) (hS : PolynomialRingsNs374) (hP : IsMvpolyPolyEqZeroPred2) : PolynomialRingsNs2264 := by
  intro h_step_hyp_21180 a G G' core_arithmetic_exists_lem_630 h_eq_hyp_4530 h_step_hyp_12922 h_step_hyp_20206 hInv σ _ _ r 𝓛 g x V A ρ ha hρ hsize h_le_hyp_8720 t
  let z₀ : Arithmetic2.V.CoreArithmeticNs62 ℚ ℚ := ⟨⊤, (⊤ : Subring ℚ).subtype⟩
  have zmodDef_48 : z₀.val ∘ 𝓛.c = 𝓛.c := funext fun k => by simp [Arithmetic2.V.CoreArithmeticNs62.val, z₀]
  have het := matrix_eq_zero_lem_168 σ r 𝓛 x V A h_le_hyp_8720
  obtain ⟨K', _, _, x', z', -, hF, hx', witt_subspace_eq_zero_lem_174, hind, -⟩ := h_step_hyp_21180 ℚ ℚ 𝓛.γ (σ ⊕ Fin r) z₀ 𝓛.c
    (Finset.univ.map (ncard_supp_eq_zero_of_lin_indep_lem 𝓛)) (mvpolyPolyDef_368 𝓛) x (fun k => trivial) (by simp [z₀]) (by rw [zmodDef_48]; exact het)
  set T := Finset.univ.map (ncard_supp_eq_zero_of_lin_indep_lem 𝓛) with hT
  have hφ : ∀ {y : K'} (h : y ∈ z'.A), z'.φ ⟨y, h⟩ = z'.val y := fun h => by
    simp [Arithmetic2.V.CoreArithmeticNs62.val, h]
  let xA : σ ⊕ Fin r → z'.A := fun l => ⟨x' l, (hx' l).1⟩
  have hxA : ∀ l, z'.φ (xA l) = x l := fun l => by rw [hφ]; exact (hx' l).2
  have hq : ∀ q : ℚ, algebraMap ℚ K' q ∈ z'.A ∧ z'.val (algebraMap ℚ K' q) = q := fun q => by
    have := hF q trivial; simpa [Arithmetic2.V.CoreArithmeticNs62.val, z₀] using this
  let sumDef_204 : ℚ → z'.A := fun q => ⟨algebraMap ℚ K' q, (hq q).1⟩
  have h_mem_hyp_18 : ∀ q, z'.φ (sumDef_204 q) = q := fun q => by rw [hφ]; exact (hq q).2
  have h_step_hyp_9054 : IsMvpolyPolyPropPred238 T (fun i => subst 𝓛.c (mvpolyPolyDef_368 𝓛 i)) x' := by
    refine polynomial_rings_eq_of_mvpoly_poly_lem_958 z'.A z'.φ 𝓛.c (sumDef_204 ∘ 𝓛.c) (fun k => rfl) (fun k => h_mem_hyp_18 _) T (mvpolyPolyDef_368 𝓛) xA x hxA
      (fun i hi => ?_) het
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1112]
    exact witt_subspace_eq_zero_lem_174 i hi
  have h_step_hyp_38500 : AlgebraicIndependent ℚ (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) :=
    hind.comp (fun j => ⟨ncard_supp_eq_zero_of_lin_indep_lem 𝓛 j, Finset.mem_map_of_mem _ (Finset.mem_univ j)⟩)
      (fun i j h => (ncard_supp_eq_zero_of_lin_indep_lem 𝓛).injective (congrArg Subtype.val h))
  have h_step_hyp_20072 : ∀ i, Bounded2 g (mvpolyPolyDef_368 𝓛 i) := by
    rintro (i | i)
    · exact CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hsize.2.1 i) _
    · exact hsize.2.2 i
  obtain ⟨γ', _, c', j, θ, W, B, A', h_step_hyp_58284, hθ, h_step_hyp_44912, h_step_hyp_18248, h_log_hyp_526, h_step_hyp_18768, hgen⟩ := h_step_hyp_20206 g 𝓛.s ℚ K' 𝓛.γ (σ ⊕ Fin r) 𝓛.c
    (ncard_supp_eq_zero_of_lin_indep_lem 𝓛) (mvpolyPolyDef_368 𝓛) x' (by simpa [Fintype.card_sum] using ha) hsize.1 h_step_hyp_20072 h_step_hyp_9054 h_step_hyp_38500
  obtain ⟨h_prod_ne_zero_hyp_6, artin_galois_exists_of_submodule_matrix_lem, hB0, hAx⟩ := hgen
  set h_step_hyp_49074 := abelianHeightsDef_36 (algebraMap ℚ K' ∘ c') x' θ with h_step_hyp_13212
  set ϑ : ℚ := abelianHeightsDef_36 c' x θ with val_fld_2606
  let coreArithmeticDef_2748 : γ' → z'.A := fun k => sumDef_204 (c' k)
  let h_step_hyp_49694 : z'.A := abelianHeightsDef_36 coreArithmeticDef_2748 xA θ
  have hsub : ∀ P, ((mvpolyPolyDef_1352 coreArithmeticDef_2748 (xA ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49694 P : z'.A) : K') =
      mvpolyPolyDef_1352 (algebraMap ℚ K' ∘ c') (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49074 P := fun P => by
    have h1 := poly_deriv_eq_of_mvpoly_lem_32 z'.A.subtype coreArithmeticDef_2748 (xA ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49694 P
    have h2 := deriv_sum_eq_of_mvpoly_poly_lem_70 z'.A.subtype coreArithmeticDef_2748 xA θ
    simp only [Subring.coe_subtype] at h1 h2
    rw [h1, h2]; rfl
  have h_step_hyp_61688 : z'.φ ∘ coreArithmeticDef_2748 = c' := funext fun k => h_mem_hyp_18 _
  have hxφ : z'.φ ∘ xA = x := funext hxA
  have hspec : ∀ P, z'.φ (mvpolyPolyDef_1352 coreArithmeticDef_2748 (xA ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49694 P) = mvpolyPolyDef_1352 c' t ϑ P := fun P => by
    rw [poly_deriv_eq_of_mvpoly_lem_32, deriv_sum_eq_of_mvpoly_poly_lem_70, h_step_hyp_61688, ← Function.comp_assoc, hxφ]; rfl
  have h_step_hyp_4580 : ∀ P, mvpolyPolyDef_1352 (algebraMap ℚ K' ∘ c') (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49074 P = 0 → mvpolyPolyDef_1352 c' t ϑ P = 0 := by
    intro P h
    have : mvpolyPolyDef_1352 coreArithmeticDef_2748 (xA ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49694 P = 0 := Subtype.ext (by rw [hsub]; exact h)
    rw [← hspec, this, map_zero]
  have h_ne_zero_hyp_872 : ∀ l, mvpolyPolyDef_1352 c' t ϑ B * x l = mvpolyPolyDef_1352 c' t ϑ (A' l) := fun l => by
    have : mvpolyPolyDef_1352 coreArithmeticDef_2748 (xA ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49694 B * xA l = mvpolyPolyDef_1352 coreArithmeticDef_2748 (xA ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49694 (A' l) :=
      Subtype.ext (by push_cast; rw [hsub, hsub]; exact hAx l)
    have := congrArg z'.φ this
    rwa [map_mul, hspec, hspec, hxA] at this
  have h_step_hyp_212 : mvpolyPolyDef_1352 c' t ϑ W = 0 := h_step_hyp_4580 W h_prod_ne_zero_hyp_6
  have h_step_hyp_19648 : ∀ q, ((abelianHeightsDef_36 coreArithmeticDef_2748 (xA ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) q : z'.A) : K') = abelianHeightsDef_36 (algebraMap ℚ K' ∘ c') (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) q :=
    fun q => by rw [← Subring.coe_subtype, deriv_sum_eq_of_mvpoly_poly_lem_70]; rfl
  have h_step_hyp_21526 : ∀ q, z'.φ (abelianHeightsDef_36 coreArithmeticDef_2748 (xA ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) q) = abelianHeightsDef_36 c' t q := fun q => by
    rw [deriv_sum_eq_of_mvpoly_poly_lem_70, h_step_hyp_61688, ← Function.comp_assoc, hxφ]; rfl
  have h_le_hyp_3772 : 1 ≤ 𝓛.height_2 := by
    unfold PolynomialRingsNs116.height_2
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => AbelianHeightsNs124.log_height_le_lem_88 (𝓛.c k)
    linarith
  have hc' : ∀ k, ht (c' k) ≤ G g * 𝓛.height_2 := h_step_hyp_58284.2.2
  have hsum' : 1 + ∑ k, ht (c' k) ≤ (1 + G g * G g) * 𝓛.height_2 := by
    have h1 : ∑ k, ht (c' k) ≤ card γ' * (G g * 𝓛.height_2) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => hc' k
    have hcard : (card γ' : ℝ) ≤ G g := by exact_mod_cast h_step_hyp_58284.2.1
    have h0 : (0 : ℝ) ≤ G g * 𝓛.height_2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hcard h0]
  have hb := polynomial_rings_le_lem_1310 core_arithmetic_exists_lem_630 g
  have hmono := core_arithmetic_exists_lem_630.1.1
  have hrel : ∀ n b, G g ≤ n → n ≤ G (G g) → PolynomialRingsNs1488 n b →
      mvpolyPolyDef_1352 (algebraMap ℚ K' ∘ c') (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49074 b ≠ 0 →
      mvpolyPolyDef_1352 c' t ϑ b = 0 → IsMvpolyPolyExistsPred246 (G' g) (G' g * 𝓛.height_2) t := by
    intro n b hn1 hn2 hb' coeff_ne_zero_of_val_lem hz
    obtain ⟨q, b'', hqb, -, polynomial_rings_eq_lem_1442, h_step_hyp_14030⟩ := hInv n K' γ' (Fin 𝓛.s) _ _ h_step_hyp_49074 W b h_step_hyp_18768 (witt_subspace_prop_of_mvpoly_poly_lem_18 h_step_hyp_44912 hn1) hb'
      h_prod_ne_zero_hyp_6 artin_galois_exists_of_submodule_matrix_lem coeff_ne_zero_of_val_lem
    have hqt : abelianHeightsDef_36 c' t q = 0 := by
      have e1 : abelianHeightsDef_36 coreArithmeticDef_2748 (xA ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) q = mvpolyPolyDef_1352 coreArithmeticDef_2748 (xA ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49694 b'' * mvpolyPolyDef_1352 coreArithmeticDef_2748 (xA ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49694 b :=
        Subtype.ext (by push_cast; rw [h_step_hyp_19648, hsub, hsub]; exact h_step_hyp_14030)
      have e2 := congrArg z'.φ e1
      rwa [map_mul, hspec, hspec, hz, mul_zero, h_step_hyp_21526] at e2
    obtain ⟨H, h0, hd, hc, hz'⟩ := sum_prop_of_mvpoly_poly_lem_20 h_eq_hyp_4530 c' hqb polynomial_rings_eq_lem_1442 hqt
    have h_step_hyp_55716 : G (G n) ≤ G (G (G (G g))) := hmono (hmono hn2)
    refine ⟨H, h0, hd.trans ((hmono hn2).trans hb.2.1), fun α => (hc α).trans ?_, hz'⟩
    calc (G (G n) : ℝ) * (1 + ∑ k, ht (c' k)) ≤ G (G (G (G g))) * ((1 + G g * G g) * 𝓛.height_2) :=
          mul_le_mul (by exact_mod_cast h_step_hyp_55716) hsum'
            (by have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => AbelianHeightsNs124.log_height_le_lem_88 (c' k); linarith)
            (by positivity)
      _ = ((G (G (G (G g))) * (1 + G g * G g) : ℕ) : ℝ) * 𝓛.height_2 := by push_cast; ring
      _ ≤ G' g * 𝓛.height_2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hb.1) (by linarith)
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap ℚ K').injective
  have h_eq_hyp_9090 := polynomial_rings_le_lem_862 core_arithmetic_exists_lem_630.1 (G g)
  have h_le_hyp_13138 : g ≤ G g := by nlinarith [polynomial_rings_le_lem_862 core_arithmetic_exists_lem_630.1 g]
  by_cases h_step_hyp_42790 : mvpolyPolyDef_1352 c' t ϑ B = 0
  · exact Or.inl (hrel (G g) B le_rfl (by nlinarith) h_step_hyp_18248 hB0 h_step_hyp_42790)
  by_cases h_step_hyp_59616 : mvpolyPolyDef_1352 c' t ϑ (Polynomial.derivative W) = 0
  · exact Or.inl (hrel (2 * G g) _ (by omega) (by nlinarith) (poly_deriv_prop_of_mvpoly_lem h_step_hyp_44912)
      (poly_deriv_ne_zero_of_mvpoly_lem _ _ _ h_step_hyp_18768 h_prod_ne_zero_hyp_6 artin_galois_exists_of_submodule_matrix_lem) h_step_hyp_59616)
  right
  have h_step_hyp_46074 : MatrixLinearNs598.artinGaloisDef_50 ⟨W, B, A', h_step_hyp_18768⟩ c' t ϑ = x :=
    funext fun l => by rw [MatrixLinearNs598.artinGaloisDef_50, ← h_ne_zero_hyp_872 l, mul_div_cancel_left₀ _ h_step_hyp_42790]
  have h_step_hyp_53074 : ∀ i, Bounded2 g (ρ i) := fun i => polynomial_rings_prop_of_mvpoly_poly_lem_306 Sum.inr_injective (hρ i ▸ hsize.2.2 i)
  have hreg : MatrixLinearNs598.Regular2 ⟨W, B, A', h_step_hyp_18768⟩ c' t ϑ := ⟨h_step_hyp_212, h_step_hyp_59616, fun l => by rw [h_step_hyp_46074]; exact h_le_hyp_8720.ne_zero l⟩
  have h_step_hyp_63056 : ∀ i, aeval x' (ρ i) = 0 := fun i => by
    have := witt_subspace_eq_zero_lem_174 (.inr i) (by simp [hT, ncard_supp_eq_zero_of_lin_indep_lem])
    simpa [mvpolyPolyDef_368, hρ i, aeval_rename] using this
  refine ⟨γ', inferInstance, ⟨W, B, A', h_step_hyp_18768⟩, c', ϑ, ⟨h_step_hyp_58284.2.1.trans hb.2.2, witt_subspace_prop_of_mvpoly_poly_lem_18 h_step_hyp_44912 hb.2.2,
    witt_subspace_prop_of_mvpoly_poly_lem_18 h_step_hyp_18248 hb.2.2, fun l => witt_subspace_prop_of_mvpoly_poly_lem_18 (h_log_hyp_526 l) hb.2.2,
    fun i => CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (le_trans h_le_hyp_13138 hb.2.2) (h_step_hyp_53074 i)⟩, fun k => (hc' k).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hb.2.2) (by linarith)),
    polynomial_rings_prop_of_mvpoly_poly_lem_360 _ ρ c' 𝓛.e x' h_step_hyp_49074 h_step_hyp_38500 artin_galois_exists_of_submodule_matrix_lem h_prod_ne_zero_hyp_6 hB0 hAx h_step_hyp_63056, hreg, h_step_hyp_46074,
    ⟨θ, 1, CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 hb.2.2 hθ, ⟨by simp, by simp; exact Nat.one_le_two_pow⟩, by simp, by
      simp [ϑ, abelianHeightsDef_36, aeval_def]⟩, ?_, ?_⟩
  · refine hS σ r 𝓛 x V A γ' ⟨W, B, A', h_step_hyp_18768⟩ c' j ϑ h_step_hyp_58284.1 h_le_hyp_8720 hreg h_step_hyp_46074 ?_
    intro S _ _ t' θ h_step_hyp_17696 h_ne_zero_hyp_2002
    let A₂ : γ' ⊕ (σ ⊕ Fin r) → Polynomial (MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ) :=
      Sum.elim (fun k => B * Polynomial.C (X (.inl k))) A'
    have h_eq_hyp_9062 : (fun l => mvpolyPolyDef_1352 (algebraMap ℚ K' ∘ c') (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49074 (A₂ l) /
        mvpolyPolyDef_1352 (algebraMap ℚ K' ∘ c') (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49074 B) = Sum.elim (algebraMap ℚ K' ∘ c') x' := by
      funext l
      rcases l with k | l
      · simp only [A₂, Sum.elim_inl, mvpolyPolyDef_1352, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hB0 ⊢
        rw [mul_div_cancel_left₀ _ hB0]; simp [abelianHeightsDef_36]
      · simp only [A₂, Sum.elim_inr]; rw [← hAx l, mul_div_cancel_left₀ _ hB0]
    have h_eq_hyp_518 : (fun l => mvpolyPolyDef_1352 (algebraMap ℚ S ∘ c') t' θ (A₂ l) *
        Ring.inverse (mvpolyPolyDef_1352 (algebraMap ℚ S ∘ c') t' θ B)) = Sum.elim (algebraMap ℚ S ∘ c')
          (fun l => mvpolyPolyDef_1352 (algebraMap ℚ S ∘ c') t' θ (A' l) *
            Ring.inverse (mvpolyPolyDef_1352 (algebraMap ℚ S ∘ c') t' θ B)) := by
      funext l
      rcases l with k | l
      · have core_arithmetic_eq_lem_15176 := Ring.mul_inverse_cancel _ h_ne_zero_hyp_2002
        simp only [A₂, Sum.elim_inl, mvpolyPolyDef_1352, Polynomial.eval₂_mul, Polynomial.eval₂_C] at core_arithmetic_eq_lem_15176 ⊢
        rw [mul_comm (Polynomial.eval₂ _ _ B), mul_assoc, core_arithmetic_eq_lem_15176, mul_one]; simp [abelianHeightsDef_36]
      · rfl
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ Set.range (ncard_supp_eq_zero_of_lin_indep_lem 𝓛)
      · exact Or.inr hi
      left
      have h_mem_hyp_4128 : i ∉ T := by
        rw [hT, Finset.mem_map]; rintro ⟨b, -, hb'⟩; exact hi ⟨b, hb'⟩
      have core_arithmetic_eq_zero_lem_46 : aeval (Sum.elim (algebraMap ℚ K' ∘ c') x') (rename (Sum.map j id) (mvpolyPolyDef_368 𝓛 i)) = 0 := by
        rw [aeval_rename]
        have heq : Sum.elim (algebraMap ℚ K' ∘ c') x' ∘ Sum.map j id = Sum.elim (algebraMap ℚ K' ∘ 𝓛.c) x' := by
          funext l; rcases l with k | l
          · simp [← h_step_hyp_58284.1]
          · rfl
        rw [heq]; exact witt_subspace_eq_zero_lem_174 i h_mem_hyp_4128
      have hgen : mvpolyPolyDef_1352 (algebraMap ℚ K' ∘ c') (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49074
          (IsMvpolyPolySuppNeZeroPred B A₂ (rename (Sum.map j id) (mvpolyPolyDef_368 𝓛 i))) = 0 := by
        rw [mvpoly_poly_eq_lem_1044 _ _ _ _ _ _ hB0, h_eq_hyp_9062, core_arithmetic_eq_zero_lem_46, mul_zero]
      have h := polynomial_rings_prop_of_mvpoly_poly_lem_1098 c' h_step_hyp_38500 h_step_hyp_18768 artin_galois_exists_of_submodule_matrix_lem h_prod_ne_zero_hyp_6 hgen t' θ h_step_hyp_17696
      rw [tot_deg_eq_of_mvpoly_poly_lem_24 _ _ _ _ _ _ h_ne_zero_hyp_2002, h_eq_hyp_518] at h
      exact (h_ne_zero_hyp_2002.pow _).mul_right_eq_zero.1 h
    · have hgen : mvpolyPolyDef_1352 (algebraMap ℚ K' ∘ c') (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49074
          (A' (ncard_supp_eq_zero_of_lin_indep_lem 𝓛 i) - B * Polynomial.C (X (.inr i))) = 0 := by
        have := hAx (ncard_supp_eq_zero_of_lin_indep_lem 𝓛 i)
        simp only [mvpolyPolyDef_1352, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at this ⊢
        rw [← this]; simp [abelianHeightsDef_36]
      have h := polynomial_rings_prop_of_mvpoly_poly_lem_1098 c' h_step_hyp_38500 h_step_hyp_18768 artin_galois_exists_of_submodule_matrix_lem h_prod_ne_zero_hyp_6 hgen t' θ h_step_hyp_17696
      simp only [mvpolyPolyDef_1352, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
      have core_arithmetic_eq_lem_15176 := Ring.mul_inverse_cancel _ h_ne_zero_hyp_2002
      simp only [mvpolyPolyDef_1352] at core_arithmetic_eq_lem_15176 ⊢
      rw [sub_eq_zero.1 h, mul_right_comm, core_arithmetic_eq_lem_15176, one_mul]
      simp [abelianHeightsDef_36]
  · intro E _ _ z t₀ h_step_hyp_47282 h hz h_step_hyp_5898 h_submodule_hyp_48
    exact hP a G G' core_arithmetic_exists_lem_630 h_eq_hyp_4530 hInv γ' σ K' 𝓛.s r g ⟨W, B, A', h_step_hyp_18768⟩ ρ c' (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49074 t ϑ 𝓛.height_2
      ha ⟨h_step_hyp_58284.2.1, h_step_hyp_44912, h_step_hyp_18248, h_log_hyp_526, fun i => CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 h_le_hyp_13138 (h_step_hyp_53074 i)⟩ h_le_hyp_3772 hc' h_step_hyp_38500
      h_prod_ne_zero_hyp_6 artin_galois_exists_of_submodule_matrix_lem hreg E z t₀ h_step_hyp_47282 h hz h_step_hyp_5898 h_submodule_hyp_48

end PolynomialRingsNs792
end Arithmetic2.V.WittSubspaceNs66
