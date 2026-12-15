import Proofs.PolynomialRings.PointBoundsMvpolyPolyEq
import Proofs.PolynomialRings.PolynomialRingsNs2264PolynomialRingsEqPart6
import Proofs.PolynomialRings.WittSubspaceNs66PolynomialRingsLe

noncomputable section
namespace Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
open MvPolynomial NumberField AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.WittSubspaceNs66.PolynomialRingsNs1376
open Arithmetic2.V.WittSubspaceNs66.PolynomialRingsNs1728 Arithmetic2.V.WittSubspaceNs66.PolynomialRingsNs792
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Arithmetic2.RelativeForm (ArtinGaloisNs1958 height_2)
open Fintype (card)

namespace WittSubspaceWeightNs6

theorem artin_galois_eq_of_mvpoly_poly_lem_406 {γ δ ι S : Type} [CommRing S] (c : γ ⊕ δ → S) (t : ι → S)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    abelianHeightsDef_36 c t (rename (Sum.map Sum.inl id) q) = abelianHeightsDef_36 (c ∘ Sum.inl) t q := by
  simp only [abelianHeightsDef_36, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext l
  rcases l with k | k <;> rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1402 {γ δ ι S : Type} [CommRing S] (c : γ ⊕ δ → S) (t : ι → S) (θ : S)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyDef_1352 c t θ (P.map (rename (Sum.map Sum.inl id)).toRingHom) = mvpolyPolyDef_1352 (c ∘ Sum.inl) t θ P := by
  have h : (abelianHeightsDef_36 c t).comp (rename (Sum.map Sum.inl id) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] _).toRingHom =
      abelianHeightsDef_36 (c ∘ Sum.inl) t :=
    RingHom.ext fun q => artin_galois_eq_of_mvpoly_poly_lem_406 c t q
  simp only [mvpolyPolyDef_1352, Polynomial.eval₂_map, h]

theorem artin_galois_prop_of_mvpoly_poly_lem_376 {σ τ : Type} {n : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (f : σ → τ)
    (h : PolynomialRingsNs1488 n P) : PolynomialRingsNs1488 n (P.map (rename f).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans h.1, fun k => by
    rw [Polynomial.coeff_map]; exact CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 (h.2 k) f⟩

theorem abelian_heights_prop_lem_492 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (h : IsMvpolyPolyExistsPred246 e r t) (he : e ≤ e') (hr : r ≤ r') : IsMvpolyPolyExistsPred246 e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

theorem polynomial_rings_le_lem_1326 {γ σ : Type} [Fintype γ] {s r n n' : ℕ} {𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)}
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (h : 𝒮.PolynomialRingsNs10 ρ n) (hn : n ≤ n') : 𝒮.PolynomialRingsNs10 ρ n' :=
  ⟨h.1.trans hn, witt_subspace_prop_of_mvpoly_poly_lem_18 h.2.1 hn, witt_subspace_prop_of_mvpoly_poly_lem_18 h.2.2.1 hn, fun l => witt_subspace_prop_of_mvpoly_poly_lem_18 (h.2.2.2.1 l) hn,
    fun i => CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 hn (h.2.2.2.2 i)⟩

theorem polynomial_rings_le_lem_1466 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (g i : ℕ) : (G^[i] g + 2) ^ 2 ≤ G^[i + 1] g := by
  rw [Function.iterate_succ_apply']
  exact polynomial_rings_le_lem_862 hG _

theorem mono_eq_lem {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] g ≤ G^[j] g :=
  (monotone_nat_of_le_succ (f := fun i => G^[i] g) fun n => by nlinarith [polynomial_rings_le_lem_1466 hG g n]) h

theorem artin_galois_le_lem_1806 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (g : ℕ) {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    G^[i] g * G^[j] g ≤ G^[k + 1] g := by
  have h1 := mono_eq_lem hG g hi
  have h2 := mono_eq_lem hG g hj
  have h3 := polynomial_rings_le_lem_1466 hG g k
  nlinarith [Nat.mul_le_mul h1 h2]

theorem polynomial_rings_le_lem_1012 {p q U h k : ℝ} (hp : 0 ≤ p) (hq : 1 ≤ q) (hpq : p * q ≤ U) (hh : 1 ≤ h) (hk : 0 ≤ k) :
    p * (q * h + k) ≤ U * (h + k) := by
  have e1 : p * k ≤ p * q * k := by nlinarith [mul_le_mul_of_nonneg_left hq hp]
  have e2 : p * q * (h + k) ≤ U * (h + k) := mul_le_mul_of_nonneg_right hpq (by linarith)
  nlinarith

end WittSubspaceWeightNs6

open WittSubspaceWeightNs6

theorem polynomial_rings_eq_lem_2554 : IsPolynomialRingsEqPred512 := by
  intro h_mem_hyp_686 h_log_sum_mem_hyp_16 h_mem_hyp_1210 hV matrix_eq_zero_lem_168 hS h_step_hyp_53246 h_step_hyp_13256 h_step_hyp_46092 h_step_hyp_21180 a G G' core_arithmetic_exists_lem_630 h_eq_hyp_4530 _ h_step_hyp_20206 hInv hFH F _ _ σ _ _ r 𝓛 c₀ g x V A ρ ha
    hρ hsize h_le_hyp_8720 t
  have hG := core_arithmetic_exists_lem_630.1
  let z₀ : Arithmetic2.V.CoreArithmeticNs62 F F := ⟨⊤, (⊤ : Subring F).subtype⟩
  have zmodDef_48 : z₀.val ∘ c₀ = c₀ := funext fun k => by simp [Arithmetic2.V.CoreArithmeticNs62.val, z₀]
  have het := matrix_eq_zero_lem_168 F σ r 𝓛 c₀ x V A h_le_hyp_8720
  obtain ⟨K', _, _, x', z', -, hF, hx', witt_subspace_eq_zero_lem_174, hind, -⟩ := h_step_hyp_21180 F F 𝓛.γ (σ ⊕ Fin r) z₀ c₀
    (Finset.univ.map (ncard_supp_eq_zero_of_lin_indep_lem 𝓛)) (mvpolyPolyDef_368 𝓛) x (fun k => trivial) (by simp [z₀]) (by rw [zmodDef_48]; exact het)
  set T := Finset.univ.map (ncard_supp_eq_zero_of_lin_indep_lem 𝓛) with hT
  have hφ : ∀ {y : K'} (h : y ∈ z'.A), z'.φ ⟨y, h⟩ = z'.val y := fun h => by
    simp [Arithmetic2.V.CoreArithmeticNs62.val, h]
  let xA : σ ⊕ Fin r → z'.A := fun l => ⟨x' l, (hx' l).1⟩
  have hxA : ∀ l, z'.φ (xA l) = x l := fun l => by rw [hφ]; exact (hx' l).2
  have hq : ∀ q : F, algebraMap F K' q ∈ z'.A ∧ z'.val (algebraMap F K' q) = q := fun q => by
    have := hF q trivial; simpa [Arithmetic2.V.CoreArithmeticNs62.val, z₀] using this
  let sumDef_204 : F → z'.A := fun q => ⟨algebraMap F K' q, (hq q).1⟩
  have h_mem_hyp_18 : ∀ q, z'.φ (sumDef_204 q) = q := fun q => by rw [hφ]; exact (hq q).2
  have h_step_hyp_9054 : IsMvpolyPolyPropPred238 T (fun i => subst c₀ (mvpolyPolyDef_368 𝓛 i)) x' := by
    refine h_log_sum_mem_hyp_16 F 𝓛.γ (σ ⊕ Fin r) K' z'.A z'.φ c₀ (sumDef_204 ∘ c₀) (fun k => rfl) (fun k => h_mem_hyp_18 _) T (mvpolyPolyDef_368 𝓛) xA x hxA
      (fun i hi => ?_) het
    rw [← PolynomialRingsNs1634.polynomial_rings_eq_of_mvpoly_poly_lem_1226]
    exact witt_subspace_eq_zero_lem_174 i hi
  have h_step_hyp_38500 : AlgebraicIndependent F (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) :=
    hind.comp (fun j => ⟨ncard_supp_eq_zero_of_lin_indep_lem 𝓛 j, Finset.mem_map_of_mem _ (Finset.mem_univ j)⟩)
      (fun i j h => (ncard_supp_eq_zero_of_lin_indep_lem 𝓛).injective (congrArg Subtype.val h))
  have h_step_hyp_20072 : ∀ i, Bounded2 g (mvpolyPolyDef_368 𝓛 i) := by
    rintro (i | i)
    · exact CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hsize.2.1 i) _
    · exact hsize.2.2 i
  have hsa : 𝓛.s ≤ a := by
    have := Fintype.card_le_of_embedding 𝓛.e
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨γ', _, c', j, θ, W, B, A', h_step_hyp_58284, hθ, h_step_hyp_44912, h_step_hyp_18248, h_log_hyp_526, h_step_hyp_18768, hgen⟩ := h_step_hyp_20206 g 𝓛.s F K' 𝓛.γ (σ ⊕ Fin r) c₀
    (ncard_supp_eq_zero_of_lin_indep_lem 𝓛) (mvpolyPolyDef_368 𝓛) x' (by simpa [Fintype.card_sum] using ha) hsize.1 h_step_hyp_20072 h_step_hyp_9054 h_step_hyp_38500
  obtain ⟨h_prod_ne_zero_hyp_6, artin_galois_exists_of_submodule_matrix_lem, hB0, hAx⟩ := hgen
  set h_step_hyp_49074 := abelianHeightsDef_36 (algebraMap F K' ∘ c') x' θ with h_step_hyp_13212
  have h_le_hyp_3772 : 1 ≤ height_2 c₀ := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => MatrixLinearNs768.PolynomialRingsNs14.AbelianHeightsNs124.log_height_le_lem_88 (c₀ k)
    simp only [height_2]
    linarith
  have hc' : ∀ k, ht (c' k) ≤ G g * height_2 c₀ := h_step_hyp_58284.2.2
  have h_le_hyp_13138 : g ≤ G g := by nlinarith [polynomial_rings_le_lem_862 hG g]
  have h_le_hyp_9454 : 1 ≤ G g := by nlinarith [polynomial_rings_le_lem_862 hG g]
  have hH : 1 ≤ (G g : ℝ) * height_2 c₀ := by
    have : (1 : ℝ) ≤ G g := by exact_mod_cast h_le_hyp_9454
    nlinarith
  obtain ⟨δ, _, d, W₁, h_step_hyp_14980, hδ, h_step_hyp_15980, hd, h_step_hyp_63030, h_step_hyp_44682, val_fld_1804⟩ := h_step_hyp_53246 a G hG h_eq_hyp_4530 hFH F K' γ' 𝓛.s (G g) c'
    (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49074 W (G g * height_2 c₀) hsa h_step_hyp_58284.2.1 h_step_hyp_18768 h_step_hyp_44912 hH hc' h_step_hyp_38500 h_prod_ne_zero_hyp_6 artin_galois_exists_of_submodule_matrix_lem
  set c'' : γ' ⊕ δ → F := Sum.elim c' d with prop_fld_290
  set B₁ := B.map (rename (Sum.map Sum.inl id) : MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ →ₐ[ℤ] _).toRingHom with hB₁
  set A₁ := fun l => (A' l).map (rename (Sum.map Sum.inl id) :
    MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ →ₐ[ℤ] MvPolynomial ((γ' ⊕ δ) ⊕ Fin 𝓛.s) ℤ).toRingHom with hA₁
  set θ₁ : MvPolynomial ((γ' ⊕ δ) ⊕ (σ ⊕ Fin r)) ℤ := rename (Sum.map Sum.inl id) θ with hθ₁
  have h_step_hyp_41836 : abelianHeightsDef_36 (algebraMap F K' ∘ c'') x' θ₁ = h_step_hyp_49074 := by
    rw [hθ₁, artin_galois_eq_of_mvpoly_poly_lem_406]; rfl
  have h_step_hyp_22740 : mvpolyPolyDef_1352 (algebraMap F K' ∘ c'') (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49074 B₁ ≠ 0 := by
    rw [hB₁, polynomial_rings_eq_of_mvpoly_poly_lem_1402]; exact hB0
  have h_step_hyp_9374 : ∀ l, mvpolyPolyDef_1352 (algebraMap F K' ∘ c'') (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49074 B₁ * x' l =
      mvpolyPolyDef_1352 (algebraMap F K' ∘ c'') (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49074 (A₁ l) := fun l => by
    rw [hB₁, hA₁, polynomial_rings_eq_of_mvpoly_poly_lem_1402, polynomial_rings_eq_of_mvpoly_poly_lem_1402]; exact hAx l
  set ϑ : F := abelianHeightsDef_36 c'' x θ₁ with val_fld_2606
  let coreArithmeticDef_2748 : γ' ⊕ δ → z'.A := fun k => sumDef_204 (c'' k)
  let h_step_hyp_49694 : z'.A := abelianHeightsDef_36 coreArithmeticDef_2748 xA θ₁
  have hsub : ∀ P, ((mvpolyPolyDef_1352 coreArithmeticDef_2748 (xA ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49694 P : z'.A) : K') =
      mvpolyPolyDef_1352 (algebraMap F K' ∘ c'') (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49074 P := fun P => by
    have h1 := poly_deriv_eq_of_mvpoly_lem_32 z'.A.subtype coreArithmeticDef_2748 (xA ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49694 P
    have h2 := deriv_sum_eq_of_mvpoly_poly_lem_70 z'.A.subtype coreArithmeticDef_2748 xA θ₁
    simp only [Subring.coe_subtype] at h1 h2
    rw [h1, h2, ← h_step_hyp_41836]; rfl
  have h_step_hyp_61688 : z'.φ ∘ coreArithmeticDef_2748 = c'' := funext fun k => h_mem_hyp_18 _
  have hxφ : z'.φ ∘ xA = x := funext hxA
  have hspec : ∀ P, z'.φ (mvpolyPolyDef_1352 coreArithmeticDef_2748 (xA ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49694 P) = mvpolyPolyDef_1352 c'' t ϑ P := fun P => by
    rw [poly_deriv_eq_of_mvpoly_lem_32, deriv_sum_eq_of_mvpoly_poly_lem_70, h_step_hyp_61688, ← Function.comp_assoc, hxφ]; rfl
  have h_step_hyp_4580 : ∀ P, mvpolyPolyDef_1352 (algebraMap F K' ∘ c'') (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49074 P = 0 → mvpolyPolyDef_1352 c'' t ϑ P = 0 := by
    intro P h
    have : mvpolyPolyDef_1352 coreArithmeticDef_2748 (xA ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49694 P = 0 := Subtype.ext (by rw [hsub]; exact h)
    rw [← hspec, this, map_zero]
  have h_ne_zero_hyp_872 : ∀ l, mvpolyPolyDef_1352 c'' t ϑ B₁ * x l = mvpolyPolyDef_1352 c'' t ϑ (A₁ l) := fun l => by
    have : mvpolyPolyDef_1352 coreArithmeticDef_2748 (xA ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49694 B₁ * xA l = mvpolyPolyDef_1352 coreArithmeticDef_2748 (xA ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49694 (A₁ l) :=
      Subtype.ext (by push_cast; rw [hsub, hsub]; exact h_step_hyp_9374 l)
    have := congrArg z'.φ this
    rwa [map_mul, hspec, hspec, hxA] at this
  have h_step_hyp_212 : mvpolyPolyDef_1352 c'' t ϑ W₁ = 0 := h_step_hyp_4580 W₁ h_step_hyp_63030
  have h_step_hyp_19648 : ∀ q, ((abelianHeightsDef_36 coreArithmeticDef_2748 (xA ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) q : z'.A) : K') = abelianHeightsDef_36 (algebraMap F K' ∘ c'') (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) q :=
    fun q => by rw [← Subring.coe_subtype, deriv_sum_eq_of_mvpoly_poly_lem_70]; rfl
  have h_step_hyp_21526 : ∀ q, z'.φ (abelianHeightsDef_36 coreArithmeticDef_2748 (xA ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) q) = abelianHeightsDef_36 c'' t q := fun q => by
    rw [deriv_sum_eq_of_mvpoly_poly_lem_70, h_step_hyp_61688, ← Function.comp_assoc, hxφ]; rfl
  have h12 : G g ≤ G (G g) := mono_eq_lem hG g (i := 1) (j := 2) (by norm_num)
  have h23 : (G (G g) + 2) ^ 2 ≤ G^[3] g := polynomial_rings_le_lem_1466 hG g 2
  have h2n : 2 * G (G g) ≤ G^[3] g := by nlinarith
  have h_step_hyp_118 : card (γ' ⊕ δ) ≤ G^[3] g := by
    rw [Fintype.card_sum]
    have : card γ' ≤ G g := h_step_hyp_58284.2.1
    nlinarith
  have h_le_hyp_11060 : ∀ k, ht (c'' k) ≤ G^[5] g * height_2 c₀ := by
    have h_norm_lt_hyp_10 : G g ≤ G^[5] g := mono_eq_lem hG g (i := 1) (j := 5) (by norm_num)
    have h_le_hyp_3688 : G^[3] (G g) * G g ≤ G^[5] g := artin_galois_le_lem_1806 hG g (i := 4) (j := 1) (k := 4) (by norm_num)
      (by norm_num)
    rintro (k | k)
    · calc ht (c'' (.inl k)) = ht (c' k) := rfl
        _ ≤ G g * height_2 c₀ := hc' k
        _ ≤ G^[5] g * height_2 c₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast h_norm_lt_hyp_10) (by linarith)
    · calc ht (c'' (.inr k)) = ht (d k) := rfl
        _ ≤ G^[3] (G g) * (G g * height_2 c₀) := hd k
        _ = ((G^[3] (G g) * G g : ℕ) : ℝ) * height_2 c₀ := by push_cast; ring
        _ ≤ G^[5] g * height_2 c₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_3688) (by linarith)
  have hsum : 1 + ∑ k, ht (c'' k) ≤ ((1 + G^[3] g * G^[5] g : ℕ) : ℝ) * height_2 c₀ := by
    have h1 : ∑ k, ht (c'' k) ≤ card (γ' ⊕ δ) * (G^[5] g * height_2 c₀) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => h_le_hyp_11060 k
    have hcard : (card (γ' ⊕ δ) : ℝ) ≤ G^[3] g := by exact_mod_cast h_step_hyp_118
    have h0 : (0 : ℝ) ≤ G^[5] g * height_2 c₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hcard h0]
  have h_eq_hyp_32 : G^[9] g ≤ G' g := core_arithmetic_exists_lem_630.2 g
  have h_step_hyp_47332 : G^[7] g ≤ G^[9] g := mono_eq_lem hG g (by norm_num)
  have hrel : ∀ b, PolynomialRingsNs1488 (2 * G (G g)) b → mvpolyPolyDef_1352 (algebraMap F K' ∘ c'') (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49074 b ≠ 0 →
      mvpolyPolyDef_1352 c'' t ϑ b = 0 → IsMvpolyPolyExistsPred246 (G' g) (G' g * height_2 c₀) t := by
    intro b hb' coeff_ne_zero_of_val_lem hz
    obtain ⟨q, b'', hqb, -, polynomial_rings_eq_lem_1442, h_step_hyp_14030⟩ := hInv (2 * G (G g)) K' (γ' ⊕ δ) (Fin 𝓛.s) _ _ h_step_hyp_49074 W₁ b h_step_hyp_14980
      (witt_subspace_prop_of_mvpoly_poly_lem_18 h_step_hyp_15980 (by omega)) hb' h_step_hyp_63030 h_step_hyp_44682 coeff_ne_zero_of_val_lem
    have hqt : abelianHeightsDef_36 c'' t q = 0 := by
      have e1 : abelianHeightsDef_36 coreArithmeticDef_2748 (xA ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) q = mvpolyPolyDef_1352 coreArithmeticDef_2748 (xA ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49694 b'' * mvpolyPolyDef_1352 coreArithmeticDef_2748 (xA ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49694 b :=
        Subtype.ext (by push_cast; rw [h_step_hyp_19648, hsub, hsub]; exact h_step_hyp_14030)
      have e2 := congrArg z'.φ e1
      rwa [map_mul, hspec, hspec, hz, mul_zero, h_step_hyp_21526] at e2
    have hR := h_mem_hyp_1210 G h_eq_hyp_4530 F (γ' ⊕ δ) K' 𝓛.s _ c'' (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) q t hqb polynomial_rings_eq_lem_1442 hqt
    have h_le_hyp_8176 : G (2 * G (G g)) ≤ G^[4] g := hG.1 h2n
    have h_le_hyp_11738 : G (G (2 * G (G g))) ≤ G^[5] g := hG.1 h_le_hyp_8176
    have h_step_hyp_20874 : G^[3] g * G^[5] g ≤ G^[6] g := artin_galois_le_lem_1806 hG g (by norm_num) (by norm_num)
    have h_le_hyp_344 : G^[5] g ≤ G^[6] g := mono_eq_lem hG g (by norm_num)
    have h_le_hyp_11184 : (G^[6] g + 2) ^ 2 ≤ G^[7] g := polynomial_rings_le_lem_1466 hG g 6
    have hN : G (G (2 * G (G g))) * (1 + G^[3] g * G^[5] g) ≤ G' g := by
      calc G (G (2 * G (G g))) * (1 + G^[3] g * G^[5] g) ≤ (G^[6] g + 2) * (G^[6] g + 2) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ ≤ G' g := by nlinarith
    refine abelian_heights_prop_lem_492 hR ?_ ?_
    · have : G^[4] g ≤ G^[9] g := mono_eq_lem hG g (by norm_num)
      omega
    · calc (G (G (2 * G (G g))) : ℝ) * (1 + ∑ k, ht (c'' k))
          ≤ G (G (2 * G (G g))) * (((1 + G^[3] g * G^[5] g : ℕ) : ℝ) * height_2 c₀) :=
            mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
        _ = ((G (G (2 * G (G g))) * (1 + G^[3] g * G^[5] g) : ℕ) : ℝ) * height_2 c₀ := by push_cast; ring
        _ ≤ G' g * height_2 c₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by linarith)
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap F K').injective
  have h_step_hyp_26436 : PolynomialRingsNs1488 (G g) B₁ := artin_galois_prop_of_mvpoly_poly_lem_376 _ h_step_hyp_18248
  have h_step_hyp_45002 : ∀ l, PolynomialRingsNs1488 (G g) (A₁ l) := fun l => artin_galois_prop_of_mvpoly_poly_lem_376 _ (h_log_hyp_526 l)
  by_cases h_step_hyp_42790 : mvpolyPolyDef_1352 c'' t ϑ B₁ = 0
  · exact Or.inl (hrel B₁ (witt_subspace_prop_of_mvpoly_poly_lem_18 h_step_hyp_26436 (by omega)) h_step_hyp_22740 h_step_hyp_42790)
  by_cases h_step_hyp_59616 : mvpolyPolyDef_1352 c'' t ϑ (Polynomial.derivative W₁) = 0
  · exact Or.inl (hrel _ (poly_deriv_prop_of_mvpoly_lem h_step_hyp_15980) (poly_deriv_ne_zero_of_mvpoly_lem _ _ _ h_step_hyp_14980 h_step_hyp_63030 h_step_hyp_44682) h_step_hyp_59616)
  right
  have h_step_hyp_46074 : MatrixLinearNs598.artinGaloisDef_50 ⟨W₁, B₁, A₁, h_step_hyp_14980⟩ c'' t ϑ = x :=
    funext fun l => by rw [MatrixLinearNs598.artinGaloisDef_50, ← h_ne_zero_hyp_872 l, mul_div_cancel_left₀ _ h_step_hyp_42790]
  have h_step_hyp_53074 : ∀ i, Bounded2 g (ρ i) := fun i => polynomial_rings_prop_of_mvpoly_poly_lem_306 Sum.inr_injective (hρ i ▸ hsize.2.2 i)
  have hreg : MatrixLinearNs598.Regular2 ⟨W₁, B₁, A₁, h_step_hyp_14980⟩ c'' t ϑ := ⟨h_step_hyp_212, h_step_hyp_59616, fun l => by rw [h_step_hyp_46074]; exact h_le_hyp_8720.ne_zero l⟩
  have h_step_hyp_63056 : ∀ i, aeval x' (ρ i) = 0 := fun i => by
    have := witt_subspace_eq_zero_lem_174 (.inr i) (by simp [hT, ncard_supp_eq_zero_of_lin_indep_lem])
    simpa [mvpolyPolyDef_368, hρ i, aeval_rename] using this
  have h1 : G g ≤ G^[3] g := mono_eq_lem hG g (i := 1) (j := 3) (by norm_num)
  have h_step_hyp_27080 : MatrixLinearNs598.PolynomialRingsNs10 ⟨W₁, B₁, A₁, h_step_hyp_14980⟩ ρ (G^[3] g) :=
    ⟨h_step_hyp_118, witt_subspace_prop_of_mvpoly_poly_lem_18 h_step_hyp_15980 (by omega), witt_subspace_prop_of_mvpoly_poly_lem_18 h_step_hyp_26436 h1, fun l => witt_subspace_prop_of_mvpoly_poly_lem_18 (h_step_hyp_45002 l) h1,
      fun i => CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (h_step_hyp_53074 i)⟩
  have h3 : G^[3] g ≤ G' g := (mono_eq_lem hG g (by norm_num)).trans h_eq_hyp_32
  have h5 : G^[5] g ≤ G' g := (mono_eq_lem hG g (by norm_num)).trans h_eq_hyp_32
  refine ⟨γ' ⊕ δ, inferInstance, ⟨W₁, B₁, A₁, h_step_hyp_14980⟩, c'', ϑ, polynomial_rings_le_lem_1326 h_step_hyp_27080 h3, fun k => (h_le_hyp_11060 k).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h5) (by linarith)),
    hV F (γ' ⊕ δ) σ K' 𝓛.s r ⟨W₁, B₁, A₁, h_step_hyp_14980⟩ ρ c'' 𝓛.e x' h_step_hyp_49074 h_step_hyp_38500 h_step_hyp_44682 h_step_hyp_63030 h_step_hyp_22740 h_step_hyp_9374 h_step_hyp_63056, hreg, h_step_hyp_46074,
    ⟨θ₁, 1, CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (h1.trans h3) (CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 hθ _),
      ⟨by simp, by simp; exact Nat.one_le_two_pow⟩, by simp, by simp [ϑ, abelianHeightsDef_36, aeval_def]⟩, ?_, ?_⟩
  ·
    refine hS F σ r 𝓛 c₀ x V A (γ' ⊕ δ) ⟨W₁, B₁, A₁, h_step_hyp_14980⟩ c'' (Sum.inl ∘ j) ϑ h_step_hyp_58284.1 h_le_hyp_8720 hreg h_step_hyp_46074 ?_
    intro S _ _ t' θ' h_step_hyp_17696 h_ne_zero_hyp_2002
    let A₂ : (γ' ⊕ δ) ⊕ (σ ⊕ Fin r) → Polynomial (MvPolynomial ((γ' ⊕ δ) ⊕ Fin 𝓛.s) ℤ) :=
      Sum.elim (fun k => B₁ * Polynomial.C (X (.inl k))) A₁
    have h_eq_hyp_9062 : (fun l => mvpolyPolyDef_1352 (algebraMap F K' ∘ c'') (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49074 (A₂ l) /
        mvpolyPolyDef_1352 (algebraMap F K' ∘ c'') (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49074 B₁) = Sum.elim (algebraMap F K' ∘ c'') x' := by
      funext l
      rcases l with k | l
      · simp only [A₂, Sum.elim_inl, mvpolyPolyDef_1352, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h_step_hyp_22740 ⊢
        rw [mul_div_cancel_left₀ _ h_step_hyp_22740]; simp [abelianHeightsDef_36]
      · simp only [A₂, Sum.elim_inr]; rw [← h_step_hyp_9374 l, mul_div_cancel_left₀ _ h_step_hyp_22740]
    have h_eq_hyp_518 : (fun l => mvpolyPolyDef_1352 (algebraMap F S ∘ c'') t' θ' (A₂ l) *
        Ring.inverse (mvpolyPolyDef_1352 (algebraMap F S ∘ c'') t' θ' B₁)) = Sum.elim (algebraMap F S ∘ c'')
          (fun l => mvpolyPolyDef_1352 (algebraMap F S ∘ c'') t' θ' (A₁ l) *
            Ring.inverse (mvpolyPolyDef_1352 (algebraMap F S ∘ c'') t' θ' B₁)) := by
      funext l
      rcases l with k | l
      · have core_arithmetic_eq_lem_15176 := Ring.mul_inverse_cancel _ h_ne_zero_hyp_2002
        simp only [A₂, Sum.elim_inl, mvpolyPolyDef_1352, Polynomial.eval₂_mul, Polynomial.eval₂_C] at core_arithmetic_eq_lem_15176 ⊢
        rw [mul_comm (Polynomial.eval₂ _ _ B₁), mul_assoc, core_arithmetic_eq_lem_15176, mul_one]; simp [abelianHeightsDef_36]
      · rfl
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ Set.range (ncard_supp_eq_zero_of_lin_indep_lem 𝓛)
      · exact Or.inr hi
      left
      have h_mem_hyp_4128 : i ∉ T := by
        rw [hT, Finset.mem_map]; rintro ⟨b, -, hb'⟩; exact hi ⟨b, hb'⟩
      have core_arithmetic_eq_zero_lem_46 : aeval (Sum.elim (algebraMap F K' ∘ c'') x') (rename (Sum.map (Sum.inl ∘ j) id) (mvpolyPolyDef_368 𝓛 i)) = 0 := by
        rw [aeval_rename]
        have heq : Sum.elim (algebraMap F K' ∘ c'') x' ∘ Sum.map (Sum.inl ∘ j) id =
            Sum.elim (algebraMap F K' ∘ c₀) x' := by
          funext l; rcases l with k | l
          · simp [c'', ← h_step_hyp_58284.1]
          · rfl
        rw [heq]; exact witt_subspace_eq_zero_lem_174 i h_mem_hyp_4128
      have hgen : mvpolyPolyDef_1352 (algebraMap F K' ∘ c'') (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49074
          (IsMvpolyPolySuppNeZeroPred B₁ A₂ (rename (Sum.map (Sum.inl ∘ j) id) (mvpolyPolyDef_368 𝓛 i))) = 0 := by
        rw [mvpoly_poly_eq_lem_1044 _ _ _ _ _ _ h_step_hyp_22740, h_eq_hyp_9062, core_arithmetic_eq_zero_lem_46, mul_zero]
      have h := h_mem_hyp_686 F (γ' ⊕ δ) (Fin 𝓛.s) K' S c'' (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49074 W₁ _ h_step_hyp_38500 h_step_hyp_14980 h_step_hyp_44682 h_step_hyp_63030 hgen t' θ' h_step_hyp_17696
      rw [tot_deg_eq_of_mvpoly_poly_lem_24 _ _ _ _ _ _ h_ne_zero_hyp_2002, h_eq_hyp_518] at h
      exact (h_ne_zero_hyp_2002.pow _).mul_right_eq_zero.1 h
    · have hgen : mvpolyPolyDef_1352 (algebraMap F K' ∘ c'') (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49074
          (A₁ (ncard_supp_eq_zero_of_lin_indep_lem 𝓛 i) - B₁ * Polynomial.C (X (.inr i))) = 0 := by
        have := h_step_hyp_9374 (ncard_supp_eq_zero_of_lin_indep_lem 𝓛 i)
        simp only [mvpolyPolyDef_1352, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at this ⊢
        rw [← this]; simp [abelianHeightsDef_36]
      have h := h_mem_hyp_686 F (γ' ⊕ δ) (Fin 𝓛.s) K' S c'' (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49074 W₁ _ h_step_hyp_38500 h_step_hyp_14980 h_step_hyp_44682 h_step_hyp_63030 hgen t' θ' h_step_hyp_17696
      simp only [mvpolyPolyDef_1352, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
      have core_arithmetic_eq_lem_15176 := Ring.mul_inverse_cancel _ h_ne_zero_hyp_2002
      simp only [mvpolyPolyDef_1352] at core_arithmetic_eq_lem_15176 ⊢
      rw [sub_eq_zero.1 h, mul_right_comm, core_arithmetic_eq_lem_15176, one_mul]
      simp [abelianHeightsDef_36]
  ·
    intro E _ _ z t₀ h_step_hyp_47282 h hz h_step_hyp_5898 h_submodule_hyp_48
    have h_step_hyp_16318 : 1 ≤ (G^[5] g : ℝ) * height_2 c₀ := by
      have : (1 : ℝ) ≤ G^[5] g := by exact_mod_cast h_le_hyp_9454.trans (mono_eq_lem hG g (i := 1) (j := 5) (by norm_num))
      nlinarith
    rcases h_step_hyp_46092 h_mem_hyp_686 a G hG (h_step_hyp_13256 h_mem_hyp_686 a G hG hInv h_eq_hyp_4530) F (γ' ⊕ δ) σ 𝓛.s r (G^[3] g) ⟨W₁, B₁, A₁, h_step_hyp_14980⟩ ρ c'' t ϑ
        (G^[5] g * height_2 c₀) K' (x' ∘ ncard_supp_eq_zero_of_lin_indep_lem 𝓛) h_step_hyp_49074 ha h_step_hyp_27080 h_step_hyp_16318 h_le_hyp_11060 hreg h_step_hyp_38500 h_step_hyp_63030 val_fld_1804 E z t₀ h_step_hyp_47282 h hz h_step_hyp_5898
        h_submodule_hyp_48 with hR | hR
    · left
      have h7 : G^[4] (G^[3] g) = G^[7] g := (Function.iterate_add_apply G 4 3 g).symm
      have h_step_hyp_31818 : G^[7] g * G^[5] g ≤ G^[8] g := artin_galois_le_lem_1806 hG g (by norm_num) (by norm_num)
      have h_le_hyp_30 : G^[8] g ≤ G^[9] g := mono_eq_lem hG g (by norm_num)
      refine abelian_heights_prop_lem_492 hR (by rw [h7]; omega) ?_
      rw [h7]
      have h_lt_hyp_1872 : (1 : ℝ) ≤ G^[5] g := by exact_mod_cast h_le_hyp_9454.trans (mono_eq_lem hG g (i := 1) (j := 5) (by norm_num))
      have h_le_hyp_14864 : ((G^[7] g : ℕ) : ℝ) * G^[5] g ≤ G' g := by exact_mod_cast h_step_hyp_31818.trans (h_le_hyp_30.trans h_eq_hyp_32)
      exact polynomial_rings_le_lem_1012 (Nat.cast_nonneg _) h_lt_hyp_1872 h_le_hyp_14864 h_le_hyp_3772 (abs_nonneg h)
    · exact Or.inr hR

end Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
