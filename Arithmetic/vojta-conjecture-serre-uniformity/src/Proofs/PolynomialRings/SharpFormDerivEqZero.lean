import Proofs.WittSubspace.SharpFormCombinatoricsGraphNs10
import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe
import Proofs.PolynomialRings.SharpFormNormCoeffSumMem
import Proofs.AbelianHeights.SharpFormLogHeightFinrank
import Proofs.PolynomialRings.WittSubspaceNs66PolynomialRingsEqPart2

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (mvpolyPolySuppDef_48)
open Fintype (card)

namespace PolynomialRingsNs204

theorem deriv_eq_zero_of_mvpoly_poly_lem_60 {α β : Type} (f : α → β) (P : MvPolynomial α ℤ) {l : β} (hl : ∀ k, f k ≠ l) :
    pderiv l (rename f P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp => simp [Derivation.leibniz, hp, pderiv_X, Pi.single_apply, hl k]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_108 {α β : Type} {f : α → β} (hf : Function.Injective f) (P : MvPolynomial α ℤ) :
    mvpolyPolySuppDef_48 (rename f P) = mvpolyPolySuppDef_48 P := by
  classical
  unfold mvpolyPolySuppDef_48
  rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : Bounded2 g P) (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {τ : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial τ ℤ)} (h : PolynomialRingsNs1488 g P)
    (hg : g ≤ g') : PolynomialRingsNs1488 g' P :=
  ⟨h.1.trans hg, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2 k) hg⟩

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

theorem polynomial_rings_le_of_mvpoly_poly_lem_168 {ι : Type} [Fintype ι] (φ : ι → MvPolynomial ι ℤ) {a D : ℕ} (hι : card ι ≤ a) (h_le_hyp_3044 : a ≤ D)
    (hD : ∀ o, (φ o).totalDegree ≤ D) : card (PolynomialRingsNormNs.mvpolyPolyDef_50 φ) ≤ (D + 1) ^ (a + 1) := by
  classical
  rw [Fintype.card_sigma]
  calc ∑ o, card (φ o).support ≤ ∑ _o : ι, (D + 1) ^ a := Finset.sum_le_sum fun o _ => by
        rw [Fintype.card_coe]
        exact (PolynomialRingsNormNs.card_supp_le_of_mvpoly_poly_lem_30 _ (hD o)).trans (Nat.pow_le_pow_right (Nat.succ_pos D) hι)
    _ = card ι * (D + 1) ^ a := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ (D + 1) * (D + 1) ^ a := Nat.mul_le_mul_right _ (by omega)
    _ = (D + 1) ^ (a + 1) := by ring

theorem log_coeff_le_of_mvpoly_poly_lem {τ : Type} {X D : ℕ} (hX : 1 ≤ X) {P : MvPolynomial τ ℤ} (hP : mvpolyPolySuppDef_48 P ≤ X ^ D) (m : τ →₀ ℕ) :
    AbcStatement.ht ((P.coeff m : ℤ) : ℚ) ≤ D * Real.log X := by
  have h1 : (P.coeff m).natAbs ≤ X ^ D := by
    by_cases hm : m ∈ P.support
    · exact (Finset.single_le_sum (f := fun m => (P.coeff m).natAbs) (fun _ _ => Nat.zero_le _) hm).trans hP
    · simp [notMem_support_iff.mp hm]
  have := AbelianHeightsNs454.log_height_finrank_le_of_abs_lem_2 _ (X ^ D) (Nat.one_le_pow _ _ (by omega)) h1
  rwa [Nat.cast_pow, Real.log_pow] at this

theorem polynomial_rings_le_lem_1408 (h_le_hyp_5482 : IsCoreArithmeticLePred296) (a L D g : ℕ) (hD : D = size (L + sumDef_256 a 2))
    (hg : g = (D + 1) ^ (a + 1) * 2 ^ (a + 2)) : (coreArithmeticDef_1626 a)^[729] g * (g * D + 2) ≤ size (L + 2 * sumDef_256 a 2) := by
  have hD0 : D ≤ 2 ^ 2 ^ (L + sumDef_256 a 2) := le_of_eq hD
  have hD1 : D + 1 ≤ 2 ^ 2 ^ (L + sumDef_256 a 2 + 1) := PolynomialRingsNormNs.mono_abs_eq_lem_14 hD0 Nat.one_le_two_pow
  have h_eq_hyp_8248 : (D + 1) ^ (a + 1) ≤ 2 ^ 2 ^ (L + sumDef_256 a 2 + 1 + (a + 1)) :=
    PolynomialRingsNormNs.abelian_heights_le_lem_76 hD1 Nat.lt_two_pow_self.le
  have h_step_hyp_34306 : 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + sumDef_256 a 2 + a + 2) :=
    (Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le).trans (PolynomialRingsNormNs.core_arithmetic_le_lem_5722 (by omega))
  have hg1 : g ≤ 2 ^ 2 ^ (L + sumDef_256 a 2 + a + 2 + 1) := by
    rw [hg]; exact PolynomialRingsNormNs.abelian_heights_le_lem_24 (h_eq_hyp_8248.trans (PolynomialRingsNormNs.core_arithmetic_le_lem_5722 (by omega))) h_step_hyp_34306
  have h_eq_hyp_986 : D ≤ 2 ^ 2 ^ (L + sumDef_256 a 2 + a + 2 + 1) := hD0.trans (PolynomialRingsNormNs.core_arithmetic_le_lem_5722 (by omega))
  have h_mem_hyp_16 : g * D ≤ 2 ^ 2 ^ (L + sumDef_256 a 2 + a + 2 + 1 + 1) := PolynomialRingsNormNs.abelian_heights_le_lem_24 hg1 h_eq_hyp_986
  have h2 : 2 ≤ 2 ^ 2 ^ (L + sumDef_256 a 2 + a + 2 + 1 + 1) :=
    (PolynomialRingsNormNs.core_arithmetic_le_lem_5170 2).trans (PolynomialRingsNormNs.core_arithmetic_le_lem_5722 (by omega))
  have h_le_hyp_15280 : g * D + 2 ≤ 2 ^ 2 ^ (L + sumDef_256 a 2 + a + 2 + 1 + 1 + 1) := PolynomialRingsNormNs.mono_abs_eq_lem_14 h_mem_hyp_16 h2
  have ha : a ≤ 2 ^ 2 ^ (L + sumDef_256 a 2 + a + 2 + 1) :=
    (PolynomialRingsNormNs.core_arithmetic_le_lem_5170 a).trans (PolynomialRingsNormNs.core_arithmetic_le_lem_5722 (by omega))
  have h_le_hyp_8424 : a + g ≤ 2 ^ 2 ^ (L + sumDef_256 a 2 + a + 2 + 1 + 1) := PolynomialRingsNormNs.mono_abs_eq_lem_14 ha hg1
  have h_le_hyp_7158 : a + g + 2 ≤ 2 ^ 2 ^ (L + sumDef_256 a 2 + a + 2 + 1 + 1 + 1) := PolynomialRingsNormNs.mono_abs_eq_lem_14 h_le_hyp_8424 h2
  have matrix_linear_eq_lem_5150 : (a + 11) ^ (2 * 729) ≤ 2 ^ ((a + 4) * 1458) := by
    rw [show 2 * 729 = 1458 by norm_num, pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have : a < 2 ^ a := Nat.lt_two_pow_self
    have h : 2 ^ (a + 4) = 16 * 2 ^ a := by rw [pow_add]; ring
    omega
  have core_arithmetic_le_of_exp_norm_lem : (coreArithmeticDef_1626 a)^[729] g ≤ 2 ^ 2 ^ (L + sumDef_256 a 2 + a + 2 + 1 + 1 + 1 + (a + 4) * 1458) :=
    ((h_le_hyp_5482 a).2.1 729 g).trans (PolynomialRingsNormNs.abelian_heights_le_lem_76 h_le_hyp_7158 matrix_linear_eq_lem_5150)
  have hfin := PolynomialRingsNormNs.abelian_heights_le_lem_24 core_arithmetic_le_of_exp_norm_lem (h_le_hyp_15280.trans (PolynomialRingsNormNs.core_arithmetic_le_lem_5722 (by omega)))
  refine hfin.trans (PolynomialRingsNormNs.core_arithmetic_le_lem_5722 ?_)
  have hc : sumDef_256 a 2 = (1000 * (a + 1)) ^ 2 := rfl
  have key : 1459 * a + 5838 ≤ sumDef_256 a 2 := by rw [hc]; nlinarith
  omega

end PolynomialRingsNs204

open PolynomialRingsNs204 in
theorem polynomial_rings_le_lem_878 : PolynomialRingsNs204 := by
  classical
  intro h_le_hyp_5482 hgen hreg h_lin_indep_not_hyp coreArithmeticDef_1500 F σ _ _ _ _ 𝒢 a X L s r e j ξ hR hU hξ
  have hX : 2 ≤ X := hR.2.2.1
  have hsa : 𝒢.s ≤ a := hR.1
  have h_lt_hyp_154 : a ≤ L := hR.2.1
  obtain ⟨-, h_scheme_hyp_30, hsum, -⟩ := hreg F 𝒢 a X L
  let y : Fin s → 𝒢.K := 𝒢.T ∘ j
  have hind : AlgebraicIndependent ℚ y := 𝒢.basis.1.comp j j.injective
  have h_step_hyp_20236 : ∀ b, 𝒢.MatrixLinearNs2330 X L (y b) := fun b => (h_scheme_hyp_30 hX).2 _
  have diff_deriv_eq_lem_12 : ∀ f : 𝒢.K, ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (y b) = 0) → d f = 0 := by
    intro f d hd
    have h0 : ∀ i, d (𝒢.T i) = 0 := fun i => by simpa [y] using hd (j.symm i)
    rw [hsum d]
    simp [h0]
  choose P hPs hP0 h_eq_hyp_4996 using fun l : σ ⊕ Fin r =>
    (h_lin_indep_not_hyp F 𝒢 (Fin s) y).2 a X L (ξ l) hR hind h_step_hyp_20236 (hU.2 l).1 (diff_deriv_eq_lem_12 (ξ l))
  let v : σ ⊕ Fin r → Option (Fin s) → σ ⊕ Fin r := fun l o => o.elim l fun b => Sum.inl (e b)
  have h_step_hyp_2670 : ∀ l, ξ ∘ v l = fun o : Option (Fin s) => o.elim (ξ l) y := by
    intro l; funext o
    rcases o with _ | b
    · rfl
    · exact congrFun hξ b
  let e' : Fin s ↪ σ ⊕ Fin r := ⟨fun b => Sum.inl (e b), fun b b' h => e.injective (Sum.inl_injective h)⟩
  have hxe : ξ ∘ e' = 𝒢.T ∘ j := funext fun b => congrFun hξ b
  let T : Finset (σ ⊕ Fin r) := Finset.univ.map e'
  have h_inj_hyp_140 : ∀ l, l ∉ T → Function.Injective (v l) := by
    intro l hl o o' h
    have hl' : ∀ b, Sum.inl (e b) ≠ l := fun b hb => hl (Finset.mem_map.2 ⟨b, Finset.mem_univ _, hb⟩)
    rcases o with _ | b <;> rcases o' with _ | b'
    · rfl
    · exact (hl' b' h.symm).elim
    · exact (hl' b h).elim
    · exact congrArg some (e.injective (Sum.inl_injective h))
  let φ : σ ⊕ Fin r → MvPolynomial (σ ⊕ Fin r) ℤ := fun l => if l ∈ T then 0 else rename (v l) (P l)
  have hφ : ∀ l, l ∉ T → φ l = rename (v l) (P l) := fun l hl => if_neg hl
  have hcast : ∀ (Q : MvPolynomial (σ ⊕ Fin r) ℤ), aeval ξ (map (Int.castRingHom ℚ) Q) = aeval ξ Q := by
    intro Q; rw [← algebraMap_int_eq, aeval_map_algebraMap]
  have h_step_hyp_8582 : ∀ l, l ∉ T → aeval ξ (φ l) = 0 := fun l hl => by
    rw [hφ l hl, aeval_rename, h_step_hyp_2670 l]; exact hP0 l
  have h_step_hyp_30468 : ∀ l, l ∉ T → aeval ξ (pderiv l (φ l)) ≠ 0 := by
    intro l hl h0
    have key : pderiv l (rename (v l) (P l)) = rename (v l) (pderiv none (P l)) := pderiv_rename (h_inj_hyp_140 l hl) none (P l)
    rw [hφ l hl, key, aeval_rename, h_step_hyp_2670 l] at h0
    apply h_eq_hyp_4996 l
    have hmem : ∀ o : Option (Fin s), o.elim (ξ l) y ∈ 𝒢.z.A := by
      rintro (_ | b)
      · exact (hU.2 l).1.1
      · exact 𝒢.mem _
    have := (mvpoly_poly_mem_lem_304 𝒢.z (fun o : Option (Fin s) => o.elim (ξ l) y) hmem (pderiv none (P l))).2
    rw [h0, artin_galois_eq_zero_lem_6] at this
    exact this.symm
  have h_mem_hyp_3676 : ∀ i, i ∉ T → ∀ l, l ≠ i → l ∉ T → pderiv l (φ i) = 0 := by
    intro i hi l hli hl
    rw [hφ i hi]
    refine deriv_eq_zero_of_mvpoly_poly_lem_60 _ _ fun o => ?_
    rcases o with _ | b
    · exact Ne.symm hli
    · exact fun h => hl (Finset.mem_map.2 ⟨b, Finset.mem_univ _, h⟩)
  have h_step_hyp_35400 : IsMvpolyPolyPropPred238 T (fun i => map (Int.castRingHom ℚ) (φ i)) ξ := by
    refine ⟨fun i hi => ?_, fun w hw hrel => ?_⟩
    · dsimp only
      rw [hcast]; exact h_step_hyp_8582 i hi
    · funext l
      by_cases hl : l ∈ T
      · exact hw l hl
      · have h := hrel l hl
        dsimp only at h
        rw [Finset.sum_eq_single l] at h
        · rw [pderiv_map, hcast] at h
          exact (mul_eq_zero.1 h).resolve_right (h_step_hyp_30468 l hl)
        · intro l' _ hl'
          by_cases h_mem_hyp_1608 : l' ∈ T
          · rw [hw l' h_mem_hyp_1608, zero_mul]
          · rw [pderiv_map, hcast, h_mem_hyp_3676 l hl l' hl' h_mem_hyp_1608, map_zero, mul_zero]
        · intro h'; exact absurd (Finset.mem_univ l) h'
  obtain ⟨D, hD⟩ : ∃ D, D = size (L + sumDef_256 a 2) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (D + 1) ^ (a + 1) * 2 ^ (a + 2) := ⟨_, rfl⟩
  have hι : card (σ ⊕ Fin r) ≤ a := hU.1
  have h_le_hyp_3044 : a ≤ D := h_lt_hyp_154.trans ((abelian_heights_le_lem_18 L).trans (by rw [hD]; exact polynomial_rings_le_lem_1326 (by omega)))
  have IsPolyCoeffNatDegLePred6 : ∀ o, (φ o).totalDegree ≤ D := by
    intro o
    by_cases ho : o ∈ T
    · simp [φ, ho]
    · rw [hφ o ho]; exact (totalDegree_rename_le _ _).trans ((hPs o).1.trans hD.symm.le)
  have hnorm : ∀ o, mvpolyPolySuppDef_48 (φ o) ≤ X ^ D := by
    intro o
    by_cases ho : o ∈ T
    · simp [φ, ho, mvpolyPolySuppDef_48]
    · rw [hφ o ho, polynomial_rings_eq_of_mvpoly_poly_lem_108 (h_inj_hyp_140 o ho), hD]; exact (hPs o).2
  have hcard : card (PolynomialRingsNormNs.mvpolyPolyDef_50 φ) ≤ g :=
    (polynomial_rings_le_of_mvpoly_poly_lem_168 φ hι h_le_hyp_3044 IsPolyCoeffNatDegLePred6).trans (by rw [hg]; exact Nat.le_mul_of_pos_right _ (by positivity))
  have h_step_hyp_11552 : card (σ ⊕ Fin r) ≤ 2 ^ (a + 2) :=
    hι.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega)))
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ o, Bounded2 g (PolynomialRingsNormNs.generic φ o) := fun o =>
    witt_subspace_prop_of_mvpoly_poly_lem_190 (PolynomialRingsNormNs.card_supp_le_of_tot_deg_lem φ a D h_step_hyp_11552 o (IsPolyCoeffNatDegLePred6 o))
      (by rw [hg]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _))
  have h_step_hyp_50270 : IsMvpolyPolyPropPred238 (Finset.univ.map e')
      (fun i => subst (fun k => (PolynomialRingsNormNs.coeffDef_2 φ k : ℚ)) (PolynomialRingsNormNs.generic φ i)) ξ := by
    simp only [PolynomialRingsNormNs.abelian_heights_eq_lem_2790]; exact h_step_hyp_35400
  have h_step_hyp_11940 : AlgebraicIndependent ℚ (ξ ∘ e') := by rw [hxe]; exact hind
  obtain ⟨γ', hγ', c', combinatoricsGraphDef_306, θ, W, B, A, h_step_hyp_58284, hθ, h_step_hyp_44912, h_step_hyp_18248, h_log_hyp_526, h_step_hyp_18768, hlast⟩ :=
    hgen a g s ℚ 𝒢.K (PolynomialRingsNormNs.mvpolyPolyDef_50 φ) (σ ⊕ Fin r) (fun k => (PolynomialRingsNormNs.coeffDef_2 φ k : ℚ)) e'
      (fun l => PolynomialRingsNormNs.generic φ l) ξ hι hcard supp_coeff_le_of_mvpoly_poly_lem_80 h_step_hyp_50270 h_step_hyp_11940
  obtain ⟨h_prod_ne_zero_hyp_6, artin_galois_exists_of_submodule_matrix_lem, hB0, hAx⟩ := hlast
  generalize hG : (coreArithmeticDef_1626 a)^[729] g = G at h_step_hyp_58284 hθ h_step_hyp_44912 h_step_hyp_18248 h_log_hyp_526
  have h_finrank_le_hyp_142 := polynomial_rings_le_lem_1408 h_le_hyp_5482 a L D g hD hg
  rw [hG] at h_finrank_le_hyp_142
  have hN : G ≤ size (L + 2 * sumDef_256 a 2) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) h_finrank_le_hyp_142
  have h_le_hyp_708 : mvpolyPolyDef_1352 (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (abelianHeightsDef_36 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) W = 0 := by
    rw [← hxe]; exact h_prod_ne_zero_hyp_6
  have h_eventually_hyp_196 : Arithmetic2.V.ArtinGaloisNs3096.IsMvpolyPolyPropPred4 (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j)
      (abelianHeightsDef_36 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) W := by
    rw [← hxe]; exact artin_galois_exists_of_submodule_matrix_lem
  have h_deg_ne_hyp : mvpolyPolyDef_1352 (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (abelianHeightsDef_36 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) B ≠ 0 := by
    rw [← hxe]; exact hB0
  have h_step_hyp_3162 : ∀ l, mvpolyPolyDef_1352 (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (abelianHeightsDef_36 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) B * ξ l =
      mvpolyPolyDef_1352 (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (abelianHeightsDef_36 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) (A l) := by
    rw [← hxe]; exact hAx
  have h_log_le_hyp_386 : 1 ≤ 2 * Real.log X := by
    have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
    have := Real.log_two_gt_d9
    linarith
  have h_log_le_hyp_998 : 0 ≤ Real.log X := by linarith
  have h_sum_hyp_240 : ∑ k, AbcStatement.ht ((PolynomialRingsNormNs.coeffDef_2 φ k : ℤ) : ℚ) ≤ g * D * Real.log X := by
    calc ∑ k, AbcStatement.ht ((PolynomialRingsNormNs.coeffDef_2 φ k : ℤ) : ℚ) ≤ ∑ _k : PolynomialRingsNormNs.mvpolyPolyDef_50 φ, (D : ℝ) * Real.log X :=
          Finset.sum_le_sum fun k _ => log_coeff_le_of_mvpoly_poly_lem (by omega) (hnorm k.1) k.2
      _ = card (PolynomialRingsNormNs.mvpolyPolyDef_50 φ) * ((D : ℝ) * Real.log X) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * ((D : ℝ) * Real.log X) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_998)
      _ = g * D * Real.log X := by ring
  have h1 : 1 + ∑ k, AbcStatement.ht ((PolynomialRingsNormNs.coeffDef_2 φ k : ℤ) : ℚ) ≤ ((g * D + 2 : ℕ) : ℝ) * Real.log X := by
    have e1 : ((g * D + 2 : ℕ) : ℝ) * Real.log X = g * D * Real.log X + 2 * Real.log X := by push_cast; ring
    rw [e1]; linarith
  have h2 : (G : ℝ) * (((g * D + 2 : ℕ) : ℝ) * Real.log X) ≤ (size (L + 2 * sumDef_256 a 2) : ℝ) * Real.log X := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_finrank_le_hyp_142) h_log_le_hyp_998
  have h_eq_hyp_7622 : ∀ k, AbcStatement.ht (c' k) ≤ (size (L + 2 * sumDef_256 a 2) : ℝ) * Real.log X := fun k =>
    (h_step_hyp_58284.2.2 k).trans (le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2)
  have h_step_hyp_33884 : 𝒢.MatrixLinearNs2330 X (L + 3 * sumDef_256 a 2) (abelianHeightsDef_36 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) := by
    have h := coreArithmeticDef_1500 F γ' (σ ⊕ Fin r) 𝒢 a X (L + 2 * sumDef_256 a 2) c' ξ θ hsa (by omega) hX (by omega)
      (h_step_hyp_58284.2.1.trans hN) h_eq_hyp_7622 (fun l => 𝒢.polynomial_rings_le_lem_1544 (by omega) le_rfl (by omega) (hU.2 l).1) (witt_subspace_prop_of_mvpoly_poly_lem_190 hθ hN)
    rwa [show L + 2 * sumDef_256 a 2 + sumDef_256 a 2 = L + 3 * sumDef_256 a 2 by ring] at h
  have h_ne_zero_hyp_416 : ∀ l, ξ l ≠ 0 := fun l h => (hU.2 l).2 (by rw [h]; exact artin_galois_eq_zero_lem_6 𝒢.z)
  have h_step_hyp_46074 : ∀ l, MatrixLinearNs598.artinGaloisDef_50 (⟨W, B, A, h_step_hyp_18768⟩ : MatrixLinearNs598 γ' s (σ ⊕ Fin r)) (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j)
      (abelianHeightsDef_36 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) l = ξ l := fun l => by
    show mvpolyPolyDef_1352 _ _ _ (A l) / mvpolyPolyDef_1352 _ _ _ B = ξ l
    rw [← h_step_hyp_3162 l, mul_div_cancel_left₀ _ h_deg_ne_hyp]
  refine ⟨γ', hγ', ⟨W, B, A, h_step_hyp_18768⟩, c', abelianHeightsDef_36 (algebraMap ℚ 𝒢.K ∘ c') ξ θ,
    ⟨h_step_hyp_58284.2.1.trans hN, witt_subspace_prop_of_mvpoly_poly_lem_18 h_step_hyp_44912 hN, witt_subspace_prop_of_mvpoly_poly_lem_18 h_step_hyp_18248 hN, fun l => witt_subspace_prop_of_mvpoly_poly_lem_18 (h_log_hyp_526 l) hN,
      fun _ => ⟨by simp, by simp⟩⟩, h_eq_hyp_7622, h_step_hyp_33884,
    ⟨hind, h_eventually_hyp_196, ⟨h_le_hyp_708, poly_deriv_ne_zero_of_mvpoly_lem _ _ _ h_step_hyp_18768 h_le_hyp_708 h_eventually_hyp_196, fun l => by rw [h_step_hyp_46074 l]; exact h_ne_zero_hyp_416 l⟩,
      funext h_step_hyp_46074⟩, fun ρ hρ => PolynomialRingsNs1728.polynomial_rings_prop_of_mvpoly_poly_lem_360 _ ρ c' e ξ _ h_step_hyp_11940 artin_galois_exists_of_submodule_matrix_lem h_prod_ne_zero_hyp_6 hB0 hAx hρ⟩

end Arithmetic2.V.SharpForm
