module
public import Proofs.PolynomialRings.PolynomialRingsNs80PolynomialRingsIff
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs64Extend2
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256
open MvPolynomial Arithmetic2.V.EffectiveForm Matrix Fintype
open scoped Nat

theorem tot_deg_le_of_mvpoly_poly_lem_276 {Λ σ : Type} [CommRing Λ] (p : MvPolynomial σ ℤ) :
    (mvpolyPolyIdealDef_42 Λ p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem matrix_linear_le_lem_2084 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g n a b β : ℕ} (hn : n ≤ g) (ha : a ≤ g) (hb
    : b ≤ g)
    (hβ : β ≤ G g) :
    n + b + b * (β + 1) ^ n ≤ G^[6] g ∧
      (b * (β + 1) ^ n + 1)! * (a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1) ^ (b * (β + 1) ^ n + 1)
          ≤ G^[9] g ∧
      (b * (β + 1) ^ n + 1)! * (a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1) ^ (b * (β + 1) ^ n + 1)
          + n * β +
        (β + 1) ^ n ≤ G^[11] g := by
  have g1 : g ≤ G^[1] g := hG.core_arithmetic_le_lem_262 1 g
  have h_le_hyp_11092 : β ≤ G^[1] g := by simpa using hβ
  have core_arithmetic_eq_lem_7168 : 1 ≤ G^[1] g := by have := hG.core_arithmetic_le_lem_36 g; simp only [Function.iterate_one]; omega
  have s2 : β + g ≤ G^[2] g := hG.log_le_lem_14 h_le_hyp_11092 g1
  have h_le_hyp_1686 : β + 1 ≤ G^[2] g := hG.log_le_lem_14 h_le_hyp_11092 core_arithmetic_eq_lem_7168
  have witt_subspace_eq_lem_2272 : β + g + 1 ≤ G^[3] g := hG.log_le_lem_14 s2 (hG.up core_arithmetic_eq_lem_7168 (by norm_num))
  have matrix_linear_le_lem_512 : (β + g + 1) ^ n ≤ G^[4] g := hG.artin_galois_le_of_nat_deg_lem witt_subspace_eq_lem_2272 (hG.up (hn.trans g1) (by norm_num))
  have core_arithmetic_exists_lem_1208 : (β + 1) ^ n ≤ G^[4] g := hG.artin_galois_le_of_nat_deg_lem (hG.up h_le_hyp_1686 (by norm_num)) (hG.up (hn.trans g1) (by
      norm_num))
  have SchemesCurvesNs194 : a * (β + g + 1) ^ n ≤ G^[5] g := hG.tensor_liouville_le_lem_8 (hG.up (ha.trans g1) (by norm_num)) matrix_linear_le_lem_512
  have PolynomialRingsNs2338 : b * (β + 1) ^ n ≤ G^[5] g := hG.tensor_liouville_le_lem_8 (hG.up (hb.trans g1) (by norm_num)) core_arithmetic_exists_lem_1208
  have t2 : 2 ^ g ≤ G^[2] g := hG.core_arithmetic_le_lem_770 g1
  have matrix_linear_le_lem_2088 : 2 ^ g * 2 ^ g ≤ G^[3] g := hG.tensor_liouville_le_lem_8 t2 t2
  have MatrixLinearNs1518 : a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) ≤ G^[6] g := hG.tensor_liouville_le_lem_8 SchemesCurvesNs194 (hG.up matrix_linear_le_lem_2088 (by norm_num))
  have ConvexMeasureNs702 : a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1 ≤ G^[7] g := hG.log_le_lem_14 MatrixLinearNs1518 (hG.up core_arithmetic_eq_lem_7168 (by
      norm_num))
  have PolynomialRingsNs2174 : b * (β + 1) ^ n + 1 ≤ G^[6] g := hG.log_le_lem_14 PolynomialRingsNs2338 (hG.up core_arithmetic_eq_lem_7168 (by norm_num))
  have PolynomialRingsNs1754 : (b * (β + 1) ^ n + 1)! ≤ G^[7] g := hG.core_arithmetic_le_lem_62 PolynomialRingsNs2174
  have DiscrFinrankLogStruct46 := hG.artin_galois_le_of_nat_deg_lem ConvexMeasureNs702 (hG.up PolynomialRingsNs2174 (by norm_num : 6 ≤ 7))
  have IsCoreArithmeticLePred148 := hG.tensor_liouville_le_lem_8 (hG.up PolynomialRingsNs1754 (by norm_num : 7 ≤ 8)) DiscrFinrankLogStruct46
  have nβ : n * β ≤ G^[2] g := hG.tensor_liouville_le_lem_8 (hn.trans g1) h_le_hyp_11092
  have IsCoreArithmeticLePred56 := hG.log_le_lem_14 IsCoreArithmeticLePred148 (hG.up nβ (by norm_num : 2 ≤ 9))
  have h_le_hyp_382 := hG.log_le_lem_14 IsCoreArithmeticLePred56 (hG.up core_arithmetic_exists_lem_1208 (by norm_num : 4 ≤ 10))
  have N2 : n + b ≤ G^[2] g := hG.log_le_lem_14 (hn.trans g1) (hb.trans g1)
  exact ⟨hG.log_le_lem_14 (hG.up N2 (by norm_num)) PolynomialRingsNs2338, IsCoreArithmeticLePred148, h_le_hyp_382⟩

theorem matrix_linear_eq_lem_13584 : IsMatrixLinearEqPred696 := by
  intro hH G G' hL hD g σ μ ι _ _ _ A hA
  classical
  obtain ⟨hcard, h_log_hyp_526⟩ := hA
  have hG := hL.1
  set n := card σ with hn
  set β := degreeBound n g with h_step_hyp_31898
  have hβ : β ≤ G g := hD n g (by omega)
  have IsPolyCoeffNatDegLePred6 : ∀ m i, (A m i).totalDegree ≤ g := fun m i => (h_log_hyp_526 m i).1
  obtain ⟨d, v, core_arithmetic_exists_lem_828, h_le_hyp_7622, h_step_hyp_13546, h_val_lt_hyp_40, h_mem_hyp_2074⟩ :=
    CombinatoricsGraphNs64.sum_eq_of_matrix_abs_lem (PolynomialRingsNs80.matrixMvpolyPolyDef A β (β + g)) (H := 2 ^ g)
      (fun p q => PolynomialRingsNs80.abs_le_of_mvpoly_poly_lem_10 h_log_hyp_526 p q)
  obtain ⟨hS1, hS2, val_fld_3972⟩ := matrix_linear_le_lem_2084 hG (n := n) (a := card μ) (b := card ι) (by omega)
      (by omega)
    (by omega) hβ
  set K := (card ι * (β + 1) ^ n + 1)! * (card μ * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1) ^
    (card ι * (β + 1) ^ n + 1) with hK
  have hbound : CombinatoricsGraphNs64.bound (μ × PolynomialRingsNs80.IsPolynomialRingsIffPred2 σ (β + g)) (ι × PolynomialRingsNs80.IsPolynomialRingsIffPred2 σ β) (2 ^
      g) = (K : ℤ) := by
    simp only [CombinatoricsGraphNs64.bound, Fintype.card_prod, Fintype.card_coe, PolynomialRingsNs80.mvpoly_poly_card_le_lem_18, hK]
    push_cast
    ring
  rw [hbound] at h_le_hyp_7622 h_step_hyp_13546
  have h_step_hyp_7498 : ∀ j c, (v j c).natAbs ≤ 2 ^ K := by
    intro j c
    have h1 : ((v j c).natAbs : ℤ) ≤ K := by rw [← Int.abs_eq_natAbs]; exact h_step_hyp_13546 j c
    have h2 : K < 2 ^ K := Nat.lt_two_pow_self
    omega
  set e := Fintype.equivFin (ι × PolynomialRingsNs80.IsPolynomialRingsIffPred2 σ β)
  refine ⟨card (ι × PolynomialRingsNs80.IsPolynomialRingsIffPred2 σ β), Matrix.of fun i k => PolynomialRingsNs80.mvpolyPolyProdDef β (v (e.symm k)) i,
      ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, PolynomialRingsNs80.mvpoly_poly_card_le_lem_18]
    exact hL.le hS1 (by norm_num)
  · intro i k
    exact (combinatorics_graph_eq_lem_6106 σ σ _ _ _ 0).1 (hL.le val_fld_3972 (by norm_num)) (PolynomialRingsNs80.card_prop_lem_24 _ (h_step_hyp_7498 _) i)
  · refine Matrix.ext fun m k => ?_
    have := congrFun (PolynomialRingsNs80.polynomial_rings_eq_zero_of_mvpoly_poly_lem_254 IsPolyCoeffNatDegLePred6 (h_val_lt_hyp_40 (e.symm k))) m
    simpa [Matrix.mul_apply, mulVec, dotProduct] using this
  · intro Λ _ hF hu x hx
    have h_le_hyp_6002 : d.natAbs ≤ G' g := by
      have h1 : (d.natAbs : ℤ) ≤ K := by rw [← Int.abs_eq_natAbs]; exact h_le_hyp_7622
      have h2 : K ≤ G' g := hL.le hS2 (by norm_num)
      omega
    have h_step_hyp_57906 : IsUnit ((d : ℤ) : Λ) := by
      have hdvd : d ∣ ((G' g)! : ℤ) :=
        Int.natAbs_dvd.mp (by exact_mod_cast Nat.dvd_factorial (Int.natAbs_pos.mpr core_arithmetic_exists_lem_828) h_le_hyp_6002)
      obtain ⟨c, hc⟩ := hdvd
      have hc' : ((G' g)! : Λ) = (d : Λ) * (c : Λ) := by
        exact_mod_cast congrArg (Int.cast : ℤ → Λ) hc
      rw [hc'] at hu
      exact isUnit_of_mul_isUnit_left hu
    let _ : Field Λ := hF.toField
    have h_exists_hyp_20 := hH g Λ σ μ ι (A.map (mvpolyPolyIdealDef_42 Λ)) (by omega)
      (fun m i => (tot_deg_le_of_mvpoly_poly_lem_276 (A m i)).trans (IsPolyCoeffNatDegLePred6 m i))
    have hx' := h_exists_hyp_20.1 x hx
    set B : Matrix ι (Fin (card (ι × PolynomialRingsNs80.IsPolynomialRingsIffPred2 σ β))) (MvPolynomial σ ℤ) :=
      Matrix.of fun i k => PolynomialRingsNs80.mvpolyPolyProdDef β (v (e.symm k)) i with hB
    have hcols : Submodule.span (MvPolynomial σ Λ)
        {y | A.map (mvpolyPolyIdealDef_42 Λ) *ᵥ y = 0 ∧ ∀ i, (y i).totalDegree ≤ degreeBound (card σ) g} ≤
        LinearMap.range (B.map (mvpolyPolyIdealDef_42 Λ)).mulVecLin := by
      rw [Submodule.span_le]
      rintro y ⟨hy0, h_step_hyp_37684⟩
      obtain ⟨a, ha⟩ := h_mem_hyp_2074 Λ h_step_hyp_57906 (PolynomialRingsNs80.mvpolyPolyDef_92 β y)
        (by simpa using PolynomialRingsNs80.polynomial_rings_eq_zero_of_mvpoly_poly_lem_110 h_step_hyp_37684 hy0 (β + g))
      have h_step_hyp_48096 : y = ∑ j, (C (a j) : MvPolynomial σ Λ) • PolynomialRingsNs80.mvpolyPolyProdDef β (fun q => (v j q : Λ)) :=
          by
        rw [← PolynomialRingsNs80.mvpoly_poly_sum_eq_lem_58, ← ha, PolynomialRingsNs80.polynomial_rings_eq_of_mvpoly_poly_lem_216 h_step_hyp_37684]
      rw [SetLike.mem_coe, h_step_hyp_48096]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ⟨Pi.single (e j) 1, ?_⟩
      funext i
      simp [hB, PolynomialRingsNs80.polynomial_rings_eq_lem_298]
    obtain ⟨z, hz⟩ := hcols hx'
    exact ⟨z, hz⟩

end Arithmetic2.ArtinGaloisNs1256
