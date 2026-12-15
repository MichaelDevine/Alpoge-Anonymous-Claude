import Mathlib
import Proofs.CombinatoricsGraph.MatrixLinearNs1864ZmodLtPred8
import Proofs.AbelianHeights.PolynomialRingsNs408AbelianHeightsEq
import Proofs.MatrixLinear.MatrixLinearNs272WittSubspaceEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs272

open MvPowerSeries AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.Z AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1864 AbelianHeightsNs446.MatrixLinearNs1640.PolynomialRingsNs408

noncomputable section

section CMFieldProperties

variable {B : Type} [CommRing B] [Algebra ℂ B]

theorem abelian_heights_eq_zero_of_abs_lem_4 : ∀ {n : ℕ} (δ : Fin n → Derivation ℂ B B) (b : B), matrixLinearDef_680 δ 0 b = b
  | 0, _, _ => rfl
  | n + 1, δ, b => by
    rw [combinatorics_graph_eq_lem_3734]
    have : (0 : Fin (n + 1) →₀ ℕ).tail = 0 := by
      ext i
      rfl
    rw [this, abelian_heights_eq_zero_of_abs_lem_4]
    rfl

theorem abelian_heights_eq_zero_of_abs_lem_2 : ∀ {n : ℕ} (δ : Fin n → Derivation ℂ B B) (k : Fin n) (b : B),
    matrixLinearDef_680 δ (Finsupp.single k 1) b = δ k b
  | 0, _, k, _ => k.elim0
  | n + 1, δ, k, b => by
    rw [combinatorics_graph_eq_lem_3734]
    refine Fin.cases ?_ (fun k' => ?_) k
    · have ht : (Finsupp.single (0 : Fin (n + 1)) 1).tail = 0 := by
        ext i
        simp [Finsupp.tail_apply]
      rw [ht, abelian_heights_eq_zero_of_abs_lem_4, Finsupp.single_eq_same]
      rfl
    · have ht : (Finsupp.single k'.succ 1).tail = Finsupp.single k' 1 := by
        ext i
        simp [Finsupp.tail_apply, Finsupp.single_apply, Fin.succ_inj]
      have h0 : (Finsupp.single k'.succ 1 : Fin (n + 1) →₀ ℕ) 0 = 0 := by
        simp [Fin.succ_ne_zero]
      rw [ht, h0, abelian_heights_eq_zero_of_abs_lem_2]
      rfl

theorem abelian_heights_ne_zero_of_abs_lem_2 (D : Derivation ℂ B B) : ∀ k : ℕ, (⇑D)^[k] 0 = 0
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, map_zero, abelian_heights_ne_zero_of_abs_lem_2 D k]

theorem abelian_heights_ne_zero_of_abs_lem : ∀ {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (b : B),
    μ ≠ 0 → (∀ k, δ k b = 0) → matrixLinearDef_680 δ μ b = 0
  | 0, _, μ, _, hμ, _ => absurd (Subsingleton.elim μ 0) hμ
  | n + 1, δ, μ, b, hμ, hk => by
    rw [combinatorics_graph_eq_lem_3734]
    by_cases ht : μ.tail = 0
    · rw [ht, abelian_heights_eq_zero_of_abs_lem_4]
      have h0 : μ 0 ≠ 0 := by
        intro h
        apply hμ
        rw [← Finsupp.cons_tail μ, ht, h, Finsupp.cons_zero_zero]
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hj, Function.iterate_succ_apply, hk 0, abelian_heights_ne_zero_of_abs_lem_2]
    · rw [abelian_heights_ne_zero_of_abs_lem (fun j => δ j.succ) μ.tail b ht (fun k => hk k.succ), abelian_heights_ne_zero_of_abs_lem_2]

end CMFieldProperties

variable {l : ℂ} (Λ : AbelianHeightsNs22 l) {m : ℕ}

def MatrixLinearNs1182 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) : MatrixLinearNs2040 →+* MvPowerSeries (Fin m) ℂ :=
  combinatoricsGraphDef_582 (fun j => Λ.val_iff_lem_160 (u j)) (MvPolynomial.aeval (Λ.IsSuppAbsLePred w)).toRingHom

theorem abelian_heights_eq_lem_2460 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : MatrixLinearNs2040) :
    MatrixLinearNs1182 Λ u w b = mvpolyPolyIdealDef_64 Λ u w b := rfl

theorem mvpoly_poly_coeff_eq_lem_198 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : MatrixLinearNs2040) (μ : Fin m →₀ ℕ) :
    coeff μ (MatrixLinearNs1182 Λ u w b) =
      MvPolynomial.aeval (Λ.IsSuppAbsLePred w) (prodDef_126 (fun j => Λ.val_iff_lem_160 (u j)) μ b) :=
  coeff_eq_lem_742 _ _ _ _

theorem abelian_heights_eq_lem_800 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (c : ℂ) (b : MatrixLinearNs2040) :
    MatrixLinearNs1182 Λ u w (c • b) = c • MatrixLinearNs1182 Λ u w b := by
  ext μ
  rw [mvpoly_poly_coeff_eq_lem_198, combinatorics_graph_eq_lem_6312, map_smul, coeff_smul, mvpoly_poly_coeff_eq_lem_198, smul_eq_mul]

theorem mvpoly_poly_eq_lem_1796 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : MatrixLinearNs2040) :
    constantCoeff (MatrixLinearNs1182 Λ u w b) = MvPolynomial.aeval (Λ.IsSuppAbsLePred w) b := by
  rw [← coeff_zero_eq_constantCoeff_apply, mvpoly_poly_coeff_eq_lem_198, prodDef_126]
  simp [abelian_heights_eq_zero_of_abs_lem_4]

theorem mvpoly_poly_coeff_eq_lem_188 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : MatrixLinearNs2040) (k : Fin m) :
    coeff (Finsupp.single k 1) (MatrixLinearNs1182 Λ u w b) = MvPolynomial.aeval (Λ.IsSuppAbsLePred w) (Λ.val_iff_lem_160 (u k) b) := by
  rw [mvpoly_poly_coeff_eq_lem_198, prodDef_126, abelian_heights_eq_zero_of_abs_lem_2]
  have : (∏ j, (((Finsupp.single k 1 : Fin m →₀ ℕ) j).factorial : ℂ)) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  rw [this, inv_one, one_smul]

theorem poly_eq_zero_lem_32 (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.val_iff_lem_160 v (artinGaloisDef_864 i ^ 2 - Polynomial.aeval (convexMeasureDef_152 i) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, poly_deriv_eq_lem_110, abelian_heights_eq_lem_2628]
  simp only [smul_eq_mul, nsmul_eq_mul, MvPolynomial.smul_eq_C_mul]
  push_cast
  ring

theorem mvpoly_poly_eq_zero_lem_300 (w : Fin 4 → ℂ) (i : Fin 4) (hw : w i ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice) :
    MvPolynomial.aeval (Λ.IsSuppAbsLePred w) (artinGaloisDef_864 i ^ 2 - Polynomial.aeval (convexMeasureDef_152 i) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) = 0 := by
  rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
  simp only [artinGaloisDef_864, convexMeasureDef_152, MvPolynomial.aeval_X, abelian_heights_eq_lem_2708, abelian_heights_eq_lem_442, Polynomial.coe_aeval_eq_eval]
  rw [AbelianHeightsNs22.linear_recurrence_eq_zero_of_submodule_matrix_lem_4, AbelianHeightsNs22.abelianHeightsDef_14, AbelianHeightsNs22.derivDef_4, deriv_eq_lem_256 _ _ _ hw, sub_self]

theorem poly_eq_zero_lem_12 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (i : Fin 4)
    (hw : w i ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice) :
    MatrixLinearNs1182 Λ u w (artinGaloisDef_864 i ^ 2 - Polynomial.aeval (convexMeasureDef_152 i) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) = 0 := by
  ext μ
  rw [mvpoly_poly_coeff_eq_lem_198, map_zero]
  by_cases hμ : μ = 0
  · subst hμ
    simp only [prodDef_126, abelian_heights_eq_zero_of_abs_lem_4, Finsupp.coe_zero, Pi.zero_apply, Nat.factorial_zero,
      Nat.cast_one, Finset.prod_const_one, inv_one, one_smul]
    exact mvpoly_poly_eq_zero_lem_300 Λ w i hw
  · rw [prodDef_126, abelian_heights_ne_zero_of_abs_lem _ μ _ hμ (fun k => poly_eq_zero_lem_32 Λ _ i), smul_zero, map_zero]

theorem abelian_heights_eq_lem_166 (L : PeriodPair) (z : ℂ) (h : 2 * z ∉ L.lattice) : z ∉ L.lattice := by
  intro hz
  apply h
  have : (2 : ℂ) * z = z + z := two_mul z
  rw [this]
  exact L.lattice.add_mem hz hz

theorem deriv_ne_zero_lem_42 (hinj : IsDerivMemPred4) (L : PeriodPair) (z : ℂ) (h : 2 * z ∉ L.lattice) :
    PeriodPair.derivWeierstrassP L z ≠ 0 := by
  intro h0
  have hz := abelian_heights_eq_lem_166 L z h
  have hz' : -z ∉ L.lattice := fun h' => hz (by simpa using L.lattice.neg_mem h')
  have := hinj L z (-z) hz hz' (PeriodPair.weierstrassP_neg L z).symm
    (by rw [PeriodPair.derivWeierstrassP_neg, h0, neg_zero])
  apply h
  rwa [sub_neg_eq_add, ← two_mul] at this

theorem abelian_heights_exists_lem_26 (hinj : IsDerivMemPred4) (J : Finset (Fin 4)) (p1 γ γ' : Fin 4 → ℂ)
    (hγ : γ ∈ absDef_26 J) (hγ' : γ' ∈ absDef_26 J)
    (hoff : ∀ i ∈ J, p1 i + γ i ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice)
    (h_step_hyp_20590 : ∀ i ∈ J, p1 i + γ' i ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice)
    (hdist : γ - γ' ∈ matrixLinearDef_1222 Λ J → γ = γ') (coeff_ne_zero_of_val_lem : γ ≠ γ') :
    ∃ i ∈ J, Λ.abelianHeightsDef_14 i (p1 i + γ i) ≠ Λ.abelianHeightsDef_14 i (p1 i + γ' i) ∨
      Λ.derivDef_4 i (p1 i + γ i) ≠ Λ.derivDef_4 i (p1 i + γ' i) := by
  by_contra core_arithmetic_eq_lem_7230
  push Not at core_arithmetic_eq_lem_7230
  apply coeff_ne_zero_of_val_lem
  apply hdist
  refine ⟨?_, ?_⟩
  · intro i _
    show (γ - γ') i ∈ (Λ.core_arithmetic_eq_lem_17920 i).lattice
    by_cases hi : i ∈ J
    · obtain ⟨hx, hy⟩ := core_arithmetic_eq_lem_7230 i hi
      have hx' : PeriodPair.weierstrassP (Λ.core_arithmetic_eq_lem_17920 i) (p1 i + γ i) =
          PeriodPair.weierstrassP (Λ.core_arithmetic_eq_lem_17920 i) (p1 i + γ' i) := by
        simpa [AbelianHeightsNs22.abelianHeightsDef_14] using hx
      have hy' : PeriodPair.derivWeierstrassP (Λ.core_arithmetic_eq_lem_17920 i) (p1 i + γ i) =
          PeriodPair.derivWeierstrassP (Λ.core_arithmetic_eq_lem_17920 i) (p1 i + γ' i) := by
        simpa [AbelianHeightsNs22.derivDef_4] using hy
      have := hinj _ _ _ (hoff i hi) (h_step_hyp_20590 i hi) hx' hy'
      simpa [Pi.sub_apply] using this
    · rw [Pi.sub_apply, hγ i hi, hγ' i hi, sub_zero]
      exact (Λ.core_arithmetic_eq_lem_17920 i).lattice.zero_mem
  · intro i hi
    show (γ - γ') i = 0
    rw [Pi.sub_apply, hγ i hi, hγ' i hi, sub_zero]

end

end AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs272
