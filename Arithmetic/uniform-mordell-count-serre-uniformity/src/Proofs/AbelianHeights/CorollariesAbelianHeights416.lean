module
public import Proofs.AbelianHeights.CorollariesDiscrPrimeCoeff
import Proofs.CombinatoricsGraph.CombinatoricsGraphReduceReducePolynomialRings1170

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical
open Corollaries.CombinatoricsGraphReduceNs

variable {p : ℕ} [Fact p.Prime]

private def abelianHeightsDef_416 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma abelian_heights_le_lem_74 : abelianHeightsDef_344 = abelianHeightsDef_416 160 := rfl

private lemma abelian_heights_le_lem_736 (k : ℕ) (hk : 3 ≤ k) : 100 ≤ abelianHeightsDef_416 k := by
  unfold abelianHeightsDef_416
  have h1 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 ^ 2 ^ 3 ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h1
  calc 100 ≤ 2 ^ 2 ^ 3 := by norm_num
    _ ≤ 2 ^ 2 ^ k := h2

omit [Fact p.Prime] in
private lemma core_arithmetic_le_lem_6012 (h : abelianHeightsDef_344 ≤ p) : 100 ≤ p := by
  rw [abelian_heights_le_lem_74] at h
  have := abelian_heights_le_lem_736 160 (by norm_num)
  omega

private lemma discr_eq_lem_10 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (φ : F →+* ℂ) (τ : ℍ) (μ : ℂ) (h : IsAbelianHeightsNeZeroPred52 (φ W.c₄) (φ W.c₆) τ μ) :
    φ (jInv W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 := by
  obtain ⟨hμ, h4, core_arithmetic_eq_lem_23628⟩ := h
  have hrel := congrArg φ W.c_relation
  simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
  rw [h4, core_arithmetic_eq_lem_23628] at hrel
  have hD := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ
  have core_arithmetic_exists_lem_828 : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  have h_ne_zero_hyp_158 : φ W.Δ = μ ^ 12 * ModularForm.discriminant τ := by
    rw [hD]; linear_combination hrel / 1728
  unfold jInv
  rw [map_div₀, map_pow, h_ne_zero_hyp_158, h4]
  field_simp

private def IsMatrixZmodZmodEqZeroPred (g : SL(2, ZMod p)) : Prop :=
  (g 1 0).val < (-g 1 0).val ∨ g 1 0 = 0 ∧ (g 0 0).val < (-g 0 0).val

private noncomputable def zmodMatrixZmodDef_18 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Finset SL(2, ZMod p) :=
  (matrixZmodMatrixDef_20 J).filter IsMatrixZmodZmodEqZeroPred

private lemma abelian_heights_iff_of_zmod_lem_8 {t : ZMod p} (hp : 3 ≤ p) (ht : t ≠ 0) :
    t.val < (-t).val ↔ ¬ (-t).val < t.val := by
  have : NeZero t := ⟨ht⟩
  have core_arithmetic_eq_lem_15176 : (-t).val = p - t.val := ZMod.val_neg_of_ne_zero t
  have hlt : t.val < p := ZMod.val_lt t
  have hpos : 0 < t.val := by
    rcases Nat.eq_zero_or_pos t.val with h | h
    · exact absurd ((ZMod.val_eq_zero t).mp h) ht
    · exact h
  have hodd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h | h
    · omega
    · exact h
  rw [core_arithmetic_eq_lem_15176]
  omega

private lemma abelian_heights_iff_of_zmod_lem_10 (hp : 3 ≤ p) (g : SL(2, ZMod p)) :
    IsMatrixZmodZmodEqZeroPred (-g) ↔ ¬ IsMatrixZmodZmodEqZeroPred g := by
  have hneg : ∀ i j, (-g) i j = -(g i j) := fun i j => by
    simp [SpecialLinearGroup.coe_neg]
  unfold IsMatrixZmodZmodEqZeroPred
  rw [hneg, hneg, neg_neg, neg_neg]
  by_cases h_step_hyp_48100 : g 1 0 = 0
  · have h_step_hyp_49946 : g 0 0 ≠ 0 := by
      intro h0
      have hd := g.2
      rw [Matrix.det_fin_two] at hd
      have : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = 0 := h0
      have h' : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 := h_step_hyp_48100
      rw [this, h'] at hd
      simp at hd
    simp only [h_step_hyp_48100, neg_zero, lt_self_iff_false, false_or, true_and]
    have := abelian_heights_iff_of_zmod_lem_8 hp h_step_hyp_49946
    tauto
  · have := abelian_heights_iff_of_zmod_lem_8 hp h_step_hyp_48100
    have hn : -g 1 0 ≠ 0 := neg_ne_zero.mpr h_step_hyp_48100
    simp only [h_step_hyp_48100, hn, false_and, or_false]
    tauto

private lemma abelian_heights_mem_of_matrix_zmod_lem_2 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ matrixZmodMatrixDef_20 J) : -g ∈ matrixZmodMatrixDef_20 J := by
  unfold matrixZmodMatrixDef_20 at hg ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  rw [SpecialLinearGroup.coe_neg]
  rcases hg with h | h
  · left
    rw [Matrix.neg_mul, Matrix.mul_neg, h]
  · right
    rw [Matrix.neg_mul, Matrix.mul_neg, h]

private lemma sum_mem_of_matrix_zmod_lem_4 (hp : 3 ≤ p) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (f : (Fin 3 → ZMod p) → ℂ)
    (hf : matrixZmodDef_28 ρ (-1) f = f) :
    zmodMatrixZmodDef_8 ρ J f = 2 • ∑ g ∈ zmodMatrixZmodDef_18 J, matrixZmodDef_28 ρ g f := by
  have hF : ∀ g : SL(2, ZMod p), matrixZmodDef_28 ρ (-g) f = matrixZmodDef_28 ρ g f := fun g => by
    rw [← mul_neg_one, matrix_linear_eq_of_zmod_lem_26, hf]
  unfold zmodMatrixZmodDef_8 zmodMatrixZmodDef_18
  rw [← Finset.sum_filter_add_sum_filter_not (matrixZmodMatrixDef_20 J) IsMatrixZmodZmodEqZeroPred, two_nsmul]
  congr 1
  refine Finset.sum_nbij' (fun g => -g) (fun g => -g) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter] at hg ⊢
    exact ⟨abelian_heights_mem_of_matrix_zmod_lem_2 hg.1, (abelian_heights_iff_of_zmod_lem_10 hp g).mpr hg.2⟩
  · intro g hg
    simp only [Finset.mem_filter] at hg ⊢
    refine ⟨abelian_heights_mem_of_matrix_zmod_lem_2 hg.1, ?_⟩
    rw [abelian_heights_iff_of_zmod_lem_10 hp]
    exact not_not.mpr hg.2
  · intro g _
    simp
  · intro g _
    simp
  · intro g _
    exact (hF g).symm

private lemma abelian_heights_eq_of_matrix_zmod_lem_6 (h_step_hyp_10942 : IsMatrixPrimeZmodExistsPred6) {n s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hp : 20 ≤ p) (hT : IsPrimeZmodDvdPred p n s k)
    (hκ : IsCoprimeSumExistsPred2 n κ) (hρ : IsMatrixZmodMatrixExistsPred2 ρ) (τ : ℍ) :
    matrixZmodDef_28 ρ (-1) (matrixDef_484 κ τ) = matrixDef_484 κ τ := by
  have hk : Even k := by
    rcases hT with ⟨_, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ <;> decide
  have mvpoly_poly_coeff_eq_lem_106 : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have he : ModularForm.eta (τ : ℂ) ^ s ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.im_pos)
  funext x
  have h := (h_step_hyp_10942 p n s k κ ρ hp hT hκ hρ).1 (-1) τ x
  rw [ModularForm.SL_slash_apply, mvpoly_poly_coeff_eq_lem_106, ModularGroup.SL_neg_smul, one_smul] at h
  have hden : UpperHalfPlane.denom (SpecialLinearGroup.toGL
      ((SpecialLinearGroup.map (Int.castRingHom ℝ)) (-1 : SL(2, ℤ)))) (τ : ℂ) = -1 := by
    simp [UpperHalfPlane.denom]
  have hz : ((-1 : ℂ)) ^ (-(k : ℤ)) = 1 := Even.neg_one_zpow ((Int.even_coe_nat k).2 hk).neg
  rw [hden, hz, mul_one] at h
  simp only [contDef_28, matrixZmodDef_28] at h ⊢
  have h' : (∑ y, (∏ i, ρ (-1) (x i) (y i)) * matrixDef_484 κ τ y) * ModularForm.eta τ ^ s =
      matrixDef_484 κ τ x * ModularForm.eta τ ^ s := by
    rw [Finset.sum_mul, h]
    exact Finset.sum_congr rfl fun y _ => by ring
  exact mul_right_cancel₀ he h'

private lemma abelian_heights_prop_of_matrix_zmod_lem_4 (h_step_hyp_40454 : IsMatrixPrimeCardNeZeroPred2) {n s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hp : abelianHeightsDef_344 ≤ p) (hT : IsPrimeZmodDvdPred p n s k)
    (hκ : IsCoprimeSumExistsPred2 n κ) (hρ : IsMatrixZmodMatrixExistsPred2 ρ) (hc : c ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (haJ : a ᵥ* J = c • a) (h_step_hyp_53618 : b ᵥ* J = -c • b) (γ : SL(2, ZMod p))
    (hγ : ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0) (K : Type) [Field K]
    (χ : matrixZmodPrimeDef p →+* K) (u : (Fin 3 → ZMod p) → matrixZmodPrimeDef p) (hχ : χ p ≠ 0)
    (hu : ∀ z, (u z : ℂ) = p ^ 6 *
      ∑ g ∈ zmodMatrixZmodDef_18 J, matrixZmodDef_28 ρ (g * γ) (fun y => (matrixSumZmodDef_2 n κ y : ℂ)) z) :
    ∃ z, χ (u z) ≠ 0 := by
  classical
  have h_le_hyp_2166 := core_arithmetic_le_lem_6012 hp
  have hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 := hT.1
  have h_le_hyp_2446 : n ≤ 19 := by omega
  have h_le_hyp_4810 : (48 : ZMod p) ≠ 0 := by
    exact_mod_cast matrix_zmod_exists_lem_6 (p := p) (m := 48) (by omega) (by omega)
  have h_nat_deg_eq_hyp_32 : (p : K) ≠ 0 := by simpa using hχ
  obtain ⟨matrix_linear_mem_lem_1702, diff_det_eq_of_matrix_lem_6⟩ := det_eq_zero_of_matrix_zmod_lem (by omega) hc ha hb haJ h_step_hyp_53618
  have h_le_hyp_1282 : γ.1 * (γ⁻¹ : SL(2, ZMod p)).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have h_zmod_eq_hyp : (γ⁻¹ : SL(2, ZMod p)).1 * γ.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  set J' : Matrix (Fin 2) (Fin 2) (ZMod p) := (γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1 with hJ'
  have h_step_hyp_2966 : J'.trace = 0 := by
    rw [hJ', Matrix.trace_mul_comm, ← Matrix.mul_assoc, h_le_hyp_1282, Matrix.one_mul, matrix_linear_mem_lem_1702]
  have hdet' : J'.det = -c ^ 2 := by
    rw [hJ', Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, diff_det_eq_of_matrix_lem_6]
    ring
  have hsplit : IsDetPrimeZmodExistsPred2 J' :=
    ⟨h_step_hyp_2966, by rw [hdet']; exact neg_ne_zero.2 (pow_ne_zero 2 hc), c, by rw [hdet']; ring⟩
  have h_mem_hyp_76 : ∀ g ∈ matrixZmodMatrixDef_20 J,
      (γ⁻¹ * g * γ : SL(2, ZMod p)) ∈ matrixZmodMatrixDef_20 J' := fun g hg =>
    zmod_mem_of_matrix_lem γ hg
  set R' : Finset SL(2, ZMod p) := (zmodMatrixZmodDef_18 J).image fun g => γ⁻¹ * g * γ with hR'
  have h_mem_hyp_3340 : R' ⊆ matrixZmodMatrixDef_20 J' := fun g hg => by
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hg
    exact h_mem_hyp_76 g₀ (Finset.mem_filter.1 hg₀).1
  have h_mem_hyp_716 : ∀ g ∈ matrixZmodMatrixDef_20 J', g ∈ R' ∨ -g ∈ R' := by
    intro g hg
    have h0 := zmod_mem_of_matrix_lem γ⁻¹ hg
    have h_le_hyp_4674 : ((γ⁻¹ : SL(2, ZMod p))⁻¹ : SL(2, ZMod p)).1 * J' * (γ⁻¹ : SL(2, ZMod p)).1 = J := by
      rw [inv_inv, hJ']
      rw [show γ.1 * ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) * (γ⁻¹ : SL(2, ZMod p)).1 =
        (γ.1 * (γ⁻¹ : SL(2, ZMod p)).1) * J * (γ.1 * (γ⁻¹ : SL(2, ZMod p)).1) by
          simp only [Matrix.mul_assoc], h_le_hyp_1282, Matrix.one_mul, Matrix.mul_one]
    rw [h_le_hyp_4674, inv_inv] at h0
    by_cases hf : IsMatrixZmodZmodEqZeroPred (γ * g * γ⁻¹)
    · left
      refine Finset.mem_image.2 ⟨γ * g * γ⁻¹, Finset.mem_filter.2 ⟨h0, hf⟩, ?_⟩
      simp [mul_assoc]
    · right
      have hf' : IsMatrixZmodZmodEqZeroPred (-(γ * g * γ⁻¹)) := (abelian_heights_iff_of_zmod_lem_10 (by omega) _).2 hf
      refine Finset.mem_image.2 ⟨-(γ * g * γ⁻¹),
        Finset.mem_filter.2 ⟨abelian_heights_mem_of_matrix_zmod_lem_2 h0, hf'⟩, ?_⟩
      simp [mul_assoc]
  have h_mem_hyp_1390 : ∀ g ∈ R', -g ∉ R' := by
    intro g hg hng
    obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨g₂, hg₂, he₂⟩ := Finset.mem_image.1 hng
    have h12 : g₂ = -g₁ := by
      have h' : γ⁻¹ * g₂ * γ = γ⁻¹ * (-g₁) * γ := by rw [he₂]; simp
      exact mul_left_cancel (mul_right_cancel h')
    rw [h12] at hg₂
    exact ((abelian_heights_iff_of_zmod_lem_10 (by omega) g₁).1 (Finset.mem_filter.1 hg₂).2)
      (Finset.mem_filter.1 hg₁).2
  set e : (Fin 3 → ZMod p) → ℂ := fun y => ((matrixSumZmodDef_2 n κ y : ℤ) : ℂ) with he
  set V : Finset (Fin 3 → ZMod p) := (IsZmodZmodIffPred n).image fun w i => (w i : ZMod p) with hV
  have h_mem_hyp_2164 : ∀ x, e x ∈ matrixZmodPrimeDef p := fun x => intCast_mem _ _
  have h_step_hyp_13332 : ∀ x ∉ V, e x = 0 := fun x hx => by
    simp only [he, sum_zmod_mem_lem_2 h_le_hyp_2446 hκ x, Int.cast_eq_zero]
    exact Finset.sum_eq_zero fun w hw =>
      ite_eq_right_iff.2 fun hwx => absurd (Finset.mem_image.2 ⟨w, hw, hwx⟩) hx
  have h_exists_hyp_312 : ∀ x ∈ V, polynomialRingsDef_1170 χ (e x) ≠ 0 := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    have zmodDef_48 : matrixSumZmodDef_2 n κ (fun i => (w i : ZMod p)) = κ w := by
      rw [sum_zmod_mem_lem_2 h_le_hyp_2446 hκ, Finset.sum_eq_single w]
      · simp
      · intro w' hw' coeff_ne_zero_of_val_lem
        exact ite_eq_right_iff.2 fun hc' => absurd (combinatorics_graph_eq_of_zmod_lem_76 (by omega) hw' hw hc') coeff_ne_zero_of_val_lem
      · intro hw'
        exact absurd hw hw'
    simp only [he, zmodDef_48, combinatorics_graph_eq_zero_lem_58]
    rcases combinatorics_graph_eq_lem_2626 hκ hw with h1 | h1 <;> simp [h1]
  have h_eq_hyp_5874 : V.card ≤ 36 := Finset.card_image_le.trans (card_le_lem_284 hn).1
  have h_nonempty_hyp_18 : V.Nonempty := (Finset.card_pos.1 (card_le_lem_284 hn).2).image _
  set ν : ZMod p := 2 * n with h_step_hyp_8420
  have h_mem_hyp_1398 : ∀ y ∈ V, y ⬝ᵥ y = ν := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    have h1 := congrArg (Int.cast : ℤ → ZMod p) (combinatorics_graph_iff_lem_196.1 hw).2.1
    push_cast at h1
    simp only [dotProduct, Fin.sum_univ_three]
    exact h1
  have hν : ν ≠ 0 := by
    have h1 := matrix_zmod_exists_lem_6 (p := p) (m := 2 * n) (by omega) (by omega)
    push_cast at h1
    exact h1
  let ψ : AddChar (ZMod p) K :=
    { toFun := fun t => polynomialRingsDef_1170 χ (primeZmodZmodDef_2 t)
      map_zero_eq_one' := by simp only [zmod_eq_lem_578, polynomial_rings_le_lem_1108]
      map_add_eq_mul' := fun a b => by
        simp only [zmod_ne_zero_lem_4, polynomial_rings_eq_lem_4084 χ (zmod_mem_lem_54 a) (zmod_mem_lem_54 b)] }
  have h_step_hyp_53744 : ∀ t, ψ t = polynomialRingsDef_1170 χ (primeZmodZmodDef_2 t) := fun t => rfl
  have hψ : ψ ≠ 1 := by
    intro h1
    have core_arithmetic_eq_lem_7230 : ∀ t : ZMod p, polynomialRingsDef_1170 χ (primeZmodZmodDef_2 t) = 1 := fun t => by
      rw [← h_step_hyp_53744, h1, AddChar.one_apply]
    have hsum := congrArg (polynomialRingsDef_1170 χ) (zmod_eq_zero_of_sum_lem_14 h_le_hyp_4810)
    rw [sum_mem_lem_118 χ _ _ fun t _ => zmod_mem_lem_54 t, polynomial_rings_eq_zero_lem_162] at hsum
    simp only [core_arithmetic_eq_lem_7230, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hsum
    exact h_nat_deg_eq_hyp_32 hsum
  have h_step_hyp_9028 : ∀ t : ZMod p, polynomialRingsDef_1170 χ (primeZmodZmodDef_2 t) ≠ 0 := fun t h0 => by
    have h : polynomialRingsDef_1170 χ (primeZmodZmodDef_2 t * primeZmodZmodDef_2 (-t)) = polynomialRingsDef_1170 χ 1 := by rw [sum_zmod_ne_zero_lem_6]
    rw [polynomial_rings_eq_lem_4084 χ (zmod_mem_lem_54 t) (zmod_mem_lem_54 (-t)), h0, zero_mul, polynomial_rings_le_lem_1108] at h
    exact zero_ne_one h
  have hE : ∀ g x y, (p : ℂ) ^ 2 * ρ g x y ∈ matrixZmodPrimeDef p := hρ.2.1
  have h_det_hyp_6 : ∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → polynomialRingsDef_1170 χ ((p : ℂ) ^ 2 * ρ g 0 0) ≠ 0 :=
    fun g hg h0 => by
    have hc' := combinatorics_graph_eq_of_zmod_lem_110 hρ hg
    have hm : ((p : ℂ) ^ 2 * ρ g 0 0) * ((p : ℂ) ^ 2 * starRingEnd ℂ (ρ g 0 0)) =
        ((p ^ 3 : ℕ) : ℂ) := by
      push_cast
      linear_combination (p : ℂ) ^ 3 * hc'
    have h_mem_hyp_668 : (p : ℂ) ^ 2 * starRingEnd ℂ (ρ g 0 0) ∈ matrixZmodPrimeDef p := by
      have := combinatorics_graph_mem_lem (hE g 0 0)
      simpa using this
    have h := congrArg (polynomialRingsDef_1170 χ) hm
    rw [polynomial_rings_eq_lem_4084 χ (hE g 0 0) h_mem_hyp_668, h0, zero_mul, combinatorics_graph_eq_lem_3428] at h
    push_cast at h
    exact pow_ne_zero 3 h_nat_deg_eq_hyp_32 h.symm
  set s' := R'.filter fun g => g 1 0 ≠ 0 with h_step_hyp_2560
  set Z := ((R'.filter fun g => g 1 0 = 0) ×ˢ V).image fun q => (q.1 0 0)⁻¹ • q.2 with h_step_hyp_32496
  have IsConvexMeasureExistsPred82 : Z.card ≤ 200 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    have h4 := card_eq_zero_of_matrix_zmod_lem hγ h_mem_hyp_3340
    nlinarith
  have h_nonempty_hyp_42 : s'.Nonempty := by
    obtain ⟨g, hg, hg10⟩ := combinatorics_graph_exists_of_matrix_zmod_lem_4 (by omega) h_step_hyp_2966 hγ
    rcases h_mem_hyp_716 g hg with h_eq_hyp_9244 | h_eq_hyp_9244
    · exact ⟨g, Finset.mem_filter.2 ⟨h_eq_hyp_9244, hg10⟩⟩
    · refine ⟨-g, Finset.mem_filter.2 ⟨h_eq_hyp_9244, ?_⟩⟩
      simpa [Matrix.SpecialLinearGroup.coe_neg] using hg10
  have h_ne_zero_hyp_1796 : ∀ g ∈ s', g 1 0 ≠ 0 ∧ -g ∉ s' := fun g hg => by
    rw [Finset.mem_filter] at hg
    exact ⟨hg.2, fun hng => h_mem_hyp_1390 g hg.1 (Finset.mem_filter.1 hng).1⟩
  have hA : ∀ g y, (p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * primeZmodZmodDef_2 (g 1 1 * ν / g 1 0) * e y ∈
      matrixZmodPrimeDef p := fun g y => by
    have h : (p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * primeZmodZmodDef_2 (g 1 1 * ν / g 1 0) * e y =
        (p : ℂ) ^ 6 * ((p : ℂ) ^ 2 * ρ g 0 0) ^ 3 * primeZmodZmodDef_2 (g 1 1 * ν / g 1 0) * e y := by ring
    rw [h]
    exact mul_mem (mul_mem (mul_mem (pow_mem (natCast_mem _ p) 6) (pow_mem (hE g 0 0) 3))
      (zmod_mem_lem_54 _)) (h_mem_hyp_2164 y)
  set cc : SL(2, ZMod p) → (Fin 3 → ZMod p) → K :=
    fun g y => polynomialRingsDef_1170 χ ((p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * primeZmodZmodDef_2 (g 1 1 * ν / g 1 0) * e y)
    with h_step_hyp_51028
  have hcc : ∀ g ∈ s', ∀ y ∈ V, cc g y ≠ 0 := fun g hg y hy => by
    have hg10 := (Finset.mem_filter.1 hg).2
    have h : (p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * primeZmodZmodDef_2 (g 1 1 * ν / g 1 0) * e y =
        (p : ℂ) ^ 6 * ((p : ℂ) ^ 2 * ρ g 0 0) ^ 3 * primeZmodZmodDef_2 (g 1 1 * ν / g 1 0) * e y := by ring
    simp only [h_step_hyp_51028, h]
    rw [polynomial_rings_eq_lem_4084 χ (mul_mem (mul_mem (pow_mem (natCast_mem _ p) 6) (pow_mem (hE g 0 0) 3))
      (zmod_mem_lem_54 _)) (h_mem_hyp_2164 y), polynomial_rings_eq_lem_4084 χ (mul_mem (pow_mem (natCast_mem _ p) 6)
      (pow_mem (hE g 0 0) 3)) (zmod_mem_lem_54 _), polynomial_rings_eq_lem_4084 χ (pow_mem (natCast_mem _ p) 6)
      (pow_mem (hE g 0 0) 3)]
    have core_arithmetic_eq_lem_23628 : polynomialRingsDef_1170 χ ((p : ℂ) ^ 6) = (p : K) ^ 6 := by
      have := combinatorics_graph_eq_lem_3428 χ (p ^ 6)
      push_cast at this
      exact this
    have h3 : polynomialRingsDef_1170 χ (((p : ℂ) ^ 2 * ρ g 0 0) ^ 3) =
        polynomialRingsDef_1170 χ ((p : ℂ) ^ 2 * ρ g 0 0) ^ 3 := by
      rw [pow_succ, pow_succ, pow_one, polynomial_rings_eq_lem_4084 χ (mul_mem (hE g 0 0) (hE g 0 0)) (hE g 0 0),
        polynomial_rings_eq_lem_4084 χ (hE g 0 0) (hE g 0 0)]
      ring
    rw [core_arithmetic_eq_lem_23628, h3]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 h_nat_deg_eq_hyp_32)
      (pow_ne_zero 3 (h_det_hyp_6 g hg10))) (h_step_hyp_9028 _)) (h_exists_hyp_312 y hy)
  obtain ⟨x, h_step_hyp_54742, hx⟩ := h_step_hyp_40454 p K ψ J' s' V Z ν cc hψ hp hsplit hγ
    ((Finset.filter_subset _ _).trans h_mem_hyp_3340) h_nonempty_hyp_42 h_ne_zero_hyp_1796 h_nonempty_hyp_18 h_eq_hyp_5874 hν h_mem_hyp_1398 IsConvexMeasureExistsPred82 hcc
  have h_step_hyp_36490 : ∀ g (φ : (Fin 3 → ZMod p) → ℂ), (∀ y, φ y ∈ matrixZmodPrimeDef p) →
      ∀ x, (p : ℂ) ^ 6 * matrixZmodDef_28 ρ g φ x ∈ matrixZmodPrimeDef p := fun g φ hφ x => by
    unfold matrixZmodDef_28
    rw [Finset.mul_sum]
    refine sum_mem fun y _ => ?_
    have h : (p : ℂ) ^ 6 * ((∏ i, ρ g (x i) (y i)) * φ y) =
        (∏ i, (p : ℂ) ^ 2 * ρ g (x i) (y i)) * φ y := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [h]
    exact mul_mem (prod_mem fun i _ => hE g _ _) (hφ y)
  set M : (Fin 3 → ZMod p) → ℂ := fun y => ∑ g ∈ R', matrixZmodDef_28 ρ g e y with h_step_hyp_22732
  have h_step_hyp_480 : polynomialRingsDef_1170 χ ((p : ℂ) ^ 12 * M x) ≠ 0 := by
    have h_log_sum_mem_hyp_4 : M x = ∑ g ∈ s', matrixZmodDef_28 ρ g e x := by
      rw [h_step_hyp_22732, h_step_hyp_2560, Finset.sum_filter_of_ne]
      intro g hg coeff_ne_zero_of_val_lem hg10
      apply coeff_ne_zero_of_val_lem
      refine combinatorics_graph_eq_zero_of_zmod_lem_4 hρ hg10 e x (h_step_hyp_13332 _ fun hmem => h_step_hyp_54742 ?_)
      have h_det_hyp_78 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
        have h1 := g.2
        rwa [Matrix.det_fin_two] at h1
      have h_step_hyp_49946 : g 0 0 ≠ 0 := by
        intro h0
        rw [h0, hg10] at h_det_hyp_78
        simp at h_det_hyp_78
      refine Finset.mem_image.2 ⟨(g, fun i => g 0 0 * x i),
        Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hg, hg10⟩, hmem⟩, ?_⟩
      funext i
      simp [← mul_assoc, inv_mul_cancel₀ h_step_hyp_49946]
    have h_abs_hyp_36 : ∀ g ∈ s', (p : ℂ) ^ 12 * matrixZmodDef_28 ρ g e x = ∑ y ∈ V,
        ((p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * primeZmodZmodDef_2 (g 1 1 * ν / g 1 0) * e y) *
          primeZmodZmodDef_2 ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := fun g hg => by
      rw [sum_mem_of_zmod_lem_12 hρ (Finset.mem_filter.1 hg).2 V ν e h_step_hyp_13332 h_mem_hyp_1398 x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [h_log_sum_mem_hyp_4, Finset.mul_sum, Finset.sum_congr rfl h_abs_hyp_36,
      sum_mem_lem_118 χ _ _ fun g _ => sum_mem fun y _ => mul_mem (hA g y) (zmod_mem_lem_54 _)]
    convert hx using 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [sum_mem_lem_118 χ _ _ fun y _ => mul_mem (hA g y) (zmod_mem_lem_54 _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [polynomial_rings_eq_lem_4084 χ (hA g y) (zmod_mem_lem_54 _)]
    rfl
  have h_det_hyp_42 : (p : ℂ) ^ 12 * M x =
      ∑ y, (∏ i, (p : ℂ) ^ 2 * ρ γ⁻¹ (x i) (y i)) * (u y : ℂ) := by
    have hinj : Set.InjOn (fun g : SL(2, ZMod p) => γ⁻¹ * g * γ) (zmodMatrixZmodDef_18 J) :=
      fun g _ h _ e => by simpa using e
    set G : (Fin 3 → ZMod p) → ℂ :=
      fun y => ∑ g ∈ zmodMatrixZmodDef_18 J, matrixZmodDef_28 ρ (g * γ) e y with hG
    have hM' : M x = matrixZmodDef_28 ρ γ⁻¹ G x := by
      rw [hG, sum_mem_of_matrix_zmod_lem, h_step_hyp_22732]
      simp only [hR']
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← matrix_linear_eq_of_zmod_lem_26, mul_assoc]
    have hW : matrixZmodDef_28 ρ γ⁻¹ G x = ∑ y, (∏ i, ρ γ⁻¹ (x i) (y i)) * G y := rfl
    rw [hM', hW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hu y, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  by_contra hno
  push Not at hno
  apply h_step_hyp_480
  rw [h_det_hyp_42, sum_mem_lem_118 χ _ _ fun y _ => mul_mem (prod_mem fun i _ => hE _ _ _) (u y).2]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [polynomial_rings_eq_lem_4084 χ (prod_mem fun i _ => hE _ _ _) (u y).2, polynomial_rings_mem_lem_526 χ (u y).2]
  simp [hno y]

theorem abelian_heights_eq_lem_960 : IsAbelianHeightsEqPred16 := by
  intro hA h_step_hyp_40454 h_step_hyp_10942 p n s k _ κ ρ J a b c F _ _ W φ τ μ x y w hp hT hκ hρ _ hc ha hb haJ h_step_hyp_53618 absDef_164
    hx hy hj hwp hwx hwy
  have h_le_hyp_11280 := core_arithmetic_le_lem_6012 hp
  have h_le_hyp_1738 := hA p n s k κ ρ (zmodMatrixZmodDef_18 J) J a b c F φ (jInv W) x y τ w (by omega) hT hκ hρ
    hc ha hb haJ h_step_hyp_53618
    (fun γ hγ K _ χ u hχ hu => abelian_heights_prop_of_matrix_zmod_lem_4 h_step_hyp_40454 hp hT hκ hρ hc ha hb haJ h_step_hyp_53618 γ hγ K χ u hχ hu)
    (discr_eq_lem_10 W φ τ μ absDef_164) hx hy hj hwp hwx hwy
  rw [sum_mem_of_matrix_zmod_lem_4 (by omega) ρ J _ (abelian_heights_eq_of_matrix_zmod_lem_6 h_step_hyp_10942 (by omega) hT hκ hρ τ)]
  intro h
  apply h_le_hyp_1738
  funext z
  have := congrFun h z
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at this
  simpa using this

end Corollaries
