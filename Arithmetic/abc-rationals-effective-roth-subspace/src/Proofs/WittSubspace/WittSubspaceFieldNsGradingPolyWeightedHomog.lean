import Proofs.WittSubspace.WittSubspaceFieldNsWittSubspaceLe
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2

section Grading
variable {σ τ K : Type} [CommRing K] {M : Type} [AddCommMonoid M]

private theorem poly_weighted_homog_prop_of_mvpoly_lem {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) {R : MvPolynomial σ K} {n : M}
    (hR : R.IsWeightedHomogeneous w n) : (aeval g R).IsWeightedHomogeneous w' n := by
  classical
  rw [R.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq, ← hR (mem_support_iff.1 ha), Finsupp.weight_apply, Finsupp.sum]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod]
  exact IsWeightedHomogeneous.prod _ _ _ fun v _ => (hg v).pow _

variable (K) in
private def mvpolyPolyDef_584 (w : σ → ℤ) : WittJetPolynomials.FilteredRingGrading (MvPolynomial σ K) where
  F z := (weightedHomogeneousSubmodule K w z).toAddSubgroup
  one := isWeightedHomogeneous_one K w
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem weighted_homog_iff_of_mvpoly_poly_lem_4 {w : σ → ℤ} {z : ℤ} {R : MvPolynomial σ K} :
    R ∈ (mvpolyPolyDef_584 K w).F z ↔ R.IsWeightedHomogeneous w z := Iff.rfl
end Grading

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def wittSubspaceDef_860 (p : ℕ) {ι : Type} {dep : ι → ℕ} : ConvexMeasureNs106 dep → ℤ := fun v => (p : ℤ) ^ v.1.2

private theorem witt_subspace_eq_of_witt_matrix_lem_18 (m N : ℕ) (MatrixLinearNs730 : Matrix (Fin N) (Fin N) (WittVector p K)) :
    wittMatrixDef_12 p K m N MatrixLinearNs730 = WittJetPolynomials.arithmeticAction MatrixLinearNs730 (threeSiteGhzOrWittVar p (fun _ : Fin N => m + 1) K) := by
  funext i
  simp only [wittMatrixDef_12, WittJetPolynomials.arithmeticAction, Matrix.mulVec, dotProduct, Matrix.map_apply, WittJetPolynomials.IsAbelianHeightsLePred24, algebraMap_eq]

private theorem witt_subspace_prop_lem_284 (m N : ℕ) (l : Fin N) :
    WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_584 K (wittSubspaceDef_860 p (dep := fun _ : Fin N => m + 1))) 1 m
        (threeSiteGhzOrWittVar p (fun _ : Fin N => m + 1) K l) := by
  intro j hj
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), weighted_homog_iff_of_mvpoly_poly_lem_4, one_mul]
  exact isWeightedHomogeneous_X K _ _

private theorem weighted_homog_coeff_prop_of_witt_matrix_lem (m N : ℕ)
    (MatrixLinearNs730 : Matrix (Fin N) (Fin N) (WittVector p K))
    (v : ConvexMeasureNs106 fun _ : Fin N => m + 1) :
    ((wittMatrixDef_12 p K m N MatrixLinearNs730 v.1.1).coeff v.1.2).IsWeightedHomogeneous (wittSubspaceDef_860 p) (wittSubspaceDef_860 p v) := by
  have h := WittJetPolynomials.LinearRecurrenceNs54.arithmeticAction (Φ := mvpolyPolyDef_584 K (wittSubspaceDef_860 p)) (k := K)
      (fun c => isWeightedHomogeneous_C _ c) MatrixLinearNs730
    (fun l => witt_subspace_prop_lem_284 m N l) v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
  rw [weighted_homog_iff_of_mvpoly_poly_lem_4, one_mul] at h
  rw [witt_subspace_eq_of_witt_matrix_lem_18]
  exact h
end Frames

section Count
variable {N m : ℕ}

private def wittSubspaceDef_310 : Fin N × Fin (m + 1) ≃ ConvexMeasureNs106 (fun _ : Fin N => m + 1) where
  toFun x := ⟨(x.1, x.2.1), x.2.2⟩
  invFun v := (v.1.1, ⟨v.1.2, v.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem witt_subspace_eq_lem_1434 (x : Fin N × Fin (m + 1)) : wittSubspaceDef_310 x = ⟨(x.1, x.2.1), x.2.2⟩ := rfl

private def wittSubspaceDef_224 : CombinatoricsGraphNs4 (fun _ : Fin N => m + 1) ≃ (Fin N → Fin (m + 1) → ℕ) :=
  Finsupp.equivFunOnFinite.trans
    { toFun := fun f k j => f (wittSubspaceDef_310 (k, j))
      invFun := fun α v => α (wittSubspaceDef_310.symm v).1 (wittSubspaceDef_310.symm v).2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem sum_eq_lem_38 {R : Type} [AddCommMonoid R] (w : ConvexMeasureNs106 (fun _ : Fin N => m + 1) → R)
    (a : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) :
    Finsupp.weight w a = ∑ k : Fin N, ∑ j : Fin (m + 1), wittSubspaceDef_224 a k j • w (wittSubspaceDef_310 (k, j)) := by
  calc Finsupp.weight w a = ∑ v, a v • w v := by
        rw [Finsupp.weight_apply]
        exact Finsupp.sum_fintype _ _ fun _ => zero_smul _ _
    _ = ∑ x : Fin N × Fin (m + 1), wittSubspaceDef_224 a x.1 x.2 • w (wittSubspaceDef_310 (x.1, x.2)) :=
        (Fintype.sum_equiv wittSubspaceDef_310 _ _ fun _ => rfl).symm
    _ = _ := Fintype.sum_prod_type' (fun k j => wittSubspaceDef_224 a k j • w (wittSubspaceDef_310 (k, j)))

variable {p : ℕ} [Fact p.Prime]

private theorem sum_eq_lem_2406 (a : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) :
    Finsupp.weight (wittSubspaceDef_860 p) a = ((∑ k, IsWittSubspaceLePred88 p (wittSubspaceDef_224 a k) : ℕ) : ℤ) := by
  rw [sum_eq_lem_38]
  simp only [IsWittSubspaceLePred88, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp [wittSubspaceDef_860, witt_subspace_eq_lem_1434, mul_comm]

private theorem sum_eq_lem_2588 (ω : Fin N → ℝ) (a : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) :
    deg_ne_lem p ω a = (∑ k, ω k * (IsWittSubspaceLePred88 p (wittSubspaceDef_224 a k) : ℝ)) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [deg_ne_lem, sum_eq_lem_38, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [IsWittSubspaceLePred88, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [val_iff_lem_160, witt_subspace_eq_lem_1434, nsmul_eq_mul, pow_succ]
  field_simp

private theorem witt_subspace_eq_lem_3234 (i : Fin N) (a : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) :
    deg_ne_lem p (wittSubspaceDef_564 {i}) a = (IsWittSubspaceLePred88 p (wittSubspaceDef_224 a i) : ℝ) / (p : ℝ) ^ m := by
  rw [sum_eq_lem_2588]
  congr 1
  simp [wittSubspaceDef_564]
end Count

theorem witt_subspace_eq_lem_532 : IsWittSubspaceEqPred1438 := by
  classical
  intro h_step_hyp_51402 p _ K _ _ N q b X m θ MatrixLinearNs730 hN hb hX hm hθ
  obtain ⟨S, hS, h_card_hyp_132⟩ := h_step_hyp_51402 p N q b X m θ (Fact.out : p.Prime).two_le hN hb hX hm hθ
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hfin : {a : Fin N → Fin (m + 1) → ℕ | ∑ k, IsWittSubspaceLePred88 p (a k) = S}.Finite :=
    Set.finite_of_ncard_pos (lt_of_le_of_lt (Nat.zero_le _) h_card_hyp_132)
  have matrix_eq_lem_1888 : ∀ i : Fin N, {a : Fin N → Fin (m + 1) → ℕ | ∑ k, IsWittSubspaceLePred88 p (a k) = S ∧
      (IsWittSubspaceLePred88 p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m}.Finite := fun i =>
    hfin.subset fun a ha => by
      simp only [Set.mem_setOf_eq] at ha ⊢
      exact ha.1
  obtain ⟨MatrixLinearNs540, val_fld_3706, h_eq_hyp_1950⟩ : ∃ MatrixLinearNs540 : Finset (CombinatoricsGraphNs4 fun _ : Fin N => m + 1),
      (∀ a, a ∈ MatrixLinearNs540 ↔ ∑ k, IsWittSubspaceLePred88 p (wittSubspaceDef_224 a k) = S) ∧
      MatrixLinearNs540.card = Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, IsWittSubspaceLePred88 p (a k) = S} :=
    ⟨hfin.toFinset.map wittSubspaceDef_224.symm.toEmbedding, fun a => by
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Set.Finite.mem_toFinset, Set.mem_setOf_eq],
      by rw [Finset.card_map, Set.ncard_eq_toFinset_card _ hfin]⟩
  obtain ⟨CoreArithmeticNs3798, h_step_hyp_57186, h_step_hyp_19228⟩ : ∃ CoreArithmeticNs3798 : Fin N → Finset (CombinatoricsGraphNs4 fun _ : Fin N => m + 1),
      (∀ i a, a ∈ CoreArithmeticNs3798 i ↔ ∑ k, IsWittSubspaceLePred88 p (wittSubspaceDef_224 a k) = S ∧
        (IsWittSubspaceLePred88 p (wittSubspaceDef_224 a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m) ∧
      ∀ i, (CoreArithmeticNs3798 i).card = Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, IsWittSubspaceLePred88 p (a k) = S ∧
        (IsWittSubspaceLePred88 p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m} :=
    ⟨fun i => (matrix_eq_lem_1888 i).toFinset.map wittSubspaceDef_224.symm.toEmbedding, fun i a => by
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Set.Finite.mem_toFinset, Set.mem_setOf_eq],
      fun i => by rw [Finset.card_map, Set.ncard_eq_toFinset_card _ (matrix_eq_lem_1888 i)]⟩
  have hlt : q * ∑ i, (CoreArithmeticNs3798 i).card < MatrixLinearNs540.card := by
    rw [h_eq_hyp_1950]
    simp only [h_step_hyp_19228]
    exact h_card_hyp_132
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ({a // a ∈ MatrixLinearNs540} → K) →ₗ[K] CoreArithmeticNs16 K fun _ : Fin N => m + 1,
      ∀ c, Φ c = ∑ a, c a • monomial (a : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) (1 : K) :=
    ⟨Fintype.linearCombination K fun a => monomial (a : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) (1 : K),
        fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ({a // a ∈ MatrixLinearNs540} → K) →ₗ[K] ((Σ x : Fin q × Fin N, {a // a ∈ CoreArithmeticNs3798 x.2}) → K),
      ∀ c j, L c j = (ev K (fun _ : Fin N => m + 1) (wittMatrixDef_12 p K m N (MatrixLinearNs730 j.1.1)) (Φ c)).coeff
        (j.2 : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) :=
    ⟨LinearMap.pi fun j => (lcoeff K (j.2 : CombinatoricsGraphNs4 fun _ : Fin N => m + 1)).comp
      ((ev K (fun _ : Fin N => m + 1) (wittMatrixDef_12 p K m N (MatrixLinearNs730 j.1.1))).toLinearMap.comp Φ),
          fun _ _ => rfl⟩
  have matrix_eq_zero_lem_168 : Fintype.card (Σ x : Fin q × Fin N, {a // a ∈ CoreArithmeticNs3798 x.2}) = q * ∑ i, (CoreArithmeticNs3798 i).card := by
    rw [Fintype.card_sigma, Fintype.sum_prod_type]
    simp only [Fintype.card_coe, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hrank : Module.finrank K ((Σ x : Fin q × Fin N, {a // a ∈ CoreArithmeticNs3798 x.2}) → K) <
      Module.finrank K ({a // a ∈ MatrixLinearNs540} → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, matrix_eq_zero_lem_168,
        Fintype.card_coe]
    exact hlt
  obtain ⟨c, hc, hc0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hrank)
  rw [LinearMap.mem_ker] at hc
  have hcoeff : ∀ a, (Φ c).coeff a = if h : a ∈ MatrixLinearNs540 then c ⟨a, h⟩ else 0 := by
    intro a
    rw [hΦ, coeff_sum]
    simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single_of_mem ⟨a, h⟩ (Finset.mem_univ _) fun b _ hb =>
        if_neg fun e => hb (Subtype.ext e)]
      exact if_pos rfl
    · exact Finset.sum_eq_zero fun b _ => if_neg fun e => h (by rw [← e]; exact b.2)
  have hsupp : ∀ a ∈ (Φ c).support, a ∈ MatrixLinearNs540 := fun a ha => by
    by_contra h
    rw [mem_support_iff, hcoeff, dif_neg h] at ha
    exact ha rfl
  have hP0 : Φ c ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hc0
    intro h
    have h' := hcoeff a.1
    rw [h, dif_pos a.2] at h'
    exact ha (by simpa using h'.symm)
  have hhom : (Φ c).IsWeightedHomogeneous (wittSubspaceDef_860 p) (S : ℤ) := fun a ha => by
    rw [sum_eq_lem_2406, (val_fld_3706 a).1 (hsupp a (mem_support_iff.2 ha))]
  refine ⟨Φ c, (S : ℝ) / (p : ℝ) ^ m, hP0, ?_, (div_le_iff₀ hq).2 hS, fun f i => ?_⟩
  · refine supp_iff_lem_32.2 fun a ha => ?_
    rw [sum_eq_lem_2588]
    simp only [Pi.one_apply, one_mul]
    rw [← Nat.cast_sum, (val_fld_3706 a).1 (hsupp a ha)]
  · refine supp_iff_lem_72.2 fun a ha => ?_
    have hQ := poly_weighted_homog_prop_of_mvpoly_lem (weighted_homog_coeff_prop_of_witt_matrix_lem m N (MatrixLinearNs730 f)) hhom
    have hw : Finsupp.weight (wittSubspaceDef_860 p) a = (S : ℤ) := hQ (mem_support_iff.1 ha)
    rw [sum_eq_lem_2406, Nat.cast_inj] at hw
    by_contra polynomial_rings_eq_of_mvpoly_poly_lem_560
    have hlt' : (IsWittSubspaceLePred88 p (wittSubspaceDef_224 a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m := by
      rw [← div_lt_iff₀ hq, ← witt_subspace_eq_lem_3234 i a]
      exact not_le.1 polynomial_rings_eq_of_mvpoly_poly_lem_560
    have h0 := congrFun hc ⟨(f, i), ⟨a, (h_step_hyp_57186 i a).2 ⟨hw, hlt'⟩⟩⟩
    rw [hL, Pi.zero_apply] at h0
    exact (mem_support_iff.1 ha) h0

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
