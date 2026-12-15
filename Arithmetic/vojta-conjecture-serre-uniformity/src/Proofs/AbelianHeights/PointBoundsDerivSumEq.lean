import Proofs.WittSubspace.PointBoundsMvpolyPolyInf
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySupp

noncomputable section
namespace Arithmetic2.PointBounds
open Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open MvPolynomial Height Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CombinatoricsGraphNs518
open Fintype (card)
open Arithmetic2.RelativeForm (ArtinGaloisNs1958 IsMatrixDerivSumEqZeroPred height_2)
variable {F : Type} [Field F]

private theorem deriv_sum_eq_of_mvpoly_poly_lem_30 {σ ι R : Type} [CommRing R] [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (φ : σ → MvPolynomial ι R) (p : MvPolynomial σ ℤ) (j : ι) :
    pderiv j (aeval φ p) = ∑ l, aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, Derivation.leibniz, h, smul_eq_mul, pderiv_X, Pi.single_apply]
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, apply_ite (aeval φ), ite_mul]

private theorem abelian_heights_eq_of_mvpoly_poly_lem_84 {σ ι : Type} (φ : σ → MvPolynomial ι ℤ) (y : ι → F) (p : MvPolynomial σ ℤ) :
    aeval y (aeval φ p) = aeval (fun l => aeval y (φ l)) p := by
  induction p using MvPolynomial.induction_on with
  | C b => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

variable {σ ν : Type} {n : ℕ} (e : ν ≃ Fin n)

private def injDef_110 : σ ⊕ ν → σ ⊕ Fin (n + 1) := Sum.map id fun j => (e j).castSucc

private theorem inj_abs_ne_lem : Function.Injective (injDef_110 (σ := σ) e) :=
  Sum.map_injective.2 ⟨Function.injective_id, Fin.castSucc_injective _ |>.comp e.injective⟩

private theorem abs_sum_ne_lem_4 (l : σ ⊕ ν) : injDef_110 e l ≠ .inr (Fin.last n) := by
  rcases l with s | j
  · simp [injDef_110]
  · simp [injDef_110, Fin.castSucc_ne_last]

private theorem sum_eq_lem_838 [Fintype σ] [Fintype ν] {M : Type} [AddCommMonoid M] (F : σ ⊕ Fin (n + 1) → M) :
    ∑ l, F l = ∑ l, F (injDef_110 e l) + F (.inr (Fin.last n)) := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_castSucc, injDef_110, Sum.map_inl, Sum.map_inr, id]
  rw [← e.sum_comp (fun k => F (.inr k.castSucc)), add_assoc]

private def mvpolyPolyDef_602 (c : ν → ℤ) (l : σ ⊕ ν) : MvPolynomial (σ ⊕ Fin (n + 1)) ℤ :=
  X (injDef_110 e l) - C (Sum.elim (fun _ => 0) c l)

private def mvpolyPolyMvpolyDef_154 (c : ν → ℤ) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) : Fin (n + 1) → MvPolynomial (σ ⊕ Fin (n + 1)) ℤ :=
  Fin.lastCases (motive := fun _ => MvPolynomial (σ ⊕ Fin (n + 1)) ℤ) (X (.inr (Fin.last n)) - 1)
    fun k => aeval (mvpolyPolyDef_602 e c) (ρ (e.symm k))

private def abelianHeightsDef_256 (c : ν → ℤ) (x : σ ⊕ ν → F) : σ ⊕ Fin (n + 1) → F :=
  Sum.elim (fun s => x (.inl s)) (Fin.lastCases (motive := fun _ => F) 1 fun k => x (.inr (e.symm k)) + c (e.symm k))

private def abelianHeightsDef_644 (v : σ → σ ⊕ ν → F) (s : σ) : σ ⊕ Fin (n + 1) → F :=
  Sum.elim (fun t => v s (.inl t)) (Fin.lastCases (motive := fun _ => F) 0 fun k => v s (.inr (e.symm k)))

private theorem abelian_heights_eq_lem_984 (c : ν → ℤ) (x : σ ⊕ ν → F) (l : σ ⊕ ν) :
    abelianHeightsDef_256 e c x (injDef_110 e l) = x l + (Sum.elim (fun _ => 0) c l : ℤ) := by
  rcases l with s | j <;> simp [abelianHeightsDef_256, injDef_110]

private theorem abelian_heights_eq_lem_2742 (v : σ → σ ⊕ ν → F) (s : σ) (l : σ ⊕ ν) :
    abelianHeightsDef_644 e v s (injDef_110 e l) = v s l := by
  rcases l with t | j <;> simp [abelianHeightsDef_644, injDef_110]

private theorem abelian_heights_eq_of_mvpoly_poly_lem (c : ν → ℤ) (x : σ ⊕ ν → F) (p : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (abelianHeightsDef_256 e c x) (aeval (mvpolyPolyDef_602 e c) p) = aeval x p := by
  have h : (fun l => aeval (abelianHeightsDef_256 e c x) (mvpolyPolyDef_602 e c l)) = x :=
    funext fun l => by simp [mvpolyPolyDef_602, abelian_heights_eq_lem_984]
  rw [abelian_heights_eq_of_mvpoly_poly_lem_84, h]

private theorem deriv_eq_of_mvpoly_poly_lem_166 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (c : ν → ℤ) (p : MvPolynomial (σ ⊕ ν) ℤ) (l : σ ⊕ ν) :
    pderiv (injDef_110 e l) (aeval (mvpolyPolyDef_602 e c) p) = aeval (mvpolyPolyDef_602 e c) (pderiv l p) := by
  rw [deriv_sum_eq_of_mvpoly_poly_lem_30]
  simp [mvpolyPolyDef_602, pderiv_X, Pi.single_apply, (inj_abs_ne_lem e).eq_iff]

private theorem deriv_prop_of_mvpoly_poly_lem_18 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (c : ν → ℤ) (p : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (Fin.last n)) (aeval (mvpolyPolyDef_602 (σ := σ) e c) p) = 0 := by
  rw [deriv_sum_eq_of_mvpoly_poly_lem_30]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp [mvpolyPolyDef_602, pderiv_X, (abs_sum_ne_lem_4 e l).symm]

private theorem mvpoly_poly_prop_lem_100 {τ : Type} (i : τ) {m : ℤ} (hm : m.natAbs ≤ 1) :
    Bounded2 1 (X i - C m : MvPolynomial τ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X i).le ((totalDegree_C m).le.trans zero_le_one)), ?_⟩
  have h := mvpoly_poly_supp_le_lem_46 (X i : MvPolynomial τ ℤ) (-C m)
  rw [mvpoly_poly_supp_le_lem_90, ← sub_eq_add_neg] at h
  have hX : mvpolyPolySuppDef_48 (X i : MvPolynomial τ ℤ) = 1 := (mvpoly_poly_supp_eq_zero_lem_6 (Finsupp.single i 1) 1).trans Int.natAbs_one
  have hC : mvpolyPolySuppDef_48 (C m : MvPolynomial τ ℤ) = m.natAbs := by rw [C_apply, mvpoly_poly_supp_eq_zero_lem_6]
  change mvpolyPolySuppDef_48 _ ≤ 2 ^ 1
  omega

private theorem tot_deg_le_of_mvpoly_poly_lem_124 {τ κ : Type} {g : ℕ} {p : MvPolynomial τ ℤ} (hp : p.totalDegree ≤ g)
    (Q : τ → MvPolynomial κ ℤ) (hQ : ∀ i, Bounded2 1 (Q i)) : (aeval Q p).totalDegree ≤ g := by
  rw [aeval_def, eval₂_eq, algebraMap_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  simpa using (supp_coeff_le_of_mvpoly_poly_lem_22 p hp Q hQ hd).1

theorem abelian_heights_eq_lem_1072 : MvpolyPolyTotDegStruct24 := by
  classical
  intro F _ _ g σ ν _ _ _ _ ρ x v hg hρ hT hx
  obtain ⟨witt_subspace_eq_zero_lem_174, diff_det_eq_of_matrix_lem_6, core_arithmetic_eq_lem_15176, det_exists_lem_30⟩ := hT
  set e := Fintype.equivFin ν
  set c : ν → ℤ := fun j => if x (.inr j) = 0 then 1 else 0 with hc
  have hshift : ∀ l, Bounded2 1 (mvpolyPolyDef_602 (σ := σ) e c l) := by
    intro l
    refine mvpoly_poly_prop_lem_100 _ ?_
    rcases l with s | j
    · simp
    · simp only [Sum.elim_inr, hc]
      split_ifs <;> simp
  refine ⟨mvpolyPolyMvpolyDef_154 e c ρ, abelianHeightsDef_256 e c x, abelianHeightsDef_644 e v, injDef_110 e, fun i => ?_,
    ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩, fun l => ?_, rfl, ?_, fun l hl => ?_⟩
  · cases i using Fin.lastCases with
    | last =>
      have h := mvpoly_poly_prop_lem_100 (τ := σ ⊕ Fin (card ν + 1)) (.inr (Fin.last _)) (m := 1) (by simp)
      rw [C_1] at h
      simp only [mvpolyPolyMvpolyDef_154, Fin.lastCases_last]
      exact ⟨h.1.trans hg, witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) h⟩
    | cast k =>
      simp only [mvpolyPolyMvpolyDef_154, Fin.lastCases_castSucc]
      exact ⟨tot_deg_le_of_mvpoly_poly_lem_124 (hρ _).1 _ hshift, witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (combinatorics_graph_prop_of_mvpoly_poly_lem_82 (hρ _) _ hshift)⟩
  · cases i using Fin.lastCases with
    | last => simp [mvpolyPolyMvpolyDef_154, abelianHeightsDef_256]
    | cast k =>
      simp only [mvpolyPolyMvpolyDef_154, Fin.lastCases_castSucc, abelian_heights_eq_of_mvpoly_poly_lem]
      exact witt_subspace_eq_zero_lem_174 _
  · rw [Matrix.det_succ_row _ (Fin.last _), Fin.sum_univ_castSucc]
    have artin_galois_le_lem_3434 : ∀ j, aeval (abelianHeightsDef_256 e c x) (pderiv (.inr j) (mvpolyPolyMvpolyDef_154 e c ρ (Fin.last _))) =
        if j = Fin.last _ then 1 else 0 := by
      intro j
      simp [mvpolyPolyMvpolyDef_154, pderiv_X, Pi.single_apply, eq_comm]
    have h_step_hyp_9594 : (Matrix.of fun i j => aeval (abelianHeightsDef_256 e c x) (pderiv (.inr j) (mvpolyPolyMvpolyDef_154 e c ρ i))).submatrix
        (Fin.last _).succAbove (Fin.last _).succAbove =
        (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).submatrix e.symm e.symm := by
      ext i j
      have hj : (Sum.inr j.castSucc : σ ⊕ Fin (card ν + 1)) = injDef_110 e (.inr (e.symm j)) := by simp [injDef_110]
      simp only [Fin.succAbove_last, Matrix.submatrix_apply, Matrix.of_apply, mvpolyPolyMvpolyDef_154, Fin.lastCases_castSucc]
      rw [hj, deriv_eq_of_mvpoly_poly_lem_166, abelian_heights_eq_of_mvpoly_poly_lem]
    simp only [Matrix.of_apply] at h_step_hyp_9594 ⊢
    simp only [artin_galois_le_lem_3434, Fin.castSucc_ne_last, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
      mul_one, h_step_hyp_9594, Matrix.det_submatrix_equiv_self, Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    exact diff_det_eq_of_matrix_lem_6
  · simp [abelianHeightsDef_644, core_arithmetic_eq_lem_15176]
  · cases i using Fin.lastCases with
    | last =>
      rw [sum_eq_lem_838 e]
      simp [mvpolyPolyMvpolyDef_154, abelianHeightsDef_644, pderiv_X, fun l => (abs_sum_ne_lem_4 e l).symm]
    | cast k =>
      rw [sum_eq_lem_838 e]
      simp only [mvpolyPolyMvpolyDef_154, Fin.lastCases_castSucc, deriv_eq_of_mvpoly_poly_lem_166, abelian_heights_eq_of_mvpoly_poly_lem, abelian_heights_eq_lem_2742,
        deriv_prop_of_mvpoly_poly_lem_18, map_zero, mul_zero, add_zero]
      exact det_exists_lem_30 s _
  · rcases l with s | k
    · simpa [abelianHeightsDef_256] using hx s
    · cases k using Fin.lastCases with
      | last => simp [abelianHeightsDef_256]
      | cast k => by_cases h : x (.inr (e.symm k)) = 0 <;> simp [abelianHeightsDef_256, hc, h]
  · rw [sum_eq_lem_838 e]
    have hlast : abelianHeightsDef_256 e c x (.inr (Fin.last _)) = 1 := by simp [abelianHeightsDef_256]
    rw [hlast, logHeight₁_one, add_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [abelian_heights_eq_lem_984]
    rcases l with s | j
    · simp
    · by_cases h : x (.inr j) = 0 <;> simp [hc, h]
  · refine ⟨?_, fun s => abelian_heights_eq_lem_2742 e v s l⟩
    rw [abelian_heights_eq_lem_984]
    rcases l with s | j
    · simp
    · simp [hc, hl]

end Arithmetic2.PointBounds
