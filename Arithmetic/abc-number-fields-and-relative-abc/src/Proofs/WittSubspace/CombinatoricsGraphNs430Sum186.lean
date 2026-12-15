import Proofs.WittSubspace.IsValidWittAuxiliaryPolyWittSubspaceNs514Part2
import Foundations.WittJets.WittJetPolynomialsWittSubspace328
import Foundations.TensorSpectrum.WittJetPolynomialsProdEqSum

section

noncomputable section
open scoped ENNReal

namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.CombinatoricsGraphNs430

variable (p : ℕ) [Fact p.Prime]

open Classical in
def sumDef_186 {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop)
    (b : Fin s × Fin m →₀ ℕ) : ℝ≥0∞ :=
  if A b then x ^ Finsupp.weight (wittMvpolyPolyDef_78 p) b else 0

theorem sum_eq_lem_1770 {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    sumDef_180 p x A = ∑' b, sumDef_186 p x A b := rfl

theorem prime_abs_ne_zero_lem_6 {s m : ℕ} (v : Fin s × Fin m) : wittMvpolyPolyDef_78 p v ≠ 0 := by
  simp [wittMvpolyPolyDef_78, (Fact.out : p.Prime).ne_zero]

theorem card_ncard_abs_le_lem_4 {s m : ℕ} (w : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w}.Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin s × Fin m => Set.Iic w) fun _ =>
      Set.finite_Iic w).preimage
    Finsupp.equivFunOnFinite.injective.injOn).subset ?_
  intro b hb
  simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Iic]
  intro v
  exact (Finsupp.le_weight _ (prime_abs_ne_zero_lem_6 p v) b).trans hb

theorem abs_le_of_sum_lem_6 {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    ∑' w : ℕ, x ^ w * count_2 {b | Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w ∧ A b} =
        sumDef_180 p x A * (1 - x)⁻¹ := by
  simp only [count_2, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, sum_eq_lem_1770, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  by_cases hA : A b
  · rw [sumDef_186, if_pos hA, ← sum_le_lem_142]
    refine tsum_congr fun w => ?_
    by_cases h : Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w <;> simp [Set.indicator_apply, h, hA]
  · simp [sumDef_186, Set.indicator_apply, hA]

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.CombinatoricsGraphNs430

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem witt_subspace_prop_of_witt_lem_84 {n m : ℕ} {w : WittVector p S} (h : n ≤ m) (hw : WittJetPolynomials.WittSubspaceNs716.Z m w) :
    WittJetPolynomials.WittSubspaceNs716.Z n w :=
  fun l hl => hw l (lt_of_lt_of_le hl h)

def wittDef_78 (n : ℕ) : AddSubgroup (WittVector p S) where
  carrier := {w | WittJetPolynomials.WittSubspaceNs716.Z n w}
  add_mem' hx hy := (WittJetPolynomials.MatrixLinearNs62.coeff_eq_zero_of_witt_lem_2 hx hy).1
  zero_mem' l _ := by simp
  neg_mem' {w} hw := by
    have e := WittVector.eq_iterate_verschiebung hw
    intro l hl
    show (-w).coeff l = 0
    rw [e, ← iterate_map_neg]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hl

variable (p S) in
def wittDef_46 [CharP S p] : WittJetPolynomials.FilteredRingGrading (WittVector p S) where
  F x := wittDef_78 (-x).toNat
  one l hl := by simp at hl
  mul {x y a b} ha hb := witt_subspace_prop_of_witt_lem_84 (by omega) (WittJetPolynomials.WittSubspaceNs716.Z.mul ha hb)

theorem witt_mono_coeff_eq_lem [CharP S p] : Monotone (wittDef_46 p S).F :=
  fun _ _ hxy _ hw => witt_subspace_prop_of_witt_lem_84 (by omega) hw

theorem coeff_eq_of_witt_lem_100 {n : ℕ} (x y : WittVector p S) (hy : WittJetPolynomials.WittSubspaceNs716.Z n y) :
    (x + y).coeff n = x.coeff n + y.coeff n := by
  have IsCoreArithmeticExistsPred526 : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have e := WittVector.select_add_select_not (fun l => l < n) x
  have h2 : WittJetPolynomials.WittSubspaceNs716.Z n (WittVector.select (fun l => ¬ l < n) x) := fun l hl => by
    rw [IsCoreArithmeticExistsPred526, if_neg (not_not.2 hl)]
  have hs := WittJetPolynomials.MatrixLinearNs62.coeff_eq_zero_of_witt_lem_2 h2 hy
  have ex : x + y = WittVector.select (fun l => l < n) x +
      (WittVector.select (fun l => ¬ l < n) x + y) := by
    rw [← add_assoc, e]
  have hd : ∀ l, (WittVector.select (fun l => l < n) x).coeff l = 0 ∨
      (WittVector.select (fun l => ¬ l < n) x + y).coeff l = 0 := by
    intro l
    by_cases hl : l < n
    · exact Or.inr (hs.1 l hl)
    · left; rw [IsCoreArithmeticExistsPred526, if_neg hl]
  rw [ex, WittVector.coeff_add_of_disjoint (h := hd), hs.2, IsCoreArithmeticExistsPred526, IsCoreArithmeticExistsPred526, if_neg (lt_irrefl n),
    if_pos (lt_irrefl n), zero_add]

theorem coeff_sum_mem_of_witt_lem_4 {ι : Type} (s : Finset ι) (f : ι → WittVector p S) (n : ℕ)
    (h : ∀ i ∈ s, WittJetPolynomials.WittSubspaceNs716.Z n (f i)) :
    WittJetPolynomials.WittSubspaceNs716.Z n (∑ i ∈ s, f i) ∧ (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun l _ => by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hs := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    have ha := WittJetPolynomials.MatrixLinearNs62.coeff_eq_zero_of_witt_lem_2 (h i (Finset.mem_insert_self i s)) hs.1
    exact ⟨ha.1, by rw [ha.2, hs.2]⟩

theorem coeff_eq_of_witt_lem_22 [CharP S p] {n : ℕ} (z w : WittVector p S) (hw : WittJetPolynomials.WittSubspaceNs716.Z n w) :
    (z * w).coeff n = z.coeff 0 ^ p ^ n * w.coeff n := by
  have e := WittVector.eq_iterate_verschiebung hw
  set u := w.shift n
  have hu : w.coeff n = u.coeff 0 := by
    rw [e]; simpa using WittVector.iterate_verschiebung_coeff u n 0
  have hm := WittVector.iterate_verschiebung_mul z u 0 n
  simp only [Function.iterate_zero, id_eq, zero_add] at hm
  have hc := WittVector.iterate_verschiebung_coeff
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[n] z * u) n 0
  rw [zero_add] at hc
  rw [hu, e, hm, hc, WittVector.mul_coeff_zero, WittVector.iterate_frobenius_coeff]

theorem coeff_eq_of_witt_mvpoly_lem_6 {Λ σ : Type} [CommRing Λ] (c : Λ →+* WittVector p S)
    (a : σ → WittVector p S)
    (Q : MvPolynomial σ Λ) (j : ℕ) :
    (eval₂ c (fun i => WittJetPolynomials.MatrixLinearNs62.mvpoly_poly_eq_lem_4 j (a i)) Q).coeff 0 = (eval₂ c a Q).coeff 0 := by
  have h : WittVector.truncate (j + 1) (eval₂ c (fun i => WittJetPolynomials.MatrixLinearNs62.mvpoly_poly_eq_lem_4 j (a i)) Q) =
      WittVector.truncate (j + 1) (eval₂ c a Q) := by
    rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
    congr 1
    funext i
    exact WittJetPolynomials.MatrixLinearNs62.witt_eq_lem_58 j (a i)
  exact WittJetPolynomials.witt_coeff_iff_lem_8.1 h 0 (Nat.zero_le j)

theorem coeff_eq_of_witt_lem_58 (a : WittVector p S) (j : ℕ) :
    WittJetPolynomials.WittSubspaceNs716.Z (j + 1) (a - WittJetPolynomials.MatrixLinearNs62.mvpoly_poly_eq_lem_4 j a) ∧ (a - WittJetPolynomials.MatrixLinearNs62.mvpoly_poly_eq_lem_4 j a).coeff (j + 1) =
        a.coeff (j + 1) := by
  have IsCoreArithmeticExistsPred526 : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have matrix_linear_mem_lem_1702 : WittJetPolynomials.MatrixLinearNs62.mvpoly_poly_eq_lem_4 j a = WittVector.select (fun l => l ≤ j) a := by
    ext l
    rw [IsCoreArithmeticExistsPred526]
    simp [WittJetPolynomials.MatrixLinearNs62.mvpoly_poly_eq_lem_4]
  have e := WittVector.select_add_select_not (fun l => l ≤ j) a
  have hd : a - WittJetPolynomials.MatrixLinearNs62.mvpoly_poly_eq_lem_4 j a = WittVector.select (fun l => ¬ l ≤ j) a := by
    rw [matrix_linear_mem_lem_1702]
    calc a - WittVector.select (fun l => l ≤ j) a
        = (WittVector.select (fun l => l ≤ j) a + WittVector.select (fun l => ¬ l ≤ j) a) -
            WittVector.select (fun l => l ≤ j) a := by rw [e]
      _ = WittVector.select (fun l => ¬ l ≤ j) a := add_sub_cancel_left _ _
  rw [hd]
  refine ⟨fun l hl => ?_, ?_⟩
  · rw [IsCoreArithmeticExistsPred526, if_neg (by omega)]
  · rw [IsCoreArithmeticExistsPred526, if_pos (by omega)]

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial

open MvPolynomial Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial in
theorem Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.witt_prime_eq_lem : ∀ (p : ℕ) [Fact p.Prime],
    Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.IsWittSubspaceEqPred1476 p := by
  intro p _
  unfold Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.IsWittSubspaceEqPred1476 Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.WittMvpolyPolyStruct26
  intro hT Λ S σ _ _ _ _ _ c a P j
  set t : σ → WittVector p S := fun i => WittJetPolynomials.MatrixLinearNs62.mvpoly_poly_eq_lem_4 j (a i) with ht
  set h : σ → WittVector p S := fun i => a i - t i with hh
  have IsConvexMeasureExistsPred82 : ∀ i, WittJetPolynomials.WittSubspaceNs716.Z (j + 1) (h i) := fun i => (coeff_eq_of_witt_lem_58 (a i) j).1
  have hT' := (hT Λ (WittVector p S) σ c (wittDef_46 p S) 0
      (j + 1) P.totalDegree t h P witt_mono_coeff_eq_lem
    (fun x l hl => by simp at hl) (fun i => ⟨fun l hl => by simp at hl,
      witt_subspace_prop_of_witt_lem_84 (by simp) (IsConvexMeasureExistsPred82 i)⟩) le_rfl).2
  have h_step_hyp_20326 : t + h = a := by funext i; simp [hh]
  rw [h_step_hyp_20326] at hT'
  set R := eval₂ c a P - eval₂ c t P - ∑ i, eval₂ c t (pderiv i P) * h i with hR
  have h_step_hyp_47912 : WittJetPolynomials.WittSubspaceNs716.Z (j + 2) R := witt_subspace_prop_of_witt_lem_84 (by simp; omega) hT'
  have h_abs_hyp_36 : ∀ i ∈ (Finset.univ : Finset σ), WittJetPolynomials.WittSubspaceNs716.Z (j + 1) (eval₂ c t (pderiv i P) * h i) :=
    fun i _ => witt_subspace_prop_of_witt_lem_84 (by simp) (WittJetPolynomials.WittSubspaceNs716.Z.mul (i := 0)
        (fun l hl => absurd hl (Nat.not_lt_zero l)) (IsConvexMeasureExistsPred82 i))
  have hsum := coeff_sum_mem_of_witt_lem_4 Finset.univ _ (j + 1) h_abs_hyp_36
  have hY := WittJetPolynomials.MatrixLinearNs62.coeff_eq_zero_of_witt_lem_2 hsum.1 (witt_subspace_prop_of_witt_lem_84 (by omega) h_step_hyp_47912)
  have coreArithmeticDef_660 : eval₂ c a P = eval₂ c t P + ((∑ i, eval₂ c t (pderiv i P) * h i) + R) := by
    rw [hR]; ring
  rw [coreArithmeticDef_660, coeff_eq_of_witt_lem_100 _ _ hY.1, hY.2, hsum.2, h_step_hyp_47912 (j + 1) (by omega), add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_eq_of_witt_lem_22 _ _ (IsConvexMeasureExistsPred82 i), ht, coeff_eq_of_witt_mvpoly_lem_6, (coeff_eq_of_witt_lem_58 (a i) j).2]

end

end

section

noncomputable section

namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial

open MvPolynomial WittJetPolynomials

variable {Λ W σ : Type*} [CommRing Λ] [CommRing W] [Fintype σ] [DecidableEq σ]

def mvpolyPolyDef_858 (c : Λ →+* W) (a h : σ → W) : MvPolynomial σ Λ →+ W where
  toFun P := eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i
  map_zero' := by simp
  map_add' P Q := by
    simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]
    abel

theorem deriv_sum_eq_of_mvpoly_poly_lem_32 (c : Λ →+* W) (a h : σ → W) (P : MvPolynomial σ Λ) :
    mvpolyPolyDef_858 c a h P = eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i :=
  rfl

def PolynomialRingsNs588 (c : Λ →+* W) (Ψ : FilteredRingGrading W) (κ δ : ℕ) (a h : σ → W) (d : ℕ)
    (P : MvPolynomial σ Λ) :
    Prop :=
  eval₂ c a P ∈ Ψ.F (κ * d) ∧ (∀ k, eval₂ c a (pderiv k P) ∈ Ψ.F (κ * d - κ)) ∧
    mvpolyPolyDef_858 c a h P ∈ Ψ.F (κ * d - 2 * δ)

variable {c : Λ →+* W} {Ψ : FilteredRingGrading W} {κ δ : ℕ} {a h : σ → W}

theorem PolynomialRingsNs588.add {d : ℕ} {P Q : MvPolynomial σ Λ}
    (hP : PolynomialRingsNs588 c Ψ κ δ a h d P)
    (hQ : PolynomialRingsNs588 c Ψ κ δ a h d Q) : PolynomialRingsNs588 c Ψ κ δ a h d (P + Q) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_add]; exact add_mem hP.1 hQ.1
  · rw [map_add, eval₂_add]; exact add_mem (hP.2.1 k) (hQ.2.1 k)
  · rw [map_add]; exact add_mem hP.2.2 hQ.2.2

theorem PolynomialRingsNs588.mvpoly_poly_eq_lem_20 (d : ℕ) : PolynomialRingsNs588 c Ψ κ δ a h d 0 := by
  refine ⟨?_, fun k => ?_, ?_⟩ <;> simp

theorem PolynomialRingsNs588.mono (hΨ : Monotone Ψ.F) {d e : ℕ} (hde : d ≤ e) {P : MvPolynomial σ Λ}
    (hP : PolynomialRingsNs588 c Ψ κ δ a h d P) : PolynomialRingsNs588 c Ψ κ δ a h e P := by
  have hle : (κ : ℤ) * d ≤ κ * e := mul_le_mul_of_nonneg_left (by exact_mod_cast hde)
      (by positivity)
  exact ⟨hΨ hle hP.1, fun k => hΨ (by linarith) (hP.2.1 k), hΨ (by linarith) hP.2.2⟩

theorem mvpoly_poly_mono_mem_lem_2 (hc : ∀ x, c x ∈ Ψ.F 0) (r : Λ) :
    PolynomialRingsNs588 c Ψ κ δ a h 0 (C r) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · simpa using hc r
  · simp
  · simp [deriv_sum_eq_of_mvpoly_poly_lem_32]

theorem PolynomialRingsNs588.polynomial_rings_prop_of_mvpoly_poly_lem_10 (hΨ : Monotone Ψ.F) (h_mem_hyp_2864 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    {d : ℕ} {Q : MvPolynomial σ Λ} (hQ : PolynomialRingsNs588 c Ψ κ δ a h d Q) (i : σ) :
    PolynomialRingsNs588 c Ψ κ δ a h (d + 1) (X i * Q) := by
  obtain ⟨hE, hD, hR⟩ := hQ
  have ha := (h_mem_hyp_2864 i).1
  have hh : ∀ k, h k ∈ Ψ.F (-(δ : ℤ)) := fun k => (h_mem_hyp_2864 k).2
  have hκ : (0 : ℤ) ≤ κ := Nat.cast_nonneg κ
  have hδ : (0 : ℤ) ≤ δ := Nat.cast_nonneg δ
  have up : ∀ {x : W} {m n : ℤ}, x ∈ Ψ.F m → m ≤ n → x ∈ Ψ.F n := fun hx hmn => hΨ hmn hx
  have hderiv : ∀ k, eval₂ c a (pderiv k (X i * Q)) =
      (if k = i then eval₂ c a Q else 0) + a i * eval₂ c a (pderiv k Q) := by
    intro k
    rw [Derivation.leibniz, eval₂_add, smul_eq_mul, smul_eq_mul, eval₂_mul, eval₂_mul, eval₂_X]
    by_cases hki : k = i
    · subst hki; simp [pderiv_X, add_comm]
    · simp [pderiv_X, Pi.single_apply, hki, Ne.symm hki, add_comm]
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_mul, eval₂_X]
    exact up (Ψ.mul ha hE) (by push_cast; linarith)
  · rw [hderiv k]
    refine add_mem ?_ (up (Ψ.mul ha (hD k)) (by push_cast; linarith))
    split_ifs
    · exact up hE (by push_cast; linarith)
    · exact zero_mem _
  · have hsum : ∑ k, eval₂ c a (pderiv k (X i * Q)) * h k =
        eval₂ c a Q * h i + a i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
      simp only [hderiv, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]
    have h_eq_hyp_310 : mvpolyPolyDef_858 c a h (X i * Q) =
        (a i + h i) * mvpolyPolyDef_858 c a h Q + h i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
      rw [deriv_sum_eq_of_mvpoly_poly_lem_32, deriv_sum_eq_of_mvpoly_poly_lem_32, hsum, eval₂_mul, eval₂_mul, eval₂_X,
          eval₂_X,
        Pi.add_apply]
      ring
    rw [h_eq_hyp_310]
    refine add_mem (up (Ψ.mul (add_mem ha (up (hh i) (by linarith))) hR)
        (by push_cast; linarith)) ?_
    exact up (Ψ.mul (hh i) (sum_mem fun k _ => Ψ.mul (hD k) (hh k))) (by push_cast; linarith)

theorem PolynomialRingsNs588.polynomial_rings_prop_of_mvpoly_poly_lem_16 (hΨ : Monotone Ψ.F)
    (h_mem_hyp_2864 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    {d : ℕ} {Q : MvPolynomial σ Λ} (hQ : PolynomialRingsNs588 c Ψ κ δ a h d Q) (i : σ) (b : ℕ) :
    PolynomialRingsNs588 c Ψ κ δ a h (d + b) (X i ^ b * Q) := by
  induction b with
  | zero => simpa using hQ
  | succ b ih =>
    rw [pow_succ', mul_assoc, ← add_assoc]
    exact ih.polynomial_rings_prop_of_mvpoly_poly_lem_10 hΨ h_mem_hyp_2864 i

theorem polynomial_rings_eq_of_mono_lem_2 (hΨ : Monotone Ψ.F) (hc : ∀ x, c x ∈ Ψ.F 0)
    (h_mem_hyp_2864 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) (m : σ →₀ ℕ) (r : Λ) :
    PolynomialRingsNs588 c Ψ κ δ a h (m.sum fun _ e => e) (monomial m r) := by
  induction m using Finsupp.induction
  next =>
    rw [Finsupp.sum_zero_index, ← C_apply]
    exact mvpoly_poly_mono_mem_lem_2 hc r
  next x b f _ _ ih =>
    rw [monomial_single_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, add_comm b]
    exact ih.polynomial_rings_prop_of_mvpoly_poly_lem_16 hΨ h_mem_hyp_2864 x b

theorem polynomial_rings_eq_lem_5598 : MvpolyPolyDerivStruct32 := by
  intro Λ W σ _ _ _ _ c Ψ κ δ g a h P hΨ hc h_mem_hyp_2864 hg
  have hP : PolynomialRingsNs588 c Ψ κ δ a h g P := by
    rw [P.as_sum]
    refine Finset.sum_induction _ (PolynomialRingsNs588 c Ψ κ δ a h g) (fun _ _ => PolynomialRingsNs588.add)
      (PolynomialRingsNs588.mvpoly_poly_eq_lem_20 g) fun m hm => ?_
    exact (polynomial_rings_eq_of_mono_lem_2 hΨ hc h_mem_hyp_2864 m _).mono hΨ ((le_totalDegree hm).trans hg)
  obtain ⟨h1, -, h2⟩ := hP
  rw [deriv_sum_eq_of_mvpoly_poly_lem_32] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial
open scoped ENNReal

theorem core_arithmetic_prop_of_prime_lem_20 (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) :
    sumDef_180 p (s := s) (m := m) x (fun _ => True) = ∏ v : Fin s × Fin m, (1 - x ^ wittMvpolyPolyDef_78 p v)⁻¹ := by
  rw [← WittJetPolynomials.prod_eq_of_sum_lem_6]
  unfold sumDef_180
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin m) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  rw [if_pos trivial, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul]
  rw [← pow_mul, mul_comm]

theorem core_arithmetic_prop_of_prime_lem_80 (p : ℕ) [Fact p.Prime] {s m : ℕ} {x : ℝ≥0∞} (hx : x < 1) :
    sumDef_180 p (s := s) (m := m) x (fun _ => True) ≠ 0 ∧
      sumDef_180 p (s := s) (m := m) x (fun _ => True) ≠ ⊤ := by
  rw [core_arithmetic_prop_of_prime_lem_20]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : wittMvpolyPolyDef_78 p v ≠ 0 :=
    mul_ne_zero (Nat.succ_ne_zero _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact (tsub_pos_of_lt (pow_lt_one₀ zero_le hx hw)).ne'

def coreArithmeticDef_2450 (N : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((N : ℝ)⁻¹)

theorem core_arithmetic_lt_lem_128 {N : ℕ} (hN : N ≠ 0) : coreArithmeticDef_2450 N ^ N = 2⁻¹ := by
  unfold coreArithmeticDef_2450
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN),
    ENNReal.rpow_one]

theorem core_arithmetic_ne_zero_lem_102 (N : ℕ) : 0 < coreArithmeticDef_2450 N :=
  ENNReal.rpow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) (ENNReal.inv_ne_top.2 two_ne_zero)

theorem core_arithmetic_le_lem_5038 {N : ℕ} (hN : N ≠ 0) : coreArithmeticDef_2450 N < 1 := by
  by_contra h
  have h1 : 1 ≤ coreArithmeticDef_2450 N ^ N := one_le_pow₀ (not_lt.1 h)
  rw [core_arithmetic_lt_lem_128 hN] at h1
  exact absurd h1 (by norm_num)

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial

theorem Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.prime_ne_zero_lem_16 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.IsWittSubspaceExistsPred212 p := by
  intro p _ s l _
  have hN : p ^ 2 ^ l ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hx := Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.core_arithmetic_le_lem_5038 hN
  exact ⟨_, Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.core_arithmetic_ne_zero_lem_102 _, hx, Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.core_arithmetic_lt_lem_128 hN,
    Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.core_arithmetic_prop_of_prime_lem_80 p hx⟩

end

end
