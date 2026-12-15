module
public import Proofs.WittSubspace.PolynomialRingsNs52CoversWittTeichmullerDeriv
public import Proofs.WittSubspace.CoreArithmeticNs174EvalMvpolyPoly228
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart3

public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville Arithmetic2.V.CoreArithmeticNs174 Arithmetic2.V.CoreArithmeticNs174.WittSubspaceEvalNs
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Fintype (card)

section ConvexMeasureNs2232
open MvPolynomial Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
variable {σ τ : Type}

private def mvpolyPolySuppDef_82 (q : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  ∑ k ∈ q.support, mvpolyPolySuppDef_48 (q.coeff k)

private def IsMvpolyPolySuppLePred14 (n : ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ n ∧ (∀ k, (q.coeff k).totalDegree ≤ n) ∧ mvpolyPolySuppDef_82 q ≤ 2 ^ n

private theorem coeff_sum_mem_of_mvpoly_poly_lem {q : Polynomial (MvPolynomial σ ℤ)} {S : Finset ℕ}
    (h : q.support ⊆ S) : mvpolyPolySuppDef_82 q = ∑ k ∈ S, mvpolyPolySuppDef_48 (q.coeff k) :=
  Finset.sum_subset h fun k _ hk => by rw [Polynomial.notMem_support_iff.1 hk, mvpoly_poly_eq_zero_lem_252]

private theorem witt_subspace_le_of_mvpoly_poly_lem_10 (p q : Polynomial (MvPolynomial σ ℤ)) :
    mvpolyPolySuppDef_82 (p + q) ≤ mvpolyPolySuppDef_82 p + mvpolyPolySuppDef_82 q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem (Polynomial.support_add (p := p) (q := q)),
    coeff_sum_mem_of_mvpoly_poly_lem (Finset.subset_union_left (s₂ := q.support)),
    coeff_sum_mem_of_mvpoly_poly_lem (Finset.subset_union_right (s₁ := p.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_add]; exact mvpoly_poly_supp_le_lem_46 _ _

private theorem sum_le_of_mvpoly_poly_lem_36 {ι : Type} (s : Finset ι)
    (f : ι → Polynomial (MvPolynomial σ ℤ)) :
    mvpolyPolySuppDef_82 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, mvpolyPolySuppDef_82 (f j) := by
  classical
  refine Finset.induction_on s (by simp [mvpolyPolySuppDef_82]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (witt_subspace_le_of_mvpoly_poly_lem_10 _ _).trans (Nat.add_le_add_left ih _)

private theorem poly_eq_of_mvpoly_lem_136 (k : ℕ) (c : MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_82 (Polynomial.monomial k c) = mvpolyPolySuppDef_48 c := by
  rw [coeff_sum_mem_of_mvpoly_poly_lem (Polynomial.support_monomial_subset k c), Finset.sum_singleton,
    Polynomial.coeff_monomial_same]

private theorem witt_subspace_le_of_mvpoly_poly_lem_58 (p q : Polynomial (MvPolynomial σ ℤ)) :
    mvpolyPolySuppDef_82 (p * q) ≤ mvpolyPolySuppDef_82 p * mvpolyPolySuppDef_82 q := by
  calc mvpolyPolySuppDef_82 (p * q)
      = mvpolyPolySuppDef_82 (∑ i ∈ p.support, ∑ j ∈ q.support,
          Polynomial.monomial (i + j) (p.coeff i * q.coeff j)) := by
        congr 1
        conv_lhs => rw [p.as_sum_support, q.as_sum_support]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Polynomial.monomial_mul_monomial]
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, mvpolyPolySuppDef_48 (p.coeff i) * mvpolyPolySuppDef_48 (q.coeff j) :=
        (sum_le_of_mvpoly_poly_lem_36 _ _).trans <| Finset.sum_le_sum fun i _ =>
          (sum_le_of_mvpoly_poly_lem_36 _ _).trans <| Finset.sum_le_sum fun j _ =>
            (poly_eq_of_mvpoly_lem_136 _ _).trans_le (mvpoly_poly_le_lem_272 _ _)
    _ = mvpolyPolySuppDef_82 p * mvpolyPolySuppDef_82 q := by rw [mvpolyPolySuppDef_82, mvpolyPolySuppDef_82, Finset.sum_mul_sum]

private theorem mvpoly_poly_supp_le_lem_30 (f : σ → τ) (P : MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_48 (rename f P) ≤ mvpolyPolySuppDef_48 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_le_of_mvpoly_poly_lem_54 _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [rename_monomial, mvpoly_poly_supp_eq_zero_lem_6]

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {m n : ℕ} {P : MvPolynomial σ ℤ} (h : m ≤ n)
    (hP : Bounded2 m P) :
    Bounded2 n P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {m n : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 m P)
    (hQ : Bounded2 n Q) :
    Bounded2 (m + n) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (mvpoly_poly_le_lem_272 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 {n : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 n P) (k : ℕ) :
    Bounded2 (k * n) (P ^ k) := by
  induction k with
  | zero => exact ⟨by simp, by simp⟩
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact polynomial_rings_prop_of_mvpoly_poly_lem_300 ih hP

private theorem mvpoly_poly_inj_le_lem_8 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, (mvpoly_poly_supp_eq_zero_lem_6 (Finsupp.single i 1) 1).trans_le (by norm_num)⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {n : ℕ} (f : σ → τ) {P : MvPolynomial σ ℤ}
    (hP : Bounded2 n P) :
    Bounded2 n (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (mvpoly_poly_supp_le_lem_30 f P).trans hP.2⟩

private theorem witt_subspace_prop_of_mvpoly_poly_lem_48 {m n : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : m ≤ n)
    (hq : IsMvpolyPolySuppLePred14 m q) : IsMvpolyPolySuppLePred14 n q :=
  ⟨hq.1.trans h, fun k => (hq.2.1 k).trans h, hq.2.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem witt_subspace_prop_of_mvpoly_poly_lem_126 {m n : ℕ} {p q : Polynomial (MvPolynomial σ ℤ)}
    (hp : IsMvpolyPolySuppLePred14 m p) (hq : IsMvpolyPolySuppLePred14 n q) : IsMvpolyPolySuppLePred14 (m + n) (p * q) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1), fun k => ?_,
    (witt_subspace_le_of_mvpoly_poly_lem_58 p q).trans (by rw [pow_add]; exact Nat.mul_le_mul hp.2.2 hq.2.2)⟩
  rw [Polynomial.coeff_mul]
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (hp.2.1 _) (hq.2.1 _)))

private theorem mvpoly_poly_coeff_lt_lem_34 : IsMvpolyPolySuppLePred14 0 (1 : Polynomial (MvPolynomial σ ℤ)) := by
  refine ⟨by simp, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_one]; split_ifs <;> simp
  · rw [← Polynomial.monomial_zero_one, poly_eq_of_mvpoly_lem_136, mvpoly_poly_prod_le_lem_10]; simp

private theorem witt_subspace_prop_of_mvpoly_poly_lem_100 {n : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (hq : IsMvpolyPolySuppLePred14 n q)
    (k : ℕ) :
    IsMvpolyPolySuppLePred14 (k * n) (q ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact mvpoly_poly_coeff_lt_lem_34
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact witt_subspace_prop_of_mvpoly_poly_lem_126 ih hq

private theorem poly_prop_of_mvpoly_lem_24 {n : ℕ} {c : MvPolynomial σ ℤ} (hc : Bounded2 n c) :
    IsMvpolyPolySuppLePred14 n (Polynomial.C c) := by
  refine ⟨by simp, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_C]; split_ifs
    · exact hc.1
    · simp
  · rw [← Polynomial.monomial_zero_left, poly_eq_of_mvpoly_lem_136]; exact hc.2

private theorem witt_subspace_prop_of_mvpoly_poly_lem_170 {n : ℕ} (f : σ → τ)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : IsMvpolyPolySuppLePred14 n q) :
    IsMvpolyPolySuppLePred14 n (q.map (rename f).toRingHom) := by
  refine ⟨Polynomial.natDegree_map_le.trans hq.1, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]; exact (totalDegree_rename_le f _).trans (hq.2.1 k)
  · rw [coeff_sum_mem_of_mvpoly_poly_lem (Polynomial.support_map_subset _ q)]
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) hq.2.2
    rw [Polynomial.coeff_map]; exact mvpoly_poly_supp_le_lem_30 f _

private theorem witt_subspace_prop_of_mvpoly_poly_lem_286 {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : PolynomialRingsNs1488 g q) :
    IsMvpolyPolySuppLePred14 (2 * g) q := by
  refine ⟨hq.1.trans (by omega), fun k => (hq.2 k).1.trans (by omega), ?_⟩
  rw [coeff_sum_mem_of_mvpoly_poly_lem (Polynomial.supp_subset_range_natDegree_succ.trans
    (Finset.range_subset_range.2 (Nat.succ_le_succ hq.1)))]
  calc ∑ k ∈ Finset.range (g + 1), mvpolyPolySuppDef_48 (q.coeff k)
      ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => (hq.2 k).2
    _ = (g + 1) * 2 ^ g := by simp
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

private theorem witt_subspace_prop_of_mvpoly_poly_lem_186 {n : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : IsMvpolyPolySuppLePred14 n q) :
    PolynomialRingsNs1488 n q := by
  refine ⟨hq.1, fun k => ⟨hq.2.1 k, le_trans ?_ hq.2.2⟩⟩
  by_cases hk : k ∈ q.support
  · exact Finset.single_le_sum (f := fun k => mvpolyPolySuppDef_48 (q.coeff k)) (fun _ _ => Nat.zero_le _) hk
  · rw [Polynomial.notMem_support_iff.1 hk]
    exact (le_of_eq mvpoly_poly_eq_zero_lem_252).trans (Nat.zero_le _)

end ConvexMeasureNs2232

section Cover
open MvPolynomial Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
variable {γ Φ B : Type} {s : ℕ}

private theorem witt_subspace_prop_lem_406 {g : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) (h_le_hyp_4608 : ∀ f, PolynomialRingsNs1488 g (𝓜.el f))
    (f : Φ) :
    IsMvpolyPolySuppLePred14 (2 * g) (mvpolyPolyAbsDef_60 𝓜 f) :=
  witt_subspace_prop_of_mvpoly_poly_lem_170 _ (witt_subspace_prop_of_mvpoly_poly_lem_286 (h_le_hyp_4608 f))

private theorem witt_subspace_prop_of_mvpoly_poly_lem_344 {g m : ℕ} {dl : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hdl : Bounded2 g dl) (a b k : ℕ) (j : Bool) (z : ℤ)
    {P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)}
    (hP : IsMvpolyPolySuppLePred14 m P) :
    IsMvpolyPolySuppLePred14 ((a - k) * g + (b + 1) * 1 + ((b : ℤ) + 1 + z).toNat * 1 + m)
      (coreArithmeticDef_472 dl a b k j z P) :=
  witt_subspace_prop_of_mvpoly_poly_lem_126 (poly_prop_of_mvpoly_lem_24 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_318 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ hdl) _)
    (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_inj_le_lem_8 _) _)) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_inj_le_lem_8 _) _))) hP

private theorem witt_subspace_le_lem_952 {g a b k m : ℕ} {z : ℤ} (ha : a ≤ g + 2)
    (hb : b ≤ g * (g * g + g)) (hz : z ≤ 2 * g + 1) (hm : m ≤ 2 * g * g + 4 * g) :
    (a - k) * g + (b + 1) * 1 + ((b : ℤ) + 1 + z).toNat * 1 + m ≤ 8 * (g + 2) ^ 3 := by
  have h1 : (a - k) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
  have h2 : ((b : ℤ) + 1 + z).toNat ≤ b + 2 * g + 2 := by omega
  nlinarith

private theorem witt_subspace_le_lem_798 {φ : Type} [Fintype φ] (κ : φ → WittSubspaceNs76 Φ B s) {g : ℕ}
    (hs : s ≤ g) (hφ : card φ ≤ g) (hκ : ∀ f, IsWittSubspaceLePred56 g (κ f)) : abs_eq_lem_1468 κ ≤ g * (g * g + g) :=
  calc abs_eq_lem_1468 κ ≤ ∑ _f : φ, (s * g + g) := Finset.sum_le_sum fun f _ => Nat.add_le_add
        ((Finset.sum_le_sum fun i _ => (hκ f).1 i).trans (by simp))
        ((Nat.le_add_left _ _).trans (hκ f).2)
    _ = card φ * (s * g + g) := by simp
    _ ≤ g * (g * g + g) := Nat.mul_le_mul hφ (by gcongr)

private theorem witt_subspace_le_lem_368 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    8 * (g + 2) ^ 3 ≤ G' g := by
  obtain ⟨⟨hmono, deriv_coeff_nat_deg_le_lem_6⟩, core_arithmetic_le_of_exp_norm_lem⟩ := hG
  have ideal_mem_lem_130 : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (deriv_coeff_nat_deg_le_lem_6 b))
  have hx : (g + 2) ^ 2 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (deriv_coeff_nat_deg_le_lem_6 g)
  have hx2 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hc : (g + 2) ^ 3 ≤ (G g + 2) ^ 3 := Nat.pow_le_pow_left (by nlinarith) 3
  have h_dvd_hyp_98 : 8 ≤ (G g + 2) ^ 3 :=
    (Nat.pow_le_pow_left (show 2 ≤ G g + 2 by omega) 3).trans' (by norm_num)
  calc 8 * (g + 2) ^ 3 ≤ (G g + 2) ^ 3 * (G g + 2) ^ 3 := Nat.mul_le_mul h_dvd_hyp_98 hc
    _ = (G g + 2) ^ 6 := by ring
    _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G^[2] g := deriv_coeff_nat_deg_le_lem_6 _
    _ ≤ G^[99] g := hmono.monotone_iterate_of_le_map (ideal_mem_lem_130 g) (by norm_num)
    _ ≤ G' g := core_arithmetic_le_of_exp_norm_lem g

private theorem witt_subspace_prop_lem_866 {G G' : ℕ → ℕ} (hG : Lift G G') {γ Φ B : Type} [Fintype γ]
    [Fintype Φ] [Fintype B] {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) {φ : Type} [Fintype φ]
    (κ : φ → WittSubspaceNs76 Φ B s) {l D g : ℕ}
    (h_step_hyp_62824 : PolynomialRingsNs1628 g 𝓜) (hg : l + D + card φ ≤ g) (hκ : ∀ f, IsWittSubspaceLePred56 g (κ f)) :
    PolynomialRingsNs1084 (G' g) (SchemesCurvesNs32 𝓜 κ l D) := by
  obtain ⟨hcard, hdl, hW, h_le_hyp_4608, -⟩ := h_step_hyp_62824
  have hb := witt_subspace_le_lem_798 κ (by omega) (by omega) hκ
  have hM := witt_subspace_le_lem_368 hG g
  have hsize : ∀ {q : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)},
      IsMvpolyPolySuppLePred14 (8 * (g + 2) ^ 3) q → PolynomialRingsNs1488 (G' g) q := fun hq =>
    witt_subspace_prop_of_mvpoly_poly_lem_186 (witt_subspace_prop_of_mvpoly_poly_lem_48 hM hq)
  have h_step_hyp_50078 := witt_subspace_prop_lem_406 𝓜 h_le_hyp_4608
  refine ⟨?_, ?_, fun f i => hsize ?_, fun f => hsize ?_⟩
  · refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_318 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ hdl) _)
      (polynomial_rings_prop_of_mvpoly_poly_lem_318 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 _) (mvpoly_poly_inj_le_lem_8 _)) _))
    have : (l + D + 2) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · exact witt_subspace_prop_of_mvpoly_poly_lem_186 (witt_subspace_prop_of_mvpoly_poly_lem_48 (by nlinarith)
      (witt_subspace_prop_of_mvpoly_poly_lem_170 _ (witt_subspace_prop_of_mvpoly_poly_lem_286 hW)))
  · have he := (hκ f).1
    have hε := (hκ f).2
    rcases i with (_ | g') | (_ | i) | i
    · exact witt_subspace_prop_of_mvpoly_poly_lem_48 (witt_subspace_le_lem_952 (by omega) hb (by omega) (by nlinarith))
        (witt_subspace_prop_of_mvpoly_poly_lem_344 hdl _ _ 1 _ 0 (h_step_hyp_50078 _))
    · exact witt_subspace_prop_of_mvpoly_poly_lem_48 (witt_subspace_le_lem_952 (by omega) hb (by omega) (by nlinarith))
        (witt_subspace_prop_of_mvpoly_poly_lem_344 hdl _ _ 2 _ 0 (witt_subspace_prop_of_mvpoly_poly_lem_126 (h_step_hyp_50078 _) (h_step_hyp_50078 _)))
    · exact witt_subspace_prop_of_mvpoly_poly_lem_48 (witt_subspace_le_lem_952 (by omega) hb (by omega) (by nlinarith))
        (witt_subspace_prop_of_mvpoly_poly_lem_344 hdl _ _ 0 _ 1 mvpoly_poly_coeff_lt_lem_34)
    · have := he i
      exact witt_subspace_prop_of_mvpoly_poly_lem_48 (witt_subspace_le_lem_952 (by omega) hb (by omega) (by nlinarith))
        (witt_subspace_prop_of_mvpoly_poly_lem_344 hdl _ _ 1 _ (-(κ f).e i) (h_step_hyp_50078 _))
    · have := he i
      exact witt_subspace_prop_of_mvpoly_poly_lem_48 (witt_subspace_le_lem_952 (by omega) hb (by omega) (by nlinarith))
        (witt_subspace_prop_of_mvpoly_poly_lem_344 hdl _ _ 1 _ ((κ f).e i + (κ f).ε) (h_step_hyp_50078 _))
  · have hm : l * (2 * g) + D * (2 * g) ≤ 2 * g * g + 4 * g := by nlinarith
    exact witt_subspace_prop_of_mvpoly_poly_lem_48 (witt_subspace_le_lem_952 (by omega) hb (by omega) hm)
      (witt_subspace_prop_of_mvpoly_poly_lem_344 hdl _ _ (l + D) _ (-((κ f).N : ℤ))
        (witt_subspace_prop_of_mvpoly_poly_lem_126 (witt_subspace_prop_of_mvpoly_poly_lem_100 (h_step_hyp_50078 _) l) (witt_subspace_prop_of_mvpoly_poly_lem_100 (h_step_hyp_50078         _) D)))

end Cover

section Properties
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
variable {γ Φ B : Type} {s : ℕ}

private theorem witt_prime_ne_zero_lem_2 (𝓜 : ArtinGaloisNs80 γ s Φ B) {φ : Type} [Fintype φ] (κ : φ → WittSubspaceNs76 Φ B s)
    (l D : ℕ) :
    (∀ I, PolyDerivProdStruct 𝓜 I → (SchemesCurvesNs32 𝓜 κ l D).ArtinGaloisNs90 I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (f : φ) Q R,
      (κ f).PolynomialRingsNs232 𝓜 l D p n c Q R → (SchemesCurvesNs32 𝓜 κ l D).PolynomialRingsNs232 p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F)
      (u : Bool → Fˣ), abelianHeightsDef_36 c t 𝓜.dl ≠ 0 → mvpolyPolyDef_1352 c t ϑ 𝓜.W = 0 →
      (∀ f, abelianHeightsDef_36 c t 𝓜.dl * v f = mvpolyPolyDef_1352 c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      abelianHeightsDef_36 c x (SchemesCurvesNs32 𝓜 κ l D).D ≠ 0 ∧ mvpolyPolyDef_1352 c x ϑ (SchemesCurvesNs32 𝓜 κ l D).W = 0 ∧
        (∀ f i, mvpolyPolyDef_1352 c x ϑ ((SchemesCurvesNs32 𝓜 κ l D).z f i) / abelianHeightsDef_36 c x (SchemesCurvesNs32 𝓜 κ l D).D =
          (κ f).tower 𝓜 v u i) ∧
        ∀ f, mvpolyPolyDef_1352 c x ϑ ((SchemesCurvesNs32 𝓜 κ l D).β f) / abelianHeightsDef_36 c x (SchemesCurvesNs32 𝓜 κ l D).D =
          (κ f).wittSubspaceDef_534 𝓜 l D v u := by
  refine ⟨?_, ?_, ?_⟩
  · intro I hI S _ c x Θ hc hD hW
    have hd : abelianHeightsDef_36 c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD (by
      change abelianHeightsDef_36 c x (mvpolyPolyDerivDef _ _ _) = 0
      rw [witt_subspace_eq_of_mvpoly_poly_lem_352, h, zero_pow (by omega), zero_mul])
    have hW' : mvpolyPolyDef_1352 c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by
      rw [← witt_subspace_eq_of_mvpoly_poly_lem_46]; exact hW
    have h := (hI S c (x ∘ Sum.inl) Θ
      (fun f => (abelianHeightsDef_36 c (x ∘ Sum.inl) 𝓜.dl)⁻¹ * mvpolyPolyDef_1352 c (x ∘ Sum.inl) Θ (𝓜.el f)) hc
      (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    change mvpolyPolyDef_1352 c x Θ (Polynomial.derivative (𝓜.W.map mvpolyPolyDef_554)) ≠ 0
    rw [Polynomial.derivative_map, witt_subspace_eq_of_mvpoly_poly_lem_46]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW IsConvexMeasureExistsPred82 hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S).injective p
    have h_step_hyp_36800 : IsUnit (abelianHeightsDef_36 c' x (SchemesCurvesNs32 𝓜 κ l D).D) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have h_step_hyp_59710 := h_step_hyp_36800
    change IsUnit (abelianHeightsDef_36 c' x (mvpolyPolyDerivDef _ _ _)) at h_step_hyp_59710
    rw [witt_subspace_eq_of_mvpoly_poly_lem_352, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega),
      IsUnit.mul_iff] at h_step_hyp_59710
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := h_step_hyp_59710
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    set u : Bool → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    set v : Φ → WittVector p S := fun f => ↑U⁻¹ * mvpolyPolyDef_1352 c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have core_arithmetic_eq_lem_15176 : ∀ f, abelianHeightsDef_36 c' (x ∘ Sum.inl) 𝓜.dl * v f = mvpolyPolyDef_1352 c' (x ∘ Sum.inl) Θ (𝓜.el f) :=
      fun f => by rw [← hU]; exact U.mul_inv_cancel_left _
    have hW' : mvpolyPolyDef_1352 c' (x ∘ Sum.inl) Θ 𝓜.W = 0 := by
      rw [← witt_subspace_eq_of_mvpoly_poly_lem_46]; exact hW
    have hZ' : Z = (κ f).tower 𝓜 v u := funext fun i => h_step_hyp_36800.mul_left_cancel ((IsConvexMeasureExistsPred82 i).trans
      (witt_subspace_eq_lem_424 𝓜 core_arithmetic_eq_lem_15176 u hx (κ f) (by omega) (witt_subspace_le_lem_178 κ f) i))
    have hβ' : β = (κ f).wittSubspaceDef_534 𝓜 l D v u := h_step_hyp_36800.mul_left_cancel (hβ.trans
      (witt_subspace_eq_lem_166 𝓜 core_arithmetic_eq_lem_15176 u hx (κ f) (by omega) (witt_subspace_le_lem_430 κ f)))
    rw [hZ', hβ']
    exact hF S (fun i => x (.inl i)) Θ v u (hU ▸ U.isUnit) hW' core_arithmetic_eq_lem_15176
  · intro F _ c t ϑ v u hdl hW core_arithmetic_eq_lem_15176 x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have ht : x ∘ Sum.inl = t := rfl
    have hv' : ∀ f, abelianHeightsDef_36 c (x ∘ Sum.inl) 𝓜.dl * v f =
        mvpolyPolyDef_1352 c (x ∘ Sum.inl) ϑ (𝓜.el f) := by
      rw [ht]; exact core_arithmetic_eq_lem_15176
    have hD : abelianHeightsDef_36 c x (SchemesCurvesNs32 𝓜 κ l D).D ≠ 0 := by
      change abelianHeightsDef_36 c x (mvpolyPolyDerivDef _ _ _) ≠ 0
      rw [witt_subspace_eq_of_mvpoly_poly_lem_352, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl)
        (pow_ne_zero _ (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)))
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · change mvpolyPolyDef_1352 c x ϑ (𝓜.W.map mvpolyPolyDef_554) = 0
      rw [witt_subspace_eq_of_mvpoly_poly_lem_46]; exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact witt_subspace_eq_lem_424 𝓜 hv' u hx (κ f) (by omega) (witt_subspace_le_lem_178 κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact witt_subspace_eq_lem_166 𝓜 hv' u hx (κ f) (by omega) (witt_subspace_le_lem_430 κ f)

end Properties

theorem witt_subspace_eq_lem_2804 : WittSubspaceNs434 := by
  intro G G' hG γ Φ B _ _ _ s 𝓜 φ _ κ l D g h_step_hyp_62824 hg hκ
  exact ⟨SchemesCurvesNs32 𝓜 κ l D, witt_subspace_prop_lem_866 hG 𝓜 κ h_step_hyp_62824 hg hκ, witt_prime_ne_zero_lem_2 𝓜 κ l D⟩

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
