import Proofs.WittSubspace.WittSubspaceNs392DefsWittSubspace748
import Proofs.CoreArithmetic.WittSubspaceNs392CoreArithmeticLtPart4

open MvPolynomial

noncomputable section
namespace Arithmetic2.WittSubspaceNs392
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

namespace PolynomialRingsLinearNs2

variable {m : ℕ}

def artinGaloisDef_50 (l : Fin 2) (j : Fin (m + 1)) : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) := ⟨(l, j), j.2⟩

def polynomialRingsDef_808 (b : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) (l : Fin 2) (j : Fin (m + 1)) : ℕ := b (artinGaloisDef_50 l j)

def polynomialRingsDef_816 (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1)) :=
  Finsupp.equivFunOnFinite.symm fun v =>
    (![(Fin.cons c α : Fin (m + 1) → ℕ), (Fin.cons c' α' : Fin (m + 1) → ℕ)] v.1.1) ⟨v.1.2, v.2⟩

theorem polynomial_rings_eq_lem_1084 (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    polynomialRingsDef_808 (polynomialRingsDef_816 c α c' α') 0 = Fin.cons c α := rfl

theorem polynomial_rings_eq_lem_2786 (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    polynomialRingsDef_808 (polynomialRingsDef_816 c α c' α') 1 = Fin.cons c' α' := rfl

theorem polynomial_rings_eq_lem_4322 (b : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    polynomialRingsDef_808 b 0 0 = b ⟨(0, 0), Nat.succ_pos m⟩ := rfl

theorem polynomial_rings_eq_lem_5068 {b b' : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))} (h : ∀ l, polynomialRingsDef_808 b l = polynomialRingsDef_808 b' l) :
    b = b' := by
  ext ⟨⟨l, j⟩, hj⟩
  exact congrFun (h l) ⟨j, hj⟩

theorem polynomial_rings_eq_lem_5926 (b : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    b = polynomialRingsDef_816 (polynomialRingsDef_808 b 0 0) (Fin.tail (polynomialRingsDef_808 b 0))
      (polynomialRingsDef_808 b 1 0) (Fin.tail (polynomialRingsDef_808 b 1)) := by
  refine polynomial_rings_eq_lem_5068 fun l => ?_
  fin_cases l
  · exact (Fin.cons_self_tail (polynomialRingsDef_808 b 0)).symm
  · exact (Fin.cons_self_tail (polynomialRingsDef_808 b 1)).symm

theorem polynomial_rings_eq_lem_7294 (b : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) {c c' : ℕ} (hc : c = polynomialRingsDef_808 b 0 0)
    (hc' : c' = polynomialRingsDef_808 b 1 0) :
    polynomialRingsDef_816 c (Fin.tail (polynomialRingsDef_808 b 0)) c' (Fin.tail (polynomialRingsDef_808 b 1)) = b := by
  subst hc hc'
  exact (polynomial_rings_eq_lem_5926 b).symm

theorem witt_subspace_eq_of_sum_lem_14 {M : Type*} [AddCommMonoid M] (w : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → M)
    (b : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    Finsupp.weight w b = ∑ l : Fin 2, ∑ j : Fin (m + 1), polynomialRingsDef_808 b l j • w (artinGaloisDef_50 l j) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

theorem polynomial_rings_prop_of_sum_lem_8 (p : ℕ) (b : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) (l : Fin 2) :
    absDef_436 p b l = ∑ j : Fin (m + 1), polynomialRingsDef_808 b l j * p ^ (j : ℕ) := by
  rw [absDef_436, witt_subspace_eq_of_sum_lem_14]
  fin_cases l <;> simp [artinGaloisDef_50]

theorem inj_card_abs_le_lem (p : ℕ) (b : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) (l : Fin 2) :
    absDef_436 p b l = polynomialRingsDef_808 b l 0 + IsAbsPropPred p (Fin.tail (polynomialRingsDef_808 b l)) := by
  rw [polynomial_rings_prop_of_sum_lem_8, Fin.sum_univ_succ, IsAbsPropPred]
  simp [Fin.tail, mul_comm]

theorem polynomial_rings_eq_lem_6658 (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    absDef_436 p (polynomialRingsDef_816 c α c' α') 0 = c + IsAbsPropPred p α ∧
      absDef_436 p (polynomialRingsDef_816 c α c' α') 1 = c' + IsAbsPropPred p α' := by
  refine ⟨?_, ?_⟩ <;>
    simp only [inj_card_abs_le_lem, polynomial_rings_eq_lem_1084, polynomial_rings_eq_lem_2786, Fin.cons_zero,
      Fin.tail_cons]

theorem polynomial_rings_eq_lem_4966 (p : ℕ) (b : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    wittSubspaceDef_368 p m b = MatrixLinearNs108 p (Fin.tail (polynomialRingsDef_808 b 0)) + MatrixLinearNs108 p (Fin.tail (polynomialRingsDef_808 b 1)) := by
  rw [wittSubspaceDef_368, witt_subspace_eq_of_sum_lem_14, Fin.sum_univ_two, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [MatrixLinearNs108, Fin.tail, artinGaloisDef_50, mul_comm]

theorem polynomial_rings_eq_lem_7022 (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    wittSubspaceDef_368 p m (polynomialRingsDef_816 c α c' α') = MatrixLinearNs108 p α + MatrixLinearNs108 p α' := by
  rw [polynomial_rings_eq_lem_4966, polynomial_rings_eq_lem_1084, polynomial_rings_eq_lem_2786, Fin.tail_cons,
    Fin.tail_cons]

theorem convex_measure_eq_lem_3452 (p : ℕ) (hp : p ≠ 0) (ω : Fin 2 → ℝ) (b : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    deg_ne_lem p ω b = (ω 0 * absDef_436 p b 0 + ω 1 * absDef_436 p b 1) / (p : ℝ) ^ m := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rw [deg_ne_lem, witt_subspace_eq_of_sum_lem_14, polynomial_rings_prop_of_sum_lem_8, polynomial_rings_prop_of_sum_lem_8, Fin.sum_univ_two]
  simp only [val_iff_lem_160, primeDef_54, artinGaloisDef_50, nsmul_eq_mul]
  push_cast
  rw [add_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> field_simp <;> ring

theorem polynomial_rings_lt_lem_248 {PolynomialRingsNs1632 tensorLiouvilleDef_126 c s u e0 : ℕ} (hcs : c = PolynomialRingsNs1632 + tensorLiouvilleDef_126 + s)
    (h : (e0 + 2 + 1) * c < (e0 + 2 - 1) * PolynomialRingsNs1632 + (c + u)) : PolynomialRingsNs1632 + (e0 + 2) * (tensorLiouvilleDef_126 + s) < u := by
  subst hcs
  simp only [Nat.add_succ_sub_one] at h
  nlinarith

section Linear
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem coeff_eq_lem_726 (a : CombinatoricsGraphNs4 dep) (t : K) : monomial a t = t • monomial a 1 := by
  rw [smul_monomial, smul_eq_mul, mul_one]

theorem coeff_eq_lem_954 {A : Type*} (f : CoreArithmeticNs16 K dep →ₗ[K] CoreArithmeticNs16 K dep) (u : A →₀ K) (g : A → CombinatoricsGraphNs4 dep)
    (b : CombinatoricsGraphNs4 dep) :
    (f (u.sum fun a t => monomial (g a) t)).coeff b =
      u.sum fun a t => t * (f (monomial (g a) 1)).coeff b := by
  simp only [Finsupp.sum, map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coeff_eq_lem_726, map_smul, coeff_smul, smul_eq_mul]

theorem supp_exists_of_mvpoly_poly_lem_12 (f : CoreArithmeticNs16 K dep →ₗ[K] CoreArithmeticNs16 K dep) (Q : CoreArithmeticNs16 K dep) {b : CombinatoricsGraphNs4 dep}
    (hb : b ∈ (f Q).support) : ∃ a ∈ Q.support, b ∈ (f (monomial a 1)).support := by
  rw [mem_support_iff, Q.as_sum, map_sum, coeff_sum] at hb
  obtain ⟨a, ha, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [coeff_eq_lem_726, map_smul, coeff_smul, smul_eq_mul] at coeff_ne_zero_of_val_lem
  exact ⟨a, ha, mem_support_iff.2 (right_ne_zero_of_mul coeff_ne_zero_of_val_lem)⟩

end Linear

private def wittSubspaceDef_666 (p N : ℕ) (x : ℕ × (Fin m → ℕ) × (Fin m → ℕ)) : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1)) :=
  polynomialRingsDef_816 x.1 x.2.1 (N * p ^ m - x.1 - IsAbsPropPred p x.2.1 - IsAbsPropPred p x.2.2) x.2.2

private def wittSubspaceDef_408 (p D i N : ℕ) (x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ)) :
    CombinatoricsGraphNs4 (primeDef_54 2 (m + 1)) :=
  polynomialRingsDef_816 (D * p ^ m + i * p ^ m + x.1.2) x.2.1
    (N * p ^ m - (D * p ^ m + i * p ^ m + x.1.2) - IsAbsPropPred p x.2.2) x.2.2

private def artinGaloisDef_40 (p m D i : ℕ) {q : ℕ} (c : Fin q × (AbelianHeightsNs112 p m D i ⊕ ArtinGaloisNs2818 p m D i)) : ℕ :=
  Sum.elim (fun x => MatrixLinearNs108 p x.1.2.1 + MatrixLinearNs108 p x.1.2.2) (fun x => MatrixLinearNs108 p x.1.2.1 + MatrixLinearNs108 p x.1.2.2)
    c.2

private def wittMatrixDef (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m D i N : ℕ) {q : ℕ}
    (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K))
    (c : Fin q × (AbelianHeightsNs112 p m D i ⊕ ArtinGaloisNs2818 p m D i)) (a : MatrixLinearStruct354 p m N) : K :=
  Sum.elim
    (fun x => (wittMatrixDef_20 p K m (B' c.1) (monomial (wittSubspaceDef_666 p N a.1) 1)).coeff (wittSubspaceDef_666 p N x.1))
    (fun x => (artin_galois_eq_lem_7100 p K m (x.1.1.1 + 2) (wittMatrixDef_20 p K m (B' c.1)
      (monomial (wittSubspaceDef_666 p N a.1) 1))).coeff (wittSubspaceDef_408 p D i N x.1)) c.2

private theorem witt_subspace_prop_of_sum_lem_6 (h_card_hyp_132 : IsSumLePred48) {p m q D i N : ℕ} {T : ℝ} (hp : 2 ≤ p)
    (hq : 2 ≤ q) (hT : 0 < T) (hm : 1 ≤ m) (hi : 1 ≤ i) (h_card_lt_hyp : ConvexMeasureNs326 q m D i N T) :
    ∑' c : Fin q × (AbelianHeightsNs112 p m D i ⊕ ArtinGaloisNs2818 p m D i), artin_galois_eq_lem_56 p m T ^ artinGaloisDef_40 p m D i c <
      ∑' a : MatrixLinearStruct354 p m N, artin_galois_eq_lem_56 p m T ^ (MatrixLinearNs108 p a.1.2.1 + MatrixLinearNs108 p a.1.2.2) := by
  refine lt_of_eq_of_lt ?_ (h_card_hyp_132 q p m D i N T hq hp hT hm hi h_card_lt_hyp)
  rw [ENNReal.tsum_prod', tsum_congr fun _ => Summable.tsum_sum ENNReal.summable ENNReal.summable]
  simp only [artinGaloisDef_40, Sum.elim_inl, Sum.elim_inr, tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private theorem witt_subspace_le_of_witt_matrix_lem_2 (hframe : IsWittMatrixPrimeLePred) (h_step_hyp_260 : IsPrimeSuppLePred) {p : ℕ}
    [Fact p.Prime] {K : Type} [Field K] [CharP K p] {D i N q : ℕ}
    (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K))
    (c : Fin q × (AbelianHeightsNs112 p m D i ⊕ ArtinGaloisNs2818 p m D i)) (a : MatrixLinearStruct354 p m N)
    (h : wittMatrixDef p K m D i N B' c a ≠ 0) :
    artinGaloisDef_40 p m D i c ≤ MatrixLinearNs108 p a.1.2.1 + MatrixLinearNs108 p a.1.2.2 := by
  obtain ⟨v, x | x⟩ := c
  · have hx := (hframe p K m (B' v) _ _ (mem_support_iff.2 h)).2
    simpa only [artinGaloisDef_40, Sum.elim_inl, wittSubspaceDef_666, polynomial_rings_eq_lem_7022] using hx
  · obtain ⟨b, hb, hx⟩ :=
      supp_exists_of_mvpoly_poly_lem_12 (artin_galois_eq_lem_7100 p K m (x.1.1.1 + 2)).toLinearMap _ (mem_support_iff.2 h)
    have hx' := ((h_step_hyp_260 p K m (x.1.1.1 + 2) b).1 _ hx).2.2.trans (hframe p K m (B' v) _ b hb).2
    simpa only [artinGaloisDef_40, Sum.elim_inr, wittSubspaceDef_666, wittSubspaceDef_408, polynomial_rings_eq_lem_7022] using hx'

section Poly
variable {K : Type} [Field K] {p N : ℕ}

private def mvpolyPolyCoeffDef_48 (p N : ℕ) (u : MatrixLinearStruct354 p m N →₀ K) : CoreArithmeticNs16 K (primeDef_54 2 (m + 1)) :=
  u.sum fun a t => monomial (wittSubspaceDef_666 p N a.1) t

private theorem witt_subspace_eq_of_inj_lem_16 :
    Function.Injective fun a : MatrixLinearStruct354 p m N => wittSubspaceDef_666 p N a.1 := by
  intro a a' h
  have h0 := congrArg (fun b => polynomialRingsDef_808 b 0) h
  have h1 := congrArg (fun b => polynomialRingsDef_808 b 1) h
  simp only [wittSubspaceDef_666, polynomial_rings_eq_lem_1084, polynomial_rings_eq_lem_2786, Fin.cons_inj]
    at h0 h1
  exact Subtype.ext (Prod.ext h0.1 (Prod.ext h0.2 h1.2))

private theorem coeff_eq_lem_24 (u : MatrixLinearStruct354 p m N →₀ K) (a : MatrixLinearStruct354 p m N) :
    (mvpolyPolyCoeffDef_48 p N u).coeff (wittSubspaceDef_666 p N a.1) = u a := by
  rw [mvpolyPolyCoeffDef_48, Finsupp.sum, coeff_sum, Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · exact fun a' _ coeff_ne_zero_of_val_lem => by simp [coeff_monomial, witt_subspace_eq_of_inj_lem_16.ne coeff_ne_zero_of_val_lem]
  · exact fun ha => by simp [Finsupp.notMem_support_iff.1 ha]

private theorem witt_subspace_exists_lem_118 {u : MatrixLinearStruct354 p m N →₀ K} (hu : u ≠ 0) : mvpolyPolyCoeffDef_48 p N u ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, u a ≠ 0 := by simpa using DFunLike.ne_iff.1 hu
  intro h
  exact ha (by simpa [h] using (coeff_eq_lem_24 u a).symm)

private theorem witt_subspace_eq_of_supp_lem_26 {u : MatrixLinearStruct354 p m N →₀ K} {b : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))}
    (hb : b ∈ (mvpolyPolyCoeffDef_48 p N u).support) : absDef_436 p b 0 + absDef_436 p b 1 = N * p ^ m := by
  rw [mem_support_iff, mvpolyPolyCoeffDef_48, Finsupp.sum, coeff_sum] at hb
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  obtain rfl : wittSubspaceDef_666 p N a.1 = b := by
    by_contra coeff_ne_zero_of_val_lem
    exact ha (by simp [coeff_monomial, coeff_ne_zero_of_val_lem])
  obtain ⟨h0, h1⟩ := polynomial_rings_eq_lem_6658 p a.1.1 a.1.2.1
    (N * p ^ m - a.1.1 - IsAbsPropPred p a.1.2.1 - IsAbsPropPred p a.1.2.2) a.1.2.2
  rw [wittSubspaceDef_666, h0, h1]
  have := a.2
  omega

end Poly

section Bounds
variable {K : Type} [Field K] {p D i N : ℕ} {Q : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))}

private theorem witt_subspace_mem_of_prime_supp_lem [Fact p.Prime]
    (hiso : ∀ b ∈ Q.support, absDef_436 p b 0 + absDef_436 p b 1 = N * p ^ m) : Q ∈ submoduleAbsDef_16 p _ K 1 N := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine supp_iff_lem_32.2 fun b hb => ?_
  have h : (absDef_436 p b 0 : ℝ) + absDef_436 p b 1 = N * (p : ℝ) ^ m := by exact_mod_cast hiso b hb
  have hp' : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  rw [convex_measure_eq_lem_3452 p hp, Pi.one_apply, Pi.one_apply, one_mul, one_mul, h, mul_div_cancel_right₀ _ hp']

private theorem supp_le_of_coeff_lem_2 (hiso : ∀ b ∈ Q.support, absDef_436 p b 0 + absDef_436 p b 1 = N * p ^ m)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x : AbelianHeightsNs112 p m D i, Q.coeff (wittSubspaceDef_666 p N x.1) = 0) :
    ∀ b ∈ Q.support, (D + i) * p ^ m ≤ absDef_436 p b 0 := by
  intro b hb
  by_contra hlt
  push Not at hlt
  have hbt := hiso b hb
  rw [inj_card_abs_le_lem] at hlt
  have h0 := polynomial_rings_le_of_mvpoly_poly_lem_152 ⟨(polynomialRingsDef_808 b 0 0, Fin.tail (polynomialRingsDef_808 b 0), Fin.tail (polynomialRingsDef_808 b 1)), hlt⟩
  have hc' : N * p ^ m - polynomialRingsDef_808 b 0 0 - IsAbsPropPred p (Fin.tail (polynomialRingsDef_808 b 0)) -
      IsAbsPropPred p (Fin.tail (polynomialRingsDef_808 b 1)) = polynomialRingsDef_808 b 1 0 := by
    rw [inj_card_abs_le_lem, inj_card_abs_le_lem] at hbt
    omega
  rw [wittSubspaceDef_666, polynomial_rings_eq_lem_7294 b rfl hc'] at h0
  exact (mem_support_iff.1 hb) h0

private theorem witt_subspace_mem_of_prime_supp_lem_2 [Fact p.Prime]
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ b ∈ Q.support, (D + i) * p ^ m ≤ absDef_436 p b 0) : Q ∈ IsSubmoduleAbsLePred4 p _ K (wittSubspaceDef_564 {0}) (D + i) := by
  have hp : p.Prime := Fact.out
  refine supp_iff_lem_72.2 fun b hb => ?_
  rw [convex_measure_eq_lem_3452 p hp.ne_zero, le_div_iff₀ (pow_pos (Nat.cast_pos.2 hp.pos) m)]
  simp only [wittSubspaceDef_564, Fin.isValue, Finset.mem_singleton, ↓reduceIte, one_mul, one_ne_zero, zero_mul,
    add_zero]
  exact_mod_cast polynomial_rings_le_of_mvpoly_poly_lem_152 b hb

private theorem witt_subspace_prop_of_prime_supp_lem (h_step_hyp_260 : IsPrimeSuppLePred) [Fact p.Prime] [CharP K p]
    (hiso : ∀ b ∈ Q.support, absDef_436 p b 0 + absDef_436 p b 1 = N * p ^ m)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ b ∈ Q.support, (D + i) * p ^ m ≤ absDef_436 p b 0)
    (h_step_hyp_59630 : ∀ x : ArtinGaloisNs2818 p m D i, (artin_galois_eq_lem_7100 p K m (x.1.1.1 + 2) Q).coeff (wittSubspaceDef_408 p D i N x.1) = 0)
    {e : ℕ} (he : 1 ≤ e) : IsSuppLePred p K m e ((e - 1) * (D * p ^ m)) Q := by
  intro b hb
  obtain ⟨a, ha, hb'⟩ := supp_exists_of_mvpoly_poly_lem_12 (artin_galois_eq_lem_7100 p K m e).toLinearMap _ hb
  obtain ⟨hc, h1, -⟩ := (h_step_hyp_260 p K m e a).1 b hb'
  rcases Nat.lt_or_ge e 2 with matrix_linear_eq_lem_6442 | matrix_linear_eq_lem_6442
  · obtain rfl : e = 1 := by omega
    simpa using (h_step_hyp_260 p K m 1 a).2 b hb'
  · obtain ⟨e0, rfl⟩ : ∃ e0, e = e0 + 2 := ⟨e - 2, by omega⟩
    have hlo : D * p ^ m + i * p ^ m ≤ absDef_436 p a 0 := by
      rw [← add_mul]
      exact polynomial_rings_le_of_mvpoly_poly_lem_152 a ha
    have hia := hiso a ha
    rw [← polynomial_rings_eq_lem_4322] at hc ⊢
    obtain ⟨s, hs⟩ : ∃ s, polynomialRingsDef_808 b 0 0 = D * p ^ m + i * p ^ m + s :=
      ⟨absDef_436 p a 0 - (D * p ^ m + i * p ^ m), by rw [hc]; omega⟩
    by_contra hlt
    push Not at hlt
    rw [inj_card_abs_le_lem p b 0] at hlt
    have h0 := h_step_hyp_59630 ⟨((e0, s), Fin.tail (polynomialRingsDef_808 b 0), Fin.tail (polynomialRingsDef_808 b 1)), polynomial_rings_lt_lem_248 hs hlt⟩
    have hb1 := inj_card_abs_le_lem p b 1
    have hc' : N * p ^ m - (D * p ^ m + i * p ^ m + s) - IsAbsPropPred p (Fin.tail (polynomialRingsDef_808 b 1)) =
        polynomialRingsDef_808 b 1 0 := by
      omega
    rw [wittSubspaceDef_408, polynomial_rings_eq_lem_7294 b hs.symm hc'] at h0
    exact (mem_support_iff.1 hb) h0

end Bounds

end PolynomialRingsLinearNs2

open PolynomialRingsLinearNs2

theorem prime_eq_lem_42 : IsWittSubspaceEqPred670 := by
  intro h_card_hyp_132 hframe h_step_hyp_260 p _ K _ _ m q D i N T B' hq hT hm hi h_card_lt_hyp
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu0, hu⟩ := WittJetPolynomials.sum_ne_zero_of_mvpoly_poly_lem_10 (k := K)
    (fun a : MatrixLinearStruct354 p m N => MatrixLinearNs108 p a.1.2.1 + MatrixLinearNs108 p a.1.2.2) (artinGaloisDef_40 p m D i)
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)) (core_arithmetic_lt_lem_280 hp.two_le hT)
    (witt_subspace_prop_of_sum_lem_6 h_card_hyp_132 hp.two_le hq hT hm hi h_card_lt_hyp) (wittMatrixDef p K m D i N B')
    (witt_subspace_le_of_witt_matrix_lem_2 hframe h_step_hyp_260 B')
  have hiso : ∀ v, ∀ b ∈ (wittMatrixDef_20 p K m (B' v) (mvpolyPolyCoeffDef_48 p N u)).support,
      absDef_436 p b 0 + absDef_436 p b 1 = N * p ^ m := by
    intro v b hb
    obtain ⟨a, ha, hb⟩ := supp_exists_of_mvpoly_poly_lem_12 (wittMatrixDef_20 p K m (B' v)).toLinearMap _ hb
    rw [(hframe p K m (B' v) a b hb).1]
    exact witt_subspace_eq_of_supp_lem_26 ha
  have polynomial_rings_le_of_mvpoly_poly_lem_152 v := supp_le_of_coeff_lem_2 (hiso v) fun x =>
    (coeff_eq_lem_954 (wittMatrixDef_20 p K m (B' v)).toLinearMap u _ _).trans (hu (v, .inl x))
  refine ⟨mvpolyPolyCoeffDef_48 p N u, witt_subspace_exists_lem_118 hu0,
    witt_subspace_mem_of_prime_supp_lem fun b => witt_subspace_eq_of_supp_lem_26,
    fun v => ⟨witt_subspace_mem_of_prime_supp_lem_2 (polynomial_rings_le_of_mvpoly_poly_lem_152 v), fun e he => ?_⟩⟩
  refine witt_subspace_prop_of_prime_supp_lem h_step_hyp_260 (hiso v) (polynomial_rings_le_of_mvpoly_poly_lem_152 v) (fun x => ?_) he
  exact (coeff_eq_lem_954 ((artin_galois_eq_lem_7100 p K m (x.1.1.1 + 2)).comp (wittMatrixDef_20 p K m (B' v))).toLinearMap u _
    _).trans (hu (v, .inr x))

end Arithmetic2.WittSubspaceNs392
