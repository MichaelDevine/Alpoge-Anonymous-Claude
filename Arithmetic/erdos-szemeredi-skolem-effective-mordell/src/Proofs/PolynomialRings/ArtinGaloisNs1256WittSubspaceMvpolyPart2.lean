module
public import Proofs.MatrixLinear.ArtinGaloisNs1256MatrixLinear1596
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256
open MvPolynomial Arithmetic2.V.EffectiveForm Fintype
open scoped Nat Matrix

section ConvexMeasureNs2232
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

private theorem mvpoly_poly_le_lem_90 : Bounded2 g (0 : MvPolynomial σ ℤ) := by
  obtain ⟨-, h, -⟩ := combinatorics_graph_eq_lem_6106 σ σ g g 0 0
  exact h

private theorem mvpoly_poly_inj_le_lem_8 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, h, -⟩ := combinatorics_graph_eq_lem_6106 σ σ 0 0 0 0
  exact h i

private theorem mvpoly_poly_tot_deg_le_lem_60 (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded2 g (C m : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, -, h, -⟩ := combinatorics_graph_eq_lem_6106 σ σ g g 0 0
  exact h m hm

private theorem mvpoly_poly_tot_deg_eq_lem_20 (hP : Bounded2 g P) : Bounded2 g (-P) := by
  obtain ⟨-, -, -, -, h, -⟩ := combinatorics_graph_eq_lem_6106 σ σ g g P P
  exact h hP

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := combinatorics_graph_eq_lem_6106 σ σ g g' P Q
  exact h hP hQ

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 (hP : Bounded2 g P) (k : ℕ) : Bounded2 (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := combinatorics_graph_eq_lem_6106 σ σ g g P P
  exact h hP k

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_82 {τ : Type} (hP : Bounded2 g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, Bounded2 g' (f i)) : Bounded2 (g + g * g') (aeval f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := combinatorics_graph_eq_lem_6106 σ τ g g' P 0
  exact h hP f hf

private theorem card_sum_mem_of_mvpoly_poly_lem_10 {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) : Bounded2 (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := combinatorics_graph_eq_lem_6106 σ τ g g 0 0
  exact (h s f hf).1

private theorem prod_mem_of_mvpoly_poly_lem_12 {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) : Bounded2 (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := combinatorics_graph_eq_lem_6106 σ τ g g 0 0
  exact (h s f hf).2

private theorem mvpoly_poly_prop_lem_102 (R : MvPolynomial (Option σ) ℤ) (hR : Bounded2 g R) :
    PolynomialRingsNs1488 g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := combinatorics_graph_eq_lem_6106 σ σ g g 0 0
  exact h R hR

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_44 (R : MvPolynomial (Option σ) ℤ)
    (hR : PolynomialRingsNs1488 g (optionEquivLeft ℤ σ R)) : Bounded2 (2 * g + 1) R := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := combinatorics_graph_eq_lem_6106 σ σ g g 0 0
  exact h R hR

private theorem mvpoly_poly_coeff_le_lem_94 (hP : Bounded2 g P) : PolynomialRingsNs1488 g (Polynomial.C P) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [hP, mvpoly_poly_le_lem_90]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_222 {p : Polynomial (MvPolynomial σ ℤ)} (hp : PolynomialRingsNs1488 g p) :
    Bounded2 (2 * g + 1) ((optionEquivLeft ℤ σ).symm p) :=
  combinatorics_graph_prop_of_mvpoly_poly_lem_44 _ (by rwa [AlgEquiv.apply_symm_apply])

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_768 {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : Bounded2 g ((optionEquivLeft ℤ σ).symm p)) : PolynomialRingsNs1488 g p := by
  simpa using mvpoly_poly_prop_lem_102 _ hp

private theorem mvpoly_poly_prop_lem_132 {n : ℕ} (hn : n ≤ g) (i : σ) :
    Bounded2 (g + 1) (n • (X i : MvPolynomial σ ℤ)) := by
  rw [nsmul_eq_mul, ← map_natCast (C : ℤ →+* MvPolynomial σ ℤ)]
  refine polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_tot_deg_le_lem_60 _ ?_) (mvpoly_poly_inj_le_lem_8 i)
  simpa using hn.trans Nat.lt_two_pow_self.le

end ConvexMeasureNs2232

namespace ArtinGaloisNs80
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : ArtinGaloisNs80 g w)

def mvpolyPolyDef_762 (l : ι) : MvPolynomial ι ℤ :=
  (M.eqn l).eval₂ (aeval M.base).toRingHom (M.lead • (X l : MvPolynomial ι ℤ))

theorem mvpoly_poly_nat_deg_lt_lem_4 (l : ι) : M.mvpolyPolyDef_762 l ∈ primePrimeDef w := M.mvpoly_poly_mem_fld l

theorem nat_deg_lt_of_mvpoly_poly_lem (l : ι) (p : Polynomial (MvPolynomial (Fin M.dim) ℤ)) :
    (p %ₘ M.eqn l).natDegree < g + 1 :=
  Nat.lt_succ_of_le ((Polynomial.natDegree_modByMonic_le p (M.prop_fld_388 l)).trans (M.size.2.2.2.2.1 l).1.1)

theorem mvpoly_poly_ideal_mem_lem_56 (l : ι) (j : ℕ) :
    (M.lead • (X l : MvPolynomial ι ℤ)) ^ j - ((Polynomial.X ^ j) %ₘ M.eqn l).eval₂ (aeval M.base).toRingHom
      (M.lead • (X l : MvPolynomial ι ℤ)) ∈ Ideal.span (Set.range M.mvpolyPolyDef_762) := by
  have h := congrArg (Polynomial.eval₂ (aeval M.base).toRingHom (M.lead • (X l : MvPolynomial ι ℤ)))
    (Polynomial.modByMonic_add_div (Polynomial.X ^ j) (M.eqn l))
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h
  rw [← h, add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩)

variable [Fintype ι] [DecidableEq ι]

def sum_exists_lem_8 (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) : MvPolynomial ι ℤ :=
  ∑ β, aeval M.base (a β) * ∏ l, (M.lead • (X l : MvPolynomial ι ℤ)) ^ (β l : ℕ)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1228 (r r' : MvPolynomial (Fin M.dim) ℤ) (a a' : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.sum_exists_lem_8 (fun β => r * a β + r' * a' β) = aeval M.base r * M.sum_exists_lem_8 a + aeval M.base r' * M.sum_exists_lem_8 a' := by
  simp only [sum_exists_lem_8, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem sum_eq_of_mvpoly_poly_lem_110 {m : ℕ} (c : (ι → Fin (g + 1)) → Fin m → MvPolynomial (Fin M.dim) ℤ)
    (z : Fin m → MvPolynomial (Fin M.dim) ℤ) :
    M.sum_exists_lem_8 (fun β => ∑ j, c β j * z j) = ∑ j, aeval M.base (z j) * M.sum_exists_lem_8 (fun β => c β j) := by
  simp only [sum_exists_lem_8, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
  ring

def mvpolyPolyCoeffDef_52 (u : ι →₀ ℕ) (β : ι → Fin (g + 1)) : MvPolynomial (Fin M.dim) ℤ :=
  ∏ l, ((Polynomial.X ^ u l) %ₘ M.eqn l).coeff (β l)

theorem mvpoly_poly_prod_eq_lem_26 (u : ι →₀ ℕ) :
    ∏ l, ((Polynomial.X ^ u l) %ₘ M.eqn l).eval₂ (aeval M.base).toRingHom (M.lead • (X l : MvPolynomial ι ℤ)) =
      M.sum_exists_lem_8 (M.mvpolyPolyCoeffDef_52 u) := by
  have h : ∀ l, ((Polynomial.X ^ u l) %ₘ M.eqn l).eval₂ (aeval M.base).toRingHom
      (M.lead • (X l : MvPolynomial ι ℤ)) = ∑ i : Fin (g + 1), aeval M.base (((Polynomial.X ^ u l) %ₘ M.eqn l).coeff i) *
        (M.lead • (X l : MvPolynomial ι ℤ)) ^ (i : ℕ) := fun l => by
    rw [Polynomial.eval₂_eq_sum_range' _ (M.nat_deg_lt_of_mvpoly_poly_lem l _)]
    exact (Fin.sum_univ_eq_sum_range (fun i => aeval M.base (((Polynomial.X ^ u l) %ₘ M.eqn l).coeff i) *
      (M.lead • (X l : MvPolynomial ι ℤ)) ^ i) (g + 1)).symm
  simp_rw [h]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_mul_distrib, mvpolyPolyCoeffDef_52, map_prod]

theorem mvpoly_poly_ideal_mem_lem_44 (u : ι →₀ ℕ) (c : ℤ) :
    (M.lead : MvPolynomial ι ℤ) ^ (∑ l, u l) * monomial u c - M.sum_exists_lem_8 (fun β => C c * M.mvpolyPolyCoeffDef_52 u β) ∈
      Ideal.span (Set.range M.mvpolyPolyDef_762) := by
  have h1 : (M.lead : MvPolynomial ι ℤ) ^ (∑ l, u l) * monomial u c =
      C c * ∏ l, (M.lead • (X l : MvPolynomial ι ℤ)) ^ u l := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [nsmul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  have h2 : M.sum_exists_lem_8 (fun β => C c * M.mvpolyPolyCoeffDef_52 u β) = C c * M.sum_exists_lem_8 (M.mvpolyPolyCoeffDef_52 u) := by
    simp only [sum_exists_lem_8, map_mul, aeval_C, algebraMap_eq, Finset.mul_sum, mul_assoc]
  have h3 : ∏ l, (M.lead • (X l : MvPolynomial ι ℤ)) ^ u l - M.sum_exists_lem_8 (M.mvpolyPolyCoeffDef_52 u) ∈
      Ideal.span (Set.range M.mvpolyPolyDef_762) := by
    rw [← M.mvpoly_poly_prod_eq_lem_26, ← Ideal.Quotient.eq, map_prod, map_prod]
    exact Finset.prod_congr rfl fun l _ => Ideal.Quotient.eq.mpr (M.mvpoly_poly_ideal_mem_lem_56 l (u l))
  rw [h1, h2, ← mul_sub]
  exact Ideal.mul_mem_left _ _ h3

theorem mvpoly_poly_ideal_exists_lem_4 (F : MvPolynomial ι ℤ) : ∃ (k : ℕ) (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ),
    (M.lead : MvPolynomial ι ℤ) ^ k * F - M.sum_exists_lem_8 a ∈ Ideal.span (Set.range M.mvpolyPolyDef_762) := by
  induction F using MvPolynomial.induction_on' with
  | monomial u c => exact ⟨_, _, M.mvpoly_poly_ideal_mem_lem_44 u c⟩
  | add p q hp hq =>
    obtain ⟨k, a, ha⟩ := hp
    obtain ⟨k', a', ha'⟩ := hq
    refine ⟨k + k', fun β => ((M.lead ^ k' : ℕ) : MvPolynomial (Fin M.dim) ℤ) * a β +
      ((M.lead ^ k : ℕ) : MvPolynomial (Fin M.dim) ℤ) * a' β, ?_⟩
    rw [M.polynomial_rings_eq_of_mvpoly_poly_lem_1228, map_natCast, map_natCast]
    have : (M.lead : MvPolynomial ι ℤ) ^ (k + k') * (p + q) - (((M.lead ^ k' : ℕ) : MvPolynomial ι ℤ) * M.sum_exists_lem_8 a +
        ((M.lead ^ k : ℕ) : MvPolynomial ι ℤ) * M.sum_exists_lem_8 a') =
        (M.lead : MvPolynomial ι ℤ) ^ k' * ((M.lead : MvPolynomial ι ℤ) ^ k * p - M.sum_exists_lem_8 a) +
          (M.lead : MvPolynomial ι ℤ) ^ k * ((M.lead : MvPolynomial ι ℤ) ^ k' * q - M.sum_exists_lem_8 a') := by
      push_cast
      ring
    rw [this]
    exact add_mem (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ ha')

end ArtinGaloisNs80

private theorem sum_le_lem_1486 {ι : Type} [Fintype ι] {g : ℕ} (β : ι → Fin (g + 1)) : ∑ l, (β l : ℕ) ≤ card ι * g := by
  have := Finset.sum_le_card_nsmul Finset.univ (fun l => (β l : ℕ)) g fun l _ => Nat.lt_succ_iff.mp (β l).2
  simpa using this

namespace ArtinGaloisNs80
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : ArtinGaloisNs80 g w)

abbrev mvpolyPolyDef_1016 : Fin M.dim → K := fun k => aeval w (M.base k)

theorem artin_galois_eq_of_mvpoly_poly_lem_140 (p : MvPolynomial (Fin M.dim) ℤ) : aeval w (aeval M.base p) = aeval M.mvpolyPolyDef_1016 p := by
  rw [← AlgHom.comp_apply, comp_aeval]

def mvpolyPolyDef_110 : Polynomial (MvPolynomial (Fin M.dim) ℤ) →+* K :=
  (aeval w).toRingHom.comp (Polynomial.eval₂RingHom (aeval M.base).toRingHom M.prim)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1068 (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) :
    M.mvpolyPolyDef_110 q = aeval w (q.eval₂ (aeval M.base).toRingHom M.prim) := rfl

theorem poly_eq_of_mvpoly_lem_168 (p : MvPolynomial (Fin M.dim) ℤ) : M.mvpolyPolyDef_110 (Polynomial.C p) = aeval M.mvpolyPolyDef_1016 p := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1068, Polynomial.eval₂_C]
  exact M.artin_galois_eq_of_mvpoly_poly_lem_140 p

theorem polynomial_rings_eq_lem_6614 (l : ι) : M.mvpolyPolyDef_110 (M.num l) = aeval M.mvpolyPolyDef_1016 M.den * w l := by
  have h := M.den_mul l
  rw [RingHom.mem_ker, map_sub, map_mul, aeval_X, sub_eq_zero] at h
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1068, ← h]
  exact congrArg (· * w l) (M.artin_galois_eq_of_mvpoly_poly_lem_140 M.den)

theorem polynomial_rings_ne_zero_lem_358 : aeval M.mvpolyPolyDef_1016 M.den ≠ 0 := by
  intro h
  apply M.den_ne_zero
  have h0 : map (algebraMap ℤ ℚ) M.den = map (algebraMap ℤ ℚ) 0 :=
    M.indep (by rw [aeval_map_algebraMap, map_zero, map_zero]; exact h)
  exact map_injective _ (algebraMap ℤ ℚ).injective_int h0

variable [Fintype ι] [DecidableEq ι]

def IsMvpolyPolySuppNeZeroPred (β : ι → Fin (g + 1)) : Polynomial (MvPolynomial (Fin M.dim) ℤ) :=
  Polynomial.C M.den ^ (card ι * g - ∑ l, (β l : ℕ)) *
    ∏ l, (Polynomial.C (C (M.lead : ℤ)) * M.num l) ^ (β l : ℕ)

def mvpolyPolySumDef_24 (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) : Polynomial (MvPolynomial (Fin M.dim) ℤ) :=
  ∑ β, Polynomial.C (a β) * M.IsMvpolyPolySuppNeZeroPred β

theorem polynomial_rings_eq_of_mvpoly_poly_lem_248 (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.mvpolyPolyDef_110 (M.mvpolyPolySumDef_24 a) = aeval M.mvpolyPolyDef_1016 M.den ^ (card ι * g) * aeval w (M.sum_exists_lem_8 a) := by
  simp only [mvpolyPolySumDef_24, sum_exists_lem_8, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [IsMvpolyPolySuppNeZeroPred, map_mul, map_pow, map_prod, poly_eq_of_mvpoly_lem_168, polynomial_rings_eq_lem_6614, nsmul_eq_mul, map_natCast,
    aeval_X, M.artin_galois_eq_of_mvpoly_poly_lem_140]
  have hs := sum_le_lem_1486 β
  set δ := aeval M.mvpolyPolyDef_1016 M.den
  have h1 : ∏ l, ((M.lead : K) * (δ * w l)) ^ (β l : ℕ) =
      δ ^ (∑ l, (β l : ℕ)) * ∏ l, ((M.lead : K) * w l) ^ (β l : ℕ) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← mul_pow]
    ring
  rw [h1, ← pow_sub_mul_pow δ hs]
  ring

theorem polynomial_rings_iff_of_mvpoly_poly_lem_38 (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.sum_exists_lem_8 a ∈ primePrimeDef w ↔ M.minimal ∣ M.mvpolyPolySumDef_24 a := by
  rw [← M.mvpoly_poly_fld_12, RingHom.mem_ker, RingHom.mem_ker]
  change _ ↔ M.mvpolyPolyDef_110 (M.mvpolyPolySumDef_24 a) = 0
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_248, mul_eq_zero, or_iff_right (pow_ne_zero _ M.polynomial_rings_ne_zero_lem_358)]

end ArtinGaloisNs80

def polynomialRingsDef_414 (g c : ℕ) : ℕ := c * g * g + 1

def IsNatDegLePred28 (g c : ℕ) : ℕ := c * g * g + g + 1

namespace ArtinGaloisNs80
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : ArtinGaloisNs80 g w) [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem poly_nat_deg_le_lem_2 (β : ι → Fin (g + 1)) : (M.IsMvpolyPolySuppNeZeroPred β).natDegree ≤ card ι * g * g := by
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [← Polynomial.C_pow, Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have h1 : ∀ l, ((Polynomial.C (C (M.lead : ℤ)) * M.num l) ^ (β l : ℕ)).natDegree ≤ (β l : ℕ) * g := by
    intro l
    have h2 := Polynomial.natDegree_C_mul_le (C (M.lead : ℤ)) (M.num l)
    have h3 := (M.size.2.2.2.2.1 l).2.1
    have h4 := Polynomial.natDegree_pow_le (p := Polynomial.C (C (M.lead : ℤ)) * M.num l) (n := (β l : ℕ))
    exact h4.trans (Nat.mul_le_mul_left _ (h2.trans h3))
  have h5 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => h1 l
  rw [← Finset.sum_mul] at h5
  exact h5.trans (Nat.mul_le_mul_right _ (sum_le_lem_1486 β))

def mvpolyPolyMvpolyDef_140 (x : (ι → Fin (g + 1)) ⊕ Fin (polynomialRingsDef_414 g (card ι)) → MvPolynomial (Fin M.dim) ℤ) :
    Polynomial (MvPolynomial (Fin M.dim) ℤ) :=
  ∑ β, Polynomial.C (x (.inl β)) * M.IsMvpolyPolySuppNeZeroPred β -
    ∑ j, Polynomial.C (x (.inr j)) * (M.minimal * Polynomial.X ^ (j : ℕ))

theorem nat_deg_lt_of_mvpoly_poly_lem_2 (x : (ι → Fin (g + 1)) ⊕ Fin (polynomialRingsDef_414 g (card ι)) → MvPolynomial (Fin M.dim) ℤ) :
    (M.mvpolyPolyMvpolyDef_140 x).natDegree < IsNatDegLePred28 g (card ι) := by
  have artin_galois_exists_of_submodule_matrix_lem := (M.size.2.2.2.2.2.1).1
  refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ fun β _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans (M.poly_nat_deg_le_lem_2 β)) ?_
    unfold IsNatDegLePred28
    omega
  · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := card ι * g * g + g) fun j _ => ?_) ?_
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_mul_le).trans ?_)
      have hj := j.2
      unfold polynomialRingsDef_414 at hj
      have := Polynomial.natDegree_X_pow_le (R := MvPolynomial (Fin M.dim) ℤ) (j : ℕ)
      omega
    · unfold IsNatDegLePred28
      omega

def mvpolyPolyDef_368 : Matrix (Fin (IsNatDegLePred28 g (card ι))) ((ι → Fin (g + 1)) ⊕ Fin (polynomialRingsDef_414 g (card ι)))
    (MvPolynomial (Fin M.dim) ℤ) :=
  Matrix.of fun i => Sum.elim (fun β => (M.IsMvpolyPolySuppNeZeroPred β).coeff i) (fun j => -(M.minimal * Polynomial.X ^ (j : ℕ)).coeff i)

theorem coeff_eq_of_mvpoly_poly_lem_322 (x : (ι → Fin (g + 1)) ⊕ Fin (polynomialRingsDef_414 g (card ι)) → MvPolynomial (Fin M.dim) ℤ)
    (i : Fin (IsNatDegLePred28 g (card ι))) : (M.mvpolyPolyDef_368 *ᵥ x) i = (M.mvpolyPolyMvpolyDef_140 x).coeff i := by
  rw [mvpolyPolyMvpolyDef_140, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mvpolyPolyDef_368, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  simp_rw [mul_comm (x _)]

theorem polynomial_rings_iff_of_mvpoly_poly_lem_72 (x : (ι → Fin (g + 1)) ⊕ Fin (polynomialRingsDef_414 g (card ι)) → MvPolynomial (Fin M.dim) ℤ) :
    M.mvpolyPolyDef_368 *ᵥ x = 0 ↔ M.mvpolyPolyMvpolyDef_140 x = 0 := by
  constructor
  · intro h
    refine Polynomial.ext fun n => ?_
    rw [Polynomial.coeff_zero]
    by_cases hn : n < IsNatDegLePred28 g (card ι)
    · rw [← M.coeff_eq_of_mvpoly_poly_lem_322 x ⟨n, hn⟩, h, Pi.zero_apply]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((M.nat_deg_lt_of_mvpoly_poly_lem_2 x).trans_le (not_lt.mp hn))
  · intro h
    funext i
    rw [M.coeff_eq_of_mvpoly_poly_lem_322, h, Polynomial.coeff_zero, Pi.zero_apply]

theorem polynomial_rings_mem_of_mvpoly_poly_lem_150 (x : (ι → Fin (g + 1)) ⊕ Fin (polynomialRingsDef_414 g (card ι)) → MvPolynomial (Fin M.dim) ℤ)
    (h : M.mvpolyPolyDef_368 *ᵥ x = 0) : M.sum_exists_lem_8 (fun β => x (.inl β)) ∈ primePrimeDef w := by
  rw [M.polynomial_rings_iff_of_mvpoly_poly_lem_38]
  have h' := sub_eq_zero.mp ((M.polynomial_rings_iff_of_mvpoly_poly_lem_72 x).mp h)
  refine ⟨∑ j, Polynomial.C (x (.inr j)) * Polynomial.X ^ (j : ℕ), ?_⟩
  rw [mvpolyPolySumDef_24, h', Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem mvpoly_poly_eq_zero_lem_262 (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) (h : M.sum_exists_lem_8 a ∈ primePrimeDef w) :
    ∃ s : Fin (polynomialRingsDef_414 g (card ι)) → MvPolynomial (Fin M.dim) ℤ, M.mvpolyPolyDef_368 *ᵥ Sum.elim a s = 0 := by
  obtain ⟨r, hr⟩ := (M.polynomial_rings_iff_of_mvpoly_poly_lem_38 a).mp h
  have IsPolyCoeffNatDegLePred6 : r.natDegree < polynomialRingsDef_414 g (card ι) := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [polynomialRingsDef_414]
    · have h1 := Polynomial.Monic.natDegree_mul' M.val_fld_4892 hr0
      have h2 : (M.mvpolyPolySumDef_24 a).natDegree ≤ card ι * g * g :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun β _ =>
          (Polynomial.natDegree_C_mul_le _ _).trans (M.poly_nat_deg_le_lem_2 β)
      rw [hr, h1] at h2
      unfold polynomialRingsDef_414
      omega
  refine ⟨fun j => r.coeff j, (M.polynomial_rings_iff_of_mvpoly_poly_lem_72 _).mpr ?_⟩
  have hsum : ∑ j : Fin (polynomialRingsDef_414 g (card ι)), Polynomial.C (r.coeff j) * (M.minimal * Polynomial.X ^ (j : ℕ)) =
      M.minimal * r := by
    conv_rhs => rw [Polynomial.as_sum_range' r _ IsPolyCoeffNatDegLePred6]
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    ring
  simp only [mvpolyPolyMvpolyDef_140, Sum.elim_inl, Sum.elim_inr]
  rw [hsum, ← hr, mvpolyPolySumDef_24, sub_self]

end ArtinGaloisNs80

def polynomialRingsDef_154 (g : ℕ) : ℕ := g + g * g + g * (g + 1) + (g + 1)

def polynomialRingsDef_716 (g c : ℕ) : ℕ := c * g * (2 * g + 1) + c * (g * (2 * g + 1 + (2 * g + 1)))

def coreArithmeticDef_714 (g c : ℕ) : ℕ := g + IsNatDegLePred28 g c + ((g + 1) ^ c + polynomialRingsDef_414 g c) + (g + polynomialRingsDef_716 g c)

def polynomialRingsDef_1044 (g c b : ℕ) : ℕ := b + b * g + c * (g * (g + 1)) + (g + 1) ^ c

namespace ArtinGaloisNs80
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : ArtinGaloisNs80 g w)

theorem polynomial_rings_eq_lem_1160 (l : ι) : Bounded2 (polynomialRingsDef_154 g) (M.mvpolyPolyDef_762 l) := by
  obtain ⟨-, hlead, hbase, -, h_mem_hyp_2504, -⟩ := M.size
  rw [mvpolyPolyDef_762, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (h_mem_hyp_2504 l).1.1)]
  have h := card_sum_mem_of_mvpoly_poly_lem_10 (Finset.range (g + 1)) _ fun i hi => polynomial_rings_prop_of_mvpoly_poly_lem_300
    (combinatorics_graph_prop_of_mvpoly_poly_lem_82 ((h_mem_hyp_2504 l).1.2 i) M.base hbase)
    (witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_prop_lem_132 hlead l) i))
  rw [Finset.card_range] at h
  exact h

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem polynomial_rings_eq_lem_1066 (β : ι → Fin (g + 1)) : PolynomialRingsNs1488 (polynomialRingsDef_716 g (card ι)) (M.IsMvpolyPolySuppNeZeroPred β) := by
  obtain ⟨-, hlead, -, -, h_mem_hyp_2504, -, hden⟩ := M.size
  refine polynomial_rings_prop_of_mvpoly_poly_lem_768 ?_
  simp only [IsMvpolyPolySuppNeZeroPred, map_mul, map_pow, map_prod]
  have hC : Bounded2 g (C (M.lead : ℤ) : MvPolynomial (Fin M.dim) ℤ) :=
    mvpoly_poly_tot_deg_le_lem_60 _ (by simpa using hlead.trans Nat.lt_two_pow_self.le)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ l, Bounded2 (g * (2 * g + 1 + (2 * g + 1)))
      (((optionEquivLeft ℤ (Fin M.dim)).symm (Polynomial.C (C (M.lead : ℤ))) *
        (optionEquivLeft ℤ (Fin M.dim)).symm (M.num l)) ^ (β l : ℕ)) := fun l =>
    witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (β l).2))
      (polynomial_rings_prop_of_mvpoly_poly_lem_318 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_222 (mvpoly_poly_coeff_le_lem_94 hC)) (polynomial_rings_prop_of_mvpoly_poly_lem_222 (h_mem_hyp_2504 l).2)) _)
  have mvpoly_poly_tot_deg_le_lem_206 := prod_mem_of_mvpoly_poly_lem_12 Finset.univ _ fun l _ => deriv_coeff_nat_deg_le_lem_6 l
  rw [Finset.card_univ] at mvpoly_poly_tot_deg_le_lem_206
  have h_sum_eq_hyp_48 := witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.mul_le_mul_right _ (Nat.sub_le (card ι * g) (∑ l, (β l : ℕ))))
    (polynomial_rings_prop_of_mvpoly_poly_lem_318 (polynomial_rings_prop_of_mvpoly_poly_lem_222 (mvpoly_poly_coeff_le_lem_94 hden)) (card ι * g - ∑ l, (β l : ℕ)))
  exact polynomial_rings_prop_of_mvpoly_poly_lem_300 h_sum_eq_hyp_48 mvpoly_poly_tot_deg_le_lem_206

theorem polynomial_rings_prop_of_mvpoly_poly_lem_262 : ConvexMeasurePermNs (coreArithmeticDef_714 g (card ι)) M.mvpolyPolyDef_368 := by
  obtain ⟨hdim, -, -, -, -, artin_galois_exists_of_submodule_matrix_lem, -⟩ := M.size
  refine ⟨?_, fun i j => ?_⟩
  · simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_fun]
    unfold coreArithmeticDef_714
    omega
  · rcases j with β | j
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by unfold coreArithmeticDef_714; omega) ((M.polynomial_rings_eq_lem_1066 β).2 i)
    · refine witt_subspace_prop_of_mvpoly_poly_lem_190 (show g ≤ coreArithmeticDef_714 g (card ι) by unfold coreArithmeticDef_714; omega) ?_
      simp only [mvpolyPolyDef_368, Matrix.of_apply, Sum.elim_inr, Polynomial.coeff_mul_X_pow']
      split_ifs
      exacts [mvpoly_poly_tot_deg_eq_lem_20 (artin_galois_exists_of_submodule_matrix_lem.2 _), mvpoly_poly_tot_deg_eq_lem_20 mvpoly_poly_le_lem_90]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_266 {b : ℕ} (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) (ha : ∀ β, Bounded2 b (a β)) :
    Bounded2 (polynomialRingsDef_1044 g (card ι) b) (M.sum_exists_lem_8 a) := by
  obtain ⟨-, hlead, hbase, -⟩ := M.size
  have h := card_sum_mem_of_mvpoly_poly_lem_10 Finset.univ _ fun β (_ : β ∈ Finset.univ) => polynomial_rings_prop_of_mvpoly_poly_lem_300
    (combinatorics_graph_prop_of_mvpoly_poly_lem_82 (ha β) M.base hbase)
    (by
      have := prod_mem_of_mvpoly_poly_lem_12 Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
        witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (β l).2))
          (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_prop_lem_132 (σ := ι) hlead l) (β l : ℕ))
      rwa [Finset.card_univ] at this)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
  exact h

end ArtinGaloisNs80

end Arithmetic2.ArtinGaloisNs1256
