module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly78
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876
open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype
open scoped Nat Matrix

section AuxNs6858
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem aux_sym_6714 (h : g ≤ g') (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P P).1 h hP

private theorem mvpoly_lem_83 : aux_sym_388 g (0 : MvPolynomial σ ℤ) := by
  obtain ⟨-, h, -⟩ := aux_lem_31905 σ σ g g 0 0
  exact h

private theorem mvpoly_lem_226 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, h, -⟩ := aux_lem_31905 σ σ 0 0 0 0
  exact h i

private theorem mvpoly_lem_66 (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : aux_sym_388 g (C m : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, -, h, -⟩ := aux_lem_31905 σ σ g g 0 0
  exact h m hm

private theorem aux_lem_16499 (hP : aux_sym_388 g P) : aux_sym_388 g (-P) := by
  obtain ⟨-, -, -, -, h, -⟩ := aux_lem_31905 σ σ g g P P
  exact h hP

private theorem aux_lem_8754 (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := aux_lem_31905 σ σ g g' P Q
  exact h hP hQ

private theorem aux_lem_9332 (hP : aux_sym_388 g P) (k : ℕ) : aux_sym_388 (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := aux_lem_31905 σ σ g g P P
  exact h hP k

private theorem aeval_of_mvpoly_lem_47 {τ : Type} (hP : aux_sym_388 g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, aux_sym_388 g' (f i)) : aux_sym_388 (g + g * g') (aeval f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := aux_lem_31905 σ τ g g' P 0
  exact h hP f hf

private theorem sum_of_mvpoly_lem_2 {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, aux_sym_388 g (f i)) : aux_sym_388 (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := aux_lem_31905 σ τ g g 0 0
  exact (h s f hf).1

private theorem prod_of_mvpoly_lem_2 {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, aux_sym_388 g (f i)) : aux_sym_388 (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := aux_lem_31905 σ τ g g 0 0
  exact (h s f hf).2

private theorem of_mvpoly_option_lem_8 (R : MvPolynomial (Option σ) ℤ) (hR : aux_sym_388 g R) :
    AuxNs4315 g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := aux_lem_31905 σ σ g g 0 0
  exact h R hR

private theorem of_mvpoly_option_lem_9 (R : MvPolynomial (Option σ) ℤ)
    (hR : AuxNs4315 g (optionEquivLeft ℤ σ R)) : aux_sym_388 (2 * g + 1) R := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := aux_lem_31905 σ σ g g 0 0
  exact h R hR

private theorem poly_lem_107 (hP : aux_sym_388 g P) : AuxNs4315 g (Polynomial.C P) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [hP, mvpoly_lem_83]

private theorem of_mvpoly_poly_lem_17 {p : Polynomial (MvPolynomial σ ℤ)} (hp : AuxNs4315 g p) :
    aux_sym_388 (2 * g + 1) ((optionEquivLeft ℤ σ).symm p) :=
  of_mvpoly_option_lem_9 _ (by rwa [AlgEquiv.apply_symm_apply])

private theorem of_mvpoly_poly_lem_82 {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : aux_sym_388 g ((optionEquivLeft ℤ σ).symm p)) : AuxNs4315 g p := by
  simpa using of_mvpoly_option_lem_8 _ hp

private theorem mvpoly_lem_100 {n : ℕ} (hn : n ≤ g) (i : σ) :
    aux_sym_388 (g + 1) (n • (X i : MvPolynomial σ ℤ)) := by
  rw [nsmul_eq_mul, ← map_natCast (C : ℤ →+* MvPolynomial σ ℤ)]
  refine aux_lem_8754 (mvpoly_lem_66 _ ?_) (mvpoly_lem_226 i)
  simpa using hn.trans Nat.lt_two_pow_self.le

end AuxNs6858

namespace AuxNs400
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : AuxNs400 g w)

def mvpolyAevalEvalDef_4 (l : ι) : MvPolynomial ι ℤ :=
  (M.eqn l).eval₂ (aeval M.base).toRingHom (M.lead • (X l : MvPolynomial ι ℤ))

theorem aux_sym_5503 (l : ι) : M.mvpolyAevalEvalDef_4 l ∈ aux_decl_31 w := M.aeval_eval_fld_3 l

theorem poly_lt_of_mvpoly_lem (l : ι) (p : Polynomial (MvPolynomial (Fin M.dim) ℤ)) :
    (p %ₘ M.eqn l).natDegree < g + 1 :=
  Nat.lt_succ_of_le ((Polynomial.natDegree_modByMonic_le p (M.poly_fld_4 l)).trans (M.size.2.2.2.2.1 l).1.1)

theorem mvpoly_poly_mem_lem_12 (l : ι) (j : ℕ) :
    (M.lead • (X l : MvPolynomial ι ℤ)) ^ j - ((Polynomial.X ^ j) %ₘ M.eqn l).eval₂ (aeval M.base).toRingHom
      (M.lead • (X l : MvPolynomial ι ℤ)) ∈ Ideal.span (Set.range M.mvpolyAevalEvalDef_4) := by
  have h := congrArg (Polynomial.eval₂ (aeval M.base).toRingHom (M.lead • (X l : MvPolynomial ι ℤ)))
    (Polynomial.modByMonic_add_div (Polynomial.X ^ j) (M.eqn l))
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h
  rw [← h, add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩)

variable [Fintype ι] [DecidableEq ι]

def aux_decl_412 (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) : MvPolynomial ι ℤ :=
  ∑ β, aeval M.base (a β) * ∏ l, (M.lead • (X l : MvPolynomial ι ℤ)) ^ (β l : ℕ)

theorem aeval_eq_of_mvpoly_lem_221 (r r' : MvPolynomial (Fin M.dim) ℤ) (a a' : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.aux_decl_412 (fun β => r * a β + r' * a' β) = aeval M.base r * M.aux_decl_412 a + aeval M.base r' * M.aux_decl_412 a' := by
  simp only [aux_decl_412, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem aeval_sum_eq_of_mvpoly_lem_11 {m : ℕ} (c : (ι → Fin (g + 1)) → Fin m → MvPolynomial (Fin M.dim) ℤ)
    (z : Fin m → MvPolynomial (Fin M.dim) ℤ) :
    M.aux_decl_412 (fun β => ∑ j, c β j * z j) = ∑ j, aeval M.base (z j) * M.aux_decl_412 (fun β => c β j) := by
  simp only [aux_decl_412, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
  ring

def mvpolyPolyCoeffDef_21 (u : ι →₀ ℕ) (β : ι → Fin (g + 1)) : MvPolynomial (Fin M.dim) ℤ :=
  ∏ l, ((Polynomial.X ^ u l) %ₘ M.eqn l).coeff (β l)

theorem mvpoly_poly_lem_43 (u : ι →₀ ℕ) :
    ∏ l, ((Polynomial.X ^ u l) %ₘ M.eqn l).eval₂ (aeval M.base).toRingHom (M.lead • (X l : MvPolynomial ι ℤ)) =
      M.aux_decl_412 (M.mvpolyPolyCoeffDef_21 u) := by
  have h : ∀ l, ((Polynomial.X ^ u l) %ₘ M.eqn l).eval₂ (aeval M.base).toRingHom
      (M.lead • (X l : MvPolynomial ι ℤ)) = ∑ i : Fin (g + 1), aeval M.base (((Polynomial.X ^ u l) %ₘ M.eqn l).coeff i) *
        (M.lead • (X l : MvPolynomial ι ℤ)) ^ (i : ℕ) := fun l => by
    rw [Polynomial.eval₂_eq_sum_range' _ (M.poly_lt_of_mvpoly_lem l _)]
    exact (Fin.sum_univ_eq_sum_range (fun i => aeval M.base (((Polynomial.X ^ u l) %ₘ M.eqn l).coeff i) *
      (M.lead • (X l : MvPolynomial ι ℤ)) ^ i) (g + 1)).symm
  simp_rw [h]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_mul_distrib, mvpolyPolyCoeffDef_21, map_prod]

theorem aux_mem_lem_2029 (u : ι →₀ ℕ) (c : ℤ) :
    (M.lead : MvPolynomial ι ℤ) ^ (∑ l, u l) * monomial u c - M.aux_decl_412 (fun β => C c * M.mvpolyPolyCoeffDef_21 u β) ∈
      Ideal.span (Set.range M.mvpolyAevalEvalDef_4) := by
  have h1 : (M.lead : MvPolynomial ι ℤ) ^ (∑ l, u l) * monomial u c =
      C c * ∏ l, (M.lead • (X l : MvPolynomial ι ℤ)) ^ u l := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [nsmul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  have h2 : M.aux_decl_412 (fun β => C c * M.mvpolyPolyCoeffDef_21 u β) = C c * M.aux_decl_412 (M.mvpolyPolyCoeffDef_21 u) := by
    simp only [aux_decl_412, map_mul, aeval_C, algebraMap_eq, Finset.mul_sum, mul_assoc]
  have h3 : ∏ l, (M.lead • (X l : MvPolynomial ι ℤ)) ^ u l - M.aux_decl_412 (M.mvpolyPolyCoeffDef_21 u) ∈
      Ideal.span (Set.range M.mvpolyAevalEvalDef_4) := by
    rw [← M.mvpoly_poly_lem_43, ← Ideal.Quotient.eq, map_prod, map_prod]
    exact Finset.prod_congr rfl fun l _ => Ideal.Quotient.eq.mpr (M.mvpoly_poly_mem_lem_12 l (u l))
  rw [h1, h2, ← mul_sub]
  exact Ideal.mul_mem_left _ _ h3

theorem mvpoly_ideal_mem_lem_2 (F : MvPolynomial ι ℤ) : ∃ (k : ℕ) (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ),
    (M.lead : MvPolynomial ι ℤ) ^ k * F - M.aux_decl_412 a ∈ Ideal.span (Set.range M.mvpolyAevalEvalDef_4) := by
  induction F using MvPolynomial.induction_on' with
  | monomial u c => exact ⟨_, _, M.aux_mem_lem_2029 u c⟩
  | add p q hp hq =>
    obtain ⟨k, a, ha⟩ := hp
    obtain ⟨k', a', ha'⟩ := hq
    refine ⟨k + k', fun β => ((M.lead ^ k' : ℕ) : MvPolynomial (Fin M.dim) ℤ) * a β +
      ((M.lead ^ k : ℕ) : MvPolynomial (Fin M.dim) ℤ) * a' β, ?_⟩
    rw [M.aeval_eq_of_mvpoly_lem_221, map_natCast, map_natCast]
    have : (M.lead : MvPolynomial ι ℤ) ^ (k + k') * (p + q) - (((M.lead ^ k' : ℕ) : MvPolynomial ι ℤ) * M.aux_decl_412 a +
        ((M.lead ^ k : ℕ) : MvPolynomial ι ℤ) * M.aux_decl_412 a') =
        (M.lead : MvPolynomial ι ℤ) ^ k' * ((M.lead : MvPolynomial ι ℤ) ^ k * p - M.aux_decl_412 a) +
          (M.lead : MvPolynomial ι ℤ) ^ k * ((M.lead : MvPolynomial ι ℤ) ^ k' * q - M.aux_decl_412 a') := by
      push_cast
      ring
    rw [this]
    exact add_mem (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ ha')

end AuxNs400

private theorem card_sum_le_lem_73 {ι : Type} [Fintype ι] {g : ℕ} (β : ι → Fin (g + 1)) : ∑ l, (β l : ℕ) ≤ card ι * g := by
  have := Finset.sum_le_card_nsmul Finset.univ (fun l => (β l : ℕ)) g fun l _ => Nat.lt_succ_iff.mp (β l).2
  simpa using this

namespace AuxNs400
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : AuxNs400 g w)

abbrev aevalDef_25 : Fin M.dim → K := fun k => aeval w (M.base k)

theorem aeval_eq_of_mvpoly_lem_81 (p : MvPolynomial (Fin M.dim) ℤ) : aeval w (aeval M.base p) = aeval M.aevalDef_25 p := by
  rw [← AlgHom.comp_apply, comp_aeval]

def mvpolyPolyRingHomDef_2 : Polynomial (MvPolynomial (Fin M.dim) ℤ) →+* K :=
  (aeval w).toRingHom.comp (Polynomial.eval₂RingHom (aeval M.base).toRingHom M.prim)

theorem aeval_eval_eq_of_mvpoly_lem_64 (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) :
    M.mvpolyPolyRingHomDef_2 q = aeval w (q.eval₂ (aeval M.base).toRingHom M.prim) := rfl

theorem poly_aeval_eq_of_mvpoly_lem_26 (p : MvPolynomial (Fin M.dim) ℤ) : M.mvpolyPolyRingHomDef_2 (Polynomial.C p) = aeval M.aevalDef_25 p := by
  rw [aeval_eval_eq_of_mvpoly_lem_64, Polynomial.eval₂_C]
  exact M.aeval_eq_of_mvpoly_lem_81 p

theorem aeval_eq_lem_144 (l : ι) : M.mvpolyPolyRingHomDef_2 (M.num l) = aeval M.aevalDef_25 M.den * w l := by
  have h := M.den_mul l
  rw [RingHom.mem_ker, map_sub, map_mul, aeval_X, sub_eq_zero] at h
  rw [aeval_eval_eq_of_mvpoly_lem_64, ← h]
  exact congrArg (· * w l) (M.aeval_eq_of_mvpoly_lem_81 M.den)

theorem aeval_ne_zero_lem_25 : aeval M.aevalDef_25 M.den ≠ 0 := by
  intro h
  apply M.den_ne_zero
  have h0 : map (algebraMap ℤ ℚ) M.den = map (algebraMap ℤ ℚ) 0 :=
    M.indep (by rw [aeval_map_algebraMap, map_zero, map_zero]; exact h)
  exact map_injective _ (algebraMap ℤ ℚ).injective_int h0

variable [Fintype ι] [DecidableEq ι]

def aux_decl_544 (β : ι → Fin (g + 1)) : Polynomial (MvPolynomial (Fin M.dim) ℤ) :=
  Polynomial.C M.den ^ (card ι * g - ∑ l, (β l : ℕ)) *
    ∏ l, (Polynomial.C (C (M.lead : ℤ)) * M.num l) ^ (β l : ℕ)

def sumDef_71 (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) : Polynomial (MvPolynomial (Fin M.dim) ℤ) :=
  ∑ β, Polynomial.C (a β) * M.aux_decl_544 β

theorem card_aeval_eq_of_mvpoly_lem (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.mvpolyPolyRingHomDef_2 (M.sumDef_71 a) = aeval M.aevalDef_25 M.den ^ (card ι * g) * aeval w (M.aux_decl_412 a) := by
  simp only [sumDef_71, aux_decl_412, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [aux_decl_544, map_mul, map_pow, map_prod, poly_aeval_eq_of_mvpoly_lem_26, aeval_eq_lem_144, nsmul_eq_mul, map_natCast,
    aeval_X, M.aeval_eq_of_mvpoly_lem_81]
  have hs := card_sum_le_lem_73 β
  set δ := aeval M.aevalDef_25 M.den
  have h1 : ∏ l, ((M.lead : K) * (δ * w l)) ^ (β l : ℕ) =
      δ ^ (∑ l, (β l : ℕ)) * ∏ l, ((M.lead : K) * w l) ^ (β l : ℕ) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← mul_pow]
    ring
  rw [h1, ← pow_sub_mul_pow δ hs]
  ring

theorem iff_of_mvpoly_lem_10 (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.aux_decl_412 a ∈ aux_decl_31 w ↔ M.minimal ∣ M.sumDef_71 a := by
  rw [← M.mvpoly_poly_fld, RingHom.mem_ker, RingHom.mem_ker]
  change _ ↔ M.mvpolyPolyRingHomDef_2 (M.sumDef_71 a) = 0
  rw [card_aeval_eq_of_mvpoly_lem, mul_eq_zero, or_iff_right (pow_ne_zero _ M.aeval_ne_zero_lem_25)]

end AuxNs400

def auxDef_4522 (g c : ℕ) : ℕ := c * g * g + 1

def auxDef_14218 (g c : ℕ) : ℕ := c * g * g + g + 1

namespace AuxNs400
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : AuxNs400 g w) [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem poly_card_le_lem_3 (β : ι → Fin (g + 1)) : (M.aux_decl_544 β).natDegree ≤ card ι * g * g := by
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
  exact h5.trans (Nat.mul_le_mul_right _ (card_sum_le_lem_73 β))

def mvpolyPolyCardDef_3 (x : (ι → Fin (g + 1)) ⊕ Fin (auxDef_4522 g (card ι)) → MvPolynomial (Fin M.dim) ℤ) :
    Polynomial (MvPolynomial (Fin M.dim) ℤ) :=
  ∑ β, Polynomial.C (x (.inl β)) * M.aux_decl_544 β -
    ∑ j, Polynomial.C (x (.inr j)) * (M.minimal * Polynomial.X ^ (j : ℕ))

theorem poly_card_lt_of_mvpoly_lem (x : (ι → Fin (g + 1)) ⊕ Fin (auxDef_4522 g (card ι)) → MvPolynomial (Fin M.dim) ℤ) :
    (M.mvpolyPolyCardDef_3 x).natDegree < auxDef_14218 g (card ι) := by
  have aux_sym_2099 := (M.size.2.2.2.2.2.1).1
  refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ fun β _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans (M.poly_card_le_lem_3 β)) ?_
    unfold auxDef_14218
    omega
  · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := card ι * g * g + g) fun j _ => ?_) ?_
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_mul_le).trans ?_)
      have hj := j.2
      unfold auxDef_4522 at hj
      have := Polynomial.natDegree_X_pow_le (R := MvPolynomial (Fin M.dim) ℤ) (j : ℕ)
      omega
    · unfold auxDef_14218
      omega

def aux_sym_2690 : Matrix (Fin (auxDef_14218 g (card ι))) ((ι → Fin (g + 1)) ⊕ Fin (auxDef_4522 g (card ι)))
    (MvPolynomial (Fin M.dim) ℤ) :=
  Matrix.of fun i => Sum.elim (fun β => (M.aux_decl_544 β).coeff i) (fun j => -(M.minimal * Polynomial.X ^ (j : ℕ)).coeff i)

theorem coeff_eq_of_mvpoly_card_lem (x : (ι → Fin (g + 1)) ⊕ Fin (auxDef_4522 g (card ι)) → MvPolynomial (Fin M.dim) ℤ)
    (i : Fin (auxDef_14218 g (card ι))) : (M.aux_sym_2690 *ᵥ x) i = (M.mvpolyPolyCardDef_3 x).coeff i := by
  rw [mvpolyPolyCardDef_3, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, aux_sym_2690, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  simp_rw [mul_comm (x _)]

theorem iff_of_mvpoly_card_lem (x : (ι → Fin (g + 1)) ⊕ Fin (auxDef_4522 g (card ι)) → MvPolynomial (Fin M.dim) ℤ) :
    M.aux_sym_2690 *ᵥ x = 0 ↔ M.mvpolyPolyCardDef_3 x = 0 := by
  constructor
  · intro h
    refine Polynomial.ext fun n => ?_
    rw [Polynomial.coeff_zero]
    by_cases hn : n < auxDef_14218 g (card ι)
    · rw [← M.coeff_eq_of_mvpoly_card_lem x ⟨n, hn⟩, h, Pi.zero_apply]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((M.poly_card_lt_of_mvpoly_lem x).trans_le (not_lt.mp hn))
  · intro h
    funext i
    rw [M.coeff_eq_of_mvpoly_card_lem, h, Polynomial.coeff_zero, Pi.zero_apply]

theorem mem_of_mvpoly_card_lem (x : (ι → Fin (g + 1)) ⊕ Fin (auxDef_4522 g (card ι)) → MvPolynomial (Fin M.dim) ℤ)
    (h : M.aux_sym_2690 *ᵥ x = 0) : M.aux_decl_412 (fun β => x (.inl β)) ∈ aux_decl_31 w := by
  rw [M.iff_of_mvpoly_lem_10]
  have h' := sub_eq_zero.mp ((M.iff_of_mvpoly_card_lem x).mp h)
  refine ⟨∑ j, Polynomial.C (x (.inr j)) * Polynomial.X ^ (j : ℕ), ?_⟩
  rw [sumDef_71, h', Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem mvpoly_card_eq_zero_lem (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) (h : M.aux_decl_412 a ∈ aux_decl_31 w) :
    ∃ s : Fin (auxDef_4522 g (card ι)) → MvPolynomial (Fin M.dim) ℤ, M.aux_sym_2690 *ᵥ Sum.elim a s = 0 := by
  obtain ⟨r, hr⟩ := (M.iff_of_mvpoly_lem_10 a).mp h
  have aux_sym_8921 : r.natDegree < auxDef_4522 g (card ι) := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [auxDef_4522]
    · have h1 := Polynomial.Monic.natDegree_mul' M.poly_fld_13 hr0
      have h2 : (M.sumDef_71 a).natDegree ≤ card ι * g * g :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun β _ =>
          (Polynomial.natDegree_C_mul_le _ _).trans (M.poly_card_le_lem_3 β)
      rw [hr, h1] at h2
      unfold auxDef_4522
      omega
  refine ⟨fun j => r.coeff j, (M.iff_of_mvpoly_card_lem _).mpr ?_⟩
  have hsum : ∑ j : Fin (auxDef_4522 g (card ι)), Polynomial.C (r.coeff j) * (M.minimal * Polynomial.X ^ (j : ℕ)) =
      M.minimal * r := by
    conv_rhs => rw [Polynomial.as_sum_range' r _ aux_sym_8921]
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    ring
  simp only [mvpolyPolyCardDef_3, Sum.elim_inl, Sum.elim_inr]
  rw [hsum, ← hr, sumDef_71, sub_self]

end AuxNs400

def auxDef_1702 (g : ℕ) : ℕ := g + g * g + g * (g + 1) + (g + 1)

def auxDef_8000 (g c : ℕ) : ℕ := c * g * (2 * g + 1) + c * (g * (2 * g + 1 + (2 * g + 1)))

def auxDef_3319 (g c : ℕ) : ℕ := g + auxDef_14218 g c + ((g + 1) ^ c + auxDef_4522 g c) + (g + auxDef_8000 g c)

def auxDef_11662 (g c b : ℕ) : ℕ := b + b * g + c * (g * (g + 1)) + (g + 1) ^ c

namespace AuxNs400
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : AuxNs400 g w)

theorem aux_lem_5588 (l : ι) : aux_sym_388 (auxDef_1702 g) (M.mvpolyAevalEvalDef_4 l) := by
  obtain ⟨-, hlead, hbase, -, h_step_32307, -⟩ := M.size
  rw [mvpolyAevalEvalDef_4, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (h_step_32307 l).1.1)]
  have h := sum_of_mvpoly_lem_2 (Finset.range (g + 1)) _ fun i hi => aux_lem_8754
    (aeval_of_mvpoly_lem_47 ((h_step_32307 l).1.2 i) M.base hbase)
    (aux_sym_6714 (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      (aux_lem_9332 (mvpoly_lem_100 hlead l) i))
  rw [Finset.card_range] at h
  exact h

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem card_lem_26 (β : ι → Fin (g + 1)) : AuxNs4315 (auxDef_8000 g (card ι)) (M.aux_decl_544 β) := by
  obtain ⟨-, hlead, -, -, h_step_32307, -, hden⟩ := M.size
  refine of_mvpoly_poly_lem_82 ?_
  simp only [aux_decl_544, map_mul, map_pow, map_prod]
  have hC : aux_sym_388 g (C (M.lead : ℤ) : MvPolynomial (Fin M.dim) ℤ) :=
    mvpoly_lem_66 _ (by simpa using hlead.trans Nat.lt_two_pow_self.le)
  have aux_sym_5406 : ∀ l, aux_sym_388 (g * (2 * g + 1 + (2 * g + 1)))
      (((optionEquivLeft ℤ (Fin M.dim)).symm (Polynomial.C (C (M.lead : ℤ))) *
        (optionEquivLeft ℤ (Fin M.dim)).symm (M.num l)) ^ (β l : ℕ)) := fun l =>
    aux_sym_6714 (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (β l).2))
      (aux_lem_9332 (aux_lem_8754 (of_mvpoly_poly_lem_17 (poly_lem_107 hC)) (of_mvpoly_poly_lem_17 (h_step_32307 l).2)) _)
  have aux_sym_8200 := prod_of_mvpoly_lem_2 Finset.univ _ fun l _ => aux_sym_5406 l
  rw [Finset.card_univ] at aux_sym_8200
  have h_step_52588 := aux_sym_6714 (Nat.mul_le_mul_right _ (Nat.sub_le (card ι * g) (∑ l, (β l : ℕ))))
    (aux_lem_9332 (of_mvpoly_poly_lem_17 (poly_lem_107 hden)) (card ι * g - ∑ l, (β l : ℕ)))
  exact aux_lem_8754 h_step_52588 aux_sym_8200

theorem aux_lem_7639 : aux_sym_270 (auxDef_3319 g (card ι)) M.aux_sym_2690 := by
  obtain ⟨hdim, -, -, -, -, aux_sym_2099, -⟩ := M.size
  refine ⟨?_, fun i j => ?_⟩
  · simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_fun]
    unfold auxDef_3319
    omega
  · rcases j with β | j
    · exact aux_sym_6714 (by unfold auxDef_3319; omega) ((M.card_lem_26 β).2 i)
    · refine aux_sym_6714 (show g ≤ auxDef_3319 g (card ι) by unfold auxDef_3319; omega) ?_
      simp only [aux_sym_2690, Matrix.of_apply, Sum.elim_inr, Polynomial.coeff_mul_X_pow']
      split_ifs
      exacts [aux_lem_16499 (aux_sym_2099.2 _), aux_lem_16499 mvpoly_lem_83]

theorem card_of_mvpoly_lem_3 {b : ℕ} (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) (ha : ∀ β, aux_sym_388 b (a β)) :
    aux_sym_388 (auxDef_11662 g (card ι) b) (M.aux_decl_412 a) := by
  obtain ⟨-, hlead, hbase, -⟩ := M.size
  have h := sum_of_mvpoly_lem_2 Finset.univ _ fun β (_ : β ∈ Finset.univ) => aux_lem_8754
    (aeval_of_mvpoly_lem_47 (ha β) M.base hbase)
    (by
      have := prod_of_mvpoly_lem_2 Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
        aux_sym_6714 (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (β l).2))
          (aux_lem_9332 (mvpoly_lem_100 (σ := ι) hlead l) (β l : ℕ))
      rwa [Finset.card_univ] at this)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
  exact h

end AuxNs400

end aux_sym_5167.AuxNs2876
