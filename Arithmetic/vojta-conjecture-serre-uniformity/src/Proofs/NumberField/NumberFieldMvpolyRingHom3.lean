import Proofs.NumberField.NumberFieldPlaceMvpoly17

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs1055
open NumberField Module MvPolynomial Finset

variable {r k : ℕ}

abbrev aux_decl_698 (j : Fin (r * k)) : Fin r := (finProdFinEquiv.symm j).1

def auxDef_153 (J : Finset (Fin (r * k))) : Fin r →₀ ℕ := ∑ j ∈ J, Finsupp.single (aux_decl_698 j) 1

def finsetDef_252 (μ : Fin r →₀ ℕ) : Finset (Fin (r * k)) :=
  univ.filter fun j => ((finProdFinEquiv.symm j).2 : ℕ) < μ (finProdFinEquiv.symm j).1

theorem card_eq_of_finset_lem_10 (J : Finset (Fin (r * k))) (i : Fin r) :
    auxDef_153 J i = (J.filter fun j => aux_decl_698 j = i).card := by
  simp [auxDef_153, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

theorem card_eq_of_finset_lem_12 (J : Finset (Fin (r * k))) : (auxDef_153 J).degree = J.card := by
  simp [auxDef_153, map_sum]

theorem prod_eq_of_finset_lem_16 {M : Type} [CommMonoid M] (J : Finset (Fin (r * k))) (f : Fin r → M) :
    (auxDef_153 J).prod (fun i n => f i ^ n) = ∏ j ∈ J, f (aux_decl_698 j) := by
  rw [auxDef_153, ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Finsupp.prod_single_index]

theorem aux_eq_lem_8718 {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    auxDef_153 (finsetDef_252 (k := k) μ) = μ := by
  ext i
  rw [card_eq_of_finset_lem_10]
  have : ((finsetDef_252 (k := k) μ).filter fun j => aux_decl_698 j = i) =
      (univ.filter fun t : Fin k => (t : ℕ) < μ i).map
        ⟨fun t => finProdFinEquiv (i, t), fun a b h => by simpa using h⟩ := by
    ext j
    simp only [finsetDef_252, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(finProdFinEquiv.symm j).2, by rw [← h2]; exact h1, ?_⟩
      rw [← h2]
      exact finProdFinEquiv.apply_symm_apply j
    · rintro ⟨t, ht, rfl⟩
      change ((finProdFinEquiv.symm (finProdFinEquiv (i, t))).2 : ℕ) <
          μ (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 ∧
        (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 = i
      rw [Equiv.symm_apply_apply]
      exact ⟨ht, rfl⟩
  rw [this, card_map]
  have h := Fin.card_filter_val_lt (n := k) (m := μ i)
  have := hμ i
  rw [h]
  omega

theorem aux_iff_lem_274 {m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ aux_decl_961 r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [aux_decl_961, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true,
    Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact hn
  · intro h
    exact ⟨_, h, rfl⟩

theorem aux_mem_lem_1335 {m : ℕ} (I : finsetCardDef_41 m (r * k)) : auxDef_153 I.1 ∈ aux_decl_961 r m := by
  rw [aux_iff_lem_274, card_eq_of_finset_lem_12]
  exact I.2

def AuxNs3930 {R : Type} [CommRing R] (d : ℕ) (p : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < d → p.coeff μ = 0

theorem AuxNs3930.mul {R : Type} [CommRing R] {a b : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : AuxNs3930 a p) (hq : AuxNs3930 b q) : AuxNs3930 (a + b) (p * q) := by
  classical
  intro μ hμ
  rw [coeff_mul]
  refine sum_eq_zero fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hp _ h1, zero_mul]
  · rw [hq _ (by omega), mul_zero]

theorem of_mvpoly_lem_425 {R : Type} [CommRing R] (p : MvPolynomial (Fin r) R) : AuxNs3930 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem of_mvpoly_lem_296 {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : constantCoeff p = 0) : AuxNs3930 1 p := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  rwa [← constantCoeff_eq]

theorem of_mvpoly_lem_32 {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : AuxNs3930 1 p) (n : ℕ) : AuxNs3930 n (p ^ n) := by
  induction n with
  | zero => exact of_mvpoly_lem_425 _
  | succ n ih => rw [pow_succ]; exact ih.mul hp

def mvpolyCoeffAevalDef_6 {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) : R :=
  (aeval Φ (monomial ν (1 : R))).coeff μ

theorem aeval_of_mvpoly_lem_35 {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) (ν : Fin r →₀ ℕ) :
    AuxNs3930 ν.degree (aeval Φ (monomial ν (1 : R))) := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod, Finsupp.degree_apply]
  generalize ν.support = S
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    exact of_mvpoly_lem_425 _
  | insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (of_mvpoly_lem_32 (of_mvpoly_lem_296 (hΦ i)) _).mul ih

theorem eq_zero_of_mvpoly_lem_44 {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {μ ν : Fin r →₀ ℕ} (h : μ.degree < ν.degree) :
    mvpolyCoeffAevalDef_6 Φ μ ν = 0 :=
  aeval_of_mvpoly_lem_35 hΦ ν μ h

theorem aux_eq_lem_4381 {R : Type} [CommRing R] (ν : Fin r →₀ ℕ) (a : R) :
    monomial ν a = C a * monomial ν 1 := by
  rw [C_mul_monomial, mul_one]

theorem coeff_aeval_eq_of_mvpoly_lem_23 {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) (a : R) :
    (aeval Φ (monomial ν a)).coeff μ = a * mvpolyCoeffAevalDef_6 Φ μ ν := by
  rw [aux_eq_lem_4381, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, mvpolyCoeffAevalDef_6]

theorem coeff_aeval_eq_of_mvpoly_lem_25 {R : Type} [CommRing R] {m : ℕ}
    {Φ : Fin r → MvPolynomial (Fin r) R} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    {T : MvPolynomial (Fin r) R} (hT : constantCoeff T = 0) {μ : Fin r →₀ ℕ}
    (hμ : μ.degree < m) :
    (aeval Φ T).coeff μ = ∑ ν ∈ aux_decl_961 r m, T.coeff ν * mvpolyCoeffAevalDef_6 Φ μ ν := by
  classical
  conv_lhs => rw [← support_sum_monomial_coeff T]
  rw [map_sum, coeff_sum]
  simp_rw [coeff_aeval_eq_of_mvpoly_lem_23]
  refine (sum_subset subset_union_left fun ν _ hν => ?_).trans
    (sum_subset subset_union_right fun ν _ hν => ?_).symm
  · rw [notMem_support_iff.1 hν, zero_mul]
  · rw [aux_iff_lem_274, not_and_or, not_le, not_lt] at hν
    rcases hν with h | h
    · have : ν = 0 := (Finsupp.degree_eq_zero_iff ν).1 (by omega)
      rw [this, ← constantCoeff_eq, hT, zero_mul]
    · rw [eq_zero_of_mvpoly_lem_44 hΦ (by omega), mul_zero]

section AuxNs1114
variable {F : Type} [Field F]

def auxDef_3598 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) (I : Finset (Fin (r * k))) :
    𝓞 F :=
  ∑ J, (c J : 𝓞 F) * auxDef_10582 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I J

def AuxNs1351 (c : Finset (Fin (r * k)) → ℤ) : MvPolynomial (Fin r) ℤ :=
  ∑ J, monomial (auxDef_153 J) (c J)

theorem sum_prod_mem_of_finset_lem_8 (s : Fin r → 𝓞 F) (J : Finset (Fin (r * k))) (a : ℤ) :
    aux_sym_6628 s (monomial (auxDef_153 J) a) =
      ∑ I ∈ J.powerset, monomial (auxDef_153 I) ((a : 𝓞 F) * ∏ j ∈ J \ I, s (aux_decl_698 j)) := by
  rw [aux_sym_6628, aeval_monomial, prod_eq_of_finset_lem_16]
  have aux_sym_1264 : ∀ j : Fin (r * k),
      (C (s (aux_decl_698 j)) + X (aux_decl_698 j) : MvPolynomial (Fin r) (𝓞 F)) =
        X (aux_decl_698 j) + C (s (aux_decl_698 j)) := fun _ => add_comm _ _
  simp only [aux_sym_1264]
  rw [prod_add, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  have hX :
      ∏ j ∈ I, (X (aux_decl_698 j) : MvPolynomial (Fin r) (𝓞 F)) = monomial (auxDef_153 I) 1 := by
    rw [auxDef_153, monomial_sum_one]
    rfl
  rw [hX, ← map_prod C, eq_intCast,
    ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F)) a, mul_comm (monomial _ _),
    ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]

theorem sum_eq_of_finset_lem_71 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    aux_sym_6628 s (AuxNs1351 c) = ∑ I, monomial (auxDef_153 I) (auxDef_3598 s c I) := by
  have h1 : aux_sym_6628 s (AuxNs1351 c) = ∑ J, aux_sym_6628 s (monomial (auxDef_153 J) (c J)) :=
    map_sum (aeval _) _ _
  rw [h1]
  simp_rw [sum_prod_mem_of_finset_lem_8, auxDef_3598, map_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  have aux_sym_5406 : J.powerset = univ.filter (· ⊆ J) := by
    ext
    simp
  rw [aux_sym_5406, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  unfold auxDef_10582
  split_ifs
  · rfl
  · simp

theorem aeval_eq_of_finset_lem_4 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    aux_sym_42 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = aeval s (AuxNs1351 c) := by
  rw [aux_sym_42, AuxNs1351, map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [aeval_monomial, prod_eq_of_finset_lem_16, auxDef_10582, ite_eq_left (empty_subset J), sdiff_empty, eq_intCast]

theorem coeff_aeval_of_mvpoly_lem {m : ℕ} (s : Fin r → 𝓞 F)
    {Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (c : Finset (Fin (r * k)) → ℤ)
    (hc : aux_sym_42 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = 0)
    {μ : Fin r →₀ ℕ} (hμ : μ.degree < m) :
    (aeval Φ (aux_sym_6628 s (AuxNs1351 c))).coeff μ =
      ∑ I : finsetCardDef_41 m (r * k), mvpolyCoeffAevalDef_6 Φ μ (auxDef_153 I.1) * auxDef_3598 s c I.1 := by
  rw [sum_eq_of_finset_lem_71, map_sum, coeff_sum]
  simp_rw [coeff_aeval_eq_of_mvpoly_lem_23, mul_comm (auxDef_3598 s c _)]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun I : Finset (Fin (r * k)) => 1 ≤ I.card ∧ I.card < m), add_eq_left]
  refine sum_eq_zero fun I _ => ?_
  rcases not_and_or.1 I.2 with h | h
  · have hI : I.1 = ∅ := card_eq_zero.1 (by omega)
    rw [hI]
    have : auxDef_3598 s c ∅ = 0 := hc
    rw [this, mul_zero]
  · rw [eq_zero_of_mvpoly_lem_44 hΦ (by rw [card_eq_of_finset_lem_12]; omega), zero_mul]

end AuxNs1114

end aux_sym_5167.aux_sym_10058.AuxNs1055
