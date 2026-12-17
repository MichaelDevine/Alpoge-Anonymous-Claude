import Proofs.IntermediateField.IntermediateFieldMvpolyPoly20
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs6517.W
open IntermediateField Set Polynomial Module
open aux_sym_9017 (ht AuxNs5301 aux_le_lem_338 aux_le_lem_7029 aux_sym_2116 aux_ne_zero_lem_662)
open aux_sym_10583 (Over)
variable {k K ι : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] {z : ι → K} {a b : K} {c c' : ℕ}

variable (k) in
def H (z : ι → K) (c : ℕ) (a : K) : Prop := ∀ O : ValuationSubring K, Over k O → O.valuation a ≤ ht z O ^ c

theorem H.mono (h : H k z c a) (e : c ≤ c') : H k z c' a := fun O o => (h O o).trans (pow_le_pow_right₀ (aux_le_lem_338 z O) e)
theorem H.mul (h : H k z c a) (h' : H k z c' b) : H k z (c + c') (a * b) := fun O o => by
  rw [map_mul, pow_add]
  exact mul_le_mul' (h O o) (h' O o)
theorem aux_sym_799 {O : ValuationSubring K} (h : ∀ i, z i ∈ O) : ht z O = 1 :=
  le_antisymm (aux_sym_2116 le_rfl fun i => (O.valuation_le_one_iff _).2 (h i)) (aux_le_lem_338 z O)
theorem aux_sym_62 {O : ValuationSubring K} (e : O.valuation (a * b) = 1) (h : O.valuation a ≤ 1) (h' : O.valuation b ≤ 1) : O.valuation b = 1 := by
  rw [map_mul] at e
  exact le_antisymm h' (e.ge.trans (mul_le_of_le_one_left' h))

omit [Fintype ι] in
theorem aux_sym_4613 {O : ValuationSubring K} (o : Over k O) (h : ∀ i, z i ∈ O) (p : MvPolynomial ι k) : O.valuation (MvPolynomial.aeval z p) ≤ 1 := by
  rw [O.valuation_le_one_iff]
  induction p using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.aeval_C]; exact o r
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (h i)

omit [Fintype ι] in
theorem aux_sym_111 {O : ValuationSubring K} (o : Over k O) (h : ∀ i, z i ∈ O) {p q : MvPolynomial ι k} (d : p ∣ q)
    (e : O.valuation (MvPolynomial.aeval z q) = 1) : O.valuation (MvPolynomial.aeval z p) = 1 := by
  obtain ⟨r, rfl⟩ := d
  rw [mul_comm, map_mul (MvPolynomial.aeval z)] at e
  exact aux_sym_62 e (aux_sym_4613 o h r) (aux_sym_4613 o h p)

theorem aux_lem_11026 {F : Type} [Field F] [Algebra F K] (O : ValuationSubring K)
    (h : ∀ O' : ValuationSubring K, (∀ x : F, algebraMap F K x ∈ O → algebraMap F K x ∈ O') → a ∈ O') (i : ℕ) :
    algebraMap F K ((minpoly F a).coeff i) ∈ O := by
  have : IsIntegral (O.comap (algebraMap F K)) a := by
    by_contra n
    have : IsIntegrallyClosedIn (integralClosure (O.comap (algebraMap F K)) K).toSubring K :=
      inferInstanceAs (IsIntegrallyClosedIn (integralClosure (O.comap (algebraMap F K)) K) K)
    obtain ⟨V, l, m⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
      (R := (integralClosure (O.comap (algebraMap F K)) K).toSubring) (x := a) n
    exact m (h V fun x hx => l ((integralClosure (O.comap (algebraMap F K)) K).algebraMap_mem ⟨x, hx⟩))
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' F this, coeff_map]
  exact ((minpoly (O.comap (algebraMap F K)) a).coeff i).2

theorem aux_sym_3308 (O : ValuationSubring K) (aux_sym_3389 : b ≠ 0) : a / b ∈ O ↔ O.valuation a ≤ O.valuation b := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 aux_sym_3389))]

variable [FiniteDimensional (adjoin k (range z)) K]

theorem aux_decl_4 (h : H k z c a) (O : ValuationSubring K) (o : Over k O) (i : ℕ) :
    O.valuation (algebraMap _ K ((minpoly (adjoin k (range z)) a).coeff i)) ≤ (ht z O ^ c) ^ ((minpoly (adjoin k (range z)) a).natDegree - i) := by
  obtain ⟨β, m, h_step_31829, e⟩ := aux_ne_zero_lem_662 z O
  have h_step_7854 : β ∈ adjoin k (range z) := by
    rcases m with rfl | m
    exacts [one_mem _, subset_adjoin _ _ m]
  obtain ⟨r, hr⟩ : ∃ r : adjoin k (range z), algebraMap _ K r = β ^ c := ⟨⟨β ^ c, pow_mem h_step_7854 c⟩, rfl⟩
  have aux_sym_6612 : r ≠ 0 := fun q => pow_ne_zero c h_step_31829 (by rw [← hr, q, map_zero])
  obtain ⟨a', rfl⟩ : ∃ a', a = r • a' := ⟨r⁻¹ • a, (smul_inv_smul₀ aux_sym_6612 a).symm⟩
  rw [IsIntegrallyClosed.minpoly_smul aux_sym_6612 (IsIntegral.of_finite _ a'), coeff_scaleRoots, natDegree_scaleRoots, map_mul, map_mul, map_pow,
    map_pow, hr, map_pow, e]
  refine mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (aux_lem_11026 O (fun O' l => ?_) i))
  have t : ∀ x ∈ adjoin k (range z), O.valuation x ≤ ht z O → O'.valuation x ≤ O'.valuation β := fun x m q =>
    (aux_sym_3308 O' h_step_31829).1 (l ⟨x / β, div_mem m h_step_7854⟩ ((aux_sym_3308 O h_step_31829).2 (q.trans e.ge)))
  have q : ht z O' ≤ O'.valuation β := aux_sym_2116 ((map_one O'.valuation).ge.trans (t 1 (one_mem _) ((map_one _).le.trans (aux_le_lem_338 z O))))
    fun j => t _ (subset_adjoin _ _ ⟨j, rfl⟩) (aux_le_lem_7029 z O j)
  have q' := (h O' fun x => l (algebraMap k _ x) (o x)).trans (pow_le_pow_left' q c)
  rw [← map_pow, ← aux_sym_3308 O' (pow_ne_zero c h_step_31829), Algebra.smul_def, hr, mul_div_cancel_left₀ _ (pow_ne_zero c h_step_31829)] at q'
  exact q'

theorem ev (h : H k z c a) (q : (adjoin k (range z))[X]) (hq : ∀ i, ∃ n : ℕ, q.coeff i = (minpoly (adjoin k (range z)) a).coeff (i + 1) * n) :
    H k z (c * finrank (adjoin k (range z)) K) (aeval a q) := by
  intro O o
  rw [aeval_eq_sum_range]
  refine O.valuation.map_sum_le fun i _ => ?_
  obtain ⟨n, e⟩ := hq i
  by_cases l : i + 1 ≤ (minpoly (adjoin k (range z)) a).natDegree
  · rw [Algebra.smul_def, e, map_mul, map_mul, map_mul, map_pow, map_natCast, pow_mul]
    refine (mul_le_mul' (mul_le_mul' (aux_decl_4 h O o (i + 1)) ((O.valuation_le_one_iff _).2 (natCast_mem O n))) (pow_le_pow_left' (h O o) i)).trans ?_
    rw [mul_one, ← pow_add]
    have := minpoly.natDegree_le (A := adjoin k (range z)) a
    exact pow_le_pow_right₀ (one_le_pow₀ (aux_le_lem_338 z O)) (by omega)
  · rw [e, coeff_eq_zero_of_natDegree_lt (not_le.1 l), zero_mul, zero_smul, map_zero]
    exact zero_le

theorem aux_sym_56 (h : H k z c a) (a0 : a ≠ 0) : ∃ (r : adjoin k (range z)) (ψ : K), r ≠ 0 ∧ algebraMap _ K r = ψ * a ∧
    H k z (c * finrank (adjoin k (range z)) K) ψ ∧ H k z (c * finrank (adjoin k (range z)) K) (algebraMap _ K r) := by
  refine ⟨-(minpoly (adjoin k (range z)) a).coeff 0, aeval a (minpoly (adjoin k (range z)) a).divX,
    neg_ne_zero.2 (minpoly.coeff_zero_ne_zero (IsIntegral.of_finite _ a) a0), ?_,
    ev h _ fun i => ⟨1, by rw [coeff_divX, Nat.cast_one, mul_one]⟩, fun O o => ?_⟩
  · have := congrArg (aeval a) (divX_mul_X_add (minpoly (adjoin k (range z)) a))
    rw [minpoly.aeval, map_add, map_mul, aeval_X, aeval_C] at this
    rw [map_neg]
    exact neg_eq_of_add_eq_zero_left this
  · rw [map_neg, Valuation.map_neg, pow_mul]
    exact (aux_decl_4 h O o 0).trans (pow_le_pow_right₀ (one_le_pow₀ (aux_le_lem_338 z O)) (minpoly.natDegree_le (A := adjoin k (range z)) a))

variable [CharZero k] [Nonempty ι] (aux_sym_6750 : AuxNs2186.mvpolyAevalDef_80) (hz : AlgebraicIndependent k z) {s : ℕ} (hs : finrank (adjoin k (range z)) K ≤ s)
include aux_sym_6750 hz hs

theorem aux_sym_2804 (h : H k z c a) (a0 : a ≠ 0) : ∃ p ≠ (0 : MvPolynomial ι k), p.totalDegree ≤ c * s ∧
    ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (MvPolynomial.aeval z p) = 1 → O.valuation a = 1 := by
  obtain ⟨r, ψ, aux_sym_6612, e, h1, h2⟩ := aux_sym_56 h a0
  have r1 : algebraMap _ K r ≠ 0 := (_root_.map_ne_zero _).2 aux_sym_6612
  obtain ⟨p, e', d⟩ := aux_sym_6750 k K ι z hz (algebraMap _ K r) r.2 r1 (c * finrank (adjoin k (range z)) K) 0 fun O aux_sym_3417 => by
    rw [pow_zero, mul_one]
    exact h2 O aux_sym_3417.1
  refine ⟨p, fun q => r1 (by rw [e', q, map_zero]), le_trans d (Nat.mul_le_mul_left c hs), fun O o m q => ?_⟩
  rw [← e', e] at q
  exact aux_sym_62 q ((h1 O o).trans_eq (by rw [aux_sym_799 m, one_pow])) ((h O o).trans_eq (by rw [aux_sym_799 m, one_pow]))

theorem aux_sym_4978 (eta : aux_sym_9017.auxDef_8522) {θ φ : K} (top : adjoin (adjoin k (range z)) {θ} = ⊤) (aux_sym_5027 : φ ≠ 0) (h1 : H k z s φ) (h2 : H k z s (φ * θ)) :
    ∃ p ≠ (0 : MvPolynomial ι k), p.totalDegree ≤ (s * s + s) * s * s ∧ ∀ O, Over k O → (∀ i, z i ∈ O) →
      O.valuation (MvPolynomial.aeval z p) = 1 → ∀ δ : Derivation ℤ K K, AuxNs5301 δ O (adjoin k (range z) : Set K) → AuxNs5301 δ O univ := by
  have := aux_sym_9017.aux_sym_7755 k (adjoin k (range z))
  obtain ⟨r, ψ, aux_sym_6612, e, h3, -⟩ := aux_sym_56 h1 aux_sym_5027
  obtain ⟨t, ht', top'⟩ : ∃ t, H k z (s * s + s) t ∧ adjoin (adjoin k (range z)) {t} = ⊤ := by
    refine ⟨_, (h3.mono (Nat.mul_le_mul_left s hs)).mul h2, top_unique (top.ge.trans (adjoin_simple_le_iff.2 ?_))⟩
    have := smul_mem _ (x := r⁻¹) (mem_adjoin_simple_self (adjoin k (range z)) (ψ * (φ * θ)))
    rwa [show r⁻¹ • (ψ * (φ * θ)) = θ by rw [← mul_assoc, ← e, ← Algebra.smul_def, inv_smul_smul₀ aux_sym_6612]] at this
  have i := IsIntegral.of_finite (adjoin k (range z)) t
  obtain ⟨p, p0, d, hp⟩ := aux_sym_2804 aux_sym_6750 hz hs ((ev ht' (derivative (minpoly _ t)) fun i => ⟨i + 1, by rw [coeff_derivative, Nat.cast_succ]⟩).mono
    (Nat.mul_le_mul_left _ hs)) ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval _ t))
  refine ⟨p, p0, d, fun O o m q δ aux_sym_4428 x _ => ?_⟩
  refine eta (adjoin k (range z)) K O t (minpoly _ t) δ ⟨minpoly.monic i, minpoly.aeval _ t, fun n => (O.valuation_le_one_iff _).1
    ((aux_decl_4 ht' O o n).trans_eq (by rw [aux_sym_799 m, one_pow, one_pow])), hp O o m q⟩ ?_ x (top'.ge trivial)
  rintro _ ⟨y, rfl⟩
  exact aux_sym_4428 _ y.2

theorem aux_decl_21 (eta : aux_sym_9017.auxDef_8522) {θ : K} (top : adjoin (adjoin k (range z)) {θ} = ⊤) (T : Finset K) (hT : T.card ≤ s) (aux_sym_8380 : 0 ∉ T)
    (h : ∀ τ, τ = θ ∨ τ ∈ T → ∃ φ ≠ 0, H k z s φ ∧ H k z s (φ * τ)) : ∃ p ≠ (0 : MvPolynomial ι k), p.totalDegree ≤ (s + 2) ^ 4 ∧
      ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (MvPolynomial.aeval z p) = 1 →
        (∀ δ : Derivation ℤ K K, AuxNs5301 δ O (adjoin k (range z) : Set K) → AuxNs5301 δ O univ) ∧ ∀ τ ∈ T, O.valuation τ = 1 := by
  obtain ⟨φ, aux_sym_5027, h1, h2⟩ := h θ (.inl rfl)
  obtain ⟨p, p0, d, hp⟩ := aux_sym_4978 aux_sym_6750 hz hs eta top aux_sym_5027 h1 h2
  have : ∀ τ ∈ T, ∃ p ≠ (0 : MvPolynomial ι k), p.totalDegree ≤ s * s + s * s ∧
      ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (MvPolynomial.aeval z p) = 1 → O.valuation τ = 1 := fun τ m => by
    obtain ⟨φ, aux_sym_5027, h1, h2⟩ := h τ (.inr m)
    obtain ⟨p, p0, d, hp⟩ := aux_sym_2804 aux_sym_6750 hz hs h1 aux_sym_5027
    obtain ⟨q, q0, d', hq⟩ := aux_sym_2804 aux_sym_6750 hz hs h2 (mul_ne_zero aux_sym_5027 fun e => aux_sym_8380 (e ▸ m))
    refine ⟨p * q, mul_ne_zero p0 q0, (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add d d'), fun O o m e => ?_⟩
    have := hq O o m (aux_sym_111 o m (dvd_mul_left _ _) e)
    rwa [map_mul, hp O o m (aux_sym_111 o m (dvd_mul_right _ _) e), one_mul] at this
  choose! q q0 d' hq using this
  refine ⟨p * ∏ τ ∈ T, q τ, mul_ne_zero p0 (Finset.prod_ne_zero_iff.2 q0), ?_, fun O o m e => ⟨hp O o m (aux_sym_111 o m (dvd_mul_right _ _) e),
    fun τ t => hq τ t O o m (aux_sym_111 o m ((Finset.dvd_prod_of_mem q t).mul_left p) e)⟩⟩
  refine (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add d ((MvPolynomial.totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ d').trans (Nat.mul_le_mul_right _ hT)))).trans ?_)
  exact Nat.le.intro (k := 5 * s ^ 3 + 24 * s ^ 2 + 32 * s + 16) (by ring)
end AuxNs2186.AuxNs6517.W
