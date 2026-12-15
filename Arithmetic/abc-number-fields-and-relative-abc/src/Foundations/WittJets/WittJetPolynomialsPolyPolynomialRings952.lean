module
public import Foundations.WittJets.WittJetPolynomialsMvpolyPoly1248
public import Foundations.TensorSpectrum.WittJetPolynomialsFinPlaceLog
public import Foundations.TensorSpectrum.WittJetPolynomialsMatrixLinearLe

@[expose] public section

noncomputable section
namespace WittJetPolynomials
open MvPolynomial
open scoped Polynomial ENNReal

namespace WittSubspacePolyNs

def polynomial_rings_prop_lem_952 (n m : ℕ) : Fin n × Fin (m + 1) ↪ V n :=
  ⟨fun v => (v.1, v.2.val), fun x y h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)⟩

def IsCoreArithmeticEqPred10 {n m : ℕ} (a : CombinatoricsGraphNs4 n m) : V n →₀ ℕ :=
  Finsupp.embDomain (polynomial_rings_prop_lem_952 n m) (Finsupp.equivFunOnFinite.symm a)

variable {n m : ℕ}

theorem inj_eq_lem_342 : Function.Injective (IsCoreArithmeticEqPred10 (n := n) (m := m)) := fun _ _ h =>
  Finsupp.equivFunOnFinite.symm.injective (Finsupp.embDomain_injective _ h)

theorem matrix_coeff_eq_zero_of_sum_lem (a : CombinatoricsGraphNs4 n m) (v : Fin n × Fin (m + 1)) : IsCoreArithmeticEqPred10 a (v.1, v.2.val) = a v :=
  (Finsupp.embDomain_apply_self (polynomial_rings_prop_lem_952 n m) _ v).trans (by simp)

theorem supp_exists_lem_42 (w : V n → ℕ) (a : CombinatoricsGraphNs4 n m) : Finsupp.weight w (IsCoreArithmeticEqPred10 a) = a.wt w := by
  rw [Finsupp.weight_apply, IsCoreArithmeticEqPred10, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
  simp [CombinatoricsGraphNs4.wt, smul_eq_mul]
  rfl

theorem core_arithmetic_exists_lem_738 {d : V n →₀ ℕ} (hd : ∀ v ∈ d.support, v.2 ≤ m) : ∃ a : CombinatoricsGraphNs4 n m, IsCoreArithmeticEqPred10 a = d := by
  refine ⟨fun v => d (v.1, v.2.val), ?_⟩
  ext ⟨i, j⟩
  by_cases hj : j ≤ m
  · exact matrix_coeff_eq_zero_of_sum_lem (fun v => d (v.1, v.2.val)) (i, ⟨j, Nat.lt_succ_of_le hj⟩)
  · rw [IsCoreArithmeticEqPred10, Finsupp.embDomain_of_notMem_range]
    · by_contra h
      exact hj (hd _ (Finsupp.mem_support_iff.2 (Ne.symm h)))
    · rintro ⟨v, core_arithmetic_eq_lem_15176⟩
      apply hj
      have h2 : (v.2 : ℕ) = j := congrArg Prod.snd core_arithmetic_eq_lem_15176
      rw [← h2]; exact Nat.le_of_lt_succ v.2.2

theorem witt_subspace_eq_of_mvpoly_poly_lem_136 {k : Type*} [CommRing k] {Q : MvPolynomial (V n) k}
    (hQ : Q ∈ supported k {v : V n | v.2 ≤ m}) {d : V n →₀ ℕ} (hd : d ∈ Q.support) :
    ∃ a : CombinatoricsGraphNs4 n m, IsCoreArithmeticEqPred10 a = d :=
  core_arithmetic_exists_lem_738 fun v core_arithmetic_eq_lem_15176 => by
    rw [mem_supported] at hQ
    exact hQ (Finset.mem_coe.2 ((mem_vars_iff_mem_support v).2 ⟨d, hd, core_arithmetic_eq_lem_15176⟩))

theorem witt_subspace_ne_lem_34 (a : CombinatoricsGraphNs4 n m) (i : Fin n) : a.wt (polynomial_rings_lt_lem_158 i) = a (i, 0) := by
  rw [CombinatoricsGraphNs4.wt, Fintype.sum_eq_single (i, 0)]
  · simp [polynomial_rings_lt_lem_158]
  · intro v core_arithmetic_eq_lem_15176
    have : ((v.1, v.2.val) : V n) ≠ (i, 0) := by
      intro h; apply core_arithmetic_eq_lem_15176; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)
    simp [polynomial_rings_lt_lem_158, this]

theorem sum_eq_lem_1808 (p : ℕ) (a : CombinatoricsGraphNs4 n m) : a.wt (sumDef_514 p) = ∑ i, a.wt (wittSubspaceDef_654 p i) := by
  simp only [CombinatoricsGraphNs4.wt, sumDef_514, wittSubspaceDef_654]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

theorem witt_subspace_prop_lem_426 {k : Type*} [CommRing k] (w : V n → ℕ) (a : CombinatoricsGraphNs4 n m) :
    PolynomialRingsNs1934 w (a.wt w) (monomial (IsCoreArithmeticEqPred10 a) (1 : k)) := by
  intro d hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), supp_exists_lem_42]

section Poly
variable {k : Type*} [CommRing k]

def witt_subspace_eq_of_mvpoly_poly_lem (u : CombinatoricsGraphNs4 n m →₀ k) : MvPolynomial (V n) k :=
  ∑ a ∈ u.support, monomial (IsCoreArithmeticEqPred10 a) (u a)

theorem coeff_eq_lem_262 (u : CombinatoricsGraphNs4 n m →₀ k) (a : CombinatoricsGraphNs4 n m) : AddMonoidAlgebra.coeff (witt_subspace_eq_of_mvpoly_poly_lem u) (IsCoreArithmeticEqPred10 a) = u a := by
  classical
  rw [witt_subspace_eq_of_mvpoly_poly_lem, coeff_sum, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [coeff_monomial, if_neg]
    exact fun h => hb (inj_eq_lem_342 h)
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

theorem witt_subspace_ne_zero_lem_88 {u : CombinatoricsGraphNs4 n m →₀ k} (hu : u ≠ 0) : witt_subspace_eq_of_mvpoly_poly_lem u ≠ 0 := by
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hu
  intro h
  apply ha
  rw [← coeff_eq_lem_262 u a, h]
  simp

theorem supp_abs_le_lem (u : CombinatoricsGraphNs4 n m →₀ k) : witt_subspace_eq_of_mvpoly_poly_lem u ∈ supported k {v : V n | v.2 ≤ m} := by
  refine Subalgebra.sum_mem _ fun a _ => ?_
  rw [mem_supported]
  intro v core_arithmetic_eq_lem_15176
  obtain ⟨d, hd, core_arithmetic_eq_lem_15176⟩ := (mem_vars_iff_mem_support v).1 (Finset.mem_coe.1 core_arithmetic_eq_lem_15176)
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), IsCoreArithmeticEqPred10, Finsupp.support_embDomain,
    Finset.mem_map] at core_arithmetic_eq_lem_15176
  obtain ⟨w, _, rfl⟩ := core_arithmetic_eq_lem_15176
  exact Nat.le_of_lt_succ w.2.2

theorem coeff_eq_of_mvpoly_poly_lem_244 (φ : MvPolynomial (V n) k →ₐ[k] MvPolynomial (V n) k) (u : CombinatoricsGraphNs4 n m →₀ k)
    (d : V n →₀ ℕ) :
    AddMonoidAlgebra.coeff (φ (witt_subspace_eq_of_mvpoly_poly_lem u)) d = u.sum fun a t => t * AddMonoidAlgebra.coeff (φ (monomial (IsCoreArithmeticEqPred10 a) 1)) d := by
  rw [witt_subspace_eq_of_mvpoly_poly_lem, map_sum, coeff_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : monomial (IsCoreArithmeticEqPred10 a) (u a) = u a • monomial (IsCoreArithmeticEqPred10 a) (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, coeff_smul, smul_eq_mul]

end Poly

section IsMvpolyPolyIdealExistsPred180
variable (p n m l c T : ℕ)

abbrev wittSubspaceDef_786 := Σ i : Fin n, {a : CombinatoricsGraphNs4 n m // a.wt (wittSubspaceDef_654 p i) < l * T}
abbrev wittSubspaceDef_152 := Σ i : Fin n, {a : CombinatoricsGraphNs4 n m // (l + c) * T < a.wt (wittSubspaceDef_654 p i)}
abbrev sumDef_360 := Σ (e : Fin n → ℕ) (i0 : Fin n),
  {a : CombinatoricsGraphNs4 n m // (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (wittSubspaceDef_1018 p i0)}
abbrev IsMvpolyPolyIdealExistsPred180 := wittSubspaceDef_786 p n m l T ⊕ wittSubspaceDef_152 p n m l c T ⊕ sumDef_360 p n m l c T

def core_arithmetic_eq_of_matrix_lem_476 : IsMvpolyPolyIdealExistsPred180 p n m l c T → ℕ
  | .inl x => x.2.1.wt (wittSubspaceDef_598 p)
  | .inr (.inl x) => x.2.1.wt (wittSubspaceDef_598 p)
  | .inr (.inr x) => x.2.2.1.wt (wittSubspaceDef_308 p)

def matrixDef [Fact p.Prime] {k : Type*} [CommRing k] (matrixDetMatrixDef_18 : Matrix (Fin n) (Fin n) (WittVector p k)) :
    IsMvpolyPolyIdealExistsPred180 p n m l c T → CombinatoricsGraphNs4 n m → k
  | .inl x, a' => AddMonoidAlgebra.coeff (ev k (arithmeticAction matrixDetMatrixDef_18 (threeSiteGhzOrWittVar p k)) (monomial (IsCoreArithmeticEqPred10 a') 1)) (IsCoreArithmeticEqPred10 x.2.1)
  | .inr (.inl x), a' => AddMonoidAlgebra.coeff (ev k (arithmeticAction matrixDetMatrixDef_18 (threeSiteGhzOrWittVar p k)) (monomial (IsCoreArithmeticEqPred10 a') 1)) (IsCoreArithmeticEqPred10 x.2.1)
  | .inr (.inr x), a' => AddMonoidAlgebra.coeff (ev k (arithmeticAction matrixDetMatrixDef_18 (artin_galois_eq_lem_7100 p x.1 x.2.1 (X : V n → MvPolynomial (V n) k))) (monomial (IsCoreArithmeticEqPred10 a') 1)) (IsCoreArithmeticEqPred10 x.2.2.1)

theorem witt_subspace_eq_of_sum_lem (x : ℝ≥0∞) (w : V n → ℕ) (P : CombinatoricsGraphNs4 n m → Prop) :
    ∑' a : {a : CombinatoricsGraphNs4 n m // P a}, x ^ a.1.wt w = mass_2 x w P := by
  rw [mass_2]
  exact (tsum_subtype {a | P a} (fun a => x ^ a.wt w)).trans
    (tsum_congr fun _ => rfl)

theorem sum_eq_lem_2632 (q : ℕ) (x : ℝ≥0∞) :
    ∑' cc : Option (Fin q) × IsMvpolyPolyIdealExistsPred180 p n m l c T, x ^ core_arithmetic_eq_of_matrix_lem_476 p n m l c T cc.2 =
      ((q + 1 : ℕ) : ℝ≥0∞) *
        (∑ i : Fin n, mass_2 (m := m) x (wittSubspaceDef_598 p) (fun a => a.wt (wittSubspaceDef_654 p i) < l * T)
        + ∑ i : Fin n, mass_2 (m := m) x (wittSubspaceDef_598 p) (fun a => (l + c) * T < a.wt (wittSubspaceDef_654 p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, mass_2 (m := m) x (wittSubspaceDef_308 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (wittSubspaceDef_1018 p i0))) := by
  rw [ENNReal.tsum_prod', tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.summable.tsum_sum ENNReal.summable,
    ← add_assoc]
  congr 1
  · congr 1
    · rw [ENNReal.tsum_sigma', tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => witt_subspace_eq_of_sum_lem n m x (wittSubspaceDef_598 p) _
    · rw [ENNReal.tsum_sigma', tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => witt_subspace_eq_of_sum_lem n m x (wittSubspaceDef_598 p) _
  · rw [ENNReal.tsum_sigma']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_sigma', tsum_fintype]
    exact Finset.sum_congr rfl fun i _ => witt_subspace_eq_of_sum_lem n m x (wittSubspaceDef_308 p) _

end IsMvpolyPolyIdealExistsPred180

section Main
variable {p : ℕ} [Fact p.Prime] {n m l c T : ℕ} {k : Type*} [Field k] [CharP k p]

theorem witt_subspace_le_of_witt_matrix_lem (matrixDetMatrixDef_18 : Matrix (Fin n) (Fin n) (WittVector p k)) (cc : IsMvpolyPolyIdealExistsPred180 p n m l c T)
    (a' : CombinatoricsGraphNs4 n m) (h : matrixDef p n m l c T matrixDetMatrixDef_18 cc a' ≠ 0) : core_arithmetic_eq_of_matrix_lem_476 p n m l c T cc ≤ a'.wt (wittSubspaceDef_598 p) := by
  rcases cc with x | x | x
  · have := witt_subspace_prop_of_witt_mvpoly_lem_18 matrixDetMatrixDef_18 (witt_subspace_prop_lem_426 (k := k) (wittSubspaceDef_598 p) a') _ (mem_support_iff.2 h)
    rwa [supp_exists_lem_42] at this
  · have := witt_subspace_prop_of_witt_mvpoly_lem_18 matrixDetMatrixDef_18 (witt_subspace_prop_lem_426 (k := k) (wittSubspaceDef_598 p) a') _ (mem_support_iff.2 h)
    rwa [supp_exists_lem_42] at this
  · have := mvpoly_poly_prop_of_witt_lem_4 matrixDetMatrixDef_18 x.1 x.2.1 (witt_subspace_prop_lem_426 (k := k) (wittSubspaceDef_598 p) a') _ (mem_support_iff.2 h)
    rwa [supp_exists_lem_42] at this

variable {matrixDetMatrixDef_18 : Matrix (Fin n) (Fin n) (WittVector p k)} {u : CombinatoricsGraphNs4 n m →₀ k}

theorem witt_subspace_prop_lem_944 (hu : ∀ cc, (u.sum fun a t => t * matrixDef p n m l c T matrixDetMatrixDef_18 cc a) = 0) (i : Fin n) :
    PolynomialRingsNs1934 (wittSubspaceDef_654 p i) ((l + c) * T) (ev k (arithmeticAction matrixDetMatrixDef_18 (threeSiteGhzOrWittVar p k)) (witt_subspace_eq_of_mvpoly_poly_lem u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := witt_subspace_eq_of_mvpoly_poly_lem_136 (supp_abs_le_of_witt_mvpoly_lem (supp_coeff_abs_le_lem_16 m) matrixDetMatrixDef_18 (supp_abs_le_lem u)) hd
  rw [supp_exists_lem_42]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [coeff_eq_of_mvpoly_poly_lem_244]
  exact hu (.inr (.inl ⟨i, a, h⟩))

theorem core_arithmetic_prop_of_prime_zmod_lem_10 (hu : ∀ cc, (u.sum fun a t => t * matrixDef p n m l c T matrixDetMatrixDef_18 cc a) = 0) (i : Fin n) :
    PolynomialRingsNs1090 (wittSubspaceDef_654 p i) (l * T) (ev k (arithmeticAction matrixDetMatrixDef_18 (threeSiteGhzOrWittVar p k)) (witt_subspace_eq_of_mvpoly_poly_lem u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := witt_subspace_eq_of_mvpoly_poly_lem_136 (supp_abs_le_of_witt_mvpoly_lem (supp_coeff_abs_le_lem_16 m) matrixDetMatrixDef_18 (supp_abs_le_lem u)) hd
  rw [supp_exists_lem_42]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [coeff_eq_of_mvpoly_poly_lem_244]
  exact hu (.inl ⟨i, a, h⟩)

theorem mvpoly_poly_sum_prop_lem_2 (hu : ∀ cc, (u.sum fun a t => t * matrixDef p n m l c T matrixDetMatrixDef_18 cc a) = 0)
    (e : Fin n → ℕ) (i0 : Fin n) :
    PolynomialRingsNs1934 (wittSubspaceDef_1018 p i0) ((l + c) * T + 2 * T * ∑ i, e i)
      (ev k (arithmeticAction matrixDetMatrixDef_18 (artin_galois_eq_lem_7100 p e i0 (X : V n → MvPolynomial (V n) k))) (witt_subspace_eq_of_mvpoly_poly_lem u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ :=
    witt_subspace_eq_of_mvpoly_poly_lem_136 (supp_abs_le_of_witt_mvpoly_lem (mvpoly_poly_supp_le_lem_114 m e i0) matrixDetMatrixDef_18 (supp_abs_le_lem u)) hd
  have hlo : ∀ i, l * T ≤ a (i, 0) := fun i => by
    have := mvpoly_poly_prop_of_witt_lem_6 matrixDetMatrixDef_18 e i0 i (core_arithmetic_prop_of_prime_zmod_lem_10 hu i) _ hd
    rwa [supp_exists_lem_42, witt_subspace_ne_lem_34] at this
  rw [supp_exists_lem_42]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [coeff_eq_of_mvpoly_poly_lem_244]
  exact hu (.inr (.inr ⟨e, i0, a, hlo, h⟩))

end Main

end WittSubspacePolyNs

open WittSubspacePolyNs in
theorem prime_exists_lem_6 (n q : ℕ) : ∃ c : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (T : ℕ),
    (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
      (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)),
      ∃ P, IsValidWittAuxiliaryPolynomial B' m (l * T) ((l + c) * T) T P := by
  classical
  obtain ⟨c, hc⟩ := count_2 n (q + 1)
  refine ⟨c, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hc l
  refine ⟨m, fun p _ T hT k _ _ B' => ?_⟩
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := sum_ne_zero_of_mvpoly_poly_lem_10 (A := CombinatoricsGraphNs4 n m) (C := Option (Fin q) × IsMvpolyPolyIdealExistsPred180 p n m l c T)
    (k := k) (fun a => a.wt (wittSubspaceDef_598 p)) (fun cc => core_arithmetic_eq_of_matrix_lem_476 p n m l c T cc.2) hx0 hx1
    (by rw [sum_eq_lem_2632]; simpa [mass_2] using hx)
    (fun cc a' => matrixDef p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => witt_subspace_le_of_witt_matrix_lem _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * matrixDef p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * matrixDef p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨witt_subspace_eq_of_mvpoly_poly_lem u, witt_subspace_ne_zero_lem_88 hu0, supp_abs_le_lem u, ?_, fun b i => witt_subspace_prop_lem_944 (hsome b) i,
    fun b e i0 i => mvpoly_poly_prop_of_witt_lem_6 (B' b) e i0 i (core_arithmetic_prop_of_prime_zmod_lem_10 (hsome b) i),
    fun b e i0 => mvpoly_poly_sum_prop_lem_2 (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := witt_subspace_eq_of_mvpoly_poly_lem_136 (supp_abs_le_lem u) hd
  have mvpoly_poly_ideal_exists_lem_42 : ∀ i, a.wt (wittSubspaceDef_654 p i) ≤ (l + c) * T := fun i => by
    have := witt_subspace_prop_lem_944 hnone i (IsCoreArithmeticEqPred10 a) (by rwa [core_arithmetic_eq_lem_248, witt_subspace_eq_lem_1172])
    rwa [supp_exists_lem_42] at this
  rw [supp_exists_lem_42, sum_eq_lem_1808]
  calc ∑ i, a.wt (wittSubspaceDef_654 p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => mvpoly_poly_ideal_exists_lem_42 i
    _ = n * ((l + c) * T) := by simp

end WittJetPolynomials
