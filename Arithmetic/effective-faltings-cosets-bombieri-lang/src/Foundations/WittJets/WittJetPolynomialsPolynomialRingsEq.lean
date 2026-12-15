module
public import Foundations.WittJets.WittJetPolynomialsWittSubspaceEq

@[expose] public section

noncomputable section
namespace WittJetPolynomials
open MvPolynomial
open scoped Polynomial ENNReal

namespace MatrixLinearNs62
variable {p : ℕ} [Fact p.Prime]

def polynomial_rings_eq_lem_48 {S : Type*} [CommRing S] (x : S) (a : WittVector p S) : WittVector p S :=
  WittVector.mk p fun j => x ^ p ^ j * a.coeff j

theorem witt_eq_lem_130 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R)
    (a : WittVector p R) : WittVector.map f (polynomial_rings_eq_lem_48 x a) = polynomial_rings_eq_lem_48 (f x) (WittVector.map f a) := by
  ext j; simp [polynomial_rings_eq_lem_48, WittVector.map_coeff]

theorem witt_teichmuller_eq_of_mvpoly_lem_2 {σ : Type*} (x : MvPolynomial σ ℚ) (a : WittVector p (MvPolynomial σ ℚ)) :
    WittVector.teichmuller p x * a = polynomial_rings_eq_lem_48 x a := by
  apply (WittVector.ghostMap.bijective_of_invertible p (MvPolynomial σ ℚ)).1
  rw [map_mul]
  ext1 n
  simp only [Pi.mul_apply, WittVector.ghostMap_apply, WittVector.ghostComponent_teichmuller]
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, polynomial_rings_eq_lem_48, WittVector.coeff_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have e : (x ^ p ^ i) ^ p ^ (n - i) = x ^ p ^ n := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hi']
  rw [mul_pow, e]; ring

theorem witt_teichmuller_eq_of_mvpoly_lem {σ : Type*} (x : MvPolynomial σ ℤ) (a : WittVector p (MvPolynomial σ ℤ)) :
    WittVector.teichmuller p x * a = polynomial_rings_eq_lem_48 x a := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  rw [map_mul, WittVector.map_teichmuller, witt_eq_lem_130, witt_teichmuller_eq_of_mvpoly_lem_2]

theorem witt_teichmuller_eq_lem_22 {S : Type*} [CommRing S] (x : S) (a : WittVector p S) :
    WittVector.teichmuller p x * a = polynomial_rings_eq_lem_48 x a := by
  let f : MvPolynomial (Option ℕ) ℤ →+* S :=
    MvPolynomial.eval₂Hom (Int.castRingHom S) fun o => o.elim x a.coeff
  have hx : f (X none) = x := by simp [f]
  have ha : WittVector.map f (WittVector.mk p fun i => (X (some i) : MvPolynomial (Option ℕ) ℤ)) = a := by
    ext i; simp [f, WittVector.map_coeff]
  have := congrArg (WittVector.map f)
    (witt_teichmuller_eq_of_mvpoly_lem (p := p) (X none : MvPolynomial (Option ℕ) ℤ) (WittVector.mk p fun i => X (some i)))
  rwa [map_mul, WittVector.map_teichmuller, witt_eq_lem_130, hx, ha] at this

end MatrixLinearNs62

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : FilteredRingGrading S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

theorem witt_teichmuller_coeff_eq_lem_30 (x : S) (a : WittVector p S) (j : ℕ) :
    (WittVector.teichmuller p x * a).coeff j = x ^ p ^ j * a.coeff j := by
  rw [MatrixLinearNs62.witt_teichmuller_eq_lem_22]; simp [MatrixLinearNs62.polynomial_rings_eq_lem_48]

namespace MatrixLinearNs62
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]

def ideal_exists_of_prime_lem_14 (Φ : FilteredRingGrading S) : Subring (LaurentPolynomial S) where
  carrier := {f | ∀ x, f.coeff x ∈ Φ.F x}
  mul_mem' {f g} hf hg x := by
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    refine AddSubgroup.sum_mem _ fun h _ => ?_
    have := Φ.mul (hf h) (hg (-h + x))
    rwa [add_neg_cancel_left] at this
  one_mem' x := by
    have e : (1 : LaurentPolynomial S) = AddMonoidAlgebra.single 0 1 := rfl
    rw [e, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; exact Φ.one
    · exact zero_mem _
  add_mem' {f g} hf hg x := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem (hf x) (hg x)
  zero_mem' x := by simp
  neg_mem' {f} hf x := by
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]; exact neg_mem (hf x)

theorem witt_subspace_iff_lem_36 {Φ : FilteredRingGrading S} (x : ℤ) (s : S) :
    AddMonoidAlgebra.single x s ∈ ideal_exists_of_prime_lem_14 Φ ↔ s ∈ Φ.F x := by
  constructor
  · intro h; have := h x
    rwa [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
  · intro h y
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with e
    · subst e; exact h
    · exact zero_mem _

def IsWittCoeffIffPred (A : Subring S) : Subring (WittVector p S) := (WittVector.map A.subtype).range

theorem witt_poly_coeff_iff_lem {A : Subring S} {w : WittVector p S} : w ∈ IsWittCoeffIffPred A ↔ ∀ j, w.coeff j ∈ A := by
  constructor
  · rintro ⟨v, rfl⟩ j; rw [WittVector.map_coeff]; exact (v.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨w.coeff j, h j⟩, ?_⟩
    ext j; simp [WittVector.map_coeff]

def absDef_436 (γ : ℤ) (c : WittVector p S) : WittVector p (LaurentPolynomial S) :=
  WittVector.teichmuller p (LaurentPolynomial.T γ) * WittVector.map LaurentPolynomial.C c

theorem coeff_iff_of_witt_lem_6 {Φ : FilteredRingGrading S} {γ : ℤ} {c : WittVector p S} :
    absDef_436 γ c ∈ IsWittCoeffIffPred (ideal_exists_of_prime_lem_14 Φ) ↔ ∀ j, c.coeff j ∈ Φ.F (γ * (p : ℤ) ^ j) := by
  rw [witt_poly_coeff_iff_lem]
  refine forall_congr' fun j => ?_
  rw [absDef_436, witt_teichmuller_coeff_eq_lem_30, WittVector.map_coeff, LaurentPolynomial.T_pow, mul_comm,
    ← LaurentPolynomial.single_eq_C_mul_T, witt_subspace_iff_lem_36]
  have e : ((p ^ j : ℕ) : ℤ) * γ = γ * (p : ℤ) ^ j := by push_cast; ring
  rw [e]

theorem witt_subspace_eq_lem_1726 (γ : ℤ) (c d : WittVector p S) : absDef_436 γ (c + d) = absDef_436 γ c + absDef_436 γ d := by
  simp [absDef_436, mul_add]

theorem witt_eq_lem_48 (γ : ℤ) (c : WittVector p S) : absDef_436 γ (-c) = -absDef_436 γ c := by
  rw [absDef_436, absDef_436, map_neg, mul_neg]

theorem witt_poly_eq_lem (γ δ : ℤ) (c d : WittVector p S) : absDef_436 (γ + δ) (c * d) = absDef_436 γ c * absDef_436 δ d := by
  simp only [absDef_436, map_mul, LaurentPolynomial.T_add]; ring

def mvpoly_poly_eq_lem_4 (m : ℕ) (a : WittVector p S) : WittVector p S :=
  WittVector.mk p fun j => if j ≤ m then a.coeff j else 0

theorem witt_coeff_mem_lem_2 {m j : ℕ} (a : WittVector p S) (h : j ≤ m) : (mvpoly_poly_eq_lem_4 m a).coeff j = a.coeff j := by
  simp [mvpoly_poly_eq_lem_4, h]

theorem supp_exists_lem_38 {Φ : FilteredRingGrading S} {γ : ℤ} {m : ℕ} {a : WittVector p S} (h : LinearRecurrenceNs54 Φ γ m a) :
    absDef_436 γ (mvpoly_poly_eq_lem_4 m a) ∈ IsWittCoeffIffPred (ideal_exists_of_prime_lem_14 Φ) := by
  rw [coeff_iff_of_witt_lem_6]; intro j
  simp only [mvpoly_poly_eq_lem_4, WittVector.coeff_mk]
  split_ifs with hj
  · exact h j hj
  · exact zero_mem _

theorem witt_subspace_prop_of_witt_coeff_lem_4 {Φ : FilteredRingGrading S} {γ : ℤ} {m : ℕ} {c a : WittVector p S} (h : absDef_436 γ c ∈ IsWittCoeffIffPred (ideal_exists_of_prime_lem_14 Φ))
    (e : ∀ j ≤ m, a.coeff j = c.coeff j) : LinearRecurrenceNs54 Φ γ m a := fun j hj => by
  rw [e j hj]; exact coeff_iff_of_witt_lem_6.1 h j

end MatrixLinearNs62

open MatrixLinearNs62

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : FilteredRingGrading S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

theorem witt_coeff_iff_lem_8 : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b ↔
    ∀ j ≤ m, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff ⟨j, by omega⟩) h
    simpa [TruncatedWittVector.coeff_truncate] using this
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact h i (by omega)

namespace MatrixLinearNs62
theorem coeff_eq_lem_106 {m : ℕ} {a b : WittVector p S} (h : ∀ j ≤ m, a.coeff j = b.coeff j) :
    WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b := witt_coeff_iff_lem_8.2 h
theorem witt_eq_lem_58 (m : ℕ) (a : WittVector p S) :
    WittVector.truncate (m + 1) (mvpoly_poly_eq_lem_4 m a) = WittVector.truncate (m + 1) a :=
  coeff_eq_lem_106 fun j hj => witt_coeff_mem_lem_2 a hj
end MatrixLinearNs62

set_option linter.unusedSectionVars false
theorem LinearRecurrenceNs54.mvpoly_poly_eq_lem_20 : LinearRecurrenceNs54 Φ γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]; exact zero_mem _

theorem LinearRecurrenceNs54.mvpoly_poly_eq_lem : LinearRecurrenceNs54 Φ 0 m (1 : WittVector p S) := fun j _ => by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero]; simpa using Φ.one
  · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj]; exact zero_mem _

theorem LinearRecurrenceNs54.core_arithmetic_eq_lem_216 (ha : LinearRecurrenceNs54 Φ γ m a) (e : γ = δ) : LinearRecurrenceNs54 Φ δ m a := e ▸ ha

theorem LinearRecurrenceNs54.add (ha : LinearRecurrenceNs54 Φ γ m a) (hb : LinearRecurrenceNs54 Φ γ m b) : LinearRecurrenceNs54 Φ γ m (a + b) := by
  refine witt_subspace_prop_of_witt_coeff_lem_4 (c := mvpoly_poly_eq_lem_4 m a + mvpoly_poly_eq_lem_4 m b) ?_ ?_
  · rw [witt_subspace_eq_lem_1726]; exact add_mem (supp_exists_lem_38 ha) (supp_exists_lem_38 hb)
  · refine witt_coeff_iff_lem_8.1 ?_
    rw [map_add, map_add, witt_eq_lem_58, witt_eq_lem_58]

theorem LinearRecurrenceNs54.mvpoly_poly_eq_lem_14 (ha : LinearRecurrenceNs54 Φ γ m a) : LinearRecurrenceNs54 Φ γ m (-a) := by
  refine witt_subspace_prop_of_witt_coeff_lem_4 (c := -mvpoly_poly_eq_lem_4 m a) ?_ ?_
  · rw [witt_eq_lem_48]; exact neg_mem (supp_exists_lem_38 ha)
  · refine witt_coeff_iff_lem_8.1 ?_
    rw [map_neg, map_neg, witt_eq_lem_58]

theorem LinearRecurrenceNs54.mul (ha : LinearRecurrenceNs54 Φ γ m a) (hb : LinearRecurrenceNs54 Φ δ m b) : LinearRecurrenceNs54 Φ (γ + δ) m (a * b) := by
  refine witt_subspace_prop_of_witt_coeff_lem_4 (c := mvpoly_poly_eq_lem_4 m a * mvpoly_poly_eq_lem_4 m b) ?_ ?_
  · rw [witt_poly_eq_lem]; exact mul_mem (supp_exists_lem_38 ha) (supp_exists_lem_38 hb)
  · refine witt_coeff_iff_lem_8.1 ?_
    rw [map_mul, map_mul, witt_eq_lem_58, witt_eq_lem_58]

theorem LinearRecurrenceNs54.pow (ha : LinearRecurrenceNs54 Φ γ m a) (r : ℕ) : LinearRecurrenceNs54 Φ (r * γ) m (a ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact LinearRecurrenceNs54.mvpoly_poly_eq_lem.core_arithmetic_eq_lem_216 (by simp)
  | succ r ih => rw [pow_succ]; exact (ih.mul ha).core_arithmetic_eq_lem_216 (by push_cast; ring)

theorem LinearRecurrenceNs54.core_arithmetic_prop_lem_8 {ι : Type*} {t : Finset ι} {c : ι → WittVector p S} (h : ∀ i ∈ t, LinearRecurrenceNs54 Φ γ m (c i)) :
    LinearRecurrenceNs54 Φ γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 {x : S} (hx : x ∈ Φ.F γ) : LinearRecurrenceNs54 Φ γ m (WittVector.teichmuller p x) := fun j _ => by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.teichmuller_coeff_zero]; simpa using hx
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj]; exact zero_mem _

theorem LinearRecurrenceNs54.mono (hm : Monotone Φ.F) (ha : LinearRecurrenceNs54 Φ γ m a) (h : γ ≤ δ) : LinearRecurrenceNs54 Φ δ m a :=
  fun j hj => hm (mul_le_mul_of_nonneg_right h (by positivity)) (ha j hj)

theorem LinearRecurrenceNs54.IsAbelianHeightsLePred24 {k : Type*} [CommRing k] [Algebra k S] (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0)
    (c : WittVector p k) : LinearRecurrenceNs54 Φ 0 m (IsAbelianHeightsLePred24 p k S c) := fun j _ => by
  rw [WittJetPolynomials.IsAbelianHeightsLePred24, WittVector.map_coeff, zero_mul]; exact hk _

theorem LinearRecurrenceNs54.arithmeticAction {n : ℕ} {k : Type*} [CommRing k] [Algebra k S]
    (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0) (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z : Fin n → WittVector p S} (hz : ∀ i, LinearRecurrenceNs54 Φ γ m (z i)) (i : Fin n) :
    LinearRecurrenceNs54 Φ γ m (arithmeticAction B z i) := by
  simp only [WittJetPolynomials.arithmeticAction, Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun l _ => ((LinearRecurrenceNs54.IsAbelianHeightsLePred24 hk (B i l)).mul (hz l)).core_arithmetic_eq_lem_216 (zero_add γ)

namespace MatrixLinearNs62
theorem coeff_eq_zero_of_witt_lem_2 {x y : WittVector p S} {j : ℕ} (hx : ∀ l < j, x.coeff l = 0)
    (hy : ∀ l < j, y.coeff l = 0) :
    (∀ l < j, (x + y).coeff l = 0) ∧ (x + y).coeff j = x.coeff j + y.coeff j := by
  obtain ⟨u, rfl⟩ : ∃ u, x = WittVector.verschiebung^[j] u := ⟨_, WittVector.eq_iterate_verschiebung hx⟩
  obtain ⟨v, rfl⟩ : ∃ v, y = WittVector.verschiebung^[j] v := ⟨_, WittVector.eq_iterate_verschiebung hy⟩
  rw [← iterate_map_add]
  refine ⟨fun l hl => WittVector.iterate_verschiebung_coeff_eq_zero _ hl, ?_⟩
  have h1 := WittVector.iterate_verschiebung_coeff (u + v) j 0
  have h2 := WittVector.iterate_verschiebung_coeff u j 0
  have h3 := WittVector.iterate_verschiebung_coeff v j 0
  simp only [zero_add] at h1 h2 h3
  rw [h1, h2, h3, WittVector.add_coeff_zero]
end MatrixLinearNs62

theorem core_arithmetic_mem_lem_842 (A : Subring S) (j : ℕ) (ha : ∀ l < j, a.coeff l ∈ A) (hb : ∀ l < j, b.coeff l ∈ A) :
    (a + b).coeff j - a.coeff j - b.coeff j ∈ A := by
  classical
  let P : ℕ → Prop := fun l => l < j
  have IsCoreArithmeticExistsPred526 : ∀ (Q : ℕ → Prop) [DecidablePred Q] (x : WittVector p S) (l : ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l; simp [WittVector.select]
  set c := WittVector.select P a + WittVector.select P b with hc
  have h_step_hyp_61688 : ∀ l, c.coeff l ∈ A := by
    have : c ∈ IsWittCoeffIffPred A := by
      refine add_mem (witt_poly_coeff_iff_lem.2 fun l => ?_) (witt_poly_coeff_iff_lem.2 fun l => ?_) <;>
      · rw [IsCoreArithmeticExistsPred526]; split_ifs with h
        · first | exact ha l h | exact hb l h
        · exact zero_mem _
    exact witt_poly_coeff_iff_lem.1 this
  set a2 := WittVector.select (fun i => ¬P i) a
  set polynomial_rings_eq_lem_4406 := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi : ∀ (x : WittVector p S), ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl; rw [IsCoreArithmeticExistsPred526]; simp [P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + polynomial_rings_eq_lem_4406)) := by
    have matrix_linear_eq_lem_13958 : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have artin_galois_le_lem_2990 : WittVector.select P b + polynomial_rings_eq_lem_4406 = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -matrix_linear_eq_lem_13958 - artin_galois_le_lem_2990
  have hab := MatrixLinearNs62.coeff_eq_zero_of_witt_lem_2 (hi a) (hi b)
  have hcab := MatrixLinearNs62.coeff_eq_zero_of_witt_lem_2 (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · rw [IsCoreArithmeticExistsPred526, if_neg (lt_irrefl j)]
    have h1 : c2.coeff j = c.coeff j := by rw [IsCoreArithmeticExistsPred526]; simp [P]
    have h2 : a2.coeff j = a.coeff j := by rw [IsCoreArithmeticExistsPred526]; simp [P]
    have h3 : polynomial_rings_eq_lem_4406.coeff j = b.coeff j := by rw [IsCoreArithmeticExistsPred526]; simp [P]
    rw [h1, h2, h3]
    convert h_step_hyp_61688 j using 1; ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left; rw [IsCoreArithmeticExistsPred526, if_neg hl]

end WittJetPolynomials
