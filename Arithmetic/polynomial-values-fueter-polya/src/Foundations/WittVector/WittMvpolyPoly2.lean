module
public import Foundations.MvPolynomial.MvpolyPolyAlgHomEq

@[expose] public section

noncomputable section
namespace aux_sym_6310
open MvPolynomial
open scoped Polynomial ENNReal

namespace AuxNs199
variable {p : ℕ} [Fact p.Prime]

def aux_decl_176 {S : Type*} [CommRing S] (x : S) (a : WittVector p S) : WittVector p S :=
  WittVector.mk p fun j => x ^ p ^ j * a.coeff j

theorem witt_eq_of_ring_hom_lem_14 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R)
    (a : WittVector p R) : WittVector.map f (aux_decl_176 x a) = aux_decl_176 (f x) (WittVector.map f a) := by
  ext j; simp [aux_decl_176, WittVector.map_coeff]

theorem witt_eq_of_mvpoly_lem_4 {σ : Type*} (x : MvPolynomial σ ℚ) (a : WittVector p (MvPolynomial σ ℚ)) :
    WittVector.teichmuller p x * a = aux_decl_176 x a := by
  apply (WittVector.ghostMap.bijective_of_invertible p (MvPolynomial σ ℚ)).1
  rw [map_mul]
  ext1 n
  simp only [Pi.mul_apply, WittVector.ghostMap_apply, WittVector.ghostComponent_teichmuller]
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, aux_decl_176, WittVector.coeff_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have e : (x ^ p ^ i) ^ p ^ (n - i) = x ^ p ^ n := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hi']
  rw [mul_pow, e]; ring

theorem witt_eq_of_mvpoly_lem {σ : Type*} (x : MvPolynomial σ ℤ) (a : WittVector p (MvPolynomial σ ℤ)) :
    WittVector.teichmuller p x * a = aux_decl_176 x a := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  rw [map_mul, WittVector.map_teichmuller, witt_eq_of_ring_hom_lem_14, witt_eq_of_mvpoly_lem_4]

theorem witt_eq_lem_12 {S : Type*} [CommRing S] (x : S) (a : WittVector p S) :
    WittVector.teichmuller p x * a = aux_decl_176 x a := by
  let f : MvPolynomial (Option ℕ) ℤ →+* S :=
    MvPolynomial.eval₂Hom (Int.castRingHom S) fun o => o.elim x a.coeff
  have hx : f (X none) = x := by simp [f]
  have ha : WittVector.map f (WittVector.mk p fun i => (X (some i) : MvPolynomial (Option ℕ) ℤ)) = a := by
    ext i; simp [f, WittVector.map_coeff]
  have := congrArg (WittVector.map f)
    (witt_eq_of_mvpoly_lem (p := p) (X none : MvPolynomial (Option ℕ) ℤ) (WittVector.mk p fun i => X (some i)))
  rwa [map_mul, WittVector.map_teichmuller, witt_eq_of_ring_hom_lem_14, hx, ha] at this

end AuxNs199

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : aux_sym_6440 S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

theorem witt_coeff_eq_lem_31 (x : S) (a : WittVector p S) (j : ℕ) :
    (WittVector.teichmuller p x * a).coeff j = x ^ p ^ j * a.coeff j := by
  rw [AuxNs199.witt_eq_lem_12]; simp [AuxNs199.aux_decl_176]

namespace AuxNs199
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]

def aux_decl_935 (Φ : aux_sym_6440 S) : Subring (LaurentPolynomial S) where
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

theorem aux_iff_lem_566 {Φ : aux_sym_6440 S} (x : ℤ) (s : S) :
    AddMonoidAlgebra.single x s ∈ aux_decl_935 Φ ↔ s ∈ Φ.F x := by
  constructor
  · intro h; have := h x
    rwa [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
  · intro h y
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with e
    · subst e; exact h
    · exact zero_mem _

def aux_sym_5599 (A : Subring S) : Subring (WittVector p S) := (WittVector.map A.subtype).range

theorem coeff_iff_of_witt_subring_lem {A : Subring S} {w : WittVector p S} : w ∈ aux_sym_5599 A ↔ ∀ j, w.coeff j ∈ A := by
  constructor
  · rintro ⟨v, rfl⟩ j; rw [WittVector.map_coeff]; exact (v.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨w.coeff j, h j⟩, ?_⟩
    ext j; simp [WittVector.map_coeff]

def aux_sym_8248 (γ : ℤ) (c : WittVector p S) : WittVector p (LaurentPolynomial S) :=
  WittVector.teichmuller p (LaurentPolynomial.T γ) * WittVector.map LaurentPolynomial.C c

theorem coeff_iff_of_witt_lem_6 {Φ : aux_sym_6440 S} {γ : ℤ} {c : WittVector p S} :
    aux_sym_8248 γ c ∈ aux_sym_5599 (aux_decl_935 Φ) ↔ ∀ j, c.coeff j ∈ Φ.F (γ * (p : ℤ) ^ j) := by
  rw [coeff_iff_of_witt_subring_lem]
  refine forall_congr' fun j => ?_
  rw [aux_sym_8248, witt_coeff_eq_lem_31, WittVector.map_coeff, LaurentPolynomial.T_pow, mul_comm,
    ← LaurentPolynomial.single_eq_C_mul_T, aux_iff_lem_566]
  have e : ((p ^ j : ℕ) : ℤ) * γ = γ * (p : ℤ) ^ j := by push_cast; ring
  rw [e]

theorem aux_eq_lem_7971 (γ : ℤ) (c d : WittVector p S) : aux_sym_8248 γ (c + d) = aux_sym_8248 γ c + aux_sym_8248 γ d := by
  simp [aux_sym_8248, mul_add]

theorem eq_of_witt_lem_7 (γ : ℤ) (c : WittVector p S) : aux_sym_8248 γ (-c) = -aux_sym_8248 γ c := by
  rw [aux_sym_8248, aux_sym_8248, map_neg, mul_neg]

theorem aux_lem_8076 (γ δ : ℤ) (c d : WittVector p S) : aux_sym_8248 (γ + δ) (c * d) = aux_sym_8248 γ c * aux_sym_8248 δ d := by
  simp only [aux_sym_8248, map_mul, LaurentPolynomial.T_add]; ring

def aux_sym_79 (m : ℕ) (a : WittVector p S) : WittVector p S :=
  WittVector.mk p fun j => if j ≤ m then a.coeff j else 0

theorem coeff_eq_of_witt_lem_8 {m j : ℕ} (a : WittVector p S) (h : j ≤ m) : (aux_sym_79 m a).coeff j = a.coeff j := by
  simp [aux_sym_79, h]

theorem aux_lem_22578 {Φ : aux_sym_6440 S} {γ : ℤ} {m : ℕ} {a : WittVector p S} (h : aux_sym_3264 Φ γ m a) :
    aux_sym_8248 γ (aux_sym_79 m a) ∈ aux_sym_5599 (aux_decl_935 Φ) := by
  rw [coeff_iff_of_witt_lem_6]; intro j
  simp only [aux_sym_79, WittVector.coeff_mk]
  split_ifs with hj
  · exact h j hj
  · exact zero_mem _

theorem of_witt_coeff_lem {Φ : aux_sym_6440 S} {γ : ℤ} {m : ℕ} {c a : WittVector p S} (h : aux_sym_8248 γ c ∈ aux_sym_5599 (aux_decl_935 Φ))
    (e : ∀ j ≤ m, a.coeff j = c.coeff j) : aux_sym_3264 Φ γ m a := fun j hj => by
  rw [e j hj]; exact coeff_iff_of_witt_lem_6.1 h j

end AuxNs199

open AuxNs199

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : aux_sym_6440 S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

theorem witt_coeff_iff_lem_4 : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b ↔
    ∀ j ≤ m, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff ⟨j, by omega⟩) h
    simpa [TruncatedWittVector.coeff_truncate] using this
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact h i (by omega)

namespace AuxNs199
theorem aux_eq_lem_1625 {m : ℕ} {a b : WittVector p S} (h : ∀ j ≤ m, a.coeff j = b.coeff j) :
    WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b := witt_coeff_iff_lem_4.2 h
theorem witt_eq_lem_8 (m : ℕ) (a : WittVector p S) :
    WittVector.truncate (m + 1) (aux_sym_79 m a) = WittVector.truncate (m + 1) a :=
  aux_eq_lem_1625 fun j hj => coeff_eq_of_witt_lem_8 a hj
end AuxNs199

set_option linter.unusedSectionVars false
theorem aux_sym_3264.aux_sym_256 : aux_sym_3264 Φ γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]; exact zero_mem _

theorem aux_sym_3264.aux_sym_62 : aux_sym_3264 Φ 0 m (1 : WittVector p S) := fun j _ => by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero]; simpa using Φ.one
  · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj]; exact zero_mem _

theorem aux_sym_3264.aux_lem_439 (ha : aux_sym_3264 Φ γ m a) (e : γ = δ) : aux_sym_3264 Φ δ m a := e ▸ ha

theorem aux_sym_3264.add (ha : aux_sym_3264 Φ γ m a) (hb : aux_sym_3264 Φ γ m b) : aux_sym_3264 Φ γ m (a + b) := by
  refine of_witt_coeff_lem (c := aux_sym_79 m a + aux_sym_79 m b) ?_ ?_
  · rw [aux_eq_lem_7971]; exact add_mem (aux_lem_22578 ha) (aux_lem_22578 hb)
  · refine witt_coeff_iff_lem_4.1 ?_
    rw [map_add, map_add, witt_eq_lem_8, witt_eq_lem_8]

theorem aux_sym_3264.aux_sym_191 (ha : aux_sym_3264 Φ γ m a) : aux_sym_3264 Φ γ m (-a) := by
  refine of_witt_coeff_lem (c := -aux_sym_79 m a) ?_ ?_
  · rw [eq_of_witt_lem_7]; exact neg_mem (aux_lem_22578 ha)
  · refine witt_coeff_iff_lem_4.1 ?_
    rw [map_neg, map_neg, witt_eq_lem_8]

theorem aux_sym_3264.mul (ha : aux_sym_3264 Φ γ m a) (hb : aux_sym_3264 Φ δ m b) : aux_sym_3264 Φ (γ + δ) m (a * b) := by
  refine of_witt_coeff_lem (c := aux_sym_79 m a * aux_sym_79 m b) ?_ ?_
  · rw [aux_lem_8076]; exact mul_mem (aux_lem_22578 ha) (aux_lem_22578 hb)
  · refine witt_coeff_iff_lem_4.1 ?_
    rw [map_mul, map_mul, witt_eq_lem_8, witt_eq_lem_8]

theorem aux_sym_3264.pow (ha : aux_sym_3264 Φ γ m a) (r : ℕ) : aux_sym_3264 Φ (r * γ) m (a ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact aux_sym_3264.aux_sym_62.aux_lem_439 (by simp)
  | succ r ih => rw [pow_succ]; exact (ih.mul ha).aux_lem_439 (by push_cast; ring)

theorem aux_sym_3264.aux_sym_39 {ι : Type*} {t : Finset ι} {c : ι → WittVector p S} (h : ∀ i ∈ t, aux_sym_3264 Φ γ m (c i)) :
    aux_sym_3264 Φ γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact aux_sym_3264.aux_sym_256
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem aux_sym_3264.aux_sym_8355 {x : S} (hx : x ∈ Φ.F γ) : aux_sym_3264 Φ γ m (WittVector.teichmuller p x) := fun j _ => by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.teichmuller_coeff_zero]; simpa using hx
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj]; exact zero_mem _

theorem aux_sym_3264.mono (hm : Monotone Φ.F) (ha : aux_sym_3264 Φ γ m a) (h : γ ≤ δ) : aux_sym_3264 Φ δ m a :=
  fun j hj => hm (mul_le_mul_of_nonneg_right h (by positivity)) (ha j hj)

theorem aux_sym_3264.aux_sym_2745 {k : Type*} [CommRing k] [Algebra k S] (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0)
    (c : WittVector p k) : aux_sym_3264 Φ 0 m (aux_sym_2745 p k S c) := fun j _ => by
  rw [aux_sym_6310.aux_sym_2745, WittVector.map_coeff, zero_mul]; exact hk _

theorem aux_sym_3264.aux_sym_47 {n : ℕ} {k : Type*} [CommRing k] [Algebra k S]
    (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0) (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z : Fin n → WittVector p S} (hz : ∀ i, aux_sym_3264 Φ γ m (z i)) (i : Fin n) :
    aux_sym_3264 Φ γ m (aux_sym_47 B z i) := by
  simp only [aux_sym_6310.aux_sym_47, Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact aux_sym_3264.aux_sym_39 fun l _ => ((aux_sym_3264.aux_sym_2745 hk (B i l)).mul (hz l)).aux_lem_439 (zero_add γ)

namespace AuxNs199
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
end AuxNs199

theorem aux_mem_lem_1764 (A : Subring S) (j : ℕ) (ha : ∀ l < j, a.coeff l ∈ A) (hb : ∀ l < j, b.coeff l ∈ A) :
    (a + b).coeff j - a.coeff j - b.coeff j ∈ A := by
  classical
  let P : ℕ → Prop := fun l => l < j
  have aux_sym_10991 : ∀ (Q : ℕ → Prop) [DecidablePred Q] (x : WittVector p S) (l : ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l; simp [WittVector.select]
  set c := WittVector.select P a + WittVector.select P b with hc
  have h_step_54585 : ∀ l, c.coeff l ∈ A := by
    have : c ∈ aux_sym_5599 A := by
      refine add_mem (coeff_iff_of_witt_subring_lem.2 fun l => ?_) (coeff_iff_of_witt_subring_lem.2 fun l => ?_) <;>
      · rw [aux_sym_10991]; split_ifs with h
        · first | exact ha l h | exact hb l h
        · exact zero_mem _
    exact coeff_iff_of_witt_subring_lem.1 this
  set a2 := WittVector.select (fun i => ¬P i) a
  set aux_sym_6691 := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi : ∀ (x : WittVector p S), ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl; rw [aux_sym_10991]; simp [P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + aux_sym_6691)) := by
    have aux_sym_10896 : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have aux_sym_8738 : WittVector.select P b + aux_sym_6691 = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -aux_sym_10896 - aux_sym_8738
  have hab := AuxNs199.coeff_eq_zero_of_witt_lem_2 (hi a) (hi b)
  have hcab := AuxNs199.coeff_eq_zero_of_witt_lem_2 (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · rw [aux_sym_10991, if_neg (lt_irrefl j)]
    have h1 : c2.coeff j = c.coeff j := by rw [aux_sym_10991]; simp [P]
    have h2 : a2.coeff j = a.coeff j := by rw [aux_sym_10991]; simp [P]
    have h3 : aux_sym_6691.coeff j = b.coeff j := by rw [aux_sym_10991]; simp [P]
    rw [h1, h2, h3]
    convert h_step_54585 j using 1; ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left; rw [aux_sym_10991, if_neg hl]

end aux_sym_6310
