import Foundations.WittVector.WittMvpolyPoly3

noncomputable section

namespace aux_sym_4781

open aux_sym_6310

theorem aux_mem_lem_2247 {S : Type} [CommRing S] (Φ : aux_sym_6440 S) {a : S} {x : ℤ} (h : a ∈ Φ.F x) (k : ℕ) :
    a ^ k ∈ Φ.F (k * x) := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact Φ.mul ih h

theorem sum_prod_mem_of_finset_lem_9 {S ι : Type} [CommRing S] (Φ : aux_sym_6440 S) (t : Finset ι) (a : ι → S) (w : ι → ℤ)
    (h : ∀ i ∈ t, a i ∈ Φ.F (w i)) : ∏ i ∈ t, a i ∈ Φ.F (∑ i ∈ t, w i) := by
  induction t using Finset.cons_induction with
  | empty => simpa using Φ.one
  | cons i t hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact Φ.mul (h i (Finset.mem_cons_self i t)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

open MvPolynomial

variable {σ R : Type} [CommRing R] (w : σ → ℕ)

def auxDef_8765 (x : ℤ) : AddSubgroup (MvPolynomial σ R) where
  carrier := {P | ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x}
  add_mem' := by
    classical
    intro P Q hP hQ b hb
    rcases Finset.mem_union.mp (support_add hb) with h | h
    exacts [hP b h, hQ b h]
  zero_mem' := by simp
  neg_mem' := by
    intro P hP b hb
    exact hP b (by rwa [support_neg] at hb)

theorem finsupp_iff_of_mvpoly_lem {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ auxDef_8765 w x ↔ ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x :=
  Iff.rfl

theorem aux_mem_lem_1647 (a : R) : C a ∈ auxDef_8765 (σ := σ) w 0 := by
  intro b hb
  rw [C_apply] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp

theorem mvpoly_mem_lem_4 (v : σ) : (X v : MvPolynomial σ R) ∈ auxDef_8765 w (w v) := by
  intro b hb
  rw [X] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

def mvpolyFinsetDef : aux_sym_6440 (MvPolynomial σ R) where
  F := auxDef_8765 w
  one := C_1 (R := R) ▸ aux_mem_lem_1647 w 1
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    rw [map_add, Nat.cast_add]
    exact add_le_add (hP c hc) (hQ d hd)

theorem aux_mono_lem_91 : Monotone (mvpolyFinsetDef (R := R) w).F :=
  fun _ _ hxy _ hP b hb => (hP b hb).trans hxy

theorem iff_of_mvpoly_lem_7 {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ auxDef_8765 w (N : ℤ) ↔ AuxNs5760 w N P := by
  simp only [finsupp_iff_of_mvpoly_lem, AuxNs5760, Nat.cast_le]

theorem finsupp_prod_mem_of_mvpoly_lem {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ auxDef_8765 w' (w v)) (b : σ →₀ ℕ) :
    (b.prod fun v k => φ v ^ k) ∈ auxDef_8765 w' (Finsupp.weight w b) := by
  have h : _ ∈ auxDef_8765 w' _ := sum_prod_mem_of_finset_lem_9 (mvpolyFinsetDef w') b.support (fun v => φ v ^ b v)
    (fun v => (b v * w v : ℕ)) fun v _ => by
      simpa using aux_mem_lem_2247 (mvpolyFinsetDef w') (hφ v) (b v)
  simpa [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum] using h

theorem aeval_mem_of_mvpoly_lem_23 {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ auxDef_8765 w' (w v)) {x : ℤ} {Q : MvPolynomial σ R} (hQ : Q ∈ auxDef_8765 w x) :
    aeval φ Q ∈ auxDef_8765 w' x := by
  rw [Q.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h := (mvpolyFinsetDef w').mul (aux_mem_lem_1647 w' (Q.coeff b))
    (finsupp_prod_mem_of_mvpoly_lem w w' φ hφ b)
  rw [zero_add] at h
  exact aux_mono_lem_91 w' (hQ b hb) h

end aux_sym_4781
