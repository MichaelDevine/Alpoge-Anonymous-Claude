module
public import Proofs.MvPolynomial.MvpolyOptionAeval
public import Proofs.MvPolynomial.MvpolyFinsetAevalEq2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open Module MvPolynomial
variable {k : Type} [Field k] {r t : ℕ}

namespace AuxNs3328

open Classical in
def finsetDef_50 (r t : ℕ) (c : Fin (cardDef_61 r t + 1)) : Finset (Fin (cardDef_61 r t + 1)) :=
  if ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none) then ∅ else
    insert (aux_sym_271 r t (index r t c).2.1 (index r t c).2.1 none)
      (Finset.univ.image fun j => aux_sym_271 r t (index r t c).2.1 (index r t c).2.1 (some (j, true)))

theorem aux_iff_lem_764 (c : Fin (cardDef_61 r t + 1)) :
    finsetDef_50 r t c = ∅ ↔ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none) := by
  unfold finsetDef_50
  split_ifs with h
  · simp [h]
  · simp [h]

theorem aux_sym_10962 {c n : Fin (cardDef_61 r t + 1)} (h : n ∈ finsetDef_50 r t c) :
    n = aux_sym_271 r t (index r t c).2.1 (index r t c).2.1 none ∨
      ∃ j, n = aux_sym_271 r t (index r t c).2.1 (index r t c).2.1 (some (j, true)) := by
  unfold finsetDef_50 at h
  split_ifs at h
  · simp at h
  · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h
    rcases h with h | ⟨j, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, rfl⟩

theorem aux_mem_lem_2695 {c : Fin (cardDef_61 r t + 1)} (hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none)) :
    aux_sym_271 r t (index r t c).2.1 (index r t c).2.1 none ∈ finsetDef_50 r t c := by
  simp [finsetDef_50, hc]

theorem aux_mem_lem_1850 {c : Fin (cardDef_61 r t + 1)} (hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none)) (j : Fin t) :
    aux_sym_271 r t (index r t c).2.1 (index r t c).2.1 (some (j, true)) ∈ finsetDef_50 r t c := by
  simp [finsetDef_50, hc]

theorem aux_eq_lem_4692 {c : Fin (cardDef_61 r t + 1)} (m : Fin (r + 1))
    (h : aux_sym_271 r t (index r t c).1 m (index r t c).2.2 ∈ finsetDef_50 r t c) :
    aux_sym_271 r t (index r t c).1 m (index r t c).2.2 = c := by
  have hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none) := fun hc => by simp [(aux_iff_lem_764 c).2 hc] at h
  rcases aux_sym_10962 h with h' | ⟨j, h'⟩
  · obtain ⟨h1, h2, h3⟩ := aux_sym_10295 h'
    exact absurd ⟨by rw [h1], h3⟩ hc
  · obtain ⟨h1, h2, -⟩ := aux_sym_10295 h'
    rw [h2]
    exact (index r t).symm_apply_apply c

def mvpolySumDef_12 (c : Fin (cardDef_61 r t + 1)) (d : ℕ) (Q : Fin (r + 1) → MvPolynomial (Fin (cardDef_61 r t + 1)) k)
    (κ : Fin t → k) : Fin (cardDef_61 r t + 1) → MvPolynomial (Fin (cardDef_61 r t + 1)) k :=
  ∑ m, Pi.single (aux_sym_271 r t (index r t c).1 m (index r t c).2.2) (Q m * X c) -
    Pi.single c (∑ m, Q m * X (aux_sym_271 r t (index r t c).1 m (index r t c).2.2)) +
    ∑ j, Pi.single (aux_sym_271 r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) (C (κ j) * X c ^ (d + 1)) -
    Pi.single (aux_sym_271 r t (index r t c).2.1 (index r t c).2.1 none) (C (∑ j, κ j) * X c ^ (d + 1))

theorem of_mvpoly_lem_115 (c : Fin (cardDef_61 r t + 1)) (d : ℕ)
    {Q : Fin (r + 1) → MvPolynomial (Fin (cardDef_61 r t + 1)) k} (hQ : ∀ m, (Q m).IsHomogeneous d) (κ : Fin t → k)
    (n : Fin (cardDef_61 r t + 1)) : (mvpolySumDef_12 c d Q κ n).IsHomogeneous (d + 1) := by
  classical
  have hs : ∀ (a : Fin (cardDef_61 r t + 1)) (p : MvPolynomial (Fin (cardDef_61 r t + 1)) k),
      p.IsHomogeneous (d + 1) → (if n = a then p else 0).IsHomogeneous (d + 1) := fun a p hp => by
    split_ifs
    · exact hp
    · exact isHomogeneous_zero _ _ _
  have hX : ∀ m, (Q m * X c).IsHomogeneous (d + 1) := fun m => (hQ m).mul (isHomogeneous_X k c)
  have hX' : ∀ m, (Q m * X (aux_sym_271 r t (index r t c).1 m (index r t c).2.2)).IsHomogeneous (d + 1) :=
    fun m => (hQ m).mul (isHomogeneous_X k _)
  have hκ : ∀ a : k, (C a * X c ^ (d + 1) : MvPolynomial (Fin (cardDef_61 r t + 1)) k).IsHomogeneous (d + 1) :=
    fun a => by simpa using (isHomogeneous_C _ a).mul (isHomogeneous_X_pow c (d + 1))
  simp only [mvpolySumDef_12, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.single_apply]
  refine (((IsHomogeneous.sum _ _ _ fun m _ => hs _ _ (hX m)).sub
    (hs _ _ (IsHomogeneous.sum _ _ _ fun m _ => hX' m))).add
    (IsHomogeneous.sum _ _ _ fun j _ => hs _ _ (hκ _))).sub (hs _ _ (hκ _))

theorem alg_hom_aeval_of_mvpoly_lem_7 {L : Type} [Field L] [Algebra k L] {c : Fin (cardDef_61 r t + 1)}
    (hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none)) (d : ℕ) (Q : Fin (r + 1) → MvPolynomial (Fin (cardDef_61 r t + 1)) k)
    (κ : Fin t → k) {x : Fin (cardDef_61 r t + 1) → L} (y : Fin (cardDef_61 r t + 1) → L) (hxc : x c ≠ 0)
    (h0 : x (aux_sym_271 r t (index r t c).2.1 (index r t c).2.1 none) ≠ 0)
    (hj : ∀ j, x (aux_sym_271 r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) ≠ 0) :
    auxDef_5937 (d + 1) (mvpolySumDef_12 c d Q κ) (finsetDef_50 r t c) c x y =
      ∑ m, aeval x (Q m) * ((x c * y (aux_sym_271 r t (index r t c).1 m (index r t c).2.2) -
          x (aux_sym_271 r t (index r t c).1 m (index r t c).2.2) * y c) / x c ^ (d + 2)) +
        ∑ j, algebraMap k L (κ j) *
          (y (aux_sym_271 r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) /
              x (aux_sym_271 r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) -
            y (aux_sym_271 r t (index r t c).2.1 (index r t c).2.1 none) /
              x (aux_sym_271 r t (index r t c).2.1 (index r t c).2.1 none)) := by
  classical
  have hw : ∀ m, (if aux_sym_271 r t (index r t c).1 m (index r t c).2.2 ∈ finsetDef_50 r t c then
      x c / x (aux_sym_271 r t (index r t c).1 m (index r t c).2.2) else 1) = 1 := fun m => by
    split_ifs with h
    · rw [aux_eq_lem_4692 m h, div_self hxc]
    · rfl
  have hcc : (if c ∈ finsetDef_50 r t c then x c / x c else 1) = 1 := by split_ifs <;> simp [hxc]
  simp only [mvpolySumDef_12, eq_of_mvpoly_lem_170, eq_of_mvpoly_lem_29, sum_eq_of_mvpoly_finset_lem, aeval_eq_of_mvpoly_lem_98, hw, hcc,
    if_pos (aux_mem_lem_2695 hc), if_pos (aux_mem_lem_1850 hc _), map_mul, map_sum, map_pow,
    aeval_X, aeval_C, mul_one]
  simp only [Finset.sum_mul, Finset.sum_div]
  rw [show ∀ A B C D : L, A - B + C - D = (A - B) + (C - D) by intros; ring, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    field_simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    have := hj j
    field_simp
    ring

end AuxNs3328
end AuxNs3019.AuxNs3294
