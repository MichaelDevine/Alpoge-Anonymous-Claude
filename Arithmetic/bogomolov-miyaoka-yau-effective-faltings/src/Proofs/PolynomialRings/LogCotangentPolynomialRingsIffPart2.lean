module
public import Proofs.PolynomialRings.LogCotangentArtinGalois50
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart9

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r t : ℕ}

namespace PolynomialRingsNs1118

open Classical in
def IsPolynomialRingsIffPred8 (r t : ℕ) (c : Fin (cardDef_44 r t + 1)) : Finset (Fin (cardDef_44 r t + 1)) :=
  if ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none) then ∅ else
    insert (artinGaloisDef_50 r t (index r t c).2.1 (index r t c).2.1 none)
      (Finset.univ.image fun j => artinGaloisDef_50 r t (index r t c).2.1 (index r t c).2.1 (some (j, true)))

theorem polynomial_rings_iff_lem_200 (c : Fin (cardDef_44 r t + 1)) :
    IsPolynomialRingsIffPred8 r t c = ∅ ↔ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none) := by
  unfold IsPolynomialRingsIffPred8
  split_ifs with h
  · simp [h]
  · simp [h]

theorem polynomial_rings_exists_lem_844 {c n : Fin (cardDef_44 r t + 1)} (h : n ∈ IsPolynomialRingsIffPred8 r t c) :
    n = artinGaloisDef_50 r t (index r t c).2.1 (index r t c).2.1 none ∨
      ∃ j, n = artinGaloisDef_50 r t (index r t c).2.1 (index r t c).2.1 (some (j, true)) := by
  unfold IsPolynomialRingsIffPred8 at h
  split_ifs at h
  · simp at h
  · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h
    rcases h with h | ⟨j, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, rfl⟩

theorem polynomial_rings_mem_lem_624 {c : Fin (cardDef_44 r t + 1)} (hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none)) :
    artinGaloisDef_50 r t (index r t c).2.1 (index r t c).2.1 none ∈ IsPolynomialRingsIffPred8 r t c := by
  simp [IsPolynomialRingsIffPred8, hc]

theorem polynomial_rings_mem_lem_424 {c : Fin (cardDef_44 r t + 1)} (hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none)) (j : Fin t) :
    artinGaloisDef_50 r t (index r t c).2.1 (index r t c).2.1 (some (j, true)) ∈ IsPolynomialRingsIffPred8 r t c := by
  simp [IsPolynomialRingsIffPred8, hc]

theorem polynomial_rings_eq_lem_2012 {c : Fin (cardDef_44 r t + 1)} (m : Fin (r + 1))
    (h : artinGaloisDef_50 r t (index r t c).1 m (index r t c).2.2 ∈ IsPolynomialRingsIffPred8 r t c) :
    artinGaloisDef_50 r t (index r t c).1 m (index r t c).2.2 = c := by
  have hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none) := fun hc => by simp [(polynomial_rings_iff_lem_200 c).2 hc] at h
  rcases polynomial_rings_exists_lem_844 h with h' | ⟨j, h'⟩
  · obtain ⟨h1, h2, h3⟩ := inj_prop_lem_228 h'
    exact absurd ⟨by rw [h1], h3⟩ hc
  · obtain ⟨h1, h2, -⟩ := inj_prop_lem_228 h'
    rw [h2]
    exact (index r t).symm_apply_apply c

def mvpolyPolyMvpolyDef_74 (c : Fin (cardDef_44 r t + 1)) (d : ℕ) (Q : Fin (r + 1) → MvPolynomial (Fin (cardDef_44 r t + 1)) k)
    (κ : Fin t → k) : Fin (cardDef_44 r t + 1) → MvPolynomial (Fin (cardDef_44 r t + 1)) k :=
  ∑ m, Pi.single (artinGaloisDef_50 r t (index r t c).1 m (index r t c).2.2) (Q m * X c) -
    Pi.single c (∑ m, Q m * X (artinGaloisDef_50 r t (index r t c).1 m (index r t c).2.2)) +
    ∑ j, Pi.single (artinGaloisDef_50 r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) (C (κ j) * X c ^ (d + 1)) -
    Pi.single (artinGaloisDef_50 r t (index r t c).2.1 (index r t c).2.1 none) (C (∑ j, κ j) * X c ^ (d + 1))

theorem polynomial_rings_prop_of_mvpoly_poly_lem_316 (c : Fin (cardDef_44 r t + 1)) (d : ℕ)
    {Q : Fin (r + 1) → MvPolynomial (Fin (cardDef_44 r t + 1)) k} (hQ : ∀ m, (Q m).IsHomogeneous d) (κ : Fin t → k)
    (n : Fin (cardDef_44 r t + 1)) : (mvpolyPolyMvpolyDef_74 c d Q κ n).IsHomogeneous (d + 1) := by
  classical
  have hs : ∀ (a : Fin (cardDef_44 r t + 1)) (p : MvPolynomial (Fin (cardDef_44 r t + 1)) k),
      p.IsHomogeneous (d + 1) → (if n = a then p else 0).IsHomogeneous (d + 1) := fun a p hp => by
    split_ifs
    · exact hp
    · exact isHomogeneous_zero _ _ _
  have hX : ∀ m, (Q m * X c).IsHomogeneous (d + 1) := fun m => (hQ m).mul (isHomogeneous_X k c)
  have hX' : ∀ m, (Q m * X (artinGaloisDef_50 r t (index r t c).1 m (index r t c).2.2)).IsHomogeneous (d + 1) :=
    fun m => (hQ m).mul (isHomogeneous_X k _)
  have hκ : ∀ a : k, (C a * X c ^ (d + 1) : MvPolynomial (Fin (cardDef_44 r t + 1)) k).IsHomogeneous (d + 1) :=
    fun a => by simpa using (isHomogeneous_C _ a).mul (isHomogeneous_X_pow c (d + 1))
  simp only [mvpolyPolyMvpolyDef_74, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.single_apply]
  refine (((IsHomogeneous.sum _ _ _ fun m _ => hs _ _ (hX m)).sub
    (hs _ _ (IsHomogeneous.sum _ _ _ fun m _ => hX' m))).add
    (IsHomogeneous.sum _ _ _ fun j _ => hs _ _ (hκ _))).sub (hs _ _ (hκ _))

theorem polynomial_rings_prop_of_mvpoly_poly_lem_542 {L : Type} [Field L] [Algebra k L] {c : Fin (cardDef_44 r t + 1)}
    (hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none)) (d : ℕ) (Q : Fin (r + 1) → MvPolynomial (Fin (cardDef_44 r t + 1)) k)
    (κ : Fin t → k) {x : Fin (cardDef_44 r t + 1) → L} (y : Fin (cardDef_44 r t + 1) → L) (hxc : x c ≠ 0)
    (h0 : x (artinGaloisDef_50 r t (index r t c).2.1 (index r t c).2.1 none) ≠ 0)
    (hj : ∀ j, x (artinGaloisDef_50 r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) ≠ 0) :
    logValue (d + 1) (mvpolyPolyMvpolyDef_74 c d Q κ) (IsPolynomialRingsIffPred8 r t c) c x y =
      ∑ m, aeval x (Q m) * ((x c * y (artinGaloisDef_50 r t (index r t c).1 m (index r t c).2.2) -
          x (artinGaloisDef_50 r t (index r t c).1 m (index r t c).2.2) * y c) / x c ^ (d + 2)) +
        ∑ j, algebraMap k L (κ j) *
          (y (artinGaloisDef_50 r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) /
              x (artinGaloisDef_50 r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) -
            y (artinGaloisDef_50 r t (index r t c).2.1 (index r t c).2.1 none) /
              x (artinGaloisDef_50 r t (index r t c).2.1 (index r t c).2.1 none)) := by
  classical
  have hw : ∀ m, (if artinGaloisDef_50 r t (index r t c).1 m (index r t c).2.2 ∈ IsPolynomialRingsIffPred8 r t c then
      x c / x (artinGaloisDef_50 r t (index r t c).1 m (index r t c).2.2) else 1) = 1 := fun m => by
    split_ifs with h
    · rw [polynomial_rings_eq_lem_2012 m h, div_self hxc]
    · rfl
  have hcc : (if c ∈ IsPolynomialRingsIffPred8 r t c then x c / x c else 1) = 1 := by split_ifs <;> simp [hxc]
  simp only [mvpolyPolyMvpolyDef_74, polynomial_rings_eq_of_mvpoly_poly_lem_764, polynomial_rings_eq_of_mvpoly_poly_lem_154, sum_mem_of_mvpoly_poly_lem_6, polynomial_rings_mem_of_mvpoly_poly_lem_98, hw, hcc,
    if_pos (polynomial_rings_mem_lem_624 hc), if_pos (polynomial_rings_mem_lem_424 hc _), map_mul, map_sum, map_pow,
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

end PolynomialRingsNs1118
end Corollaries.LogCotangent
