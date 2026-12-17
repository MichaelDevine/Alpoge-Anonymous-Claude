module
public import Proofs.MvPolynomial.MvpolyMatrixLinearMap

@[expose] public section

universe u

namespace aux_sym_5167.aux_sym_6953.AuxNs41

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {ι B : Type*} [CommRing B]

private lemma eq_of_mvpoly_lem_292 {φ ψ : MvPolynomial ι B} {n m : ℕ}
    (hφ : φ.IsHomogeneous n) (h : n ≤ m) :
    homogeneousComponent m (φ * ψ) = φ * homogeneousComponent (m - n) ψ := by
  rw [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_left_mem_of_le (homogeneousSubmodule ι B) hφ h

private lemma eq_zero_of_mvpoly_lem_18 {φ ψ : MvPolynomial ι B} {n m : ℕ}
    (hφ : φ.IsHomogeneous n) (h : m < n) : homogeneousComponent m (φ * ψ) = 0 := by
  rw [← decomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_left_mem_of_not_le (homogeneousSubmodule ι B) hφ
    (not_le.2 h)

private noncomputable def mvpolySubmoduleDef (e : ℤ) : Submodule B (MvPolynomial ι B) :=
  if 0 ≤ e then homogeneousSubmodule ι B e.toNat else ⊥

private lemma aux_iff_lem_1640 (C : AuxNs5437 ι B) {j : ℕ} {d : ℤ}
    {v : Fin (C.rank j) → MvPolynomial ι B} :
    v ∈ C.aux_sym_2433 j d ↔ ∀ l, v l ∈ mvpolySubmoduleDef (d - C.twist j l) := by
  simp [AuxNs5437.aux_sym_2433, mvpolySubmoduleDef, Submodule.mem_pi]

private lemma of_mvpoly_lem_305 {e : ℤ} {p : MvPolynomial ι B}
    (hp : p ∈ mvpolySubmoduleDef e) (he : 0 ≤ e) : p.IsHomogeneous e.toNat := by
  simpa [mvpolySubmoduleDef, he] using hp

private lemma eq_zero_of_mvpoly_lem_32 {e : ℤ} {p : MvPolynomial ι B}
    (hp : p ∈ mvpolySubmoduleDef e) (he : e < 0) : p = 0 := by
  simpa [mvpolySubmoduleDef, not_le.2 he] using hp

private lemma aux_sym_9079 {a p : MvPolynomial ι B} {s t d : ℤ}
    (ha : a ≠ 0 → ∃ n : ℕ, (n : ℤ) = s - t ∧ a.IsHomogeneous n)
    (hp : p ∈ mvpolySubmoduleDef (d - s)) : a * p ∈ mvpolySubmoduleDef (d - t) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  obtain ⟨n, hn, hna⟩ := ha ha0
  rcases lt_or_ge (d - s) 0 with hs | hs
  · simp [eq_zero_of_mvpoly_lem_32 hp hs]
  have hpe := of_mvpoly_lem_305 hp hs
  have ht : 0 ≤ d - t := by omega
  simp only [mvpolySubmoduleDef, ht, ↓reduceIte, mem_homogeneousSubmodule]
  convert hna.mul hpe using 1
  omega

private lemma aux_sym_902 (C : AuxNs5437 ι B) (j : ℕ) {d : ℤ}
    {v : Fin (C.rank (j + 1)) → MvPolynomial ι B} (aux_sym_6589 : v ∈ C.aux_sym_2433 (j + 1) d) :
    (C.diff j).mulVec v ∈ C.aux_sym_2433 j d := by
  rw [aux_iff_lem_1640] at aux_sym_6589 ⊢
  intro k
  rw [Matrix.mulVec, dotProduct]
  exact Submodule.sum_mem _ fun l _ ↦ aux_sym_9079 (C.homogeneous j k l) (aux_sym_6589 l)

private lemma matrix_eq_of_mvpoly_lem_4 (C : AuxNs5437 ι B) (j : ℕ) {d : ℤ}
    {v : Fin (C.rank (j + 1)) → MvPolynomial ι B} (aux_sym_6589 : v ∈ C.aux_sym_2433 (j + 1) d)
    {u : Fin (C.rank (j + 2)) → MvPolynomial ι B} (hu : (C.diff (j + 1)).mulVec u = v) :
    ∃ u' ∈ C.aux_sym_2433 (j + 2) d, (C.diff (j + 1)).mulVec u' = v := by
  classical
  set u' : Fin (C.rank (j + 2)) → MvPolynomial ι B := fun l ↦
    if 0 ≤ d - C.twist (j + 2) l then homogeneousComponent (d - C.twist (j + 2) l).toNat (u l)
    else 0
  have hmem : u' ∈ C.aux_sym_2433 (j + 2) d := by
    rw [aux_iff_lem_1640]
    intro l
    by_cases hl : 0 ≤ d - C.twist (j + 2) l
    · simp only [u', hl, ↓reduceIte, mvpolySubmoduleDef, mem_homogeneousSubmodule]
      exact homogeneousComponent_isHomogeneous _ _
    · simp only [u', hl, ↓reduceIte]
      exact zero_mem _
  refine ⟨u', hmem, funext fun k ↦ ?_⟩
  have h_step_10227 := (aux_iff_lem_1640 C).1 aux_sym_6589 k
  have hwk := (aux_iff_lem_1640 C).1 (aux_sym_902 C (j + 1) hmem) k
  rcases lt_or_ge (d - C.twist (j + 1) k) 0 with hk | hk
  · rw [eq_zero_of_mvpoly_lem_32 hwk hk, eq_zero_of_mvpoly_lem_32 h_step_10227 hk]
  rw [← homogeneousComponent_eq_self (of_mvpoly_lem_305 h_step_10227 hk), ← hu]
  simp only [Matrix.mulVec, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rcases eq_or_ne (C.diff (j + 1) k l) 0 with h0 | h0
  · simp [h0]
  obtain ⟨n, hn, aux_sym_8910⟩ := C.homogeneous (j + 1) k l h0
  replace hn : (n : ℤ) = C.twist (j + 2) l - C.twist (j + 1) k := hn
  rcases lt_or_ge (d - C.twist (j + 1) k).toNat n with hlt | hle
  · have hl : ¬0 ≤ d - C.twist (j + 2) l := by omega
    rw [eq_zero_of_mvpoly_lem_18 aux_sym_8910 hlt]
    simp only [u', hl, ↓reduceIte, mul_zero]
  · have hl : 0 ≤ d - C.twist (j + 2) l := by omega
    rw [eq_of_mvpoly_lem_292 aux_sym_8910 hle]
    simp only [u', hl, ↓reduceIte]
    congr 3
    omega

theorem aux_lem_25716 : matrixDef_183.{u} := by
  intro ι B _ _ C j
  refine ⟨fun d v aux_sym_6589 ↦ aux_sym_902 C j aux_sym_6589, fun d₀ ↦ ⟨fun h d hd v aux_sym_6589 aux_sym_10642 ↦ ?_, ?_⟩⟩
  · obtain ⟨u, hu⟩ := h d hd v aux_sym_6589 aux_sym_10642
    exact matrix_eq_of_mvpoly_lem_4 C j aux_sym_6589 hu
  · intro h d hd v aux_sym_6589 aux_sym_10642
    obtain ⟨u, -, hu⟩ := h d hd v aux_sym_6589 aux_sym_10642
    exact ⟨u, hu⟩

end aux_sym_5167.aux_sym_6953.AuxNs41
