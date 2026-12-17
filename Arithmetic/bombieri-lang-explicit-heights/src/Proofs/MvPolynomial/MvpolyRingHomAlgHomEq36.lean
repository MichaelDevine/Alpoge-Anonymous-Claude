import Proofs.MvPolynomial.MvpolyComputableFinset7

noncomputable section

namespace aux_sym_5167.AuxNs5782.AuxNs2384

open MvPolynomial V.aux_sym_956 V.aux_sym_7037 Height

theorem aeval_eq_of_mvpoly_ring_hom_lem_11 {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (w : σ → R)
    (P : MvPolynomial σ ℤ) : f (aeval w P) = aeval (f ∘ w) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

def mvpolyListDef_2 (T : List ℕ) (D : AuxNs44) : MvPolynomial ℕ ℤ := D.val (aux_sym_357 T X)

theorem aeval_eq_of_list_lem {E : Type} [CommRing E] (T : List ℕ) (D : AuxNs44) (w : ℕ → E) :
    aeval w (mvpolyListDef_2 T D) = D.val (aux_sym_357 T w) := by
  have hX : ((aeval w : MvPolynomial ℕ ℤ →ₐ[ℤ] E) : MvPolynomial ℕ ℤ →+* E) ∘ X = w :=
    funext fun i => aeval_X w i
  have h := aux_eq_lem_13763 ((aeval w : MvPolynomial ℕ ℤ →ₐ[ℤ] E) : MvPolynomial ℕ ℤ →+* E) (aux_sym_357 T X) D
  rw [eq_of_list_lem_32 _ (map_zero _), hX] at h
  exact h

def aux_sym_5996 {F : Type} [Zero F] {N : ℕ} (y : Fin N → F) (l : ℕ) : F := if h : l < N then y ⟨l, h⟩ else 0

theorem list_eq_lem_8 {F : Type} [Zero F] {N : ℕ} (y : Fin N → F) : aux_sym_357 (List.range N) (aux_sym_5996 y) = aux_sym_5996 y := by
  funext l
  rw [list_lem_14]
  split_ifs with h
  · rfl
  · simp [aux_sym_5996, h]

variable {c : AuxNs5881} {N : ℕ} {T : List ℕ} {η x : ℕ → ℂ}

theorem list_eq_of_ring_hom_complex_lem {F : Type} [Field F] (i : F →+* ℂ) {y : Fin N → F} (hy : ∀ j, i (y j) = x j) :
    i ∘ aux_sym_5996 y = aux_sym_357 (List.range N) x := by
  funext l
  rw [Function.comp_apply, list_lem_14, aux_sym_5996]
  split_ifs with h
  · exact hy _
  · exact map_zero i

theorem of_ring_hom_complex_lem {e : ℕ} {F : Type} [Field F] (i : F →+* ℂ) (u : Fin T.length → F)
    (hu : ∀ l, i (u l) = x (T.get l)) (h : aux_sym_6190 e u) : AuxNs2918 e T x := by
  obtain ⟨H, hH, hb, h0⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have h1 := congrArg i h0
  rw [aeval_eq_of_mvpoly_ring_hom_lem_11, map_zero] at h1
  rw [← h1]
  congr 2
  funext l
  exact (hu l).symm

theorem aux_lem_11653 (hC : MvpolyMatrixDetStruct3) (hB : AuxNs3435) (aux_sym_6589 : c.AuxNs91 N T η) {e : ℕ}
    (he : size c.1 ≤ e) (hD : c.1.val (aux_sym_357 T x) = 0) : AuxNs2918 e T x := by
  let v : ℕ → MvPolynomial (Fin T.length) ℤ := fun k => if h : k < T.length then X ⟨k, h⟩ else 0
  have hv' : ∀ w : ℕ → ℂ, c.1.val (aux_sym_357 T w) = aeval (fun l => w (T.get l)) (c.1.val v) := by
    intro w
    rw [← AlgHom.coe_toRingHom, aux_eq_lem_13763]
    congr 1
    funext k
    by_cases h : k < T.length
    · simp [v, h, eq_of_list_lem_132 _ _ h]
    · simp [v, h, eq_zero_of_list_lem_23 _ _ (not_lt.1 h)]
  refine ⟨c.1.val v, fun h0 => aux_sym_6589.1 ?_, aux_sym_6714 hB he (hC.bounded c.1 v fun k => ?_), ?_⟩
  · rw [hv' η, h0, map_zero]
  · by_cases h : k < T.length
    · exact Or.inr ⟨⟨k, h⟩, by simp [v, h]⟩
    · exact Or.inl (by simp [v, h])
  · rw [← hv' x]
    exact hD

variable (aux_sym_6589 : c.AuxNs91 N T η) (hT : ∀ i ∈ T, i < N) (hbelow : AuxNs1162 N η x)
  (hD : c.1.val (aux_sym_357 T x) ≠ 0) {F : Type} [Field F] (i : F →+* ℂ) {y : Fin N → F} (hy : ∀ j, i (y j) = x j)

include aux_sym_6589 hT hbelow hD hy in
theorem transfer (Φ : MvPolynomial ℕ ℤ)
    (h : aeval (aux_decl_83 (1 / c.1.val (aux_sym_357 T η)) (aux_sym_357 (List.range N) η)) Φ = 0) :
    aeval (aux_decl_83 (1 / c.1.val (aux_sym_357 T (aux_sym_5996 y))) (aux_sym_5996 y)) Φ = 0 := by
  obtain ⟨k, Ψ, hΨ⟩ := mvpoly_aeval_ne_zero_lem_39 (mvpolyListDef_2 T c.1) Φ
  have hη : aeval (aux_sym_357 (List.range N) η) (mvpolyListDef_2 T c.1) = c.1.val (aux_sym_357 T η) := by
    rw [aeval_eq_of_list_lem, list_eq_lem_15 hT]
  have h1 := hΨ ℂ (aux_sym_357 (List.range N) η) (by rw [hη]; exact aux_sym_6589.1)
  rw [hη, ← one_div, h, zero_mul] at h1
  let h_step_17131 : MvPolynomial (Fin N) ℤ := aeval (fun l => if h : l < N then X ⟨l, h⟩ else 0) Ψ
  have h_step_44832 : ∀ w : ℕ → ℂ, aeval (fun j : Fin N => w j) h_step_17131 = aeval (aux_sym_357 (List.range N) w) Ψ := by
    intro w
    rw [aeval_eq_of_mvpoly_lem_232]
    congr 2
    funext l
    rw [list_lem_14]
    split_ifs <;> simp
  have h2 : aeval (aux_sym_357 (List.range N) x) Ψ = 0 := by
    rw [← h_step_44832]
    exact hbelow h_step_17131 (by rw [h_step_44832]; exact h1.symm)
  have hd : c.1.val (aux_sym_357 T (aux_sym_5996 y)) ≠ 0 := by
    intro e
    apply hD
    have h5 := congrArg i e
    rw [map_zero, aux_eq_lem_13763, eq_of_list_lem_32 _ (map_zero _), list_eq_of_ring_hom_complex_lem i hy, list_eq_lem_15 hT] at h5
    exact h5
  have h3 : aeval (aux_sym_5996 y) Ψ = 0 := by
    apply i.injective
    rw [aeval_eq_of_mvpoly_ring_hom_lem_11, list_eq_of_ring_hom_complex_lem i hy, h2, map_zero]
  have h_step_23571 : aeval (aux_sym_5996 y) (mvpolyListDef_2 T c.1) = c.1.val (aux_sym_357 T (aux_sym_5996 y)) := aeval_eq_of_list_lem _ _ _
  have h4 := hΨ F (aux_sym_5996 y) (by rw [h_step_23571]; exact hd)
  rw [h_step_23571, h3, ← one_div] at h4
  exact (mul_eq_zero.1 h4).resolve_right (pow_ne_zero _ hd)

include aux_sym_6589 hT hbelow hD hy in
theorem aeval_eq_of_mvpoly_list_lem (Φ₁ Φ₂ : MvPolynomial ℕ ℤ)
    (h : aeval (aux_decl_83 (1 / c.1.val (aux_sym_357 T η)) (aux_sym_357 (List.range N) η)) Φ₁ =
      aeval (aux_decl_83 (1 / c.1.val (aux_sym_357 T η)) (aux_sym_357 (List.range N) η)) Φ₂) :
    aeval (aux_decl_83 (1 / c.1.val (aux_sym_357 T (aux_sym_5996 y))) (aux_sym_5996 y)) Φ₁ = aeval (aux_decl_83 (1 / c.1.val (aux_sym_357 T (aux_sym_5996 y))) (aux_sym_5996 y)) Φ₂ := by
  have := transfer aux_sym_6589 hT hbelow hD i hy (Φ₁ - Φ₂) (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at this

end aux_sym_5167.AuxNs5782.AuxNs2384
