module
public import Proofs.Derivation.DerivationMvpolyMatrix
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs5464
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.AuxNs1934
open aux_sym_5167.V.aux_sym_6479.AuxNs5464 (aux_sym_133)
open Fintype (card)

private theorem aux_sym_6714 {σ : Type} {g h : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (hgh : g ≤ h) : aux_sym_388 h P :=
  ⟨hP.1.trans hgh, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ}
    (hx : aux_sym_9536 g y x) (hgh : g ≤ h) : aux_sym_9536 h y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, aux_sym_6714 hb hgh, he⟩

private theorem aux_lem_19447 {τ K : Type} [CommRing K] (y : τ → K) {h : ℕ} (hh : 1 ≤ h) :
    aux_sym_9536 h y 0 := by
  refine ⟨X none, X_ne_zero _, aux_sym_6714 ⟨?_, ?_⟩ hh, by simp⟩
  · simp [totalDegree_X]
  · rw [support_X]
    simp

private abbrev auxDef_4941 (X : AuxStruct121) (hX : AlgebraicIndependent ℚ X.y) : AuxNs1828 where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hX

private theorem aux_lem_3306 {G : ℕ → ℕ} (hD : AuxNs32.derivationDef_3 G) (X : AuxStruct121) {g h : ℕ}
    (hX : X.AuxNs32 g) (hgh : g ≤ h) (D : Derivation ℚ X.K X.K) (hκ : ∀ y ∈ X.κ, D y = 0)
    (hT : ∀ i, aux_sym_9536 g X.y (D (X.T i))) {x : X.K} (hx : aux_sym_9536 h X.y x) :
    aux_sym_9536 (G h) X.y (D x) := by
  have hS : AuxNs302 g X.toAuxStruct16 X.y X.c X.w := hX
  have hcard : card (Fin X.m ⊕ Fin X.s) ≤ g := by
    have := hS.card_le
    omega
  refine hD (auxDef_4941 X hS.indep) h D x ⟨hcard.trans hgh, hcard.trans hgh, fun i => ?_⟩ hx
  cases i with
  | inl k =>
    have hmem : X.c (X.j k) ∈ X.κ := by
      rw [hS.base]
      exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
    have hpos : 1 ≤ card (Fin X.m ⊕ Fin X.s) := Fintype.card_pos_iff.2 ⟨.inl k⟩
    show aux_sym_9536 h X.y (D (X.y (.inl k)))
    simp only [AuxStruct121.y, Sum.elim_inl, Function.comp_apply, hκ _ hmem]
    exact aux_lem_19447 _ (hpos.trans (hcard.trans hgh))
  | inr i => exact aux_sym_10705 (hT i) hgh

private theorem eq_of_derivation_lem_798 {K : Type} [Field K] [CharZero K] {m : ℕ}
    (u : Fin (m + 1) → Derivation ℚ K K) (x : K) :
    aux_sym_133 u x = u 0 (aux_sym_133 (fun j => u j.succ) x) := by
  simp only [aux_sym_133, List.ofFn_succ, List.prod_cons]
  rfl

private theorem eq_of_derivation_lem_792 {K : Type} [Field K] [CharZero K] (u : Fin 0 → Derivation ℚ K K)
    (x : K) : aux_sym_133 u x = x := by
  simp [aux_sym_133]

private theorem aux_lem_13701 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hD : AuxNs32.derivationDef_3 G) (X : AuxStruct121) {g : ℕ}
    (hX : X.AuxNs32 g) : ∀ (n : ℕ) (u : Fin n → Derivation ℚ X.K X.K) (x : X.K),
      (∀ a, (∀ y ∈ X.κ, u a y = 0) ∧ ∀ i, aux_sym_9536 g X.y (u a (X.T i))) →
        aux_sym_9536 g X.y x → aux_sym_9536 (G^[n] g) X.y (aux_sym_133 u x)
  | 0, u, x, _, hx => by
    rw [eq_of_derivation_lem_792]
    exact hx
  | n + 1, u, x, hu, hx => by
    rw [eq_of_derivation_lem_798, Function.iterate_succ_apply']
    exact aux_lem_3306 hD X hX (hG.aux_sym_582 n g) (u 0) (hu 0).1 (hu 0).2
      (aux_lem_13701 hG hD X hX n (fun j => u j.succ) x (fun a => hu a.succ) hx)

theorem aux_lem_22667 : auxDef_8086 := by
  intro G G' aux_sym_5952 hL X g m u x hX hm hu hx
  have hD : AuxNs32.derivationDef_3 G := hL.2.2.2.2.2.2.2.1
  refine aux_sym_10705 (aux_lem_13701 aux_sym_5952.1 hD X hX m u x hu hx) ?_
  calc G^[m] g ≤ aux_sym_1727 G g := aux_sym_5952.1.aux_le_lem_5661 (hm.trans (aux_sym_5952.1.aux_sym_582 99 g))
    _ ≤ G' g := aux_sym_5952.2 g

end aux_sym_5167.V.AuxNs1934.AuxNs5464
