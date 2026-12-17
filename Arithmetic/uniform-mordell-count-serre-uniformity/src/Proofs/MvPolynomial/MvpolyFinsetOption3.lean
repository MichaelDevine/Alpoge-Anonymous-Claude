module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial

private theorem aux_sym_6714 {σ : Type} {e e' : ℕ} (hee : e ≤ e') {P : MvPolynomial σ ℤ} (hP : aux_sym_388 e P) :
    aux_sym_388 e' P :=
  ⟨hP.1.trans hee, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hee)⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (hee : e ≤ e')
    (hx : aux_sym_9536 e y x) : aux_sym_9536 e' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, aux_sym_6714 hee hb, hz⟩

private theorem mvpoly_lem_277 {σ : Type} (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  classical
  rw [support_X, Finset.sum_singleton, coeff_X]
  norm_num

private theorem aux_le_lem_8254 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : G b ≤ G^[99] b := by
  have hlt : ∀ c, c ≤ G c := fun c => by
    have aux_sym_5406 : c + 2 < (c + 2) ^ (c + 2) := Nat.lt_pow_self (by omega)
    have h_step_52168 := hG.2 c
    omega
  have hn : ∀ n, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hlt _)
  rw [Function.iterate_succ_apply']
  exact hG.1 (hn 98)

theorem aux_lem_2511 : auxDef_6195 := by
  classical
  intro G G' hL h_step_16022 aux_sym_9300 g ι F _ _ _ T ρ x hcard hρ hx l
  have hg : 1 ≤ g := (Fintype.card_pos_iff.mpr ⟨l⟩).trans_le hcard
  have hb : ∀ o : Option ι, aux_sym_388 g
      (o.elim (X l) fun i => if i ∈ T then X i else ρ i : MvPolynomial ι ℤ) := by
    rintro (_ | i)
    · exact aux_sym_6714 hg (mvpoly_lem_277 l)
    · by_cases hi : i ∈ T
      · simpa [hi] using aux_sym_6714 hg (mvpoly_lem_277 i)
      · simpa [hi] using hρ i hi
  have key := h_step_16022 ι F T ρ x (X l) (G g) hx (aux_sym_9300 g ι _ hcard hb)
  rw [aeval_X] at key
  exact aux_sym_10705 ((aux_le_lem_8254 hL.1 g).trans (hL.2 g)) key

end aux_sym_5167.V.aux_sym_7037.AuxNs32
