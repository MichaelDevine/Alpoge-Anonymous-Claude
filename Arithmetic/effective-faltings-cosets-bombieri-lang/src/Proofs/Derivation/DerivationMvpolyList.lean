module
public import Proofs.NumberField.NumberFieldValuationDerivation2
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs6660
open aux_sym_5167.AuxNs416 aux_sym_5167.V.aux_sym_7037

private lemma aux_lem_27466 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g')
    (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma aux_lem_3156 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, aux_lem_27466 h hb, hz⟩

private lemma aux_le_lem_8254 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b r : ℕ) : b ≤ G^[r] b := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have h1 : G^[r] b + 2 ≤ (G^[r] b + 2) ^ (G^[r] b + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 (G^[r] b)
    omega

theorem of_derivation_list_lem_2 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) {K : Type} [Field K]
    [CharZero K] {n b : ℕ} {τ : Fin n → K} (hτ : AlgebraicIndependent ℚ τ) (hn : n ≤ b)
    (d : Fin n → Derivation ℚ K K)
    (hd : ∀ l j, aux_sym_9536 b τ (d l (τ j))) {h : K} (hh : aux_sym_9536 b τ h) (L : List (Fin n)) :
    aux_sym_9536 (G^[L.length] b) τ (listDef_78 d L h) := by
  induction L with
  | nil => exact hh
  | cons l L ih =>
    rw [List.length_cons, Function.iterate_succ_apply']
    have hb : b ≤ G^[L.length] b := aux_le_lem_8254 hG b L.length
    let E : AuxNs1828 := { K := K, τ := Fin n, y := τ, indep := hτ }
    have aux_sym_9871 : E.AuxStruct302 (G^[L.length] b) (fun j => d l (E.y j)) :=
      ⟨by simpa [E] using hn.trans hb, by simpa [E] using hn.trans hb,
        fun j => aux_lem_3156 hb (hd l j)⟩
    exact hL.2.2.2.2.2.2.2.1 E (G^[L.length] b) (d l) (listDef_78 d L h) aux_sym_9871 ih

end aux_sym_5167.AuxNs416.AuxNs6660
