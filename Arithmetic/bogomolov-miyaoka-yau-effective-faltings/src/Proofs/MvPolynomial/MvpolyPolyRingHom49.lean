module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom25

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4625
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, h_step_8519, h_step_53716, h_step_39941⟩ := hx
  exact ⟨H, h_step_8519, AuxNs3511.aux_sym_6714 h h_step_53716, h_step_39941⟩

private theorem aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  simpa using AuxNs3511.mvpoly_lem_66 (σ := σ) (g := g) 1 (by simpa using Nat.one_le_two_pow)

private theorem aux_lem_24769 {ν K : Type} [Field K] [CharZero K] {v : ν → K} (aux_sym_6589 : AlgebraicIndependent ℚ v) :
    Function.Injective (aeval v : MvPolynomial ν ℤ →ₐ[ℤ] K) := by
  intro p q hpq
  refine map_injective (algebraMap ℤ ℚ) (fun a b h => by simpa using h)
    (algebraicIndependent_iff_injective_aeval.1 aux_sym_6589 ?_)
  rw [aeval_map_algebraMap, aeval_map_algebraMap]
  exact hpq

theorem aux_lem_19073 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : AuxNs210 G) {K τ ν : Type} [Field K] [CharZero K] [Finite τ]
    (y : τ → K) (hy : AlgebraicIndependent ℚ y) (v : ν → K) (aux_sym_6589 : AlgebraicIndependent ℚ v) {g m : ℕ}
    (hgm : g ≤ m) (hvs : ∀ t, aux_sym_9536 m y (v t)) (x : K)
    (hx : aux_sym_9536 g v x) : aux_sym_9536 (G^[4] m) y x := by
  classical
  have := Fintype.ofFinite τ
  have h_step_50180 : AuxNs32.aux_sym_309 G := hT.1.2.1
  let E : AuxNs1828 := { K := K, τ := τ, y := y, indep := hy }
  obtain ⟨H, h_step_8519, h_step_53716, h_step_39941⟩ := hx
  let φ : MvPolynomial ν ℤ →+* K := ((aeval v : MvPolynomial ν ℤ →ₐ[ℤ] K) : MvPolynomial ν ℤ →+* K)
  let Q := optionEquivLeft ℤ ν H
  have hQb : AuxNs4315 g Q := AuxNs3511.of_mvpoly_option_lem_19 h_step_53716
  let R : Polynomial K := Q.map φ
  have h_step_12408 : R ≠ 0 := by
    intro h
    refine h_step_8519 ((optionEquivLeft ℤ ν).injective ?_)
    rw [map_zero]
    exact Polynomial.map_injective φ (aux_lem_24769 aux_sym_6589) (h.trans (Polynomial.map_zero φ).symm)
  have aux_sym_8921 : R.natDegree ≤ G m := Polynomial.natDegree_map_le.trans (hQb.1.trans (hgm.trans (hG.aux_sym_117 m).le))
  have aux_sym_398 : R.eval x = 0 := by
    rw [Polynomial.eval_map, AuxNs3511.aeval_eval_of_mvpoly_lem_8]
    exact h_step_39941
  have h_step_36023 : ∀ i, aux_sym_9536 (G m) E.y (R.coeff i) := by
    intro i
    rw [Polynomial.coeff_map]
    refine (h_step_50180 E m ν).1 v (φ (Q.coeff i)) hvs
      ⟨Q.coeff i, 1, AuxNs3511.aux_sym_6714 hgm (hQb.2 i), aux_sym_413 m, ?_, ?_⟩
    · simp
    · simp [φ]
  have aux_sym_5102 := aux_lem_26023 hT E (G m) R x h_step_12408 aux_sym_8921 h_step_36023 aux_sym_398
  refine aux_sym_10705 ?_ aux_sym_5102
  have h1 : 2 * G m + 2 ≤ G^[2] m := by
    have h := hG.aux_le_lem_7996 (i := 1) (b := m) (x := G^[1] m + 2) (y := 2) le_rfl (by omega)
    rw [Function.iterate_one] at h
    nlinarith
  exact (hG.aux_le_lem_6 h1).trans (hG.aux_sym_3857 (by norm_num) le_rfl)

end AuxNs3019.AuxNs3294.AuxNs4625
