module
public import Proofs.General.AuxLemmas939
import Proofs.MvPolynomial.MvpolyMatrixDet143

@[expose] public section

namespace AuxNs3019.AuxNs4389.aux_sym_7037

open MvPolynomial aux_sym_5167.V.aux_sym_7037

theorem aeval_ne_zero_of_mvpoly_finset_lem {G : ℕ → ℕ} (hnorm : AuxNs32.auxDef_13 G) (h_step_26414 : AuxNs32.AuxNs454 G)
    (hgen : Field.AuxNs6622) {ι F K : Type} [Fintype ι] [Field F] [Field K] [CharZero K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {x : ι → F} {m : ℕ}
    (hx : mvpolyFinsetAevalDef_14 T ρ x) (hρ : ∀ i ∉ T, aux_sym_388 m (ρ i)) (hcard : Fintype.card ι ≤ m)
    (w : ι → K) (hw : AuxNs3351 w x) (h_step_779 : ∀ i ∉ T, aeval w (ρ i) = 0)
    (hind : AlgebraicIndependent ℚ fun t : T => w t)
    (aux_sym_2099 : ¬ aux_sym_6190 (G (max m (G m))) fun t : T => x t) (h : MvPolynomial ι ℤ)
    (hh : aux_sym_388 m h) (aux_sym_8036 : aeval w h ≠ 0) : aeval x h ≠ 0 := by
  intro aux_sym_6647
  apply aux_sym_2099
  have h_step_31529 : mvpolyFinsetAevalDef_14 T ρ w := hgen ι K F T ρ w x hw h_step_779 hx
  have halg : ∀ l, aux_sym_9536 (G m) (fun t : T => w t) (w l) :=
    h_step_26414 m ι K T ρ w hcard hρ h_step_31529
  let E : AuxNs1828 := { K := K, τ := {t // t ∈ T}, y := fun t => w t, indep := hind }
  obtain ⟨H, h_step_8519, h_step_53716, h_step_39941⟩ := hnorm E (max m (G m)) ι w Subtype.val h rfl
    (fun l => aux_sym_9536.mono (le_max_right _ _) (halg l)) (aux_sym_388.mono (le_max_left _ _) hh) aux_sym_8036
  exact ⟨H, h_step_8519, h_step_53716, h_step_39941 F x hw aux_sym_6647⟩

end AuxNs3019.AuxNs4389.aux_sym_7037
