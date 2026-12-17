module

public import Proofs.MvPolynomial.MvpolyPolyIdeal17

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5618.AuxNs268

open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype aux_sym_5167.AuxNs2876

def AuxNs5278 : Prop := ∀ G, aux_sym_8606 G → aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs210 G → ∀ (E : AuxNs1828) (s : ℕ)
  (F : Polynomial (MvPolynomial E.τ ℤ)) (Y : E.K) (κ : Type) [Fintype κ] (x : κ → E.K),
  card E.τ ≤ s → card κ ≤ s → F.Monic → AuxNs4315 s F →
  (∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P) →
  (∀ l, x l ∈ gen (fun o : Option E.τ => o.elim Y E.y) ∧
    IsIntegral (subalgebraDef_35 fun o : Option E.τ => o.elim Y E.y) (x l) ∧ aux_sym_9536 s E.y (x l)) →
  ∃ (N : ℕ) (P W : κ → Polynomial (MvPolynomial E.τ ℤ)), 0 < N ∧ N ≤ G^[40] s ∧
    F.resultant F.derivative F.natDegree (F.natDegree - 1) ≠ 0 ∧
    ∀ l, AuxNs4315 (G^[40] s) (P l) ∧ AuxNs4315 (G^[40] s) (W l) ∧ (W l).Monic ∧
      (P l).eval₂ (aeval E.y).toRingHom Y =
        (N : E.K) * aeval E.y (F.resultant F.derivative F.natDegree (F.natDegree - 1)) * x l ∧
      (W l).eval₂ (aeval E.y).toRingHom ((N : E.K) * x l) = 0

def auxDef_4543 : Prop := ∀ (K : Type) [Field K] [CharZero K] (ι μ : Type) (w : ι → K) (v : μ → K),
  (∀ l, w l ∈ subalgebraDef_35 v) → (∀ k, v k ∈ gen w ∧ IsIntegral (subalgebraDef_35 w) (v k)) →
  (∀ x ∈ gen w, IsIntegral (subalgebraDef_35 w) x → x ∈ subalgebraDef_35 v) → IsIntegrallyClosed (subalgebraDef_35 v)

def mvpolyPolyCoeffDef_30 : Prop := ∀ (σ : Type) (s wt : ℕ) (F : Polynomial (MvPolynomial σ ℤ)), F.Monic →
  AuxNs4315 s F → (∀ i ≤ F.natDegree, (F.coeff i).IsHomogeneous ((F.natDegree - i) * wt)) →
  (F.resultant F.derivative F.natDegree (F.natDegree - 1)).IsHomogeneous (F.natDegree * (F.natDegree - 1) * wt) ∧
    aux_sym_388 (8 * s ^ 2) (F.resultant F.derivative F.natDegree (F.natDegree - 1))

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5618.AuxNs268
