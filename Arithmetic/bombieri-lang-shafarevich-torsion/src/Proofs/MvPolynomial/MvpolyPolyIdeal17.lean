module

public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly74

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5618

open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5803

section
variable {ι α β : Type} [Fintype α] [Fintype β] {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {T : L}

def auxDef_10969 (C : AuxNs5803.Cone s ρ w θ u T n) : Fin (n + 2) → L := aux_sym_4531 C.ℓ ρ θ u (aux_sym_2772 T w)

def aux_sym_636 (C : AuxNs5803.Cone s ρ w θ u T n) (P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) : L :=
  P.eval₂ (aeval (auxDef_10969 C)).toRingHom C.y

end

def AuxNs175 : Prop := ∀ (K L : Type) [Field K] [Field L] [CharZero L] [Algebra K L] (s ρ n : ℕ) (ι α β : Type)
  [Fintype α] [Fintype β] (w : ι → K) (θ : α → ι) (u : β → ι) (T : L), Transcendental K T →
    ∀ C : AuxNs5803.Cone s ρ w θ u T n, ∃ c : K, C.y = algebraMap K L c * T ^ C.wt

def AuxNs268 : Prop := AuxNs175 → ∀ G, aux_sym_8606 G → aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs210 G → ∀ (E : AuxNs1828) (s ρ n : ℕ)
  (ι α β L : Type) [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K)
  (θ : α → ι) (u : β → ι) (X : L), E.AuxStruct302 s w → card α + card β + ρ ≤ s → Transcendental E.K X →
  ∀ C : AuxNs5803.Cone s ρ w θ u X n, ∃ (D : MvPolynomial (Fin (n + 2)) ℤ) (N : ℕ)
    (aux_sym_1281 eqn : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (base : Fin (n + 2) → Fin N)
    (product : β × α × α → Fin N) (rel : ℕ → MvPolynomial (Fin N) ℤ),
    (aux_sym_388 (G^[2000] s) D ∧ N ≤ G^[2000] s ∧
      (∀ k, AuxNs4315 (G^[2000] s) (aux_sym_1281 k) ∧ AuxNs4315 (G^[2000] s) (eqn k)) ∧
      (∀ i, aux_sym_388 (G^[2000] s) (rel i)) ∧ ∀ i, G^[2000] s ≤ i → rel i = 0) ∧
    D ≠ 0 ∧ D.IsHomogeneous D.totalDegree ∧ Polynomial.C D ∈ Ideal.span {C.F, C.F.derivative} ∧
    (∀ k, (eqn k).Monic) ∧
    (∀ j, aux_sym_636 C (aux_sym_1281 (base j)) = aeval (auxDef_10969 C) D * auxDef_10969 C j) ∧
    (∀ q, aux_sym_636 C (aux_sym_1281 (product q)) = aeval (auxDef_10969 C) D * ((C.lead : L) * aux_sym_3969 ρ θ u (aux_sym_2772 X w) q)) ∧
    (∀ k, (eqn k).eval₂ (aeval (auxDef_10969 C)).toRingHom (aux_sym_636 C (aux_sym_1281 k) / aeval (auxDef_10969 C) D) = 0) ∧
    RingHom.ker (aeval (R := ℚ) fun k => aux_sym_636 C (aux_sym_1281 k) / aeval (auxDef_10969 C) D) =
      Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ∧
    IsIntegrallyClosed (AuxNs2876.subalgebraDef_35 fun k => aux_sym_636 C (aux_sym_1281 k) / aeval (auxDef_10969 C) D)

def AuxNs4832 : Prop := AuxNs175 → ∀ G, aux_sym_8606 G → aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs210 G → ∀ (E : AuxNs1828) (s ρ n : ℕ)
  (ι α β L : Type) [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K)
  (θ : α → ι) (u : β → ι) (X : L), E.AuxStruct302 s w → card α + card β + ρ ≤ s → Transcendental E.K X →
  ∀ C : AuxNs5803.Cone s ρ w θ u X n, ∃ (D : MvPolynomial (Fin (n + 2)) ℤ)
    (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
    aux_sym_388 (G^[2000] s) D ∧ (∀ o, AuxNs4315 (G^[2000] s) (num o)) ∧ D ≠ 0 ∧ D.IsHomogeneous D.totalDegree ∧
    (∀ o i, (num o).coeff i = 0 ∨ ∃ d, d + i * C.wt = D.totalDegree + o.elim 1 (fun _ => 0) ∧
      ((num o).coeff i).IsHomogeneous d) ∧
    ∀ o, aux_sym_636 C (num o) = aeval (auxDef_10969 C) D * aux_sym_2772 X w o

def AuxNs350 : Prop := AuxNs175 → ∀ G, aux_sym_8606 G → aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs210 G → ∀ (E : AuxNs1828) (s g ρ n : ℕ)
  (ι α β L : Type) [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K)
  (θ : α → ι) (u : β → ι) (X : L), E.AuxStruct302 s w → card α + card β + ρ ≤ s → s ≤ g → Transcendental E.K X →
  ∀ (C : AuxNs5803.Cone s ρ w θ u X n) (D : MvPolynomial (Fin (n + 2)) ℤ)
    (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
    aux_sym_388 g D → (∀ o, AuxNs4315 g (num o)) → D ≠ 0 → D.IsHomogeneous D.totalDegree →
    (∀ o i, (num o).coeff i = 0 ∨ ∃ d, d + i * C.wt = D.totalDegree + o.elim 1 (fun _ => 0) ∧
      ((num o).coeff i).IsHomogeneous d) →
    (∀ o, aux_sym_636 C (num o) = aeval (auxDef_10969 C) D * aux_sym_2772 X w o) →
    ∀ a b : ι, w a ≠ 0 → w b ≠ 0 → ∃ (D' : MvPolynomial (Fin (n + 2)) ℤ)
      (p : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
      aux_sym_388 (G^[2000] g) D' ∧ AuxNs4315 (G^[2000] g) p ∧ D' ≠ 0 ∧ D'.IsHomogeneous D'.totalDegree ∧
      aux_sym_636 C p * (aux_sym_2772 X w none * aux_sym_2772 X w (some a) * aux_sym_2772 X w (some b)) = aeval (auxDef_10969 C) D'

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5618
