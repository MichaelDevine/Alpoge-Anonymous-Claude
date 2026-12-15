module

public import Proofs.ArtinGalois.PolynomialRingsNs1946CardAbsSum

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsBezoutNs2

open MvPolynomial Arithmetic2.V.EffectiveForm Fintype Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1946

section
variable {ι α β : Type} [Fintype α] [Fintype β] {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {T : L}

def mvpolyPolyDef_1122 (C : PolynomialRingsNs1946.Cone s ρ w θ u T n) : Fin (n + 2) → L := forms C.ℓ ρ θ u (IsCardAbsSumLePred2 T w)

def abelianHeightsDef_36 (C : PolynomialRingsNs1946.Cone s ρ w θ u T n) (P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) : L :=
  P.eval₂ (aeval (mvpolyPolyDef_1122 C)).toRingHom C.y

end

def CoreArithmeticNs88 : Prop := ∀ (K L : Type) [Field K] [Field L] [CharZero L] [Algebra K L] (s ρ n : ℕ) (ι α β : Type)
  [Fintype α] [Fintype β] (w : ι → K) (θ : α → ι) (u : β → ι) (T : L), Transcendental K T →
    ∀ C : PolynomialRingsNs1946.Cone s ρ w θ u T n, ∃ c : K, C.y = algebraMap K L c * T ^ C.wt

def ArtinGaloisNs54 : Prop := CoreArithmeticNs88 → ∀ G, CoreArithmeticNs3170 G → Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs54 G → ∀ (E : ArtinGaloisNs758) (s ρ n : ℕ)
  (ι α β L : Type) [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K)
  (θ : α → ι) (u : β → ι) (X : L), E.ConvexMeasureNs1988 s w → card α + card β + ρ ≤ s → Transcendental E.K X →
  ∀ C : PolynomialRingsNs1946.Cone s ρ w θ u X n, ∃ (D : MvPolynomial (Fin (n + 2)) ℤ) (N : ℕ)
    (complex_analytic_eq_lem_98 eqn : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (base : Fin (n + 2) → Fin N)
    (product : β × α × α → Fin N) (rel : ℕ → MvPolynomial (Fin N) ℤ),
    (Bounded2 (G^[2000] s) D ∧ N ≤ G^[2000] s ∧
      (∀ k, PolynomialRingsNs1488 (G^[2000] s) (complex_analytic_eq_lem_98 k) ∧ PolynomialRingsNs1488 (G^[2000] s) (eqn k)) ∧
      (∀ i, Bounded2 (G^[2000] s) (rel i)) ∧ ∀ i, G^[2000] s ≤ i → rel i = 0) ∧
    D ≠ 0 ∧ D.IsHomogeneous D.totalDegree ∧ Polynomial.C D ∈ Ideal.span {C.F, C.F.derivative} ∧
    (∀ k, (eqn k).Monic) ∧
    (∀ j, abelianHeightsDef_36 C (complex_analytic_eq_lem_98 (base j)) = aeval (mvpolyPolyDef_1122 C) D * mvpolyPolyDef_1122 C j) ∧
    (∀ q, abelianHeightsDef_36 C (complex_analytic_eq_lem_98 (product q)) = aeval (mvpolyPolyDef_1122 C) D * ((C.lead : L) * schemesCurvesDef_318 ρ θ u (IsCardAbsSumLePred2 X w) q)) ∧
    (∀ k, (eqn k).eval₂ (aeval (mvpolyPolyDef_1122 C)).toRingHom (abelianHeightsDef_36 C (complex_analytic_eq_lem_98 k) / aeval (mvpolyPolyDef_1122 C) D) = 0) ∧
    RingHom.ker (aeval (R := ℚ) fun k => abelianHeightsDef_36 C (complex_analytic_eq_lem_98 k) / aeval (mvpolyPolyDef_1122 C) D) =
      Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ∧
    IsIntegrallyClosed (ArtinGaloisNs1256.matrixLinearDef_1596 fun k => abelianHeightsDef_36 C (complex_analytic_eq_lem_98 k) / aeval (mvpolyPolyDef_1122 C) D)

def CoreArithmeticNs2822 : Prop := CoreArithmeticNs88 → ∀ G, CoreArithmeticNs3170 G → Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs54 G → ∀ (E : ArtinGaloisNs758) (s ρ n : ℕ)
  (ι α β L : Type) [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K)
  (θ : α → ι) (u : β → ι) (X : L), E.ConvexMeasureNs1988 s w → card α + card β + ρ ≤ s → Transcendental E.K X →
  ∀ C : PolynomialRingsNs1946.Cone s ρ w θ u X n, ∃ (D : MvPolynomial (Fin (n + 2)) ℤ)
    (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
    Bounded2 (G^[2000] s) D ∧ (∀ o, PolynomialRingsNs1488 (G^[2000] s) (num o)) ∧ D ≠ 0 ∧ D.IsHomogeneous D.totalDegree ∧
    (∀ o i, (num o).coeff i = 0 ∨ ∃ d, d + i * C.wt = D.totalDegree + o.elim 1 (fun _ => 0) ∧
      ((num o).coeff i).IsHomogeneous d) ∧
    ∀ o, abelianHeightsDef_36 C (num o) = aeval (mvpolyPolyDef_1122 C) D * IsCardAbsSumLePred2 X w o

def PolynomialRingsBezoutNs : Prop := CoreArithmeticNs88 → ∀ G, CoreArithmeticNs3170 G → Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs54 G → ∀ (E : ArtinGaloisNs758) (s g ρ n : ℕ)
  (ι α β L : Type) [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K)
  (θ : α → ι) (u : β → ι) (X : L), E.ConvexMeasureNs1988 s w → card α + card β + ρ ≤ s → s ≤ g → Transcendental E.K X →
  ∀ (C : PolynomialRingsNs1946.Cone s ρ w θ u X n) (D : MvPolynomial (Fin (n + 2)) ℤ)
    (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
    Bounded2 g D → (∀ o, PolynomialRingsNs1488 g (num o)) → D ≠ 0 → D.IsHomogeneous D.totalDegree →
    (∀ o i, (num o).coeff i = 0 ∨ ∃ d, d + i * C.wt = D.totalDegree + o.elim 1 (fun _ => 0) ∧
      ((num o).coeff i).IsHomogeneous d) →
    (∀ o, abelianHeightsDef_36 C (num o) = aeval (mvpolyPolyDef_1122 C) D * IsCardAbsSumLePred2 X w o) →
    ∀ a b : ι, w a ≠ 0 → w b ≠ 0 → ∃ (D' : MvPolynomial (Fin (n + 2)) ℤ)
      (p : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
      Bounded2 (G^[2000] g) D' ∧ PolynomialRingsNs1488 (G^[2000] g) p ∧ D' ≠ 0 ∧ D'.IsHomogeneous D'.totalDegree ∧
      abelianHeightsDef_36 C p * (IsCardAbsSumLePred2 X w none * IsCardAbsSumLePred2 X w (some a) * IsCardAbsSumLePred2 X w (some b)) = aeval (mvpolyPolyDef_1122 C) D'

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsBezoutNs2
