module

public import Proofs.PolynomialRings.MatrixLinearNs2836MvpolyPolyPred44

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1946

open MvPolynomial Arithmetic2.V.EffectiveForm Fintype

variable {ι α β γ : Type} [Fintype α] [Fintype β]

def IsCardAbsSumLePred2 {K L : Type} [Field K] [Field L] [Algebra K L] (T : L) (w : ι → K) : Option ι → L :=
  fun o => o.elim T fun i => algebraMap K L (w i)

def forms {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) {S : Type} [CommRing S]
    (x : Option ι → S) : Fin m → S :=
  fun j => ∑ q, (ℓ j q : S) * schemesCurvesDef_318 ρ θ u x q

structure Cone {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] (s ρ : ℕ) (w : ι → K) (θ : α → ι)
    (u : β → ι) (T : L) (n : ℕ) where
  wt : ℕ
  F : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  ℓ : Fin (n + 2) → β × α × α → ℤ
  lead : ℕ
  y : L
  Y : MvPolynomial (Option ι) ℤ
  den : MvPolynomial ι ℤ
  size : n + wt + lead ≤ s ∧ PolynomialRingsNs1488 s F ∧ (∀ j q, (ℓ j q).natAbs ≤ s) ∧ Bounded2 s Y ∧ Bounded2 s den
  ne_zero : 0 < wt ∧ 0 < lead ∧ aeval w den ≠ 0
  monic : F.Monic
  homogeneous : ∀ i ≤ F.natDegree, (F.coeff i).IsHomogeneous ((F.natDegree - i) * wt)
  indep : AlgebraicIndependent ℚ (forms ℓ ρ θ u (IsCardAbsSumLePred2 T w))
  minimal : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
    P.eval₂ (aeval (forms ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom y = 0 ↔ F ∣ P
  integral : ∀ q, ∃ W : Polynomial (MvPolynomial (Fin (n + 2)) ℤ), W.Monic ∧ PolynomialRingsNs1488 s W ∧
    W.eval₂ (aeval (forms ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom ((lead : L) * schemesCurvesDef_318 ρ θ u (IsCardAbsSumLePred2 T w) q) = 0
  contDef_14 : (algebraMap K L (aeval w den)) * y = aeval (IsCardAbsSumLePred2 T w) Y ∧
    ∀ o, IsCardAbsSumLePred2 T w o ∈ IntermediateField.adjoin (gen (forms ℓ ρ θ u (IsCardAbsSumLePred2 T w))) {y}

structure ArtinGaloisNs80 {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] (s ρ : ℕ) (w : ι → K) (θ : α → ι)
    (u : β → ι) (v : γ → ι) (T : L) (n : ℕ) where
  wt : ℕ
  F : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  Δ : MvPolynomial (Fin (n + 2)) ℤ
  num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  ℓ : Fin (n + 2) → β × α × α → ℤ
  lead : ℕ
  N : ℕ
  complex_analytic_eq_lem_98 : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  eqn : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  base : Fin (n + 2) → Fin N
  product : β × α × α → Fin N
  rel : ℕ → MvPolynomial (Fin N) ℤ
  off : MvPolynomial ι ℤ
  y : L
  size : n + wt + lead ≤ s ∧ PolynomialRingsNs1488 s F ∧ Bounded2 s Δ ∧ (∀ o, PolynomialRingsNs1488 s (num o)) ∧
    (∀ j q, (ℓ j q).natAbs ≤ s) ∧ Bounded2 s off ∧ N ≤ s ∧ (∀ k, PolynomialRingsNs1488 s (complex_analytic_eq_lem_98 k) ∧ PolynomialRingsNs1488 s (eqn k)) ∧
    (∀ i, Bounded2 s (rel i)) ∧ ∀ i, s ≤ i → rel i = 0
  ne_zero : 0 < wt ∧ 0 < lead ∧ Δ ≠ 0 ∧ aeval w off ≠ 0
  monic : F.Monic ∧ ∀ k, (eqn k).Monic
  homogeneous : Δ.IsHomogeneous Δ.totalDegree ∧
    (∀ i ≤ F.natDegree, (F.coeff i).IsHomogeneous ((F.natDegree - i) * wt)) ∧
    ∀ o i, (num o).coeff i = 0 ∨ ∃ d, d + i * wt = Δ.totalDegree + o.elim 1 (fun _ => 0) ∧
      ((num o).coeff i).IsHomogeneous d
  separable : Polynomial.C Δ ∈ Ideal.span {F, F.derivative}
  indep : AlgebraicIndependent ℚ (forms ℓ ρ θ u (IsCardAbsSumLePred2 T w))
  minimal : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
    P.eval₂ (aeval (forms ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom y = 0 ↔ F ∣ P
  abs_sum_eq_lem_12 : ∀ o, (num o).eval₂ (aeval (forms ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom y =
    aeval (forms ℓ ρ θ u (IsCardAbsSumLePred2 T w)) Δ * IsCardAbsSumLePred2 T w o
  unit : ∃ (i : β) (j : γ) (a : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (k : ℕ),
    a.eval₂ (aeval (forms ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom y *
      (IsCardAbsSumLePred2 T w none * IsCardAbsSumLePred2 T w (some (u i)) * IsCardAbsSumLePred2 T w (some (v j))) =
        aeval (forms ℓ ρ θ u (IsCardAbsSumLePred2 T w)) Δ ^ k
  val_fld_6554 : (∀ j, (complex_analytic_eq_lem_98 (base j)).eval₂ (aeval (forms ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom y =
      aeval (forms ℓ ρ θ u (IsCardAbsSumLePred2 T w)) Δ * forms ℓ ρ θ u (IsCardAbsSumLePred2 T w) j) ∧
    ∀ q, (complex_analytic_eq_lem_98 (product q)).eval₂ (aeval (forms ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom y =
      aeval (forms ℓ ρ θ u (IsCardAbsSumLePred2 T w)) Δ * ((lead : L) * schemesCurvesDef_318 ρ θ u (IsCardAbsSumLePred2 T w) q)
  mvpoly_poly_mem_fld : ∀ k, (eqn k).eval₂ (aeval (forms ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom
    ((complex_analytic_eq_lem_98 k).eval₂ (aeval (forms ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom y / aeval (forms ℓ ρ θ u (IsCardAbsSumLePred2 T w)) Δ) = 0
  relations : RingHom.ker (aeval (R := ℚ) fun k => (complex_analytic_eq_lem_98 k).eval₂ (aeval (forms ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom y /
      aeval (forms ℓ ρ θ u (IsCardAbsSumLePred2 T w)) Δ) =
    Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i))
  closed : IsIntegrallyClosed (ArtinGaloisNs1256.matrixLinearDef_1596 fun k => (complex_analytic_eq_lem_98 k).eval₂ (aeval (forms ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom y /
      aeval (forms ℓ ρ θ u (IsCardAbsSumLePred2 T w)) Δ)
  combinatorics_graph_eq_lem_462 : ∀ (L' : Type) [Field L'] (x : ι → L'), Specialises w x → aeval x off ≠ 0 →
    ∃ (t : Fin (n + 2) → L') (y : L'), aeval t Δ ≠ 0 ∧ F.eval₂ (aeval t).toRingHom y = 0 ∧
      ∀ o, (num o).eval₂ (aeval t).toRingHom y = aeval t Δ * o.elim 1 x

section
variable {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {s ρ n : ℕ} {w : ι → K} {θ : α → ι}
  {u : β → ι} {v : γ → ι} {T : L}

def ArtinGaloisNs80.value_2 (M : ArtinGaloisNs80 s ρ w θ u v T n) : Fin M.N → L :=
  fun k => (M.complex_analytic_eq_lem_98 k).eval₂ (aeval (forms M.ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom M.y /
    aeval (forms M.ℓ ρ θ u (IsCardAbsSumLePred2 T w)) M.Δ

structure ArtinGaloisNs2698 (s' : ℕ) (M : ArtinGaloisNs80 s ρ w θ u v T n) where
  res : MvPolynomial (Fin (n + 1)) ℤ
  rel : ℕ → MvPolynomial (Fin M.N) ℤ
  size : Bounded2 s' res
  ne_zero : res ≠ 0
  polynomial_rings_le_lem_78 : ∀ i, aeval M.value_2 (rel i) = 0
  smooth : ∀ (k : Type) [Field k] (z : Fin M.N → k), (∀ i, aeval z (rel i) = 0) → aeval (z ∘ M.base) M.Δ = 0 →
    aeval (z ∘ M.base ∘ Fin.succ) res ≠ 0 → IsMvpolyPolyPropPred44 (n + 2) rel z (· ≠ 0)
end

def ArtinGaloisNs716 : Prop := ∀ G, CoreArithmeticNs3170 G → Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs54 G → ∀ (E : ArtinGaloisNs758) (s ρ : ℕ) (ι α β : Type) [Fintype ι]
  [Fintype α] [Fintype β] [Nonempty E.τ] (w : ι → E.K) (θ : α → ι) (u : β → ι) (T : E.τ → α), E.ConvexMeasureNs1988 s w →
  card α + card β + ρ ≤ s → w ∘ θ ∘ T = E.y → (∃ a, w (θ a) = 1) → w ∘ u ≠ 0 →
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : Algebra E.K L) (X : L) (n : ℕ), Transcendental E.K X ∧
      Nonempty (Cone (G^[99 ^ 2] s) ρ w θ u X n)

def PolynomialRingsBezoutNs2 : Prop := ∀ G, CoreArithmeticNs3170 G → Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs54 G → ∀ (E : ArtinGaloisNs758) (s ρ n : ℕ) (ι α β γ L : Type)
  [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K) (θ : α → ι)
  (u : β → ι) (v : γ → ι) (X : L), E.ConvexMeasureNs1988 s w → card α + card β + ρ ≤ s → w ∘ u ≠ 0 → w ∘ v ≠ 0 →
    Transcendental E.K X →
    Cone s ρ w θ u X n → Nonempty (ArtinGaloisNs80 (G^[99 ^ 2] s) ρ w θ u v X n)

def PolynomialRingsFieldNs2 : Prop := ∀ G, CoreArithmeticNs3170 G → ∀ (s ρ n : ℕ) (ι α β γ K L : Type) [Fintype α] [Fintype β] [Field K]
  [Field L] [CharZero L] [Algebra K L] (w : ι → K) (θ : α → ι) (u : β → ι) (v : γ → ι) (X : L),
    ArtinGaloisNs80 s ρ w θ u v X n → ∃ M : ArtinGaloisNs80 (G^[99 ^ 2] s) ρ w θ u v X n,
      M.Δ.coeff (Finsupp.single 0 M.Δ.totalDegree) ≠ 0

def MatrixLinearNs882 : Prop := MatrixLinearNs2424 → ∀ G, CoreArithmeticNs3170 G → Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs54 G → ∀ (s ρ n : ℕ) (ι α β γ K L : Type)
  [Fintype α] [Fintype β] [Field K] [Field L] [CharZero L] [Algebra K L] (w : ι → K) (θ : α → ι) (u : β → ι)
  (v : γ → ι) (X : L) (M : ArtinGaloisNs80 s ρ w θ u v X n), M.Δ.coeff (Finsupp.single 0 M.Δ.totalDegree) ≠ 0 →
    Nonempty (ArtinGaloisNs2698 (G^[99 ^ 2] s) M)

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1946
