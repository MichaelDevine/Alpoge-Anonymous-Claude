import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392

open scoped Polynomial

noncomputable section

def weierstrassDef_63 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (l : AlgebraicClosure K) :
    Prop :=
  ∃ aux_sym_8690 : WeierstrassCurve.VariableChange (AlgebraicClosure K),
    aux_sym_8690 • W.baseChange (AlgebraicClosure K) = aux_sym_7379 l

def logDef_26 (d : ℕ) (hl : ℝ) (N : ℕ) : ℕ :=
  ⌈36000 * (d : ℝ) * (3 * hl + 26 * Real.log (6 * (N : ℝ)))⌉₊

def weierstrassNumberFieldFinrankDef_59 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (l : AlgebraicClosure K), weierstrassDef_63 W l → ¬ weierstrassEvalDef W → weierstrassAlgHomDef_3 W N →
      N ≤ logDef_26 (Module.finrank ℚ K) (aux_decl_372 l) N ^ 90

def AuxNs143 (L : PeriodPair) : Prop :=
  0 < (L.ω₂ / L.ω₁).im ∧ |(L.ω₂ / L.ω₁).re| ≤ 1 / 2 ∧ 1 ≤ ‖L.ω₂ / L.ω₁‖

def aux_sym_1134 (L : PeriodPair) (c : ℂ) : ℂ[X] :=
  (Polynomial.X + Polynomial.C (c / 3)) ^ 3 -
    Polynomial.C (L.g₂ / 4) * (Polynomial.X + Polynomial.C (c / 3)) - Polynomial.C (L.g₃ / 4)

structure AuxNs420 (l : ℂ) where
  L1 : PeriodPair
  L2 : PeriodPair
  M : Matrix (Fin 2) (Fin 2) ℤ
  aux_sym_10529 : AuxNs143 L1
  aux_sym_3014 : AuxNs143 L2
  aux_sym_7333 : L1.ω₁ = (M 0 0 : ℂ) * L2.ω₁ + (M 0 1 : ℂ) * L2.ω₂
  hM1 : L1.ω₂ = (M 1 0 : ℂ) * L2.ω₁ + (M 1 1 : ℂ) * L2.ω₂
  prim : ∀ k : ℕ, (∀ i j, (k : ℤ) ∣ M i j) → k = 1
  aux_sym_10249 : aux_sym_1134 L1 (aux_decl_67 l) = f l

namespace AuxNs420

variable {l : ℂ} (Λ : AuxNs420 l)

def N : ℕ := Λ.M.det.natAbs

def aux_sym_7739 (i : Fin 4) : PeriodPair := if (i : ℕ) < 2 then Λ.L1 else Λ.L2

def aux_sym_3081 (i : Fin 4) : ℂ[X] := aux_sym_1134 (Λ.aux_sym_7739 i) (aux_decl_67 l)

def aux_decl_281 (i : Fin 4) (z : ℂ) : ℂ := PeriodPair.weierstrassP (Λ.aux_sym_7739 i) z - aux_decl_67 l / 3

def complexDef_3 (i : Fin 4) (z : ℂ) : ℂ := PeriodPair.derivWeierstrassP (Λ.aux_sym_7739 i) z / 2

def aux_sym_18 (z : Fin 4 → ℂ) : Fin 8 → ℂ :=
  Fin.addCases (m := 4) (n := 4) (fun i => Λ.aux_decl_281 i (z i)) (fun i => Λ.complexDef_3 i (z i))

def complexDef_473 : Fin 4 → ℂ := ![Λ.L1.ω₁, Λ.L1.ω₂, Λ.L2.ω₁, Λ.L2.ω₂]

def aux_decl_421 : Fin 8 → ℂ := Λ.aux_sym_18 fun i => Λ.complexDef_473 i / 2

def aux_sym_2064 : AddSubgroup (Fin 4 → ℂ) :=
  AddSubgroup.pi Set.univ fun i => (Λ.aux_sym_7739 i).lattice.toAddSubgroup

def aux_sym_3725 : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of ![![(Λ.M 0 0 : ℂ), (Λ.M 0 1 : ℂ)], ![(Λ.M 1 0 : ℂ), (Λ.M 1 1 : ℂ)], ![1, 0], ![0, 1]]

def auxDef_13256 : Submodule ℂ (Fin 4 → ℂ) := LinearMap.range (Matrix.toLin' Λ.aux_sym_3725)

def aux_sym_3055 : Fin 4 → ℂ := fun k => Λ.aux_sym_3725 k 0

def aux_sym_2416 : Fin 4 → ℂ := fun k => Λ.aux_sym_3725 k 1

end AuxNs420

abbrev aux_sym_7951 : Type := MvPolynomial (Fin 8) ℂ

def aux_sym_1878 (i : Fin 4) : aux_sym_7951 := MvPolynomial.X (Fin.castAdd 4 i)

def aux_sym_5721 (i : Fin 4) : aux_sym_7951 := MvPolynomial.X (Fin.natAdd 4 i)

def mvpolyAlgHomComplexDef_14 : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] aux_sym_7951 := MvPolynomial.rename (Fin.castAdd 4)

namespace AuxNs420

variable {l : ℂ} (Λ : AuxNs420 l)

def aux_sym_2286 (i : Fin 4) : Derivation ℂ aux_sym_7951 aux_sym_7951 :=
  (2 * aux_sym_5721 i) • MvPolynomial.pderiv (Fin.castAdd 4 i) +
    (Polynomial.aeval (aux_sym_1878 i) (Polynomial.derivative (Λ.aux_sym_3081 i))) • MvPolynomial.pderiv (Fin.natAdd 4 i)

def aux_sym_3308 (v : Fin 4 → ℂ) : Derivation ℂ aux_sym_7951 aux_sym_7951 := ∑ i, v i • Λ.aux_sym_2286 i

def aux_sym_7216 (κ : Fin 2 → ℕ) : aux_sym_7951 → aux_sym_7951 :=
  (⇑(Λ.aux_sym_3308 Λ.aux_sym_3055))^[κ 0] ∘ (⇑(Λ.aux_sym_3308 Λ.aux_sym_2416))^[κ 1]

end AuxNs420

def aux_sym_4818 (ℓ : ℕ) : ℕ := ℓ ^ 14

def aux_sym_5232 (ℓ : ℕ) : ℕ := 2 * 10 ^ 5 * aux_sym_4818 ℓ ^ 2

def aux_sym_7047 {K1 : Type} [Field K1] (l1 : K1) (r : Fin 3 → K1) : Fin 9 → K1 :=
  ![1, l1, -(1 + l1), -(r 0 + r 1 + r 2), r 0 * r 1 + r 0 * r 2 + r 1 * r 2, -(r 0 * r 1 * r 2),
    r 0, r 1, r 2]

def aux_sym_284 {K1 : Type} [Field K1] [CharZero K1] (l1 : K1) (N : ℕ) : ℝ :=
  3 * aux_decl_372 l1 + 26 * Real.log (6 * (N : ℝ))

def auxDef_1718 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.aux_sym_3081 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
    Height.logHeight (aux_sym_7047 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ aux_sym_284 l1 Λ.N →
    1000 * (Module.finrank ℚ K1 : ℝ) * aux_sym_284 l1 Λ.N ≤ ℓ → 46000 ≤ ℓ →
      ∃ F : MvPolynomial (Fin 4) ℤ, F ≠ 0 ∧ (∀ i, F.degreeOf i < aux_sym_4818 ℓ) ∧
        ∀ κ : Fin 2 → ℕ, κ 0 + κ 1 < aux_sym_5232 ℓ →
          MvPolynomial.aeval Λ.aux_decl_421 (Λ.aux_sym_7216 κ (mvpolyAlgHomComplexDef_14 (MvPolynomial.map (Int.castRingHom ℂ) F))) = 0

def complexDef_390 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (D T : ℕ), 9 * ((144 * D) ^ 2 + 1) < T →
    ∀ F : MvPolynomial (Fin 4) ℂ, F ≠ 0 → (∀ i, F.degreeOf i < D) →
      (∀ κ : Fin 2 → ℕ, κ 0 + κ 1 < T → MvPolynomial.aeval Λ.aux_decl_421 (Λ.aux_sym_7216 κ (mvpolyAlgHomComplexDef_14 F)) = 0) →
      (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n) →
        Λ.N ≤ (144 * D) ^ 6

def auxDef_3491 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (l : AlgebraicClosure K), weierstrassDef_63 W l → aux_decl_372 l ≤ aux_decl_372 W.j + 10

def logDef_97 : Prop :=
  ∀ N : ℕ, 1 ≤ N → Real.log (6 * (N : ℝ)) ≤ 180 * (6 * (N : ℝ)) ^ ((1 : ℝ) / 180)

def AuxNs57 : Prop := weierstrassNumberFieldFinrankDef_59 → auxDef_3491 → logDef_97 → weierstrassNumberFieldFinrankDef_64 (10 ^ 1800) 180

theorem aux_lt_lem_386 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : 9 * ((144 * aux_sym_4818 ℓ) ^ 2 + 1) < aux_sym_5232 ℓ := by
  have hD : 1 ≤ aux_sym_4818 ℓ ^ 2 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hℓ)
  unfold aux_sym_5232
  rw [mul_pow]
  omega

theorem aux_le_lem_111 (ℓ : ℕ) (hℓ : 144 ≤ ℓ) : (144 * aux_sym_4818 ℓ) ^ 6 ≤ ℓ ^ 90 := by
  unfold aux_sym_4818
  calc (144 * ℓ ^ 14) ^ 6 = 144 ^ 6 * ℓ ^ 84 := by ring
    _ ≤ ℓ ^ 6 * ℓ ^ 84 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hℓ 6)
    _ = ℓ ^ 90 := by ring

theorem mem_of_complex_lem_64 {l : ℂ} (Λ : AuxNs420 l) : Λ.complexDef_473 ∈ Λ.auxDef_13256 := by
  refine ⟨![Λ.L2.ω₁, Λ.L2.ω₂], ?_⟩
  ext k
  fin_cases k <;>
    simp [AuxNs420.complexDef_473, AuxNs420.aux_sym_3725, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Λ.aux_sym_7333, Λ.hM1]

theorem mem_of_complex_lem_81 {l : ℂ} (Λ : AuxNs420 l) : Λ.complexDef_473 ∈ Λ.aux_sym_2064 := by
  intro k _
  fin_cases k <;> simp [AuxNs420.complexDef_473, AuxNs420.aux_sym_7739, PeriodPair.ω₁_mem_lattice, PeriodPair.ω₂_mem_lattice]

end

end aux_sym_8266.aux_sym_6392
