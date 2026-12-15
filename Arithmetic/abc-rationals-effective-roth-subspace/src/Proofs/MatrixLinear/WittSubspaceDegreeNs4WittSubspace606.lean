import Proofs.WittSubspace.WittSubspaceNs940FinrankSubmoduleMono

noncomputable section

namespace ExplicitBounds.WittSubspaceDegreeNs4

open MvPolynomial WittJetPolynomials

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def wittSubspaceDef_606 {s : ℕ} (g : ℕ) (i₀ i : Fin s) : ℕ := if i = i₀ then 4 * g else 8 * g

def sumDef_544 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (b : Fin s × Fin m →₀ ℕ) : ℤ :=
  x - α * Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b +
    ∑ i, (wittSubspaceDef_606 g i₀ i : ℤ) * Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b

def IsWittSubspacePropPred2 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : WittSubspaceNs940.FinrankSubmoduleMonoStruct K R s H)
    {m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (Q : WittSubspaceNs940.mvpolyPolyDef_128 R s m) : Prop :=
  ∀ b, (sumDef_544 p g α i₀ x b < 0 → Q.coeff b = 0) ∧
    Q.coeff b ∈ Φ.space (sumDef_544 p g α i₀ x b).toNat

section ConvexMeasureNs326

variable {p} {s m : ℕ} (g α : ℕ) (i₀ : Fin s)

omit [Fact p.Prime]

private theorem matrix_linear_eq_lem_12826 (x y : ℤ) (b₁ b₂ : Fin s × Fin m →₀ ℕ) :
    sumDef_544 p g α i₀ (x + y) (b₁ + b₂) = sumDef_544 p g α i₀ x b₁ + sumDef_544 p g α i₀ y b₂ := by
  simp only [sumDef_544, map_add, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  ring

private theorem matrix_linear_eq_lem_10078 (x y : ℤ) (b : Fin s × Fin m →₀ ℕ) :
    sumDef_544 p g α i₀ y b = sumDef_544 p g α i₀ x b + (y - x) := by
  simp only [sumDef_544]
  ring

private theorem matrix_linear_eq_lem_11482 (x : ℤ) : sumDef_544 p g α i₀ x (0 : Fin s × Fin m →₀ ℕ) = x := by
  simp [sumDef_544]

private theorem matrix_linear_eq_lem_2314 (x : ℤ) (v : Fin s × Fin m) :
    sumDef_544 p g α i₀ x (Finsupp.single v 1) =
      x - α * (((v.2 : ℕ) + 1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) +
        (wittSubspaceDef_606 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [sumDef_544, Finsupp.weight_apply, Finsupp.sum_single_index, WittSubspaceNs940.wittSubspaceDef_150,
      WittSubspaceNs940.IsWittPrimeMonoLePred]

end ConvexMeasureNs326

section ConvexMeasureNs1734

variable {p K} {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
  (Φ : WittSubspaceNs940.FinrankSubmoduleMonoStruct K R s H) {m : ℕ} (g α : ℕ) (i₀ : Fin s)

omit [Fact p.Prime] [CharP K p]

private theorem matrix_linear_prop_lem_296 {D : ℕ} {r : R} (hr : r ∈ Φ.space D) :
    IsWittSubspacePropPred2 p K Φ g α i₀ D (C r : WittSubspaceNs940.mvpolyPolyDef_128 R s m) := by
  intro b
  rw [coeff_C]
  split_ifs with h
  · subst h
    rw [matrix_linear_eq_lem_11482]
    exact ⟨fun h' => absurd h' (by omega), by simpa using hr⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

private theorem matrix_linear_prop_lem_2108 {x y : ℤ} {P Q : WittSubspaceNs940.mvpolyPolyDef_128 R s m}
    (hP : IsWittSubspacePropPred2 p K Φ g α i₀ x P) (hQ : IsWittSubspacePropPred2 p K Φ g α i₀ y Q) :
    IsWittSubspacePropPred2 p K Φ g α i₀ (x + y) (P * Q) := by
  intro c
  have key : ∀ c₁ c₂, c₁ + c₂ = c →
      (sumDef_544 p g α i₀ (x + y) c < 0 → P.coeff c₁ * Q.coeff c₂ = 0) ∧
        P.coeff c₁ * Q.coeff c₂ ∈ Φ.space (sumDef_544 p g α i₀ (x + y) c).toNat := by
    rintro c₁ c₂ rfl
    rw [matrix_linear_eq_lem_12826]
    by_cases h₁ : sumDef_544 p g α i₀ x c₁ < 0
    · simp [(hP c₁).1 h₁]
    by_cases h₂ : sumDef_544 p g α i₀ y c₂ < 0
    · simp [(hQ c₂).1 h₂]
    refine ⟨fun h => absurd h (by omega), ?_⟩
    rw [Int.toNat_add (by omega) (by omega)]
    exact Φ.mul_mem (hP c₁).2 (hQ c₂).2
  rw [coeff_mul]
  exact ⟨fun h => Finset.sum_eq_zero fun q hq => (key q.1 q.2 (by simpa using hq)).1 h,
    Submodule.sum_mem _ fun q hq => (key q.1 q.2 (by simpa using hq)).2⟩

end ConvexMeasureNs1734

def prime_eq_lem_132 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    (Φ : WittSubspaceNs940.FinrankSubmoduleMonoStruct K R s H) (m g α : ℕ) (i₀ : Fin s) :
    FilteredRingGrading (WittSubspaceNs940.mvpolyPolyDef_128 R s m) where
  F x :=
    { carrier := {Q | IsWittSubspacePropPred2 p K Φ g α i₀ x Q}
      add_mem' := fun h₁ h₂ b =>
        ⟨fun h => by simp [(h₁ b).1 h, (h₂ b).1 h], by simpa using add_mem (h₁ b).2 (h₂ b).2⟩
      zero_mem' := fun b => by simp
      neg_mem' := fun h b => ⟨fun hb => by simp [(h b).1 hb], by simpa using neg_mem (h b).2⟩ }
  one := show IsWittSubspacePropPred2 p K Φ g α i₀ 0 1 by simpa using matrix_linear_prop_lem_296 Φ g α i₀ (m := m) (D := 0) Φ.one_mem
  mul := matrix_linear_prop_lem_2108 Φ g α i₀

variable {p K} {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
  (Φ : WittSubspaceNs940.FinrankSubmoduleMonoStruct K R s H) (m g α : ℕ) (i₀ : Fin s)

omit [Fact p.Prime] [CharP K p]

theorem matrix_linear_iff_lem_134 (x : ℤ) (Q : WittSubspaceNs940.mvpolyPolyDef_128 R s m) :
    Q ∈ (prime_eq_lem_132 p K Φ m g α i₀).F x ↔ IsWittSubspacePropPred2 p K Φ g α i₀ x Q :=
  Iff.rfl

theorem mono_eq_lem_28 : Monotone (prime_eq_lem_132 p K Φ m g α i₀).F := by
  intro x y hxy Q hQ
  rw [matrix_linear_iff_lem_134] at hQ ⊢
  intro b
  have e := matrix_linear_eq_lem_10078 (p := p) g α i₀ x y b
  exact ⟨fun h => (hQ b).1 (by omega), Φ.mono (by omega) (hQ b).2⟩

theorem matrix_linear_mem_lem_1412 (D : ℕ) (r : R) (hr : r ∈ Φ.space D) :
    (C r : WittSubspaceNs940.mvpolyPolyDef_128 R s m) ∈ (prime_eq_lem_132 p K Φ m g α i₀).F D :=
  matrix_linear_prop_lem_296 Φ g α i₀ hr

theorem matrix_linear_mem_lem_2788 (v : Fin s × Fin m) :
    (X v : WittSubspaceNs940.mvpolyPolyDef_128 R s m) ∈ (prime_eq_lem_132 p K Φ m g α i₀).F
      ((α * ((v.2 : ℕ) + 1) - wittSubspaceDef_606 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
  rw [matrix_linear_iff_lem_134]
  intro b
  rw [coeff_X]
  split_ifs with h
  · subst h
    have e : sumDef_544 p g α i₀
        ((α * ((v.2 : ℕ) + 1) - wittSubspaceDef_606 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        (Finsupp.single v 1) = 0 := by
      rw [matrix_linear_eq_lem_2314]
      ring
    rw [e]
    exact ⟨fun h' => absurd h' (lt_irrefl 0), by simpa using Φ.one_mem⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

end ExplicitBounds.WittSubspaceDegreeNs4
