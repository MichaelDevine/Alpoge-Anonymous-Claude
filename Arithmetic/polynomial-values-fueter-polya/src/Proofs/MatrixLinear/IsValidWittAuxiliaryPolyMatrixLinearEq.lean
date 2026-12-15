module
public import Proofs.WittSubspace.IsValidWittAuxiliaryPolyWittSubspaceNs514

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial
open MvPolynomial WittJetPolynomials

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem matrix_linear_eq_lem_12826 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x y : ℤ) (b₁ b₂ : Fin s × Fin m →₀ ℕ) :
    sumDef_544 p g α i₀ (x + y) (b₁ + b₂) = sumDef_544 p g α i₀ x b₁ + sumDef_544 p g α i₀ y b₂ := by
  simp only [sumDef_544, map_add, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  ring

theorem matrix_linear_eq_lem_10078 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x y : ℤ) (b : Fin s × Fin m →₀ ℕ) :
    sumDef_544 p g α i₀ y b = sumDef_544 p g α i₀ x b + (y - x) := by
  simp only [sumDef_544]
  ring

theorem matrix_linear_eq_lem_11482 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) :
    sumDef_544 p g α i₀ x (0 : Fin s × Fin m →₀ ℕ) = x := by
  simp [sumDef_544]

theorem matrix_linear_eq_lem_2314 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (v : Fin s × Fin m) :
    sumDef_544 p g α i₀ x (Finsupp.single v 1) =
      x - α * (((v.2 : ℕ) + 1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) +
        (wittSubspaceDef_606 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [sumDef_544, Finsupp.weight_apply, Finsupp.sum_single_index, wittMvpolyPolyDef_78, wittSubspaceDef_192]

def matrixLinearDef_264 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : PolynomialRingsLemmasNs K R s H) (m g α : ℕ) (i₀ : Fin s)
    (x : ℤ) : AddSubgroup (ArtinGaloisNs2104 R s m) where
  carrier := {Q | IsWittSubspacePropPred2 p K Φ g α i₀ x Q}
  zero_mem' := by
    intro b
    have e : (0 : ArtinGaloisNs2104 R s m).coeff b = 0 := by simp
    exact ⟨fun _ => e, by rw [e]; exact zero_mem _⟩
  add_mem' := by
    intro Q₁ Q₂ h₁ h₂ b
    have e : (Q₁ + Q₂).coeff b = Q₁.coeff b + Q₂.coeff b := by simp
    refine ⟨fun h => by rw [e, (h₁ b).1 h, (h₂ b).1 h, add_zero], ?_⟩
    rw [e]
    exact add_mem (h₁ b).2 (h₂ b).2
  neg_mem' := by
    intro Q h b
    have e : (-Q).coeff b = -Q.coeff b := by simp
    refine ⟨fun hb => by rw [e, (h b).1 hb, neg_zero], ?_⟩
    rw [e]
    exact neg_mem (h b).2

variable {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : PolynomialRingsLemmasNs K R s H) (m g α : ℕ) (i₀ : Fin s)

theorem matrix_linear_mem_lem_1526 (x : ℤ) (Q : ArtinGaloisNs2104 R s m) :
    Q ∈ matrixLinearDef_264 (p := p) Φ m g α i₀ x ↔ IsWittSubspacePropPred2 p K Φ g α i₀ x Q :=
  Iff.rfl

theorem matrix_linear_mem_lem_2214 (D : ℕ) (r : R) (hr : r ∈ Φ.F D) :
    (C r : ArtinGaloisNs2104 R s m) ∈ matrixLinearDef_264 (p := p) Φ m g α i₀ D := by
  rw [matrix_linear_mem_lem_1526]
  intro b
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst h
    rw [matrix_linear_eq_lem_11482]
    exact ⟨fun h' => absurd h' (by omega), by simpa using hr⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

theorem matrix_linear_mem_lem_392 (v : Fin s × Fin m) :
    (X v : ArtinGaloisNs2104 R s m) ∈ matrixLinearDef_264 (p := p) Φ m g α i₀
      ((α * ((v.2 : ℕ) + 1) - wittSubspaceDef_606 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
  rw [matrix_linear_mem_lem_1526]
  intro b
  rw [coeff_X']
  split_ifs with h
  · subst h
    have e : sumDef_544 p g α i₀ ((α * ((v.2 : ℕ) + 1) - wittSubspaceDef_606 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        (Finsupp.single v 1) = 0 := by
      rw [matrix_linear_eq_lem_2314]
      ring
    rw [e]
    exact ⟨fun h' => absurd h' (lt_irrefl 0), by simpa using Φ.one⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

theorem mono_eq_lem_18 : Monotone (matrixLinearDef_264 (p := p) Φ m g α i₀) := by
  intro x y hxy Q hQ
  rw [matrix_linear_mem_lem_1526] at hQ ⊢
  intro b
  have e := matrix_linear_eq_lem_10078 (p := p) g α i₀ x y b
  exact ⟨fun h => (hQ b).1 (by omega),
    Φ.mono (by omega : (sumDef_544 p g α i₀ x b).toNat ≤ (sumDef_544 p g α i₀ y b).toNat) (hQ b).2⟩

theorem matrix_linear_prop_lem_1314 {x y : ℤ} {a b : ArtinGaloisNs2104 R s m} (ha : a ∈ matrixLinearDef_264 (p := p) Φ m g α i₀ x)
    (hb : b ∈ matrixLinearDef_264 (p := p) Φ m g α i₀ y) : a * b ∈ matrixLinearDef_264 (p := p) Φ m g α i₀ (x + y) := by
  rw [matrix_linear_mem_lem_1526] at ha hb ⊢
  intro c
  rw [MvPolynomial.coeff_mul]
  have key : ∀ q : (Fin s × Fin m →₀ ℕ) × (Fin s × Fin m →₀ ℕ), q.1 + q.2 = c → (sumDef_544 p g α i₀ (x + y) c < 0 → a.coeff q.1 * b.coeff q.2 = 0) ∧
      a.coeff q.1 * b.coeff q.2 ∈ Φ.F (sumDef_544 p g α i₀ (x + y) c).toNat := by
    rintro ⟨c₁, c₂⟩ hq
    dsimp only at hq ⊢
    subst hq
    rw [matrix_linear_eq_lem_12826]
    by_cases h₁ : sumDef_544 p g α i₀ x c₁ < 0
    · rw [(ha c₁).1 h₁, zero_mul]
      exact ⟨fun _ => rfl, zero_mem _⟩
    by_cases h₂ : sumDef_544 p g α i₀ y c₂ < 0
    · rw [(hb c₂).1 h₂, mul_zero]
      exact ⟨fun _ => rfl, zero_mem _⟩
    refine ⟨fun h => absurd h (by omega), ?_⟩
    have e : (sumDef_544 p g α i₀ x c₁ + sumDef_544 p g α i₀ y c₂).toNat =
        (sumDef_544 p g α i₀ x c₁).toNat + (sumDef_544 p g α i₀ y c₂).toNat := by omega
    rw [e]
    exact Φ.mul (ha c₁).2 (hb c₂).2
  exact ⟨fun h => Finset.sum_eq_zero fun q hq => (key q (by simpa using hq)).1 h,
    Submodule.sum_mem _ fun q hq => (key q (by simpa using hq)).2⟩

def matrixLinearDef_292 : FilteredRingGrading (ArtinGaloisNs2104 R s m) where
  F := matrixLinearDef_264 (p := p) Φ m g α i₀
  one := by
    simpa using matrix_linear_mem_lem_2214 (p := p) Φ m g α i₀ 0 1 Φ.one
  mul := matrix_linear_prop_lem_1314 (p := p) Φ m g α i₀

theorem prime_eq_lem_132 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], IsMonoIffPred p K := by
  intro p _ K _ _ s H m g α R _ _ Φ i₀
  exact ⟨matrixLinearDef_292 (p := p) Φ m g α i₀, mono_eq_lem_18 (p := p) Φ m g α i₀, fun x Q => Iff.rfl,
    fun D r hr => matrix_linear_mem_lem_2214 (p := p) Φ m g α i₀ D r hr, fun v => matrix_linear_mem_lem_392 (p := p) Φ m g α i₀ v⟩

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial
