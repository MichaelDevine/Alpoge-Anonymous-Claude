import Proofs.WittVector.WittMvpolyFinrankDefs2

noncomputable section

namespace aux_sym_4781.AuxNs3761

open MvPolynomial aux_sym_6310

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def auxDef_8027 {s : ℕ} (g : ℕ) (i₀ i : Fin s) : ℕ := if i = i₀ then 4 * g else 8 * g

def finsuppSumDef_12 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (b : Fin s × Fin m →₀ ℕ) : ℤ :=
  x - α * Finsupp.weight (aux_sym_8528.auxDef_1566 p) b +
    ∑ i, (auxDef_8027 g i₀ i : ℤ) * Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b

def coeffDef_2 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : aux_sym_8528.FinrankSubmoduleStruct K R s H)
    {m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (Q : aux_sym_8528.mvpolyDef_24 R s m) : Prop :=
  ∀ b, (finsuppSumDef_12 p g α i₀ x b < 0 → Q.coeff b = 0) ∧
    Q.coeff b ∈ Φ.space (finsuppSumDef_12 p g α i₀ x b).toNat

section AuxNs1240

variable {p} {s m : ℕ} (g α : ℕ) (i₀ : Fin s)

omit [Fact p.Prime]

private theorem aux_eq_lem_15184 (x y : ℤ) (b₁ b₂ : Fin s × Fin m →₀ ℕ) :
    finsuppSumDef_12 p g α i₀ (x + y) (b₁ + b₂) = finsuppSumDef_12 p g α i₀ x b₁ + finsuppSumDef_12 p g α i₀ y b₂ := by
  simp only [finsuppSumDef_12, map_add, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  ring

private theorem aux_eq_lem_11891 (x y : ℤ) (b : Fin s × Fin m →₀ ℕ) :
    finsuppSumDef_12 p g α i₀ y b = finsuppSumDef_12 p g α i₀ x b + (y - x) := by
  simp only [finsuppSumDef_12]
  ring

private theorem aux_eq_lem_13563 (x : ℤ) : finsuppSumDef_12 p g α i₀ x (0 : Fin s × Fin m →₀ ℕ) = x := by
  simp [finsuppSumDef_12]

private theorem finsupp_lem_9 (x : ℤ) (v : Fin s × Fin m) :
    finsuppSumDef_12 p g α i₀ x (Finsupp.single v 1) =
      x - α * (((v.2 : ℕ) + 1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) +
        (auxDef_8027 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [finsuppSumDef_12, Finsupp.weight_apply, Finsupp.sum_single_index, aux_sym_8528.auxDef_1566,
      aux_sym_8528.auxDef_4189]

end AuxNs1240

section AuxNs5434

variable {p K} {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
  (Φ : aux_sym_8528.FinrankSubmoduleStruct K R s H) {m : ℕ} (g α : ℕ) (i₀ : Fin s)

omit [Fact p.Prime] [CharP K p]

private theorem aux_lem_4133 {D : ℕ} {r : R} (hr : r ∈ Φ.space D) :
    coeffDef_2 p K Φ g α i₀ D (C r : aux_sym_8528.mvpolyDef_24 R s m) := by
  intro b
  rw [coeff_C]
  split_ifs with h
  · subst h
    rw [aux_eq_lem_13563]
    exact ⟨fun h' => absurd h' (by omega), by simpa using hr⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

private theorem aux_lem_27705 {x y : ℤ} {P Q : aux_sym_8528.mvpolyDef_24 R s m}
    (hP : coeffDef_2 p K Φ g α i₀ x P) (hQ : coeffDef_2 p K Φ g α i₀ y Q) :
    coeffDef_2 p K Φ g α i₀ (x + y) (P * Q) := by
  intro c
  have key : ∀ c₁ c₂, c₁ + c₂ = c →
      (finsuppSumDef_12 p g α i₀ (x + y) c < 0 → P.coeff c₁ * Q.coeff c₂ = 0) ∧
        P.coeff c₁ * Q.coeff c₂ ∈ Φ.space (finsuppSumDef_12 p g α i₀ (x + y) c).toNat := by
    rintro c₁ c₂ rfl
    rw [aux_eq_lem_15184]
    by_cases h₁ : finsuppSumDef_12 p g α i₀ x c₁ < 0
    · simp [(hP c₁).1 h₁]
    by_cases h₂ : finsuppSumDef_12 p g α i₀ y c₂ < 0
    · simp [(hQ c₂).1 h₂]
    refine ⟨fun h => absurd h (by omega), ?_⟩
    rw [Int.toNat_add (by omega) (by omega)]
    exact Φ.mul_mem (hP c₁).2 (hQ c₂).2
  rw [coeff_mul]
  exact ⟨fun h => Finset.sum_eq_zero fun q hq => (key q.1 q.2 (by simpa using hq)).1 h,
    Submodule.sum_mem _ fun q hq => (key q.1 q.2 (by simpa using hq)).2⟩

end AuxNs5434

def aux_decl_708 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    (Φ : aux_sym_8528.FinrankSubmoduleStruct K R s H) (m g α : ℕ) (i₀ : Fin s) :
    aux_sym_6440 (aux_sym_8528.mvpolyDef_24 R s m) where
  F x :=
    { carrier := {Q | coeffDef_2 p K Φ g α i₀ x Q}
      add_mem' := fun h₁ h₂ b =>
        ⟨fun h => by simp [(h₁ b).1 h, (h₂ b).1 h], by simpa using add_mem (h₁ b).2 (h₂ b).2⟩
      zero_mem' := fun b => by simp
      neg_mem' := fun h b => ⟨fun hb => by simp [(h b).1 hb], by simpa using neg_mem (h b).2⟩ }
  one := show coeffDef_2 p K Φ g α i₀ 0 1 by simpa using aux_lem_4133 Φ g α i₀ (m := m) (D := 0) Φ.one_mem
  mul := aux_lem_27705 Φ g α i₀

variable {p K} {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
  (Φ : aux_sym_8528.FinrankSubmoduleStruct K R s H) (m g α : ℕ) (i₀ : Fin s)

omit [Fact p.Prime] [CharP K p]

theorem aux_iff_lem_230 (x : ℤ) (Q : aux_sym_8528.mvpolyDef_24 R s m) :
    Q ∈ (aux_decl_708 p K Φ m g α i₀).F x ↔ coeffDef_2 p K Φ g α i₀ x Q :=
  Iff.rfl

theorem aux_mono_lem_30 : Monotone (aux_decl_708 p K Φ m g α i₀).F := by
  intro x y hxy Q hQ
  rw [aux_iff_lem_230] at hQ ⊢
  intro b
  have e := aux_eq_lem_11891 (p := p) g α i₀ x y b
  exact ⟨fun h => (hQ b).1 (by omega), Φ.mono (by omega) (hQ b).2⟩

theorem aux_mem_lem_1399 (D : ℕ) (r : R) (hr : r ∈ Φ.space D) :
    (C r : aux_sym_8528.mvpolyDef_24 R s m) ∈ (aux_decl_708 p K Φ m g α i₀).F D :=
  aux_lem_4133 Φ g α i₀ hr

theorem aux_mem_lem_2746 (v : Fin s × Fin m) :
    (X v : aux_sym_8528.mvpolyDef_24 R s m) ∈ (aux_decl_708 p K Φ m g α i₀).F
      ((α * ((v.2 : ℕ) + 1) - auxDef_8027 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
  rw [aux_iff_lem_230]
  intro b
  rw [coeff_X]
  split_ifs with h
  · subst h
    have e : finsuppSumDef_12 p g α i₀
        ((α * ((v.2 : ℕ) + 1) - auxDef_8027 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        (Finsupp.single v 1) = 0 := by
      rw [finsupp_lem_9]
      ring
    rw [e]
    exact ⟨fun h' => absurd h' (lt_irrefl 0), by simpa using Φ.one_mem⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

end aux_sym_4781.AuxNs3761
