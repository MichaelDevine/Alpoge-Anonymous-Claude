module
public import Proofs.WittVector.WittMvpolyFinrank

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs27
open MvPolynomial aux_sym_6310

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem aux_eq_lem_15184 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x y : ℤ) (b₁ b₂ : Fin s × Fin m →₀ ℕ) :
    finsuppSumDef_12 p g α i₀ (x + y) (b₁ + b₂) = finsuppSumDef_12 p g α i₀ x b₁ + finsuppSumDef_12 p g α i₀ y b₂ := by
  simp only [finsuppSumDef_12, map_add, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  ring

theorem aux_eq_lem_11891 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x y : ℤ) (b : Fin s × Fin m →₀ ℕ) :
    finsuppSumDef_12 p g α i₀ y b = finsuppSumDef_12 p g α i₀ x b + (y - x) := by
  simp only [finsuppSumDef_12]
  ring

theorem aux_eq_lem_13563 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) :
    finsuppSumDef_12 p g α i₀ x (0 : Fin s × Fin m →₀ ℕ) = x := by
  simp [finsuppSumDef_12]

theorem finsupp_lem_9 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (v : Fin s × Fin m) :
    finsuppSumDef_12 p g α i₀ x (Finsupp.single v 1) =
      x - α * (((v.2 : ℕ) + 1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) +
        (auxDef_8027 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [finsuppSumDef_12, Finsupp.weight_apply, Finsupp.sum_single_index, aux_sym_10461, aux_sym_1715]

def coeffDef_11 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : AuxNs6552 K R s H) (m g α : ℕ) (i₀ : Fin s)
    (x : ℤ) : AddSubgroup (aux_sym_7179 R s m) where
  carrier := {Q | coeffDef_2 p K Φ g α i₀ x Q}
  zero_mem' := by
    intro b
    have e : (0 : aux_sym_7179 R s m).coeff b = 0 := by simp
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

variable {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : AuxNs6552 K R s H) (m g α : ℕ) (i₀ : Fin s)

theorem aux_iff_lem_1202 (x : ℤ) (Q : aux_sym_7179 R s m) :
    Q ∈ coeffDef_11 (p := p) Φ m g α i₀ x ↔ coeffDef_2 p K Φ g α i₀ x Q :=
  Iff.rfl

theorem aux_mem_lem_2203 (D : ℕ) (r : R) (hr : r ∈ Φ.F D) :
    (C r : aux_sym_7179 R s m) ∈ coeffDef_11 (p := p) Φ m g α i₀ D := by
  rw [aux_iff_lem_1202]
  intro b
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst h
    rw [aux_eq_lem_13563]
    exact ⟨fun h' => absurd h' (by omega), by simpa using hr⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

theorem aux_mem_lem_409 (v : Fin s × Fin m) :
    (X v : aux_sym_7179 R s m) ∈ coeffDef_11 (p := p) Φ m g α i₀
      ((α * ((v.2 : ℕ) + 1) - auxDef_8027 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
  rw [aux_iff_lem_1202]
  intro b
  rw [coeff_X']
  split_ifs with h
  · subst h
    have e : finsuppSumDef_12 p g α i₀ ((α * ((v.2 : ℕ) + 1) - auxDef_8027 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        (Finsupp.single v 1) = 0 := by
      rw [finsupp_lem_9]
      ring
    rw [e]
    exact ⟨fun h' => absurd h' (lt_irrefl 0), by simpa using Φ.one⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

theorem aux_mono_lem_18 : Monotone (coeffDef_11 (p := p) Φ m g α i₀) := by
  intro x y hxy Q hQ
  rw [aux_iff_lem_1202] at hQ ⊢
  intro b
  have e := aux_eq_lem_11891 (p := p) g α i₀ x y b
  exact ⟨fun h => (hQ b).1 (by omega),
    Φ.mono (by omega : (finsuppSumDef_12 p g α i₀ x b).toNat ≤ (finsuppSumDef_12 p g α i₀ y b).toNat) (hQ b).2⟩

theorem aux_mem_lem_1475 {x y : ℤ} {a b : aux_sym_7179 R s m} (ha : a ∈ coeffDef_11 (p := p) Φ m g α i₀ x)
    (hb : b ∈ coeffDef_11 (p := p) Φ m g α i₀ y) : a * b ∈ coeffDef_11 (p := p) Φ m g α i₀ (x + y) := by
  rw [aux_iff_lem_1202] at ha hb ⊢
  intro c
  rw [MvPolynomial.coeff_mul]
  have key : ∀ q : (Fin s × Fin m →₀ ℕ) × (Fin s × Fin m →₀ ℕ), q.1 + q.2 = c → (finsuppSumDef_12 p g α i₀ (x + y) c < 0 → a.coeff q.1 * b.coeff q.2 = 0) ∧
      a.coeff q.1 * b.coeff q.2 ∈ Φ.F (finsuppSumDef_12 p g α i₀ (x + y) c).toNat := by
    rintro ⟨c₁, c₂⟩ hq
    dsimp only at hq ⊢
    subst hq
    rw [aux_eq_lem_15184]
    by_cases h₁ : finsuppSumDef_12 p g α i₀ x c₁ < 0
    · rw [(ha c₁).1 h₁, zero_mul]
      exact ⟨fun _ => rfl, zero_mem _⟩
    by_cases h₂ : finsuppSumDef_12 p g α i₀ y c₂ < 0
    · rw [(hb c₂).1 h₂, mul_zero]
      exact ⟨fun _ => rfl, zero_mem _⟩
    refine ⟨fun h => absurd h (by omega), ?_⟩
    have e : (finsuppSumDef_12 p g α i₀ x c₁ + finsuppSumDef_12 p g α i₀ y c₂).toNat =
        (finsuppSumDef_12 p g α i₀ x c₁).toNat + (finsuppSumDef_12 p g α i₀ y c₂).toNat := by omega
    rw [e]
    exact Φ.mul (ha c₁).2 (hb c₂).2
  exact ⟨fun h => Finset.sum_eq_zero fun q hq => (key q (by simpa using hq)).1 h,
    Submodule.sum_mem _ fun q hq => (key q (by simpa using hq)).2⟩

def auxDef_2588 : aux_sym_6440 (aux_sym_7179 R s m) where
  F := coeffDef_11 (p := p) Φ m g α i₀
  one := by
    simpa using aux_mem_lem_2203 (p := p) Φ m g α i₀ 0 1 Φ.one
  mul := aux_mem_lem_1475 (p := p) Φ m g α i₀

theorem aux_decl_708 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], auxDef_2362 p K := by
  intro p _ K _ _ s H m g α R _ _ Φ i₀
  exact ⟨auxDef_2588 (p := p) Φ m g α i₀, aux_mono_lem_18 (p := p) Φ m g α i₀, fun x Q => Iff.rfl,
    fun D r hr => aux_mem_lem_2203 (p := p) Φ m g α i₀ D r hr, fun v => aux_mem_lem_409 (p := p) Φ m g α i₀ v⟩

end aux_sym_5167.aux_sym_10678.AuxNs27
