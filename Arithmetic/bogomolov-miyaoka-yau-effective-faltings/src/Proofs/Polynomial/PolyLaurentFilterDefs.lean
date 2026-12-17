import Proofs.Polynomial.PolyLaurentLinearMapEq

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {R : Type} [CommRing R] {k : ℕ}

structure AuxNs4188 (n : Fin k → ℕ) (b : Fin k → R⸨X⸩) : Prop where
  monic : ∀ a, AuxNs2916 (n a) (b a)
  inj : ∀ a a', n a ≡ n a' [MOD k] → a = a'

variable {φ f : R⸨X⸩} {n : Fin k → ℕ} {b : Fin k → R⸨X⸩} {q : Fin k → R[X]} {m : ℤ}

private theorem finset_coeff_lt_of_poly_lem_3 (φ : R⸨X⸩) (b : Fin k → R⸨X⸩) (q : Fin k → R[X]) (e : ℕ) :
    ∃ N, e < N ∧ ∑ a, aeval φ (q a) * b a =
      ∑ p ∈ Finset.univ ×ˢ Finset.range N, (q p.1).coeff p.2 • (φ ^ p.2 * b p.1) := by
  refine ⟨(Finset.univ.sup fun a => (q a).natDegree) + e + 1, by omega, ?_⟩
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha => ?_
  have := Finset.le_sup (f := fun a => (q a).natDegree) ha
  rw [finset_coeff_eq_of_poly_lem_5 φ (n := (Finset.univ.sup fun a => (q a).natDegree) + e + 1) (by omega), Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => eq_of_laurent_lem_16 _ _ _

private theorem AuxNs4188.aux_injective_lem_2 (hb : AuxNs4188 n b) :
    Function.Injective fun p : Fin k × ℕ => p.2 * k + n p.1 := by
  rintro ⟨a, e⟩ ⟨a', e'⟩ h
  simp only at h
  obtain rfl : a = a' := hb.inj a a' (by
    have := congrArg (· % k) h
    simpa only [Nat.ModEq, Nat.mul_add_mod_of_lt, Nat.mul_add_mod'] using this)
  rw [Nat.eq_of_mul_eq_mul_right a.pos (Nat.add_right_cancel h)]

theorem AuxNs4188.aux_eq_zero_lem_20 (hb : AuxNs4188 n b) (hφ : AuxNs2916 k φ) (h : AuxNs3860 m (∑ a, aeval φ (q a) * b a))
    {a : Fin k} {e : ℕ} (hm : m < (e * k + n a : ℕ)) : (q a).coeff e = 0 := by
  obtain ⟨N, hN, h'⟩ := finset_coeff_lt_of_poly_lem_3 φ b q e
  rw [h'] at h
  exact eq_zero_of_sum_lem_13 hb.aux_injective_lem_2.injOn (fun p _ => (hφ.pow p.2).mul (hb.monic p.1)) h (a, e)
    (by simpa using hN) hm

theorem AuxNs4188.coeff_sum_lem (hb : AuxNs4188 n b) (hφ : AuxNs2916 k φ) {a : Fin k} {e : ℕ}
    (h : AuxNs3860 (e * k + n a : ℕ) (∑ a, aeval φ (q a) * b a)) :
    (∑ a, aeval φ (q a) * b a).coeff (-(e * k + n a : ℕ)) = (q a).coeff e := by
  obtain ⟨N, hN, h'⟩ := finset_coeff_lt_of_poly_lem_3 φ b q e
  rw [h']
  exact coeff_sum_eq_lem_7 hb.aux_injective_lem_2.injOn (fun p _ => (hφ.pow p.2).mul (hb.monic p.1)) (i := (a, e))
    (by simpa using hN) fun p _ hp => hb.aux_eq_zero_lem_20 hφ h (Int.ofNat_lt.2 hp)

theorem AuxNs4188.aux_eq_zero_lem_13 (hb : AuxNs4188 n b) (hφ : AuxNs2916 k φ) (h : ∑ a, aeval φ (q a) * b a = 0) : q = 0 := by
  ext a e
  exact hb.aux_eq_zero_lem_20 (m := -1) hφ (h ▸ AuxNs3860.aux_sym_256) (by omega)

private theorem aux_eq_lem_7401 {a a' : Fin k} (h : a * (k + 1) ≡ a' * (k + 1) [MOD k]) : a = a' :=
  Fin.ext (by simpa only [Nat.ModEq, Nat.mul_succ, Nat.mul_add_mod', Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt a'.2]
    using h)

theorem aux_lem_25415 (hf : AuxNs2916 (k + 1) f) : AuxNs4188 (fun j : Fin k => j * (k + 1)) fun j => f ^ (j : ℕ) :=
  ⟨fun j => hf.pow j, fun _ _ => aux_eq_lem_7401⟩

theorem aux_lem_27549 {l : ℕ} (hb : ∀ a : Fin k, AuxNs2916 (l + a) (b a)) : AuxNs4188 (fun a : Fin k => l + a) b :=
  ⟨hb, fun a a' h => Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' l h) a.2 a'.2)⟩

def aux_sym_257 (p : AuxStruct7 k) : ℕ := p.1.1 * k + p.1.2 * (k + 1)

theorem aux_injective_lem_258 : Function.Injective (aux_sym_257 : AuxStruct7 k → ℕ) := by
  rintro ⟨⟨i, j⟩, _⟩ ⟨⟨i', j'⟩, _⟩ h
  simp only [aux_sym_257] at h
  obtain rfl : j = j' := aux_eq_lem_7401 (by
    have := congrArg (· % k) h
    simpa only [Nat.ModEq, Nat.mul_add_mod'] using this)
  obtain rfl : i = i' := Fin.ext (Nat.eq_of_mul_eq_mul_right j.pos (Nat.add_right_cancel h))
  rfl

theorem aux_lem_30659 (hφ : AuxNs2916 k φ) (hf : AuxNs2916 (k + 1) f) (p : AuxStruct7 k) :
    AuxNs2916 (aux_sym_257 p) (φ ^ (p.1.1 : ℕ) * f ^ (p.1.2 : ℕ)) :=
  (hφ.pow _).mul (hf.pow _)

end aux_sym_5167.aux_sym_7962.AuxNs5282
