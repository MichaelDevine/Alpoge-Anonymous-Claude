import Proofs.Scheme.SchemeNumberFieldMatrix4

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.MatrixSubgroupNs
open AuxNs4536 CategoryTheory MonObj Matrix Multiplicative

variable {K : aux_decl_563} {A : AuxNs6036 K} {g : ℕ}

def pre (Φ : aux_sym_2504 A g) (n : ℕ+) (H : Subgroup (AuxStruct92 A)) : AddSubgroup (aux_sym_9078.aux_sym_6975 g → ZMod n) where
  carrier := {p | Φ.t n (ofAdd p) ∈ H}
  zero_mem' := by
    show Φ.t n (ofAdd 0) ∈ H
    rw [ofAdd_zero, map_one]; exact H.one_mem
  add_mem' {a b} ha hb := by
    show Φ.t n (ofAdd (a + b)) ∈ H
    rw [ofAdd_add, map_mul]; exact H.mul_mem ha hb
  neg_mem' {a} ha := by
    show Φ.t n (ofAdd (-a)) ∈ H
    rw [ofAdd_neg, map_inv]; exact H.inv_mem ha

theorem aux_sym_472 (Φ : aux_sym_2504 A g) (n : ℕ+) (H : Subgroup (AuxStruct92 A)) (h : ∀ P ∈ H, ∀ s, aux_sym_47 s P ∈ H) :
    Stab Φ.L n (pre Φ n H) := fun s p hp => by
  show Φ.t n (ofAdd (aux_sym_3555 n (Φ.L.ρ s) *ᵥ p)) ∈ H
  rw [← Φ.law]; exact h _ hp s

theorem aux_sym_283 (Φ : aux_sym_2504 A g) (n : ℕ+) (P : AuxStruct92 A) (hP : P ^ (n : ℕ) = 1) : ∃ p, Φ.t n (ofAdd p) = P := by
  obtain ⟨x, hx⟩ := MonoidHom.mem_range.1 (((Φ.aux_sym_6437 n).2 P).2 hP)
  exact ⟨toAdd x, by rw [ofAdd_toAdd]; exact hx⟩

theorem tor (Φ : aux_sym_2504 A g) (n : ℕ+) (p : aux_sym_9078.aux_sym_6975 g → ZMod n) : Φ.t n (ofAdd p) ^ (n : ℕ) = 1 :=
  ((Φ.aux_sym_6437 n).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)

theorem _root_.aux_sym_9716.P.aux_decl_180 : aux_sym_9716.auxDef_11369 := by
  intro K _ A _ g Φ X hD hS hP n hn H hH
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, (m : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  have hst := aux_sym_472 Φ m H (fun P h s => (hH P h).2 s)
  obtain ⟨aux_sym_3759, -, -, aux_sym_6804, h_step_3104, -⟩ := hS 1 ⊥ (fun s p hp => by
    rw [AddSubgroup.mem_bot] at hp ⊢; rw [hp, Matrix.mulVec_zero])
  have hX : 1 ≤ X := le_trans aux_sym_6804 h_step_3104
  by_cases hpr : (m : ℕ).Prime ∧ X < m
  · obtain ⟨u, hu, h1, h2⟩ := hP m (pre Φ m H) hst hpr.1 hpr.2
    obtain ⟨f, hf⟩ := hD.mor u hu
    refine ⟨1, f, one_pos, hX, ?_, ?_, fun _ _ P h_step_31056 => ?_⟩
    · intro P h_step_43576
      obtain ⟨p, rfl⟩ := aux_sym_283 Φ m P h_step_43576
      exact (congrArg (· ∈ H) (hf m p)).mpr (h1 p)
    · intro P h_step_31056
      obtain ⟨p, rfl⟩ := aux_sym_283 Φ m P (hH P h_step_31056).1
      refine ⟨Φ.t m (ofAdd p), tor Φ m p, ?_⟩
      rw [pow_one]
      exact (hf m p).trans (congrArg (fun x => Φ.t m (ofAdd x)) (h2 p h_step_31056))
    · obtain ⟨p, rfl⟩ := aux_sym_283 Φ m P (hH P h_step_31056).1
      exact (hf m p).trans (congrArg (fun x => Φ.t m (ofAdd x)) (h2 p h_step_31056))
  · obtain ⟨N, u, hu, hN, hNX, h1, h2⟩ := hS m (pre Φ m H) hst
    obtain ⟨f, hf⟩ := hD.mor u hu
    refine ⟨N, f, hN, hNX, ?_, ?_, fun h_step_48525 h2' => absurd ⟨h_step_48525, h2'⟩ hpr⟩
    · intro P h_step_43576
      obtain ⟨p, rfl⟩ := aux_sym_283 Φ m P h_step_43576
      exact (congrArg (· ∈ H) (hf m p)).mpr (h1 p)
    · intro P h_step_31056
      obtain ⟨p, rfl⟩ := aux_sym_283 Φ m P (hH P h_step_31056).1
      obtain ⟨q, hq⟩ := h2 p h_step_31056
      refine ⟨Φ.t m (ofAdd q), tor Φ m q, ?_⟩
      rw [← map_pow (Φ.t m), ← ofAdd_nsmul, ← hq]
      exact hf m q

end aux_sym_9716.P.MatrixSubgroupNs
