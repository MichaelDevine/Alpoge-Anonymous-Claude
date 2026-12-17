module
public import Proofs.Matrix.MatrixIdealEnnreal2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : aux_sym_223) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem ideal_eq_lem_69 [IsDedekindDomain O] {P : Nat.Primes} {ε : ℕ → O} (hε : idealDef_36 P ε)
    (𝔓 : Ideal O) [𝔓.IsPrime] (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal O), h_step_53303.IsPrime → ((P : ℕ) : O) ∈ h_step_53303 → h_step_53303 ≠ 𝔓 → ε N ∈ h_step_53303 ^ N)
    (a : O) (ha : ∀ h_step_53303 : Ideal O, h_step_53303.IsPrime → ((P : ℕ) : O) ∈ h_step_53303 → h_step_53303 ≠ 𝔓 → a ∉ h_step_53303) (N : ℕ) :
    ∃ c x : O, (1 : O) = a * c + x ∧ x * (1 - ε N) ∈ Ideal.span {((P : ℕ) : O) ^ N} := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, 1, by ring, by simp⟩
  set I : Ideal O := Ideal.span {((P : ℕ) : O) ^ N} with hI
  let J : Ideal O :=
    { carrier := {x | x * (1 - ε N) ∈ I}
      add_mem' := fun {x y} hx hy => by
        show (x + y) * (1 - ε N) ∈ I
        rw [add_mul]
        exact I.add_mem hx hy
      zero_mem' := by
        show (0 : O) * (1 - ε N) ∈ I
        rw [zero_mul]
        exact I.zero_mem
      smul_mem' := fun c x hx => by
        show (c * x) * (1 - ε N) ∈ I
        rw [mul_assoc]
        exact I.mul_mem_left c hx }
  have hPJ : ((P : ℕ) : O) ^ N ∈ J := by
    show ((P : ℕ) : O) ^ N * (1 - ε N) ∈ I
    exact I.mul_mem_right _ (Ideal.mem_span_singleton_self _)
  have h_step_25043 : ε N ∈ J := by
    show ε N * (1 - ε N) ∈ I
    have h := (hε N).1
    rw [show ε N * (1 - ε N) = -(ε N * ε N - ε N) by ring]
    exact I.neg_mem h
  have h_step_20657 : ε N ∉ 𝔓 := by
    intro h
    have h1 : ε N - 1 ∈ 𝔓 := Ideal.pow_le_self hN.ne' (aux_sym_3785 N)
    apply Ideal.IsPrime.ne_top ‹𝔓.IsPrime›
    rw [Ideal.eq_top_iff_one]
    have h2 := 𝔓.sub_mem h h1
    rwa [sub_sub_cancel] at h2
  have htop : Ideal.span {a} ⊔ J = ⊤ := by
    by_contra aux_sym_8036
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ aux_sym_8036
    have h_step_6228 : J ≤ M := le_trans le_sup_right hle
    have haM : a ∈ M := hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self a))
    have h_step_31127 : ((P : ℕ) : O) ∈ M := hM.isPrime.mem_of_pow_mem N (h_step_6228 hPJ)
    by_cases h_step_24403 : M = 𝔓
    · exact h_step_20657 (h_step_24403 ▸ h_step_6228 h_step_25043)
    · exact ha M hM.isPrime h_step_31127 h_step_24403 haM
  have h1 : (1 : O) ∈ Ideal.span {a} ⊔ J := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h1
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  exact ⟨c, z, by rw [← hyz]; ring, hz⟩

end aux_sym_9833.Field
