module
public import Proofs.NumberField.NumberFieldFinsetSumDefs

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace AuxNs6046
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

theorem aux_lem_9289 (q₀ : Nat.Primes) (e n N B₀ R' : ℕ) [NeZero B₀] [NeZero R'] (π : ℕ → 𝓞 L) (aux_sym_2665 : ℝ)
    (law : AuxNs2825 b c) (he : 1 ≤ e) (h_step_34512 : 1 ≤ aux_sym_2665) (hπ : ∀ k, NumberField.house (π k : L) ≤ aux_sym_2665)
    (hu : c ^ 4 * aux_sym_2665 ≤ (((q₀ : ℕ) ^ e : ℕ) : ℝ))
    (hB : c ^ 4 * aux_sym_2665 * (((q₀ : ℕ) ^ (2 * e * n) * R' : ℕ) : ℝ) ≤ (B₀ : ℝ)) (hdvd : (q₀ : ℕ) ^ e ∣ B₀)
    {Δ : Type} (Z₀ : aux_sym_1797 → Δ) (h_step_50784 : Loc Z₀) :
    ∃ G : AuxNs6046 b c, G.q₀ = q₀ ∧ G.e = e ∧ G.n = n ∧ G.N = N ∧ G.B₀ = B₀ ∧ G.R' = R' ∧ G.π = π ∧ G.aux_sym_2665 = aux_sym_2665 ∧
      Indep (fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω, fun j : Fin G.N => (G.aux_sym_491 j ω, G.aux_sym_1100 j ω)))
        Z₀ := by
  classical
  have hq : ∀ m : ℕ, NeZero ((q₀ : ℕ) ^ m * B₀) :=
    fun m => ⟨Nat.mul_ne_zero (pow_ne_zero _ q₀.2.ne_zero) (NeZero.ne _)⟩
  have : NeZero ((q₀ : ℕ) ^ (2 * e * n) * R') :=
    ⟨Nat.mul_ne_zero (pow_ne_zero _ q₀.2.ne_zero) (NeZero.ne _)⟩
  have : ∀ k : Fin n, NeZero ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀) := fun k => hq _
  obtain ⟨E, hE, hi⟩ := aux_sym_4249.aux_sym_1256.aux_lem_9289
    (((k : Fin n) → aux_sym_8728 D ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀)) × aux_sym_8728 D B₀ ×
      aux_sym_8728 D ((q₀ : ℕ) ^ (2 * e * n) * R') × (Fin N → aux_sym_8728 D ((q₀ : ℕ) ^ (2 * e * n) * R') × aux_sym_8728 D B₀)) h_step_50784
  let G : AuxNs6046 b c :=
    { q₀ := q₀, e := e, n := n, N := N, B₀ := B₀, R' := R', π := π, aux_sym_2665 := aux_sym_2665, law := law,
      aux_sym_5529 := he, fld_2980 := h_step_34512, aux_sym_7599 := hπ, le_u := hu, fld_2301 := hB, fld_2047 := hdvd,
      X := fun k ω => if h : k < n then (E ω).1 ⟨k, h⟩ else 0
      Z := fun ω => (E ω).2.1
      R := fun ω => (E ω).2.2.1
      aux_sym_491 := fun j ω => if h : j < N then ((E ω).2.2.2 ⟨j, h⟩).1 else 0
      aux_sym_1100 := fun j ω => if h : j < N then ((E ω).2.2.2 ⟨j, h⟩).2 else 0
      aux_sym_4795 := by
        have key : (fun ω => ((fun k : Fin n => if h : (k : ℕ) < n then (E ω).1 ⟨k, h⟩ else 0), (E ω).2.1,
            (E ω).2.2.1, fun j : Fin N => ((if h : (j : ℕ) < N then ((E ω).2.2.2 ⟨j, h⟩).1 else 0),
              if h : (j : ℕ) < N then ((E ω).2.2.2 ⟨j, h⟩).2 else 0))) = E := by
          funext ω
          simp
        rw [key]
        exact hE }
  refine ⟨G, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have key : (fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω,
      fun j : Fin G.N => (G.aux_sym_491 j ω, G.aux_sym_1100 j ω))) = E := by
    funext ω
    simp [G]
  rw [key]
  exact hi

end AuxNs6046
end aux_sym_9833.Field
