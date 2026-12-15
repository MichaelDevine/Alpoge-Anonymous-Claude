module
public import Proofs.CoreArithmetic.FieldCoreArithmeticNs3528

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace CoreArithmeticNs3528
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

theorem sum_eq_zero_of_submodule_card_lem (q₀ : Nat.Primes) (e n N B₀ R' : ℕ) [NeZero B₀] [NeZero R'] (π : ℕ → 𝓞 L) (val_fld_1494 : ℝ)
    (law : MatrixLinearBoxNs b c) (he : 1 ≤ e) (h_le_hyp_9688 : 1 ≤ val_fld_1494) (hπ : ∀ k, NumberField.house (π k : L) ≤ val_fld_1494)
    (hu : c ^ 4 * val_fld_1494 ≤ (((q₀ : ℕ) ^ e : ℕ) : ℝ))
    (hB : c ^ 4 * val_fld_1494 * (((q₀ : ℕ) ^ (2 * e * n) * R' : ℕ) : ℝ) ≤ (B₀ : ℝ)) (hdvd : (q₀ : ℕ) ^ e ∣ B₀)
    {Δ : Type} (Z₀ : towerBound → Δ) (h_le_hyp_14048 : Loc Z₀) :
    ∃ G : CoreArithmeticNs3528 b c, G.q₀ = q₀ ∧ G.e = e ∧ G.n = n ∧ G.N = N ∧ G.B₀ = B₀ ∧ G.R' = R' ∧ G.π = π ∧ G.val_fld_1494 = val_fld_1494 ∧
      Indep (fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω, fun j : Fin G.N => (G.CoreArithmeticNs286 j ω, G.MatrixLinearNs332 j ω)))
        Z₀ := by
  classical
  have hq : ∀ m : ℕ, NeZero ((q₀ : ℕ) ^ m * B₀) :=
    fun m => ⟨Nat.mul_ne_zero (pow_ne_zero _ q₀.2.ne_zero) (NeZero.ne _)⟩
  have : NeZero ((q₀ : ℕ) ^ (2 * e * n) * R') :=
    ⟨Nat.mul_ne_zero (pow_ne_zero _ q₀.2.ne_zero) (NeZero.ne _)⟩
  have : ∀ k : Fin n, NeZero ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀) := fun k => hq _
  obtain ⟨E, hE, hi⟩ := PlacedTensorLiouville.MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem
    (((k : Fin n) → convexMeasureDef_696 D ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀)) × convexMeasureDef_696 D B₀ ×
      convexMeasureDef_696 D ((q₀ : ℕ) ^ (2 * e * n) * R') × (Fin N → convexMeasureDef_696 D ((q₀ : ℕ) ^ (2 * e * n) * R') × convexMeasureDef_696 D B₀)) h_le_hyp_14048
  let G : CoreArithmeticNs3528 b c :=
    { q₀ := q₀, e := e, n := n, N := N, B₀ := B₀, R' := R', π := π, val_fld_1494 := val_fld_1494, law := law,
      abs_le_lem_1178 := he, prop_fld_2388 := h_le_hyp_9688, inf_place_exp_le_lem_6 := hπ, le_u := hu, prop_fld_1816 := hB, val_fld_4676 := hdvd,
      X := fun k ω => if h : k < n then (E ω).1 ⟨k, h⟩ else 0
      Z := fun ω => (E ω).2.1
      R := fun ω => (E ω).2.2.1
      CoreArithmeticNs286 := fun j ω => if h : j < N then ((E ω).2.2.2 ⟨j, h⟩).1 else 0
      MatrixLinearNs332 := fun j ω => if h : j < N then ((E ω).2.2.2 ⟨j, h⟩).2 else 0
      deriv_norm_eventually_lem := by
        have key : (fun ω => ((fun k : Fin n => if h : (k : ℕ) < n then (E ω).1 ⟨k, h⟩ else 0), (E ω).2.1,
            (E ω).2.2.1, fun j : Fin N => ((if h : (j : ℕ) < N then ((E ω).2.2.2 ⟨j, h⟩).1 else 0),
              if h : (j : ℕ) < N then ((E ω).2.2.2 ⟨j, h⟩).2 else 0))) = E := by
          funext ω
          simp
        rw [key]
        exact hE }
  refine ⟨G, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have key : (fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω,
      fun j : Fin G.N => (G.CoreArithmeticNs286 j ω, G.MatrixLinearNs332 j ω))) = E := by
    funext ω
    simp [G]
  rw [key]
  exact hi

end CoreArithmeticNs3528
end AnalyticZeroFree.Field
