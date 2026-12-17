import Proofs.Convex.ConvexMvpolyMatrix3

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078
open Matrix

def finsetDef_151 {g M : ℕ} (T : Finset (aux_sym_6119 g M)) : Prop :=
  (∀ c ∈ T, ∀ i, M ∣ 4 * (c i : ℕ)) ∧
    Set.BijOn (fun (c : aux_sym_6119 g M) i => 4 * (c i : ℕ) / M % 2) (T : Set (aux_sym_6119 g M)) {e | ∀ i, e i < 2}

open Classical in
def aux_sym_1465 (g M : ℕ) : Finset (Finset (aux_sym_6119 g M)) := Finset.univ.filter finsetDef_151

theorem iff_of_finset_lem_5 {g M : ℕ} {T : Finset (aux_sym_6119 g M)} : T ∈ aux_sym_1465 g M ↔ finsetDef_151 T := by simp [aux_sym_1465]

def auxDef_5870 : Prop := ∀ g (c : ℝ), 0 < c → AuxNs1460 fun M => 4 ∣ M ∧ Base g M c (aux_sym_1465 g M)

def auxDef_2083 : Prop := ∀ g, AuxNs1460 fun M => AuxNs5727 g M (aux_sym_1465 g M)

def ringHomComplexDef_12 : Prop := ∀ g, AuxNs1460 fun L => ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
  σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ aux_sym_5808 g, ∃ τ' ∈ aux_sym_5808 g, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ y : aux_sym_6975 g → ℤ, σ (aux_sym_5344 τ fun i => (y i : ℚ) / L) =
      κ * aux_sym_5344 τ' fun i => ((((fromBlocks (k • 1) 0 0 1 : AuxNs196 g ℤ) *ᵥ y) i : ℤ) : ℚ) / L

theorem aux_lem_33465 (h : auxDef_5870) : auxDef_369 := fun g c hc =>
  let ⟨M₀, h0, hM⟩ := h g c hc
  ⟨M₀, h0, fun M m d => ⟨(hM M m d).1, _, (hM M m d).2⟩⟩

theorem aux_lem_27721 (hB : auxDef_5870) (hR : auxDef_12687) (hA : AuxNs76) : auxDef_2083 := by
  intro g
  obtain ⟨c, hc, h_step_23599⟩ := hR g
  obtain ⟨c', η, h1, h2, h3, h_step_45986⟩ := hA g c hc
  obtain ⟨M₀, h0, hM⟩ := hB g c' h1
  exact ⟨M₀, h0, fun M m d => ⟨m, (hM M m d).1, c, c', η, h1, h2, h3, h_step_23599, h_step_45986, (hM M m d).2⟩⟩

end aux_sym_9078
