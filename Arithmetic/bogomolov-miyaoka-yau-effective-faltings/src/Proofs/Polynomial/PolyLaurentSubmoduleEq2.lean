import Proofs.Polynomial.PolyLaurentLinearMapEq
import Proofs.Polynomial.PolyLaurentRingHom4

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

private theorem eq_of_laurent_ring_hom_lem_15 (cl : AuxNs2638) {g : ℕ} {R : Type} [CommRing R] {C₀ : AuxStruct209 R g}
    (ρ : R →+* ℂ) (hρ : Function.Surjective ρ) (aux_sym_6589 : (C₀.map ρ).AuxNs91) {y : ℂ⸨X⸩} (hy : y ∈ (C₀.map ρ).ring) :
    ∃ y₀ ∈ C₀.ring, aux_decl_402 ρ y₀ = y := by
  rw [(cl g ℂ _ aux_sym_6589).1] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact ⟨C₀.f j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add y z _ _ hy hz =>
    obtain ⟨y₀, hy, rfl⟩ := hy
    obtain ⟨z₀, hz, rfl⟩ := hz
    exact ⟨y₀ + z₀, add_mem hy hz, map_add _ _ _⟩
  | smul c y _ hy =>
    obtain ⟨y₀, hy, rfl⟩ := hy
    obtain ⟨c₀, rfl⟩ := hρ c
    exact ⟨c₀ • y₀, aux_lem_590 c₀ hy, eq_of_laurent_ring_hom_lem_6 ρ c₀ y₀⟩

private theorem aux_lem_12284 {g k : ℕ} {R : Type} [CommRing R] (C₀ : AuxStruct209 R g) (ρ : R →+* ℂ) (a : Fin k → R) :
    (shift C₀ k a).map ρ = shift (C₀.map ρ) k (fun j => ρ (a j)) := by
  rw [← eq_of_laurent_ring_hom_lem, shift, map_add, map_sum]
  simp only [eq_of_laurent_ring_hom_lem_6]
  rfl

theorem aux_lem_477 (cl : AuxNs2638) (fa : AuxNs409) {g k : ℕ} {C : ℂ → AuxStruct209 ℂ g} {r : ℝ} (hr : (0 : ℂ) ∈ ball 0 r)
    (hd : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (aux_sym_6589 : ∀ s ∈ ball (0 : ℂ) r, (C s).aux_sym_7455 = (C 0).aux_sym_7455 ∧ (C s).AuxNs91) (hk : 2 * g ≤ k) (a : Fin k → ℂ)
    (h : Fin k → (C 0).ring) : ∃ (C₀ : AuxStruct209 (aux_sym_4241 r) g) (φ₀ f₀ : (aux_sym_4241 r)⸨X⸩)
      (h₀ : Fin k → (aux_sym_4241 r)⸨X⸩), C₀.AuxNs91 ∧ φ₀ ∈ C₀.ring ∧ f₀ ∈ C₀.ring ∧ AuxNs2916 k φ₀ ∧ AuxNs2916 (k + 1) f₀ ∧
      (∀ i, h₀ i ∈ C₀.ring) ∧ (∀ p : ball (0 : ℂ) r, C₀.map (auxDef_7241 p) = C p ∧ φ₀.map (auxDef_7241 p) = shift (C p) k a ∧
        f₀.map (auxDef_7241 p) = (C p).f (k + 1)) ∧ ∀ i, (h₀ i).map (auxDef_7241 ⟨0, hr⟩) = (h i).1 := by
  have : Nonempty (ball (0 : ℂ) r) := ⟨⟨0, hr⟩⟩
  obtain ⟨C₀, hC₀, aux_sym_5060⟩ := fa g _ (aux_sym_4241 r) (C 0).aux_sym_7455 (fun p : ball (0 : ℂ) r => C p)
    (fun p => (aux_sym_6589 p p.2).symm) fun j w => ⟨_, hd j w, fun _ => rfl⟩
  replace aux_sym_5060 : ∀ p : ball (0 : ℂ) r, C₀.map (auxDef_7241 p) = C p := aux_sym_5060
  obtain ⟨-, -, -, hshift, -⟩ := cl g _ C₀ hC₀
  obtain ⟨hφ, hφ'⟩ := (hshift k hk _).2 ⟨fun j => algebraMap ℂ _ (a j), rfl⟩
  obtain ⟨hf, hf'⟩ := (hshift (k + 1) (by omega) (C₀.f (k + 1))).2 ⟨0, by simp [shift]⟩
  have hlift : ∀ i, ∃ y₀ ∈ C₀.ring, aux_decl_402 (auxDef_7241 ⟨0, hr⟩) y₀ = (h i).1 := fun i =>
    eq_of_laurent_ring_hom_lem_15 cl _ (fun c => ⟨algebraMap ℂ _ c, rfl⟩) (aux_sym_5060 _ ▸ (aux_sym_6589 0 hr).2) (aux_sym_5060 _ ▸ (h i).2)
  choose h₀ hmem hh₀ using hlift
  refine ⟨C₀, _, _, h₀, hC₀, hφ, hf, hφ', hf', hmem, fun p => ⟨aux_sym_5060 p, ?_, ?_⟩, hh₀⟩
  · rw [aux_lem_12284, aux_sym_5060]
    rfl
  · rw [← aux_sym_5060]
    rfl

end aux_sym_5167.aux_sym_7962.AuxNs5282
