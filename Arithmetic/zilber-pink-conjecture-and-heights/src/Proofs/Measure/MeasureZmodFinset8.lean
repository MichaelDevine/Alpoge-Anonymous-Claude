module
public import Proofs.Measure.MeasureZmodFinsetLe5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs5438
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069

def zmodDef_302 {r : ℕ} {Γ : Type} (s u : ℕ) (ψ : ℕ → Γ) (X : aux_sym_1797 → ZMod r) (F : aux_sym_1797 → Γ) : aux_sym_1797 → Γ :=
  fun ω => if (X ω).val < s * u then ψ ((X ω).val % s) else F ω

theorem eq_of_zmod_lem_293 {r : ℕ} {Γ : Type} {s u : ℕ} {ψ : ℕ → Γ} {X : aux_sym_1797 → ZMod r} {F : aux_sym_1797 → Γ} {ω : aux_sym_1797}
    (h : (X ω).val < s * u) : zmodDef_302 s u ψ X F ω = ψ ((X ω).val % s) := by
  simp [zmodDef_302, h]

theorem finset_of_zmod_lem_7 {r : ℕ} {Γ : Type} (s u : ℕ) (ψ : ℕ → Γ) {X : aux_sym_1797 → ZMod r} {F : aux_sym_1797 → Γ}
    {I J : Finset aux_sym_247} (hX : DependsOn X (I : Set aux_sym_247)) (hF : DependsOn F (J : Set aux_sym_247)) :
    DependsOn (zmodDef_302 s u ψ X F) ((I ∪ J : Finset aux_sym_247) : Set aux_sym_247) := by
  intro x y h
  have hx : X x = X y := hX fun i hi => h i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
  have hf : F x = F y := hF fun i hi => h i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
  simp only [zmodDef_302, hx, hf]

theorem of_zmod_card_lem_3 {r s u : ℕ} [NeZero r] {Γ : Type} [Fintype Γ] (hs : Fintype.card Γ = s)
    (aux_sym_10045 : s * u ≤ r) {ψ : ℕ → Γ} (hψ : ∀ c, ∃ v, v < s ∧ ψ v = c ∧ ∀ v', v' < s → ψ v' = c → v' = v)
    {X : aux_sym_1797 → ZMod r} {F : aux_sym_1797 → Γ} (hX : AuxNs2909 X) (hF : AuxNs2909 F) (h_step_55304 : Indep X F) :
    AuxNs2909 (zmodDef_302 s u ψ X F) := by
  have hloc : Loc (aux_sym_352 X F) := hX.1.aux_sym_352 hF.1
  have hs0 : 0 < s := by
    obtain ⟨v, aux_sym_6589, _⟩ := hψ (F (fun _ => 0))
    omega
  refine ⟨hloc.aux_decl_1006 fun ω ω' h => ?_, fun c => ?_⟩
  · simp only [aux_sym_352, Prod.mk.injEq] at h
    simp only [zmodDef_302, h.1, h.2]
  obtain ⟨v₀, hv₀, h_step_52899, huniq⟩ := hψ c
  have hB : Loc fun ω => s * u ≤ (X ω).val ∧ F ω = c :=
    hloc.aux_decl_1006 fun ω ω' h => by simp only [aux_sym_352, Prod.mk.injEq] at h; simp only [h.1, h.2]
  have hsplit : aux_sym_297 (fun ω => zmodDef_302 s u ψ X F ω = c) =
      aux_sym_297 (fun ω => (X ω).val < s * u ∧ (X ω).val % s = v₀) +
        aux_sym_297 (fun ω => s * u ≤ (X ω).val ∧ F ω = c) := by
    rw [← aux_eq_lem_14195 hB fun ω h h' => by omega]
    apply aux_eq_lem_4678
    intro ω
    simp only [zmodDef_302]
    split_ifs with h
    · constructor
      · intro e
        exact Or.inl ⟨h, huniq _ (Nat.mod_lt _ hs0) e⟩
      · rintro (⟨_, e⟩ | ⟨h', _⟩)
        · rw [e, h_step_52899]
        · omega
    · constructor
      · intro e
        exact Or.inr ⟨by omega, e⟩
      · rintro (⟨h', _⟩ | ⟨_, e⟩)
        · exact absurd h' h
        · exact e
  have h1 : aux_sym_297 (fun ω => (X ω).val < s * u ∧ (X ω).val % s = v₀) = u / r := by
    rw [finset_of_zmod_lem_9 hX (fun v => v < s * u ∧ v % s = v₀)]
    congr 2
    rw [show (Finset.range r).filter (fun v => v < s * u ∧ v % s = v₀) =
        (Finset.range (s * u)).filter (fun v => v % s = v₀) by ext v; simp; omega]
    exact finset_card_eq_lem_43 hv₀
  have h2 : aux_sym_297 (fun ω => s * u ≤ (X ω).val ∧ F ω = c) = ((r - s * u : ℕ) : ℝ) / r * (1 / s) := by
    rw [aux_eq_lem_14729 h_step_55304 (fun x => s * u ≤ x.val) (· = c), le_of_zmod_lem_48 hX aux_sym_10045, hF.2 c, hs]
  rw [hsplit, h1, h2, hs, Nat.cast_sub aux_sym_10045]
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne r)
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs0.ne'
  field_simp
  push_cast
  ring

end aux_sym_9833.AuxNs5438
