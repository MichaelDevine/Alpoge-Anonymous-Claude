import Proofs.Metric.ZmodPrimeDist9

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

namespace AuxNs2732

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {Q : ℕ} {Δ : Type}

theorem eq_of_zmod_nnreal_lem_83 {Z : aux_sym_1797 → Δ} {x : Δ → ZMod Q} {a : W.M.F} (l : ℝ≥0) (aux_sym_5944 : Loc Z) (ha : aux_sym_34 Z a)
    {V : aux_sym_1797 → ℤ} (hV : Loc V) {g : auxDef_4947} (hg : aux_decl_574 g Z = Z) :
    g • nnrealDef_212 Z x a l V = nnrealDef_212 Z x a l (aux_decl_574 g V) := by
  have loc : Loc (aux_sym_76 (x ∘ Z) V) := (aux_sym_5944.aux_sym_352 hV).aux_decl_1006 fun ω ω' h => by
    simp only [aux_sym_352, aux_sym_76, Function.comp, Prod.mk.injEq] at h ⊢
    rw [h.1, h.2]
  rw [nnrealDef_212, nnrealDef_212, aux_eq_lem_10587, aux_sym_5795, ha g hg, smul_comm, aux_sym_7913 g loc]
  have move : aux_decl_574 g (aux_sym_76 (x ∘ Z) V) = aux_sym_76 (x ∘ aux_decl_574 g Z) (aux_decl_574 g V) := rfl
  rw [move, hg]

end AuxNs2732

open AuxNs2732 in
theorem aux_lem_9184 : AuxNs2732 := by
  intro p _ _ W _ j Q _ Δ l J m Z x a hs
  obtain ⟨E₀, h₀, i₀⟩ := aux_lem_9289 (ZMod (p ^ j)) hs.loc
  have h_step_10094 : aux_sym_34 E₀ (nnrealDef_212 Z x a l (aux_sym_1850 E₀)) :=
    (aux_lem_12094 (aux_sym_1850 E₀) _).mono fun ω ω' h => by simp only [aux_sym_1850, h]
  obtain ⟨eqv, -⟩ := aux_eq_lem_10563 h₀ h_step_10094
  refine ⟨auxDef_13770 E₀ (nnrealDef_212 Z x a l (aux_sym_1850 E₀)), eqv, fun E hE h_step_38355 => ?_⟩
  obtain ⟨g, hg⟩ := conj' (i₀.1.aux_sym_352 i₀.2.1) (h_step_38355.1.aux_sym_352 h_step_38355.2.1)
    (aux_sym_1069.aux_lem_3397 i₀ h_step_38355 (aux_sym_1069.aux_lem_22646 h₀ hE) fun _ => rfl)
  have aux_sym_3303 : aux_decl_574 g E₀ = E := congrArg (Prod.fst ∘ ·) hg
  have aux_sym_2350 : aux_decl_574 g Z = Z := congrArg (Prod.snd ∘ ·) hg
  rw [← aux_sym_3303, aux_eq_lem_8032 h_step_10094, eq_of_zmod_nnreal_lem_83 l hs.loc hs.fix (i₀.1.aux_decl_1006 fun ω ω' h => by simp only [aux_sym_1850, h]) aux_sym_2350]
  rfl

end aux_sym_5167.E.AuxNs6906
