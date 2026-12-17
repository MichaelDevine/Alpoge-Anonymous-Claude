module
public import Proofs.Submodule.SubmodulePrimeFilterLe
public import Proofs.Measure.MeasurableMeasureIntegral82

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {ζ : aux_sym_10453 p m → M.F}
  {A A' N N' : aux_sym_10453 p m}

namespace AuxStruct90
variable (h : AuxStruct90 m κ ζ)
include h

theorem aux_sym_2786 (hA : AuxNs3625 A) (hA' : AuxNs3625 A') (c : IsCompl A A') : aux_sym_6440.aux_sym_9799 (ζ A) (ζ A') :=
  (h.mod A A' hA hA').trans (by rw [c.sup_eq_top, c.inf_eq_bot, h.top, h.bot, aux_sym_4274])

theorem aux_sym_10934 (hA : A.FG) (hA' : AuxNs3202 A') (c : IsCompl A A') (hN : AuxNs3625 N)
    (e : N = N ⊓ A ⊔ N ⊓ A') : aux_sym_6440.AuxNs5301 (ζ A) (ζ A') (ζ N) := by
  refine ((h.aux_sym_2786 (.inl hA) (.inr hA') c).aux_sym_6701 _).2 ?_
  obtain ⟨h_step_3681, h_step_18694⟩ := aux_eq_lem_11504 c e
  rcases hN with fg | cof
  · rw [h.fld_1128 N A fg hA, h.aux_sym_1507 N A' fg hA', h_step_3681, add_neg_cancel]
  · rw [aux_sym_876, h.aux_sym_1507 A N hA cof, h.aux_sym_9702 N A' cof hA', h_step_18694, neg_add_cancel]

theorem aux_lem_31647 (hA : A.FG) (hA' : AuxNs3202 A') (c : IsCompl A A') (hN : AuxNs3625 N)
    (e : N ≤ A ∨ N ≤ A') : aux_sym_6440.AuxNs5301 (ζ A) (ζ A') (ζ N) := by
  refine h.aux_sym_10934 hA hA' c hN (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  exact e.elim (fun e => le_sup_of_le_left (le_inf le_rfl e)) fun e =>
    le_sup_of_le_right (le_inf le_rfl e)

theorem aux_lem_2964 (hA : A.FG) (hA' : AuxNs3202 A') (c : IsCompl A A') (hN : AuxNs3625 N)
    (e : A ≤ N ∨ A' ≤ N) : aux_sym_6440.AuxNs5301 (ζ A) (ζ A') (ζ N) := by
  refine h.aux_sym_10934 hA hA' c hN (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  rcases e with e | e
  · nth_rw 1 [← top_inf_eq N, ← c.sup_eq_top, sup_inf_assoc_of_le A' e, inf_comm A']
    exact sup_le_sup_right (le_inf e le_rfl) _
  · nth_rw 1 [← top_inf_eq N, ← c.symm.sup_eq_top, sup_inf_assoc_of_le A e, inf_comm A, sup_comm]
    exact sup_le_sup_left (le_inf e le_rfl) _

theorem aux_eq_lem_3050 (hN : AuxNs3625 N) (hN' : AuxNs3625 N') (e : Disjoint N N') :
    ζ N ⊞₂ ζ N' = ζ (N ⊔ N') := by
  rw [h.mod N N' hN hN', e.eq_bot, h.bot, aux_sym_4274]

theorem aux_eq_lem_8211 (hN : AuxNs3625 N) (hN' : AuxNs3625 N') (e : Codisjoint N N') :
    ζ N ⊞₂ ζ N' = ζ (N ⊓ N') := by
  rw [h.mod N N' hN hN', e.eq_top, h.top, aux_sym_3680]

theorem aux_eq_lem_13490 (hN : N.FG) : aux_sym_2804 (ζ N) ^ 2 = κ * auxDef_5109 N ⊥ := by
  rw [← aux_sym_2604, h.fld_1128 N N hN hN, inf_idem]

theorem aux_lem_5288 (g : aux_sym_2902 p m) :
    aux_sym_6440.AuxNs3561 (fun l => ζ (.span _ {aux_sym_1256.aux_sym_53 g l})) fun l => ζ (hyp g l) := by
  have fg (l) := Submodule.fg_span_singleton (R := ZMod (p ^ (m + 1))) (aux_sym_1256.aux_sym_53 g l)
  have le {i j} (ne : j ≠ i) : (Submodule.span _ {aux_sym_1256.aux_sym_53 g j} : aux_sym_10453 p m) ≤ hyp g i :=
    Submodule.span_mono (Set.singleton_subset_iff.2 ⟨_, ne, rfl⟩)
  refine ⟨fun l => h.aux_sym_2786 (.inl (fg l)) (.inr (aux_lem_33376 g l)) (aux_lem_18701 g l), fun i j => ⟨
    h.aux_lem_31647 (fg i) (aux_lem_33376 g i) (aux_lem_18701 g i) (.inl (fg j))
      ((eq_or_ne j i).imp (fun e : j = i => e ▸ le_rfl) le),
    h.aux_lem_2964 (fg i) (aux_lem_33376 g i) (aux_lem_18701 g i) (.inr (aux_lem_33376 g j))
      ((ne_or_eq i j).imp le fun e : i = j => e ▸ le_rfl)⟩⟩

end AuxStruct90

namespace AuxNs5396
variable (h : AuxNs5396 m κ ζ)
include h

theorem aux_lem_21804 (hN : AuxNs3625 N) : AuxNs285 (ζ N) := by
  obtain ⟨g, split⟩ := hN.aux_lem_18055
  exact h.normal g _ (.gen ⟨N, split, rfl⟩)

theorem aux_decl_256 (hN : AuxNs3625 N) (h0 : ζ N ≠ 0) (a : ℝ) : (ζ N).aux_decl_3 {a} = 0 :=
  (h.aux_lem_21804 hN).aux_decl_256 h0 a

end AuxNs5396

end aux_sym_4249.AuxNs4096
