module

public import Proofs.Submodule.FinrankSubmoduleLinearMapEq11

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.Top
open aux_sym_10020
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}
  {Q : AuxNs6656 a}
def aux_decl_350 (Q : AuxNs6656 a) (B : aux_sym_5458 p) : M.F := haveI : Nonempty M.F := ⟨0⟩; Classical.epsilon (AuxNs5297 Q B)

variable {B B' C : aux_sym_5458 p} {ξ : M.F} {d : auxDef_270 p}
theorem of_zmod_lem_154 (Q : AuxNs6656 a) (B : aux_sym_5458 p) [FiniteDimensional (ZMod p) B] : AuxNs5297 Q B (aux_decl_350 Q B) :=
  Classical.epsilon_spec (aux_lem_8004 Q B)

variable (hQ : Q.AuxNs3832)
include hQ
theorem aux_eq_zero_lem_1973 : aux_decl_350 Q ⊥ = 0 := (of_zmod_lem_154 Q ⊥).aux_lem_392 hQ .bot
theorem eq_of_zmod_lem_336 [FiniteDimensional (ZMod p) B] (hd : d ∉ B) :
    aux_decl_350 Q (aux_sym_215 d ⊔ B) = Q.F d ⊞₂ aux_decl_350 Q B := by
  exact (of_zmod_lem_154 Q _).aux_lem_392 hQ ((of_zmod_lem_154 Q B).step hd)
theorem aux_eq_lem_9481 (hd : d ≠ 0) : aux_decl_350 Q (aux_sym_215 d) = Q.F d := by
  simpa [aux_eq_zero_lem_1973 hQ] using eq_of_zmod_lem_336 hQ (B := ⊥) (by simpa using hd)
theorem eq_of_zmod_lem_40 (g : AuxNs6406 p) (B : aux_sym_5458 p) [FiniteDimensional (ZMod p) B] :
    a.aux_sym_4638 g (aux_decl_350 Q B) = aux_decl_350 Q (B.map g.1.toLinearMap) := by
  exact ((of_zmod_lem_154 Q B).map g).aux_lem_392 hQ (of_zmod_lem_154 Q _)
theorem finrank_zmod_eq_lem_6 (B : aux_sym_5458 p) [FiniteDimensional (ZMod p) B] :
    aux_sym_2804 (aux_decl_350 Q B) ^ 2 = aux_sym_273 Q * finrank (ZMod p) B := (of_zmod_lem_154 Q B).aux_sym_9005 hQ
theorem finrank_zmod_le_lem_4 [FiniteDimensional (ZMod p) B] (le : C ≤ B) {t : ℝ}
    (ht : ∀ u ∈ B, u ≠ 0 → t ≤ aux_sym_6129 ξ (Q.F u)) :
    aux_sym_6129 ξ (aux_decl_350 Q C) - t * finrank (ZMod p) C ≤ aux_sym_6129 ξ (aux_decl_350 Q B) - t * finrank (ZMod p) B := by
  refine aux_lem_4651 (P := fun D => aux_sym_6129 ξ (aux_decl_350 Q C) - t * finrank (ZMod p) C ≤
    aux_sym_6129 ξ (aux_decl_350 Q D) - t * finrank (ZMod p) D) le le_rfl fun D d aux_sym_2374 h_step_10505 aux_sym_6630 ih => ?_
  have := Submodule.finiteDimensional_of_le aux_sym_2374
  rw [eq_of_zmod_lem_336 hQ aux_sym_6630, finrank_zmod_eq_lem_7 aux_sym_6630]
  linarith [aux_lem_27896 ξ (Q.F d) (aux_decl_350 Q D), ht d h_step_10505 (aux_ne_zero_lem_578 aux_sym_6630)]
theorem finrank_zmod_eq_lem_4 [FiniteDimensional (ZMod p) B] (le : C ≤ B) :
    aux_sym_6129 (aux_decl_350 Q C) (aux_decl_350 Q B) = aux_sym_273 Q * finrank (ZMod p) C := by
  have := Submodule.finiteDimensional_of_le le
  have lines := (of_zmod_lem_154 Q B).aux_ne_zero_lem_987 hQ
  have up := finrank_zmod_le_lem_4 hQ le lines
  rw [aux_sym_2604, finrank_zmod_eq_lem_6 hQ, sub_self] at up
  linarith [(of_zmod_lem_154 Q C).aux_le_lem_7727 fun u hu u0 => lines u (le hu) u0, aux_sym_876 (aux_decl_350 Q C) (aux_decl_350 Q B)]
theorem finrank_zmod_le_lem_3 [FiniteDimensional (ZMod p) B] [FiniteDimensional (ZMod p) B'] (le : C ≤ B)
    (le' : C ≤ B') : aux_sym_273 Q * finrank (ZMod p) C ≤ aux_sym_6129 (aux_decl_350 Q B) (aux_decl_350 Q B') := by
  have h := finrank_zmod_le_lem_4 hQ le' (ξ := aux_decl_350 Q B) (t := 0) fun u _ u0 =>
    (aux_sym_876 _ _).trans_ge ((of_zmod_lem_154 Q B).aux_le_lem_8590 u0)
  linarith [finrank_zmod_eq_lem_4 hQ le, aux_sym_876 (aux_decl_350 Q C) (aux_decl_350 Q B)]
theorem of_finset_lem_302 {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ i, aux_sym_6440.AuxNs5301 n n' (Q.F (e p i)))
    (s : Finset ℕ) : aux_sym_6440.AuxNs5301 n n' (aux_decl_350 Q (aux_sym_271 p s)) := by
  induction s using Finset.induction_on with
  | empty => rw [aux_eq_lem_14583, aux_eq_zero_lem_1973 hQ]; exact (h.aux_sym_6701 _).2 (aux_lem_28813 _ _)
  | insert i s hi ih =>
    rw [eq_of_finset_lem_252, eq_of_zmod_lem_336 hQ (iff_of_finset_lem_22.not.2 hi)]
    exact (h.aux_sym_6701 _).2 (aux_sym_5591.box h ((h.aux_sym_6701 _).1 (hk i)) ((h.aux_sym_6701 _).1 ih))
omit hQ in
theorem aux_lem_14001 {G : AuxNs112 a} (h : Q.AuxNs5286 G) (i : ℕ) : G.auxDef_9106 0 (Q.F (e p i)) := by
  obtain hi | hi := lt_or_ge i 2
  · interval_cases i; exacts [h.1, h.2]
  let g := primeDef_163 p 1 i
  have ⟨e0, s0⟩ : g.1 (e p 0) = e p 0 ∧ aux_decl_593 g (finsuppDef_53 p 0) = finsuppDef_53 p 0 := by
    simp [g, primeDef_163, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega : 0 ≠ i)]
  rw [aux_decl_593] at s0
  have e1 : g.1 (e p 1) = e p i := by simp [g, primeDef_163]
  change aux_sym_6440.AuxNs5301 (G.F (e p 0)) (G.H (finsuppDef_53 p 0)) _
  rw [← e0, ← s0, ← e1, ← G.fld_196 g _ (aux_ne_zero_lem_5 0), ← G.fld_2958 g _ (aux_lem_23404 0),
    ← Q.fld_196 g _ (aux_ne_zero_lem_5 1)]
  exact (aux_lem_13510 _ _).2 h.2

end aux_sym_4249.aux_sym_1256.Top
