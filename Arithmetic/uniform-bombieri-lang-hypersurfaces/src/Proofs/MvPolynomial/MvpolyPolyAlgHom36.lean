import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal33
import Proofs.MvPolynomial.MvpolyPolyAlgHomEq16
set_option autoImplicit false
open MvPolynomial AuxNs AuxNs6474
noncomputable section

namespace AuxNs5378.K
namespace aux_sym_9636
variable {g : ℕ} {c : aux_sym_7787}
theorem aux_sym_7239 (h : aux_sym_4729.aux_sym_1701 g c) : AuxStruct196 (g + 2) c :=
  AuxNs3705.aux_lem_11358 (h.imp fun _ a => ⟨a.1, a.2.1, fun i => by have := a.2.2.1 i; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this, a.2.2.2⟩)
theorem aux_sym_7484 (h : AuxStruct196 g c) : aux_sym_4729.aux_sym_1701 (U 1 g) c := by
  obtain ⟨p, a, b, l, e⟩ := AuxNs3705.poly_aeval_iff_lem_2.1 h
  have u : 2 ^ g ≤ U 1 g := ((aux_sym_4729.aux_sym_4970.aux_decl_67 le_rfl).trans (ack_le_ack (by omega) le_rfl : ack 4 g ≤ ack 6 g)).trans (aux_le_lem_4935 (k := 1) (aux_eq_lem_63 g).ge)
  refine ⟨p, a, b.trans (aux_le_lem_2112 1 g), fun i => ?_, e⟩
  have : (p.coeff i).natAbs ≤ AuxNs3705.aux_decl_269 p := by
    by_cases m : i ∈ p.support
    · exact Finset.single_le_sum (f := fun i => (p.coeff i).natAbs) (fun _ _ => Nat.zero_le _) m
    · simp [Polynomial.notMem_support_iff.1 m]
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this.trans (l.trans u)
theorem aux_sym_2926 (g : ℕ) : ack 4 (g + 18) + 2 ≤ U 2 g := by
  have := ack_strictMono_right 4 (show g + 18 < g + 19 by omega)
  have := ack_strictMono_right 4 (show g + 19 < g + 20 by omega)
  have : ack 4 (g + 20) ≤ U 2 g := (ack_le_ack (by omega) (le_trans (by omega) (aux_le_lem_7045 0 g)) : ack 4 (g + 20) ≤ ack 6 (U 1 g)).trans
    (aux_le_lem_4935 (k := 1) (c := 1) le_rfl)
  omega
end aux_sym_9636
open aux_sym_9636
theorem aux_lem_13271 : aux_sym_9636 := fun K σ _ _ _ _ _ g _ _ => by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 K).injective
  have b := aux_le_lem_7045 0 g
  have u : U 1 (g + 1) ≤ U 2 g := aux_sym_604 (b := 0 + 1) (by omega)
  refine ⟨aux_sym_4729.aux_sym_4970.aux_lem_15294 (T := auxDef_8884 K) (fun _ => aux_sym_4729.aux_sym_4970.aux_eq_lem_10982) fun _ _ => aux_sym_4729.aux_sym_4970.aux_eq_lem_5874,
    aux_sym_4729.aux_sym_4970.aux_lem_15294 (T := auxDef_8367 K) (fun w : {O : ValuationSubring K // O ≠ ⊤} => aux_sym_4729.aux_sym_5849.aux_sym_1168 (v := w.1.valuation))
      fun w w' : {O : ValuationSubring K // O ≠ ⊤} => aux_sym_4729.aux_sym_5849.aux_sym_216 (aux_sym_4729.aux_sym_5849.aux_sym_4826 w.2) (aux_sym_4729.aux_sym_5849.aux_sym_4826 w'.2),
    fun _ => aux_sym_4729.aux_sym_4970.aux_lem_25219 (T := auxDef_8884 K) (fun _ => aux_sym_4729.aux_sym_4970.aux_eq_lem_10982) (fun _ _ => aux_sym_4729.aux_sym_4970.aux_eq_lem_5874) fun _ => aux_eq_lem_11687, fun c h => ?_,
    fun c h => aux_sym_2284.2 (aux_sym_7484 h), fun S => ⟨fun h _ z _ z' e => h z z' fun P p => ?_, fun h z z' e => h () z () z' fun P Q p q => ?_⟩⟩
  · obtain ⟨c, rfl⟩ := aux_sym_196 (k := aux_sym_7787) h
    exact ⟨c, aux_sym_7239 (aux_sym_2284.1 h), rfl⟩
  · have t : ∀ P : MvPolynomial σ aux_sym_7787, AuxNs30 (g + 1) P → aux_sym_4729.AuxNs30 (U 2 g) (map (algebraMap aux_sym_7787 K) (rename (co K σ).symm P)) := fun P p =>
      have p := p.aux_sym_9758 (by omega) (co K σ).symm.injective
      aux_lem_29793.2 ⟨p.1.trans ((aux_le_lem_2112 1 _).trans u), fun m => aux_sym_4729.AuxNs924.aux_sym_8505 (aux_sym_7484 (p.2 m)) u⟩
    have : aux_sym_4729.ev z _ = aux_sym_4729.ev z _ ↔ aux_sym_4729.ev z' _ = aux_sym_4729.ev z' _ := e _ _ (t P (p.mono g.le_succ)) (t 0 (aux_lem_18550 (by omega)))
    rw [aux_lem_7174, aux_lem_7174, aux_lem_7174, aux_lem_7174] at this
    simpa [rename_rename] using this
  · have s := aux_lem_26662 p q
    obtain ⟨D, d⟩ := aux_decl_209 (k := aux_sym_7787) s
    rw [← d, aux_lem_29793] at s
    have := aux_sym_2926 g
    have := e _ (AuxNs30.aux_sym_9758 (P := D) ⟨s.1.trans (by omega), fun m => (aux_sym_7239 (s.2 m)).mono this⟩ (by omega) (co K σ).injective)
    rw [← aux_lem_7174, ← aux_lem_7174, d, aux_sym_4729.ev, aux_sym_4729.ev, map_sub, map_sub, sub_eq_zero, sub_eq_zero] at this
    exact this
end AuxNs5378.K
