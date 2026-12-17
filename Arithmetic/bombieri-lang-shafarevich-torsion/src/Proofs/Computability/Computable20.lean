import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.Finset.FinsetSumProdLe
set_option autoImplicit false

namespace aux_sym_7646.E
open aux_sym_5953

theorem aux_lem_11860 : AuxStruct3 → AuxStruct338 → optionSumDef_6 := fun _ e => by
  have ad := fun {f g} a b => ((e.fld_1204 f g).2 a b).1
  have mu := fun {f g} a b => ((e.fld_1204 f g).2 a b).2.1
  have aux_sym_6979 := fun {f g} a b => ((e.fld_1204 f g).2 a b).2.2.1
  have i : Computable fun σ : ℕ => σ := Computable.id
  refine ⟨fun σ => σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)), mu ((e.fld_1204 _ _).2 i i).2.2.2
    (mu (aux_sym_6979 (ad i (.const 1)) i) (ad (mu (mu i i) (aux_sym_6979 (ad (ad i i) (.const 2)) i)) (.const 1))), fun σ => ⟨?_, ?_⟩⟩
  · have := σ.factorial_pos
    positivity
  intro k T p q h m K _ _ y τ z t π w v aux_sym_6360 o s _ aux_sym_6589
  have d : k.factorial ∣ σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)) :=
    (Nat.factorial_dvd_factorial (by omega)).mul_right _
  have nm := aux_sym_373 s
  beta_reduce
  generalize σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)) = c at d nm ⊢
  have aux_sym_6643 : w 0 ≤ 1 := by simp
  refine ⟨fun aux_sym_3836 Λ h_step_51036 hl => ⟨fun hw => ?_, fun hw => ?_⟩, fun aux_sym_3836 hw c1 hy hl => ?_⟩
  · obtain ⟨j, hj⟩ := (e.fld_1723 _ _ K k h _ _ _ w aux_sym_3836 fun _ => aux_sym_6643).2 hw
    refine (aux_decl_198 (aux_sym_6589 j) (fun L => (one_mul _).symm.trans_le (aux_decl_130 (Nat.cast_nonneg _) (hj (o, L) aux_sym_6643))) hl).trans
      (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans h_step_51036) m))
    rw [Fintype.card_unique]
    exact_mod_cast nm
  · obtain ⟨j, hj⟩ := (e.fld_1723 _ _ K k h _ _ _ w aux_sym_3836 fun _ => aux_sym_6643).1 hw
    rw [← mul_assoc]
    refine aux_lem_123 hw (aux_sym_6589 j) (zero_le_one.trans h_step_51036) (fun L => ?_) fun i l => .inr (hl i l)
    rw [mul_assoc, map_mul]
    exact aux_decl_130 zero_le_one (((aux_sym_3308 hw d).trans (hj (o, L) aux_sym_6643)).trans_eq (one_mul _).symm)
  · obtain ⟨j, hj⟩ := (e.fld_1723 _ _ K k h _ _ _ w aux_sym_3836 hy).1 hw
    have one := fun u => (c1.ge.trans (aux_sym_3308 hw d)).trans (hj u aux_sym_6643)
    refine (aux_lem_123 hw (aux_sym_6589 j) zero_le_one (fun L => (one_mul _).symm.trans_le
      (aux_decl_130 zero_le_one ((one (.inl (o, L))).trans_eq (one_mul _).symm))) fun i l => ?_).trans_eq (one_pow m)
    refine or_iff_not_imp_left.2 fun n => hl i l ?_
    have a : 1 ≤ w (auxDef_6053 (t j l) (z l)) := one (.inr (.inl l))
    have b : 1 ≤ w (auxDef_6053 (t j l) (z l)⁻¹) := one (.inr (.inr l))
    simp only [auxDef_6053, n, if_false, map_inv₀] at a b
    exact le_antisymm ((one_le_inv₀ (one_pos.trans_le a)).1 b) a

end aux_sym_7646.E
