import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace24

namespace AuxNs288

namespace AuxNs3766

namespace aux_sym_28

open NumberField NumberField.InfinitePlace Filter Topology

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] (m : Ideal (𝓞 K))

def idealSubmonoidDef : Submonoid (Ideal (𝓞 K)) where
  carrier := {I | I ≠ ⊥ ∧ IsCoprime I m}
  mul_mem' := fun ha hb => ne_of_ideal_lem_3 ha hb
  one_mem' := by
    rw [Ideal.one_eq_top]
    exact ideal_ne_lem_2 m

def auxDef_5677 : Con (idealSubmonoidDef K m) where
  r I J := idealAlgHomDef K M m I.1 J.1
  iseqv := ⟨fun I => of_ideal_lem_117 I.1, fun h => of_ideal_lem_42 h,
    fun h₁ h₂ => of_ideal_lem_20 h₁ h₂⟩
  mul' := fun h h' => of_ideal_lem_5 h h'

abbrev aux_sym_5508 : Type := (auxDef_5677 K M m).Quotient

variable {K M m}

def idealDef_102 {I : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) : aux_sym_5508 K M m :=
  (auxDef_5677 K M m).mk' ⟨I, hI⟩

variable (K M m) in
theorem card_eq_lem_129 : Nat.card (aux_sym_5508 K M m) = idealCardDef_2 K M m := by
  unfold idealCardDef_2
  symm
  apply Nat.card_congr
  exact Quot.congr
    { toFun := fun I => ⟨I.1, I.2⟩
      invFun := fun I => ⟨I.1, I.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } (fun _ _ => Iff.rfl)

variable (K M m) in
theorem aux_lem_20153 : IsCancelMul (aux_sym_5508 K M m) := by
  have hl : ∀ a b c : aux_sym_5508 K M m, a * b = a * c → b = c := by
    intro a b c
    induction a using Con.induction_on with
    | H x =>
    induction b using Con.induction_on with
    | H y =>
    induction c using Con.induction_on with
    | H z =>
    intro h
    rw [← Con.coe_mul, ← Con.coe_mul, Con.eq] at h
    rw [Con.eq]
    have h' : idealAlgHomDef K M m (y.1 * x.1) (z.1 * x.1) := by
      rw [mul_comm y.1, mul_comm z.1]
      exact h
    exact of_ideal_lem_66 x.2.1 h'
  exact
    { mul_left_cancel := fun a b c h => hl a b c h
      mul_right_cancel := fun a b c h => by
        have h' : a * b = a * c := by
          rw [mul_comm a b, mul_comm a c]
          exact h
        exact hl a b c h' }

theorem iff_of_ideal_lem_42 {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (aux_sym_5952 : J ≠ ⊥ ∧ IsCoprime J m) :
    idealDef_102 (M := M) hI = idealDef_102 aux_sym_5952 ↔ idealAlgHomDef K M m I J := by
  exact (auxDef_5677 K M m).eq

theorem eq_of_ideal_lem_38 {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (aux_sym_5952 : J ≠ ⊥ ∧ IsCoprime J m) :
    idealDef_102 (M := M) (ne_of_ideal_lem_3 hI aux_sym_5952) = idealDef_102 hI * idealDef_102 aux_sym_5952 := by
  unfold idealDef_102
  rw [← map_mul]
  rfl

theorem aux_eq_lem_9076 : idealDef_102 (M := M) (ideal_ne_lem_2 m) = 1 := by
  unfold idealDef_102
  rw [← map_one ((auxDef_5677 K M m).mk')]
  congr 1
  exact Subtype.ext Ideal.one_eq_top.symm

theorem ideal_ne_lem_13 (x : aux_sym_5508 K M m) :
    ∃ (I : Ideal (𝓞 K)) (hI : I ≠ ⊥ ∧ IsCoprime I m), idealDef_102 hI = x := by
  obtain ⟨y, hy⟩ := Con.mk'_surjective x
  exact ⟨y.1, y.2, hy⟩

end aux_sym_28

end AuxNs3766

end AuxNs288
