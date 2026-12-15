import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart9

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs4

open NumberField NumberField.InfinitePlace Filter Topology

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] (m : Ideal (𝓞 K))

def idealDef_70 : Submonoid (Ideal (𝓞 K)) where
  carrier := {I | I ≠ ⊥ ∧ IsCoprime I m}
  mul_mem' := fun ha hb => coprime_ne_of_ideal_lem ha hb
  one_mem' := by
    rw [Ideal.one_eq_top]
    exact ideal_coprime_ne_zero_lem m

def artinGaloisDef_658 : Con (idealDef_70 K m) where
  r I J := IsIdealCoprimeIdealExistsPred K M m I.1 J.1
  iseqv := ⟨fun I => ideal_coprime_lt_lem I.1, fun h => artin_galois_eq_of_ideal_lem_36 h,
    fun h₁ h₂ => artin_galois_prop_of_ideal_lem_12 h₁ h₂⟩
  mul' := fun h h' => artin_galois_prop_of_ideal_lem_2 h h'

abbrev IdealCoprimeStruct : Type := (artinGaloisDef_658 K M m).Quotient

variable {K M m}

def cardIdealCoprimeDef {I : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) : IdealCoprimeStruct K M m :=
  (artinGaloisDef_658 K M m).mk' ⟨I, hI⟩

variable (K M m) in
theorem card_eq_lem_450 : Nat.card (IdealCoprimeStruct K M m) = cardIdealDef_2 K M m := by
  unfold cardIdealDef_2
  symm
  apply Nat.card_congr
  exact Quot.congr
    { toFun := fun I => ⟨I.1, I.2⟩
      invFun := fun I => ⟨I.1, I.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } (fun _ _ => Iff.rfl)

variable (K M m) in
theorem artin_galois_eq_lem_6314 : IsCancelMul (IdealCoprimeStruct K M m) := by
  have hl : ∀ a b c : IdealCoprimeStruct K M m, a * b = a * c → b = c := by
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
    have h' : IsIdealCoprimeIdealExistsPred K M m (y.1 * x.1) (z.1 * x.1) := by
      rw [mul_comm y.1, mul_comm z.1]
      exact h
    exact artin_galois_prop_of_ideal_lem_24 x.2.1 h'
  exact
    { mul_left_cancel := fun a b c h => hl a b c h
      mul_right_cancel := fun a b c h => by
        have h' : a * b = a * c := by
          rw [mul_comm a b, mul_comm a c]
          exact h
        exact hl a b c h' }

theorem artin_galois_prop_of_ideal_coprime_lem_6 {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (matrix_eq_zero_lem_168 : J ≠ ⊥ ∧ IsCoprime J m) :
    cardIdealCoprimeDef (M := M) hI = cardIdealCoprimeDef matrix_eq_zero_lem_168 ↔ IsIdealCoprimeIdealExistsPred K M m I J := by
  exact (artinGaloisDef_658 K M m).eq

theorem artin_galois_prop_of_ideal_coprime_lem {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (matrix_eq_zero_lem_168 : J ≠ ⊥ ∧ IsCoprime J m) :
    cardIdealCoprimeDef (M := M) (coprime_ne_of_ideal_lem hI matrix_eq_zero_lem_168) = cardIdealCoprimeDef hI * cardIdealCoprimeDef matrix_eq_zero_lem_168 := by
  unfold cardIdealCoprimeDef
  rw [← map_mul]
  rfl

theorem ideal_coprime_exists_lem : cardIdealCoprimeDef (M := M) (ideal_coprime_ne_zero_lem m) = 1 := by
  unfold cardIdealCoprimeDef
  rw [← map_one ((artinGaloisDef_658 K M m).mk')]
  congr 1
  exact Subtype.ext Ideal.one_eq_top.symm

theorem ideal_coprime_exists_lem_2 (x : IdealCoprimeStruct K M m) :
    ∃ (I : Ideal (𝓞 K)) (hI : I ≠ ⊥ ∧ IsCoprime I m), cardIdealCoprimeDef hI = x := by
  obtain ⟨y, hy⟩ := Con.mk'_surjective x
  exact ⟨y.1, y.2, hy⟩

end WittSubspaceNs4

end ArtinGaloisNs1706

end Deduction
