import Proofs.ArtinGalois.EffectiveFormDerivCoeffAbs

set_option autoImplicit false

namespace SmoothHypersurfaces.EffectiveForm
namespace CoreArithmeticNs100

theorem tensorPower : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computable_abs_exists_lem : Primrec Nat.factorial :=
  (Primrec.nat_rec₁ (f := fun n ih : ℕ => (n + 1) * ih) 1
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg ((n + 1) * ·) ih).trans (Nat.factorial_succ n).symm

end CoreArithmeticNs100

theorem core_arithmetic_eq_lem_21778 : IsComputableEqPred14 := fun _ _ =>
  ⟨fun hf hg => ⟨Primrec.nat_add.comp hf hg, Primrec.nat_mul.comp hf hg, CoreArithmeticNs100.tensorPower.comp hf hg, CoreArithmeticNs100.computable_abs_exists_lem.comp hf⟩,
    fun hf hg => ⟨Primrec.nat_add.to_comp.comp hf hg, Primrec.nat_mul.to_comp.comp hf hg, CoreArithmeticNs100.tensorPower.to_comp.comp hf hg,
      CoreArithmeticNs100.computable_abs_exists_lem.to_comp.comp hf⟩⟩

end SmoothHypersurfaces.EffectiveForm
