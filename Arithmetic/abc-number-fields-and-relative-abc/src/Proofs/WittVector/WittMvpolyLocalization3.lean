import Proofs.WittVector.WittNumberFieldMvpoly62
import Proofs.NumberField.NumberFieldCard4

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs243
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
def wittLocalizationAlgHomDef : Prop := ∀ {ι : Type} (c : ℕ) (aux_sym_4569 : WittVector p (AuxNs536 K n ι)), 0 < n →
    aux_sym_4569.coeff 0 ≠ 0 →
  (∀ j < n, aux_sym_4569.coeff j ∈ submoduleDef_45 p _ K 1 (c * (p : ℝ) ^ (j + 1) / p ^ n)) →
  ∀ E : WittVector p (FractionRing (AuxNs536 K n ι)), WittVector.map (algebraMap _ _) aux_sym_4569 * E = 1 →
      ∀ j < n,
    ∃ B ∈ submoduleDef_45 p (fun _ : ι => n) K 1 (n * c * (p : ℝ) ^ (j + 1) / p ^ n),
      algebraMap _ _ (aux_sym_4569.coeff 0 ^ (n * p ^ j)) * E.coeff j = algebraMap _ _ B
end

end aux_sym_5167.aux_sym_10678.AuxNs243

end

end

section

noncomputable section
namespace aux_sym_5167
open aux_sym_349

theorem AuxNs4834.AuxNs1608.mono {T : AuxNs4834} {J₀ Q J₁ Q₁ : ℕ} (h : T.AuxNs1608 J₀ Q) (aux_sym_5952 : J₀ ≤ J₁)
    (hQ : Q ≤ Q₁) :
    T.AuxNs1608 J₁ Q₁ := by
  intro J hJ' y hy
  refine h J (le_trans (Nat.cast_le.2 aux_sym_5952) hJ') y
      ⟨hy.zero, hy.adm, fun v aux_sym_6589 l => le_trans ?_ (hy.small v aux_sym_6589 l), hy.wt, hy.aux_sym_734⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))

end aux_sym_5167

end

end
