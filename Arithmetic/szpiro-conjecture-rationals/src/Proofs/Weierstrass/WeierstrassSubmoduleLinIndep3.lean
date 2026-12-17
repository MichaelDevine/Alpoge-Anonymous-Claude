module
public import Proofs.Weierstrass.IntegralWeierstrassMatrix
public import Proofs.General.AuxLeLemmas131

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open scoped Classical in
def weierstrassSubmoduleLinIndepDef_4 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) → ∀ m : ℕ, 5 ≤ m →
    ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ)
      (r k : ℕ) (B : ℝ), weierstrassComplexDef_33 W L f → complexDerivDef_29 (W.baseChange ℚ).LFunction G →
      complexLogDef_5 f G r B → ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (weierstrassCardDef (W.baseChange ℚ) : ℝ) ^ 2 ≤
          3 * (auxDef_3712 (K 49) : ℝ) ^ 2 * (4 / 3) ^ (k * k) *
            (2 / auxDef_9936 (K 49)) ^ k * B *
            aux_sym_7981 (1 / ((m : ℝ) + 1)) (K m) (aux_sym_5228 W) *
            integralWeierstrassDef (W.map (Int.castRingHom ℝ)) * aux_decl_123 (W.baseChange ℚ) P ∧
        ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
          Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧ ∀ i,
            weierstrassFilterDef (W.baseChange ℚ) (Q i) ≤
              (4 / 3) ^ (k * k) * (2 / auxDef_9936 (K 49)) ^ (k - 1) * aux_decl_123 (W.baseChange ℚ) P

def auxDef_10194 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) →
    weierstrassFilterLogDef (auxDef_9936 (K 49) / 2) (auxDef_3712 (K 49))

theorem aux_lem_4958 (h_step_48398 : weierstrassSubmoduleLinIndepDef_6) (h_step_35765 : auxDef_5999)
    (h_step_48679 : auxDef_639) (hInt : auxDef_2113) (h_step_7039 : auxDef_4039) :
    weierstrassSubmoduleLinIndepDef_4 := by
  intro K hK m hm W L M f G r k B hD hG hB P hP
  have hS := aux_lem_7654 hInt h_step_7039 hK
  obtain ⟨hc, hL⟩ := h_step_35765 _ hS
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have aux_sym_3785 : 1 / ((m : ℝ) + 1) < 1 / 5 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  exact h_step_48398 _ _ _ _ (by positivity) aux_sym_3785 (aux_le_lem_7865 (hK m)) (hK m) hc hL (h_step_48679 _ hS)
    W L M f G r k B hD hG hB P hP

theorem aux_lem_20250 (h_step_26073 : finsetCardDef_63) (h_step_35765 : auxDef_5999)
    (h_step_48679 : auxDef_639) (hInt : auxDef_2113) (h_step_7039 : auxDef_4039) :
    auxDef_10194 := by
  intro K hK
  have hS := aux_lem_7654 hInt h_step_7039 hK
  obtain ⟨hc, hL⟩ := h_step_35765 _ hS
  exact h_step_26073 _ _ hc hL (h_step_48679 _ hS)

end AuxNs3019
