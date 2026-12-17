module

public import Proofs.Measure.MeasurableMeasureAlgHomDefs2
public import Proofs.Measure.MeasureSubmoduleZmod
import Proofs.Submodule.SubmoduleFilterFinsetEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

section AuxNs1909
variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ)
theorem AuxNs2134.aux_lem_10181 (v : aux_sym_7019 p m) :
    aux_sym_6440.aux_sym_9799 (X.ζ (.span _ {aux_sym_253 0 + v.erase 0})) (X.ζ (hyp 1 0)) := by
  have c := SubmoduleFilterNs.aux_lem_3289 (a := 0) (v := aux_sym_253 0 + v.erase 0) (by simp)
  rw [aux_sym_6440.aux_sym_9799, X.aux_sym_8186.mod _ _ (.inl (Submodule.fg_span_singleton _))
    (.inr (SubmoduleFilterNs.aux_lem_3249 0)), c.sup_eq_top, c.inf_eq_bot, X.aux_sym_8186.top, X.aux_sym_8186.bot,
    aux_sym_4274]
def AuxNs2134.aux_sym_326 (v : aux_sym_7019 p m) : AuxNs5727 Ω := ⟨_, _, X.aux_lem_10181 v⟩
def AuxNs2134.aux_sym_3472 (z : ZMod (p ^ (m + 1))) : AuxNs5727 Ω := X.aux_sym_326 (z • aux_sym_253 1)
theorem AuxNs2134.aux_eq_lem_12524 (z : ZMod (p ^ (m + 1))) :
    (X.aux_sym_3472 z).up = X.ζ (aux_decl_292 (aux_sym_253 0 + z • aux_sym_253 1) (m + 1)) := by
  simp [AuxNs2134.aux_sym_3472, AuxNs2134.aux_sym_326, aux_decl_292, Finsupp.erase_single_ne]
theorem AuxNs2134.eq_of_zmod_lem_60 (z : ZMod (p ^ (m + 1))) : (X.aux_sym_3472 z).aux_sym_9054 = X.ζ (hyp 1 0) := rfl
end AuxNs1909

variable {p n : ℕ}
def wittCoeffProdDef_2 (ξ : WittVector p K) (I : Fin n →₀ ℕ) : K :=
  ∏ j : Fin n, (ξ.coeff j ^ p ^ (n - 1 - j)) ^ I j

structure AuxNs427 (N : AuxNs5727 M) (D : ℕ) (f : WittVector p K → aux_sym_340 M) (co : (Fin n →₀ ℕ) → aux_sym_340 M) :
    Prop where
  zero : co 0 = 1
  deg : ∀ I a, N.aux_sym_297 p D a * co I = co I * N.aux_sym_297 p D (a + I.degree)
  up : ∀ ξ a b, b < a → N.aux_sym_297 p D a * f ξ * N.aux_sym_297 p D b = 0
  poly : ∀ ξ a (k : ℕ), N.aux_sym_297 p D a * f ξ * N.aux_sym_297 p D (a + k) =
    ∑ I ∈ Finset.finsuppAntidiag Finset.univ k, wittCoeffProdDef_2 ξ I • (co I * N.aux_sym_297 p D (a + k))

structure AuxNs6210 [Fact p.Prime] (L : ZMod (p ^ n) → AuxNs5727 M) (D : ℕ) (c : ℝ) where
  U : WittVector p K → (aux_sym_340 M)ˣ
  U_zero : U 0 = 1
  co : (Fin n →₀ ℕ) → aux_sym_340 M
  aux_sym_9011 : (Fin n →₀ ℕ) → aux_sym_340 M
  aux_sym_6678 : AuxNs427 (L 0) D (fun ξ => (U ξ).1) co
  fld_840 : AuxNs427 (L 0) D (fun ξ => (U ξ)⁻¹.1) aux_sym_9011
  aux_sym_1126 : ∀ φ, (∀ z, (L z).AuxNs4985 φ) →
    (∀ ξ, Commute φ (U ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (aux_sym_9011 I)
  aux_sym_472 : ∀ T, (∀ z, (L z).AuxNs6352 T) →
    (∀ ξ, Stab (U ξ).1 T ∧ Stab (U ξ)⁻¹.1 T) ∧ ∀ I, Stab (co I) T ∧ Stab (aux_sym_9011 I) T
  aux_sym_7843 : ∀ ξ ε, aux_sym_7087 (auxDef_4375 ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D)
  pt : ∀ z : ℤ, aux_sym_7087 (auxDef_4375 (U z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)

end aux_sym_4249.AuxNs4096
