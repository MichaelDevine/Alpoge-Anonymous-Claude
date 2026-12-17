import Proofs.WittVector.WittMvpolyMatrix5

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 aux_sym_8070)

namespace AuxNs3842

private theorem aux_le_lem_8080 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {t t' : ℝ} (h : t' ≤ t) :
    submoduleDef_52 p dep K 1 t ≤ submoduleDef_52 p dep K 1 t' :=
  restrictSupport_mono K fun _ ha => le_trans h ha

private theorem aux_lem_15830 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {k k' : ℝ} (h : k ≤ k') :
    submoduleDef_45 p dep K 1 k ≤ submoduleDef_45 p dep K 1 k' :=
  restrictSupport_mono K fun _ ha => le_trans ha h

private theorem le_of_prime_lem_85 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {ι κ : Type}
    {t t' : ℝ} {k k' : ℕ} (ht : t' ≤ t) (hk : k ≤ k') (r : aux_sym_3628 p κ (AuxNs536 K n ι)) :
    aux_sym_8070 p K n t k r ≤ aux_sym_8070 p K n t' k' r :=
  Submodule.map_mono (inf_le_inf (aux_le_lem_8080 ht) (aux_lem_15830 (by exact_mod_cast hk)))

end AuxNs3842

open AuxNs3842 in
theorem aux_lem_9367 : AuxNs3842 := by
  intro p _ m K σ ν _ _ _ _ ρ θ θ' k k' Q hθ hk ⟨E, hE, hQ⟩
  exact ⟨E, hE.trans hk, mul_le_mul' (le_of_prime_lem_85 p K (m + 1) (by exact_mod_cast hθ) hk _)
    (aux_lem_15830 (by exact_mod_cast hk)) hQ⟩

end aux_sym_5167.AuxNs1036
