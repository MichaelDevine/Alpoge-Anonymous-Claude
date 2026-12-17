import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.MvPolynomial.MvpolyPolySubmoduleIff3
set_option autoImplicit false

namespace AuxNs2186.AuxNs812.W
open AuxNs2186.W (aux_sym_5701 E)
theorem aux_lem_9619 {b c : ℕ → ℕ} {p q σ : ℕ} (aux_sym_3044 : b σ ≤ E p σ) (cc : ∀ s, c s ≤ E q s) : aux_sym_5701 7 (q + (p + 1 + 1) + 1 + 1 + 1) σ (b σ * (c (b σ + σ + 1) + 1) ^ σ) :=
  aux_sym_5701.mul (aux_sym_5701.mono aux_sym_3044 (by omega)) (aux_sym_5701.pow (aux_sym_5701.aux_decl_289 (aux_sym_5701.aux_sym_387 (cc _) (aux_sym_5701.aux_decl_289 (aux_sym_5701.add aux_sym_3044 aux_sym_5701.aux_decl_256)))) aux_sym_5701.aux_decl_256)
theorem aux_sym_281 (cmp : AuxNs2186.W.auxDef_10406) (rel : AuxNs2186.W.auxDef_3761) (aux_sym_9531 : AuxNs2186.auxDef_4192) (aux_sym_6931 : AuxNs2186.auxDef_8218) : AuxNs2186.W.auxDef_7877 := by
  obtain ⟨b, aux_sym_3044, cmp⟩ := cmp
  obtain ⟨c, cc, rel⟩ := rel
  exact ⟨fun σ => b σ * (c (b σ + σ + 1) + 1) ^ σ, fun σ => aux_sym_5701.mono (aux_lem_9619 (aux_sym_3044 σ) cc) (by norm_num),
    fun σ k _ _ _ un N le X cut => AuxNs1039.aux_sym_2285 aux_sym_9531 aux_sym_6931 le (cmp σ k un N le X cut) (rel (b σ + σ + 1) k N (by omega))⟩
end AuxNs2186.AuxNs812.W
