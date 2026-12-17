import Proofs.WittVector.WittMvpolySubmodule29

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs5533

theorem coeff_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (l : ι) :
    algHomDef_104 K n f ((aux_sym_3790 p (fun _ : ι => n) K l).coeff 0) = (aux_sym_3790 p (fun _ : ι' => n) K (f l)).coeff 0 := by
  simp only [aux_sym_3790, WittVector.coeff_mk]
  split_ifs with h
  · exact rename_X _ _
  · exact map_zero _

end AuxNs5533

theorem aux_lem_4861 : primeDef_48 := by
  intro p _ K _ ι ι' n f l
  rw [aux_sym_2528, aux_sym_2528, aeval_X, aeval_X, map_pow, AuxNs5533.coeff_of_prime_lem_2]

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
