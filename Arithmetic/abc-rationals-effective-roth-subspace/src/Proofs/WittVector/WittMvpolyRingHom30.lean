import Proofs.WittVector.WittNumberFieldPlace18

noncomputable section

namespace aux_sym_4781.aux_sym_5681.aux_sym_309

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def wittRingHomDef_4 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

def auxDef_7583 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) :
    aux_sym_8528.auxDef_4972 K n ι :=
  (aux_sym_3790 p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

theorem coeff_eq_of_witt_lem_25 {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type} [CommRing S] [CharP S p]
    (y : WittVector p S) : wittRingHomDef_4 p n S y = y.coeff 0 ^ p ^ (n - 1) :=
  rfl

end aux_sym_4781.aux_sym_5681.aux_sym_309
