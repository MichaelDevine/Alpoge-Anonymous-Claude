module
public import Proofs.WittVector.WittMvpolyIdeal9

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def mvpolyPrimeCoeffDef_19 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℕ) (n d j : ℕ) (G : MvPolynomial ι ℤ),
    G.IsWeightedHomogeneous w d → j < n →
    (aeval (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) G).coeff j ∈
      submoduleDef_85 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) (fun l => (w l : ℝ)) ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)

end aux_sym_5167.AuxNs191
