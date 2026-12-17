import Proofs.Valuation.ValuationMvpolyMatrix7
import Proofs.MvPolynomial.MvpolyPolyMatrix84

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.E
open Matrix Complex MvPolynomial aux_sym_6671.AuxStruct54 Filter Topology
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 aux_sym_4240 aux_sym_4958 AuxNs400 AuxNs163 aux_sym_305)
open aux_sym_9078.aux_sym_6091 (AuxNs32 mvpolyComplexDef_27 aux_sym_7026 aux_sym_4323 mvpolyOptionDef aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83 aux_sym_907 aux_sym_81 aux_sym_68 eq_of_complex_lem_1012)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809 aux_sym_5458 complexDef_360)
variable {D : AuxStruct54} {C : D.AuxNs171} {m₀ l Y : ℕ} {ζ : ℂ} {c₀ : Fin (C.r 3)} {g : AuxStruct92} (hx : AuxStruct23.complexContinuousNormDef_2) (R : aux_sym_7730 D g) {j : Bool}
  {v : complexDef_360 g} (aux_sym_6589 : v ∈ g.X)
include hx aux_sym_6589

theorem complex_analytic_lem_47 {f : aux_sym_3583 D.n ℝ → ℂ} (hf : f ∈ D.aux_sym_4913) : AnalyticAt ℂ (fun v => f (R.pt j v)) v :=
  let ⟨_, a, e⟩ := ((hx D).2.1 f hf.1).2.1
  ((a _ ⟨_, (R.mem j v aux_sym_6589).1, rfl⟩).comp_of_eq (R.aux_sym_5420 j v aux_sym_6589) rfl).congr
    ((g.op.eventually_mem aux_sym_6589).mono fun w b => (e _ (R.mem j w b).1).symm)
theorem complex_analytic_lem_78 (Λ : aux_sym_899 C ζ m₀ l Y) (h0 : C.θ 3 (R.pt j v) c₀ ≠ 0) (a : Λ.A) : AnalyticAt ℂ (fun v => Λ.U c₀ (R.pt j v) a) v :=
  (complex_analytic_lem_47 hx R aux_sym_6589 (Λ.aux_sym_5811 a)).fun_div ((complex_analytic_lem_47 hx R aux_sym_6589 ((aux_sym_151 C).aux_sym_5811 c₀)).fun_pow _) (pow_ne_zero _ h0)

end aux_sym_6671.H.E
