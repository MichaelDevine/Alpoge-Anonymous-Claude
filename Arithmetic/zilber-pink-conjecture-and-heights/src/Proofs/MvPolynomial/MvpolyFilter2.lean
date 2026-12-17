import Proofs.MvPolynomial.MvpolyLinearMapComplex7
import Proofs.MvPolynomial.MvpolyMatrixComplexNeZero6

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs6332.AuxNs2739
open aux_sym_6671 MvPolynomial Filter Topology
open aux_sym_9078 (aux_sym_5591)
theorem aux_sym_742 (aux_sym_1403 : aux_sym_298.auxDef_229) (aux_sym_4565 : aux_sym_6671.Z.AuxNs3713) (lv : aux_sym_6671.F.aux_sym_3085) : complexDef_657 := fun D M κ _ θ 𝒯 M0 aux_sym_7414 b c => by
  have q := c.bij.1
  refine ⟨fun v m => (q v m).2 ▸ aux_sym_6445.AuxNs5188.aux_sym_5420 aux_sym_1403 c b (q v m).1, fun v m q₀ r => ?_, fun v m v' m' r => ?_⟩
  · obtain ⟨S, Ψ, e, k⟩ := aux_sym_6445.AuxNs5188.aux_decl_130 aux_sym_1403 aux_sym_4565 c M0 aux_sym_7414 b (q v m).1
    obtain ⟨a1, a2, a3, -, aux_sym_6438⟩ := k q₀ r
    rw [(q v m).2] at e
    refine ⟨Ψ, a2, ?_, ((continuousAt_fst (p := (v, q₀))).eventually e).mono fun z h ⟨s, s0, u⟩ => u ▸ (h s s0).2⟩
    filter_upwards [aux_sym_6438, a1.continuousAt.eventually_ne a3] with p h n ⟨y, aux_sym_2778, s, _, u⟩
    exact ⟨_, n, h fun j P i o => by rw [u, aux_decl_381 i, o _ (q y aux_sym_2778).1, mul_zero]⟩
  obtain ⟨γ, g, e⟩ := (b.sep _ (q v m).1 _ (q v' m').1).1 r
  have a := ((lv D M).1 γ).1 g
  refine ⟨_, c.aux_sym_5811 γ a.1, by rw [← e]; exact (q v' m').2, fun w u => ?_⟩
  have n : aux_sym_47 γ (c.pt w) ∈ D.X := a.1.2.subset ⟨_, (q w u).1, rfl⟩
  exact ⟨(c.bij.2 _ n).1, (b.sep _ (q w u).1 _ (q _ (c.bij.2 _ n).1).1).2 ⟨γ, g, (c.bij.2 _ n).2.1⟩⟩

end aux_sym_4729.AuxNs6332.AuxNs2739
