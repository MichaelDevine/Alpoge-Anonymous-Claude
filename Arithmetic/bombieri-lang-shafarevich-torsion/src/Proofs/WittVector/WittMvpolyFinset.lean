import Proofs.WittVector.WittMvpolyPrime6

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_5167.AuxNs477 (wittSubmoduleComapDef)
open aux_sym_5167.AuxNs477.aux_sym_9507 (primeSumDef_3 aux_decl_96 aux_sym_8158)

theorem aux_lem_18271 (hF : AuxNs1138) : AuxNs1106 := by
  intro p _ K _ r m θ e g P y L U E' N hP hN hLU
  have key : ∀ I ∈ (aux_sym_1175 p (auxDef_2553 2 (m + 1)) K P).support.filter (fun I => aux_sym_377 p 1 I < 1),
      ∃ R : AuxStruct4 K (auxDef_994 r m), ev K (auxDef_2553 2 (m + 1))
        ![L, WittVector.map C θ * L + aux_sym_3790 p (auxDef_994 r m) K y ^ e * U] (D p K I P) = auxDef_8307 p K r m y ^ N * R := by
    intro I hI
    have hlt := (Finset.mem_filter.1 hI).2
    have h0 : 0 ≤ aux_sym_377 p 1 I := aux_le_lem_931 (p := p) (fun _ => zero_le_one) I
    refine hF p K r m θ e g P I y L U N hP ?_ hLU
    have : ((e : ℝ) + m + 1) * aux_sym_377 p 1 I ≤ (e + m + 1) := by
      have : (0 : ℝ) ≤ e + m + 1 := by positivity
      nlinarith
    linarith
  choose R hR using key
  classical
  refine ⟨∑ I ∈ (aux_sym_1175 p (auxDef_2553 2 (m + 1)) K P).support.filter (fun I => aux_sym_377 p 1 I < 1),
    (if hI : I ∈ (aux_sym_1175 p (auxDef_2553 2 (m + 1)) K P).support.filter (fun I => aux_sym_377 p 1 I < 1) then R I hI else 0) *
      ev K (auxDef_2553 2 (m + 1)) E' (monomial I 1), ?_⟩
  rw [primeSumDef_3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hI, ↓reduceDIte]
  rw [hR I hI, mul_assoc]

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
