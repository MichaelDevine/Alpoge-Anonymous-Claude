import Proofs.MvPolynomial.MvpolyPolyLaurent

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {g k d : ℕ}

def auxDef_13524 (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (μ : ℂ) (k : ℕ) (y : ℂ⸨X⸩) (j : Fin k) : ℂ :=
  μ ^ k * (Φ y).coeff (-((j : ℕ) : ℤ))

theorem eq_of_laurent_alg_hom_lem_27 (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (c : ℂ) (y : ℂ⸨X⸩) : Φ (c • y) = c • Φ y := by
  rw [← laurent_alg_hom_eq_lem_17, map_mul, AlgEquiv.commutes, laurent_alg_hom_eq_lem_17]

def laurentAlgHomSubalgebraDef_3 {C C' : AuxStruct209 ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.AuxNs199 C' μ Φ) : C.ring ≃ₐ[ℂ] C'.ring :=
  (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ h.2)

theorem complex_eq_of_laurent_alg_hom_lem (cl : AuxNs2638) {C C' : AuxStruct209 ℂ g} (hC' : C'.AuxNs91) {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩}
    (h : C.AuxNs199 C' μ Φ) {φ : C.ring} (hφ : AuxNs2916 k φ.1) : ∃ φ' : C'.ring,
      φ'.1 = shift C' k (auxDef_13524 Φ μ k φ.1) ∧ laurentAlgHomSubalgebraDef_3 h φ = (μ : ℂ)⁻¹ ^ k • φ' := by
  refine ⟨(μ : ℂ) ^ k • laurentAlgHomSubalgebraDef_3 h φ, ?_,
    by rw [smul_smul, ← mul_pow, inv_mul_cancel₀ μ.ne_zero, one_pow, one_smul]⟩
  have aux_sym_6589 : ((μ : ℂ) ^ k • laurentAlgHomSubalgebraDef_3 h φ : C'.ring).1 = (μ : ℂ) ^ k • Φ φ.1 := laurent_eq_of_subalgebra_lem _ _
  obtain ⟨h₁, h₂⟩ := h.1 (-k) φ.1 hφ.2
  have h₃ := (cl g ℂ C' hC').2.1 _ ((μ : ℂ) ^ k • laurentAlgHomSubalgebraDef_3 h φ).2 k (aux_sym_6589 ▸ AuxNs3860.smul _ h₁)
  rw [h₃, aux_sym_6589, Finset.sum_range_succ, Finset.sum_range, add_comm, HahnSeries.coeff_smul, h₂, hφ.1]
  simp [shift, auxDef_13524]

theorem iff_of_laurent_alg_hom_lem_7 {C C' : AuxStruct209 ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.AuxNs199 C' μ Φ) :
    IsIntegrallyClosed C.ring ↔ IsIntegrallyClosed C'.ring := by
  have e := (laurentAlgHomSubalgebraDef_3 h).toRingEquiv
  exact ⟨fun _ => .of_equiv e, fun _ => .of_equiv e.symm⟩

theorem AuxNs6060.complex_of_laurent_alg_hom_lem (cl : AuxNs2638) (sc : AuxNs6431) {C C' : AuxStruct209 ℂ g} (hC : C.AuxNs91) (hC' : C'.AuxNs91)
    {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.AuxNs199 C' μ Φ) (hk : 0 < k) (hg : 2 * g ≤ k) {a : Fin k → ℂ}
    {a' : Fin (k + 1) → ℂ} {u : AuxNs1909 k d} (hu : AuxNs6060 C' (auxDef_13524 Φ μ k (shift C k a))
      (auxDef_13524 Φ μ (k + 1) (shift C (k + 1) a')) u) : AuxNs6060 C a a' (u.aux_sym_226 (μ : ℂ)⁻¹) := by
  intro φ f hφ hf
  have h_step_32964 : AuxNs2916 k φ.1 := hφ ▸ (cl.aux_lem_3381 hC hg a).elim fun _ h => h.1 ▸ h.2
  have hfm : AuxNs2916 (k + 1) f.1 := hf ▸ (cl.aux_lem_3381 hC (hg.trans k.le_succ) a').elim fun _ h => h.1 ▸ h.2
  obtain ⟨φ', hφ', h_step_34247⟩ := complex_eq_of_laurent_alg_hom_lem cl hC' h h_step_32964
  obtain ⟨f', hf', aux_sym_2110⟩ := complex_eq_of_laurent_alg_hom_lem cl hC' h hfm
  exact (sc k d _ u (inv_ne_zero μ.ne_zero) hk).2.2 _ _ (laurentAlgHomSubalgebraDef_3 h) φ f φ' f' h_step_32964 hfm h_step_34247 aux_sym_2110
    (hu φ' f' (hφ ▸ hφ') (hf ▸ hf'))

theorem continuous_of_laurent_alg_hom_lem {O : Set ℂ} {C : ℂ → AuxStruct209 ℂ g} {Φ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} {μ : ℂ → ℂ}
    (hΦ : ∀ j l, ContinuousOn (fun s => (Φ s ((C s).f j)).coeff l) O) (hμ : ContinuousOn μ O) (a : Fin k → ℂ)
    (j : Fin k) : ContinuousOn (fun s => auxDef_13524 (Φ s) (μ s) k (shift (C s) k a) j) O := by
  simp only [auxDef_13524, shift, map_add, map_sum, eq_of_laurent_alg_hom_lem_27, HahnSeries.coeff_add, HahnSeries.coeff_sum,
    HahnSeries.coeff_smul]
  exact (hμ.pow k).mul ((hΦ _ _).add (continuousOn_finsetSum _ fun i _ => (hΦ i _).const_smul (a i)))

end aux_sym_5167.aux_sym_7962.AuxNs5282
