module
public import Proofs.WittVector.WittNumberFieldMvpoly27

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
namespace WittMvpolyNs

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem aux_eq_lem_8218 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : aux_sym_3628 p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [ev, aeval_X]
  exact h v.1.1 v.1.2 v.2

theorem aux_lem_20775 {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (n : ℕ)
    (ψ : S →ₐ[K] S') (z : aux_sym_3628 p ι S) :
    ψ.comp (ev K (fun _ : ι => n) z) = ev K (fun _ : ι => n) (fun l => WittVector.map ψ.toRingHom (z l)) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [ev, AlgHom.comp_apply, aeval_X, WittVector.map_coeff]
  rfl

theorem mem_of_witt_lem_19 (h_step_28045 : wittPrimeDef_3) (κ : Type) (d n k : ℕ) (e : Fin d → Fin d → WittVector p K)
    {P : AuxStruct4 K (fun _ : κ × Fin d => n)}
    (hP : P ∈ submoduleDef_52 p (fun _ : κ × Fin d => n) K 1 1 ⊓ submoduleDef_45 p (fun _ : κ × Fin d => n) K 1 k) :
    wittRingHomAlgHomDef_4 p K κ d n e P ∈ submoduleDef_52 p (fun _ : κ × Fin d => n) K 1 1 ⊓ submoduleDef_45 p (fun _ : κ × Fin d => n) K 1 k := by
  rw [Submodule.mem_inf] at hP
  obtain ⟨h1, h2⟩ := hP
  rw [submoduleDef_52, mem_restrictSupport_iff] at h1
  rw [submoduleDef_45, mem_restrictSupport_iff] at h2
  rw [← P.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ (fun a ha => ?_)
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hd : wittRingHomAlgHomDef_4 p K κ d n e (monomial a 1) ∈
      submoduleDef_85 p (fun _ : κ × Fin d => n) K 1 (aux_sym_377 p (1 : κ × Fin d → ℝ) a) :=
    h_step_28045 p K κ d n e (fun _ => 1) a
  rw [submoduleDef_85, mem_restrictSupport_iff] at hd
  have aux_sym_4153 : 1 ≤ aux_sym_377 p (1 : κ × Fin d → ℝ) a := h1 ha
  have aux_sym_2090 : aux_sym_377 p (1 : κ × Fin d → ℝ) a ≤ k := h2 ha
  rw [Submodule.mem_inf, submoduleDef_52, submoduleDef_45, mem_restrictSupport_iff, mem_restrictSupport_iff]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have hb' : aux_sym_377 p (1 : κ × Fin d → ℝ) b = aux_sym_377 p (1 : κ × Fin d → ℝ) a := hd hb
    show 1 ≤ aux_sym_377 p (1 : κ × Fin d → ℝ) b
    rw [hb']
    exact aux_sym_4153
  · have hb' : aux_sym_377 p (1 : κ × Fin d → ℝ) b = aux_sym_377 p (1 : κ × Fin d → ℝ) a := hd hb
    show aux_sym_377 p (1 : κ × Fin d → ℝ) b ≤ k
    rw [hb']
    exact aux_sym_2090

end WittMvpolyNs

open WittMvpolyNs in
theorem aux_lem_3313 (h_step_28045 : wittPrimeDef_3) (h_step_54047 : wittAlgHomPrimeDef_3) : wittRingHomAlgHomDef_2 := by
  intro p _ K _ ν κ d n k ψ e r r' h
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  refine ⟨wittRingHomAlgHomDef_4 p K κ d n e P, WittMvpolyNs.mem_of_witt_lem_19 h_step_28045 κ d n k e hP, ?_⟩
  have h1 := h_step_54047 p K κ d n e (AuxStruct4 K (fun _ : ν => n)) r'
  have h2 := WittMvpolyNs.aux_lem_20775 (K := K) n ψ r
  simp only [AlgHom.toLinearMap_apply]
  calc ev K (fun _ : κ × Fin d => n) r' (wittRingHomAlgHomDef_4 p K κ d n e P)
      = ((ev K (fun _ : κ × Fin d => n) r').comp (wittRingHomAlgHomDef_4 p K κ d n e)) P := rfl
    _ = ev K (fun _ : κ × Fin d => n) (fun l => WittVector.map ψ.toRingHom (r l)) P := by
        rw [h1]
        congr 1
        apply WittMvpolyNs.aux_eq_lem_8218
        intro l j hj
        rw [MvPolynomial.algebraMap_eq]
        exact (h l.1 l.2 j hj).symm
    _ = (ψ.comp (ev K (fun _ : κ × Fin d => n) r)) P := by rw [h2]
    _ = ψ (ev K (fun _ : κ × Fin d => n) r P) := rfl

end aux_sym_5167
