import Proofs.IntermediateField.IntermediateFieldFinrankSubmoduleEq4
import Proofs.MvPolynomial.MvpolySubmoduleComplexMem

namespace aux_sym_5167.aux_sym_7037
open AuxNs6291 IntermediateField AuxNs4505

theorem aux_sym_6113 : auxDef_1778 := by
  intro L hP h_step_49761 _ C n hC
  have hPl := hP ℂ C.K
  obtain ⟨G, hG, h_step_43943, h_step_41509⟩ := hC
  obtain ⟨hz, -, ⟨j, hj⟩⟩ := h_step_49761 ℂ C.K C.z G n C.top hG h_step_43943 h_step_41509
  refine ⟨fun D y => ?_, fun f D hD => ?_⟩
  · unfold AuxNs3853.aux_sym_241
    rw [div_eq_mul_inv]
    have h1 := hPl.mul (MvPolynomial.aeval C.z (aux_sym_5331 D fun m => y (true, m)))
      (MvPolynomial.aeval C.z (aux_sym_5331 D fun m => y (false, m)))⁻¹
    rw [hPl.inv] at h1
    have h2 := mvpoly_complex_le_lem_18 L hP C.z n hz D (fun m => y (true, m))
    have h3 := mvpoly_complex_le_lem_18 L hP C.z n hz D (fun m => y (false, m))
    have : 4 * D * n = 2 * D * n + 2 * D * n := by ring
    omega
  · have hr : Set.range C.z = {C.z 0, C.z 1} := by
      ext a; constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
    have h_step_36036 : adjoin ℂ ({C.z 0, C.z 1} : Set C.K) = ⊤ := hr ▸ C.top
    have h_step_39014 : adjoin ℂ ({C.z 1, C.z 0} : Set C.K) = ⊤ := by
      rw [Set.pair_comm]; exact h_step_36036
    have h_step_25156 : n + 1 ≤ D := by nlinarith
    fin_cases j
    · replace hj : ∀ c : ℂ, C.z 0 ≠ algebraMap ℂ C.K c := hj
      have hN : Module.finrank ℂ⟮C.z 0⟯ C.K ≤ n := by rw [← (hPl.rank _ hj).1]; exact hz 0
      obtain ⟨c, c', -, hfeq⟩ := aux_sym_177 L hP hj h_step_36036 n hN (hz 1) f D hD
      have hR : ∀ p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 0⟯ C.K),
          ((p.1 : ℕ), (p.2 : ℕ)) ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1) := by
        intro p
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨p.1.2, by have := p.2.2; omega⟩
      have hinj : Function.Injective fun p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 0⟯ C.K) =>
          ((p.1 : ℕ), (p.2 : ℕ)) := by
        intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
      obtain ⟨aux_sym_821, h_step_16070⟩ := aux_lem_27874 C.z D _ c _ hinj hR _ (fun p => rfl)
      obtain ⟨h_step_31559, h_step_33282⟩ := aux_lem_27874 C.z D _ c' _ hinj hR _ (fun p => rfl)
      refine ⟨fun b => cond b.1 (aux_sym_821 b.2) (h_step_31559 b.2), ?_⟩
      change f = MvPolynomial.aeval C.z (aux_sym_5331 D aux_sym_821) / MvPolynomial.aeval C.z (aux_sym_5331 D h_step_31559)
      rw [h_step_16070, h_step_33282]; exact hfeq
    · replace hj : ∀ c : ℂ, C.z 1 ≠ algebraMap ℂ C.K c := hj
      have hN : Module.finrank ℂ⟮C.z 1⟯ C.K ≤ n := by rw [← (hPl.rank _ hj).1]; exact hz 1
      obtain ⟨c, c', -, hfeq⟩ := aux_sym_177 L hP hj h_step_39014 n hN (hz 0) f D hD
      have hR : ∀ p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 1⟯ C.K),
          ((p.2 : ℕ), (p.1 : ℕ)) ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1) := by
        intro p
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨by have := p.2.2; omega, p.1.2⟩
      have hinj : Function.Injective fun p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 1⟯ C.K) =>
          ((p.2 : ℕ), (p.1 : ℕ)) := by
        intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.2) (Fin.ext h.1)
      obtain ⟨aux_sym_821, h_step_16070⟩ := aux_lem_27874 C.z D _ c _ hinj hR
        (fun p => C.z 1 ^ (p.1 : ℕ) * C.z 0 ^ (p.2 : ℕ)) (fun p => mul_comm _ _)
      obtain ⟨h_step_31559, h_step_33282⟩ := aux_lem_27874 C.z D _ c' _ hinj hR
        (fun p => C.z 1 ^ (p.1 : ℕ) * C.z 0 ^ (p.2 : ℕ)) (fun p => mul_comm _ _)
      refine ⟨fun b => cond b.1 (aux_sym_821 b.2) (h_step_31559 b.2), ?_⟩
      change f = MvPolynomial.aeval C.z (aux_sym_5331 D aux_sym_821) / MvPolynomial.aeval C.z (aux_sym_5331 D h_step_31559)
      rw [h_step_16070, h_step_33282]; exact hfeq

end aux_sym_5167.aux_sym_7037
