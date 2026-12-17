import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq3

namespace AuxNs4304.AuxNs98

open AuxNs2092.K aux_sym_1701 Matrix AuxNs3983

namespace AuxNs648

variable {g k r m : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ}

noncomputable def aux_sym_104 (X : AuxNs3983 g k Γ) (r : ℕ) (b : aux_sym_6119 (Fin g) (r * k)) : V (Fin g) → ℂ :=
  open Classical in if auxDef_12758 X.lattice r (aux_sym_9366 b) then aux_sym_167 X.Ω r (aux_sym_9366 b) else 0

theorem aux_lem_22725 (hr : Even r) (b : aux_sym_6119 (Fin g) (r * k)) :
    AuxNs3529 X.Ω X.lattice (r ^ 2) (aux_sym_104 X r b) := by
  unfold aux_sym_104
  split_ifs with h
  · exact aux_lem_9695 hr h
  · exact (matrixSubmoduleComplexDef_3 X.Ω X.lattice (r ^ 2)).zero_mem

theorem complex_sum_eq_lem_88 (r₀ : r ≠ 0) (hr : Even r) (F : matrixSubmoduleComplexDef_3 X.Ω X.lattice (r ^ 2)) :
    ∃ c : aux_sym_6119 (Fin g) (r * k) → ℂ, F = ∑ b, c b • (⟨aux_sym_104 X r b, aux_lem_22725 hr b⟩ : matrixSubmoduleComplexDef_3 _ _ _) := by
  obtain ⟨c, hc, sum, -⟩ := sum_lem_116 r₀ hr F.2
  refine ⟨c, Subtype.ext (sum.trans ?_)⟩
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Submodule.coe_smul]
  show _ = c b • aux_sym_104 X r b
  unfold aux_sym_104
  split_ifs with d
  · rfl
  · rw [hc b d, zero_smul, zero_smul]

theorem aux_ne_zero_lem_11 (r₀ : r ≠ 0) (hr : Even r) (x : V (Fin g)) :
    ∃ F, AuxNs3529 X.Ω X.lattice (r ^ 2) F ∧ F x ≠ 0 := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (aux_ne_zero_lem_1156 X.aux_sym_5808 hr r₀ ((r : ℝ) • x))
  let w : (Fin g → ℤ) × (Fin g → ℤ) := (fun i => (b.1 i : ℤ), fun i => (b.2 i : ℤ))
  let t : aux_sym_9092 (Fin g) := (r : ℚ)⁻¹ • auxDef_9362 w
  have ht : auxDef_12758 X.lattice r t := fun l hl => by
    obtain ⟨z, hz⟩ := aux_eq_lem_5783 (aux_mem_lem_1041 w) (X.le hl)
    refine ⟨z, ?_⟩
    rw [← hz, ← aux_eq_lem_9292, aux_eq_lem_4417 r₀]
  have h_step_24122 : aux_sym_152 t = aux_sym_283 b := by
    ext i <;> simp [t, w, aux_sym_152, aux_sym_283, auxDef_9362, div_eq_inv_mul]
  refine ⟨aux_sym_167 X.Ω r t, aux_lem_9695 hr ht, ?_⟩
  rw [aux_sym_167, h_step_24122]
  rwa [aux_eq_lem_13289 X.aux_sym_5808] at hb

theorem complex_sum_eq_lem_18 {ρ : Γ →* AddMonoid.End (matrixSubmoduleComplexDef_3 X.Ω X.lattice (r ^ 2))}
    (hρ : ∀ σ (c : ℂ) F, ρ σ (c • F) = σ.1 c • ρ σ F) {ι : Type} [Fintype ι]
    {G : ι → matrixSubmoduleComplexDef_3 X.Ω X.lattice (r ^ 2)} (hG : ∀ F, ∃ c : ι → ℂ, F = ∑ i, c i • G i) (σ : Γ)
    (F : matrixSubmoduleComplexDef_3 X.Ω X.lattice (r ^ 2)) : ∃ c : ι → ℂ, F = ∑ i, c i • ρ σ (G i) := by
  obtain ⟨c, hc⟩ := hG (ρ σ⁻¹ F)
  refine ⟨fun i => σ.1 (c i), ?_⟩
  have e : F = ρ σ (ρ σ⁻¹ F) := by
    change F = (ρ σ * ρ σ⁻¹) F
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [e, hc, map_sum]
  simp only [hρ]

variable {σ : Γ} {ψ ψ' : Fin m → V (Fin g) → ℂ} {f : (Fin g → ℂ) → Fin m → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {D C : Matrix (Fin m) (Fin m) ℂ}

theorem complex_ne_zero_lem_72 (E : AuxNs1173 f Λ) (hΛ : ∀ a, aux_sym_5201 X.Ω a ∈ Λ ↔ a ∈ X.auxDef_170)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (aux_sym_5201 X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x))
    (hψ : ∀ j, AuxNs3529 X.Ω X.lattice (16 ^ 2) (ψ j)) (hψ' : ∀ j, AuxNs3529 X.Ω X.lattice (16 ^ 2) (ψ' j))
    (h_step_27512 : ∀ j, AuxNs2310 σ.1 (X.action σ) (ψ j) (ψ' j)) (r₀ : r ≠ 0) (hr : Even r) (a : V (Fin g)) :
    ∃ u, (∃ c : ℂ, (fun j => σ.1 (ψ j a)) = c • (ψ' · u)) ∧ ∃ κ : ℂ, κ ≠ 0 ∧ ∀ F F',
      AuxNs3529 X.Ω X.lattice (r ^ 2) F → AuxNs3529 X.Ω X.lattice (r ^ 2) F' →
        AuxNs2310 σ.1 (X.action σ) F F' → σ.1 (F a) = κ * F' u := by
  obtain ⟨ρ, h_step_43143, hρ⟩ := X.complex_eq_lem_703 r₀ hr
  let G : aux_sym_6119 (Fin g) (r * k) → matrixSubmoduleComplexDef_3 X.Ω X.lattice (r ^ 2) := fun b => ⟨aux_sym_104 X r b, aux_lem_22725 hr b⟩
  have span : ∀ F, ∃ c : aux_sym_6119 (Fin g) (r * k) → ℂ, F = ∑ b, c b • G b := complex_sum_eq_lem_88 r₀ hr
  have h_step_23680 := complex_sum_eq_lem_18 hρ span σ
  have val {ι : Type} [Fintype ι] {H : matrixSubmoduleComplexDef_3 X.Ω X.lattice (r ^ 2)} {c : ι → ℂ}
      {K : ι → matrixSubmoduleComplexDef_3 X.Ω X.lattice (r ^ 2)} (h : H = ∑ i, c i • K i) (x : V (Fin g)) :
      H.1 x = ∑ i, c i * (K i).1 x := by
    rw [h, Submodule.coe_sum]
    simp [Finset.sum_apply]
  have ne' : ∀ x, ∃ b, (ρ σ (G b)).1 x ≠ 0 := fun x => by
    obtain ⟨F, hF, aux_sym_4831⟩ := aux_ne_zero_lem_11 r₀ hr x
    obtain ⟨c, hc⟩ := h_step_23680 ⟨F, hF⟩
    by_contra! h
    exact aux_sym_4831 (by simpa [h] using val hc x)
  obtain ⟨b₀, hb₀⟩ : ∃ b, (G b).1 a ≠ 0 := by
    obtain ⟨F, hF, aux_sym_4831⟩ := aux_ne_zero_lem_11 r₀ hr a
    obtain ⟨c, hc⟩ := span ⟨F, hF⟩
    by_contra! h
    exact aux_sym_4831 (by simpa [h] using val hc a)
  obtain ⟨u, c, hc⟩ := aux_lem_593 (Φ := fun b => (G b).1) (Φ' := fun b => (ρ σ (G b)).1) E hΛ hκ hD hC hψ hψ' h_step_27512
    (fun b => (G b).2) (fun b => (ρ σ (G b)).2) (fun b => h_step_43143 σ (G b)) ne' a
  obtain ⟨j₀, aux_sym_1391⟩ : ∃ j, ψ j a ≠ 0 := by
    obtain ⟨κ, aux_sym_6518, e⟩ := hκ a
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (E.ne_zero (aux_sym_5201 X.Ω a))
    refine ⟨j, ?_⟩
    rw [show ψ j a = (κ • f (aux_sym_5201 X.Ω a)) j from congrFun e j, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero aux_sym_6518 hj
  have h_step_17683 : σ.1 (ψ j₀ a) ≠ 0 := by simpa using aux_sym_1391
  have aux_sym_777 : σ.1 ((G b₀).1 a) ≠ 0 := by simpa using hb₀
  refine ⟨u, ⟨c * (ρ σ (G b₀)).1 u / σ.1 ((G b₀).1 a), funext fun j => ?_⟩, c * ψ' j₀ u / σ.1 (ψ j₀ a), ?_,
    fun F F' hF hF' cF => ?_⟩
  · have := hc j b₀
    rw [map_mul] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this
  · intro o
    have := hc j₀ b₀
    rw [map_mul] at this
    rcases div_eq_zero_iff.1 o with o | o
    · exact mul_ne_zero h_step_17683 aux_sym_777 (by rw [this, ← mul_assoc, o, zero_mul])
    · exact h_step_17683 o
  · obtain ⟨d, hd⟩ := span ⟨F, hF⟩
    have e₁ : F' = (ρ σ ⟨F, hF⟩).1 := aux_eq_lem_12338 hF' (ρ σ ⟨F, hF⟩).2 cF (h_step_43143 σ ⟨F, hF⟩)
    have e₂ : ρ σ ⟨F, hF⟩ = ∑ b, σ.1 (d b) • ρ σ (G b) := by
      rw [hd, map_sum]
      simp only [hρ]
    rw [e₁, val e₂ u, show F a = _ from val hd a, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := hc j₀ b
    rw [map_mul] at this
    rw [map_mul]
    field_simp
    linear_combination σ.1 (d b) * this

end AuxNs648

open AuxNs648 in
theorem aux_sym_1309 : AuxNs3075 → AuxNs648 := by
  intro hE g k Γ X σ a
  obtain ⟨m, ψ, f, Λ, span, E, hΛ, hκ⟩ := hE g k Γ X
  obtain ⟨ρ, h_step_43143, hρ⟩ := X.complex_eq_lem_703 (r := 16) (by norm_num) (by decide)
  have mem (j) : ψ j ∈ matrixSubmoduleComplexDef_3 X.Ω X.lattice (16 ^ 2) := by
    rw [← span]
    exact Submodule.subset_span ⟨j, rfl⟩
  let Ψ : Fin m → matrixSubmoduleComplexDef_3 X.Ω X.lattice (16 ^ 2) := fun j => ⟨ψ j, mem j⟩
  have h_step_25549 : ∀ F, ∃ c : Fin m → ℂ, F = ∑ j, c j • Ψ j := fun F => by
    have : F.1 ∈ Submodule.span ℂ (Set.range ψ) := by
      rw [span]
      exact F.2
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 this
    exact ⟨c, Subtype.ext (by rw [Submodule.coe_sum]; simpa [Ψ] using hc.symm)⟩
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin m) (Fin m) ℂ, ∀ x, (fun j => (ρ σ (Ψ j)).1 x) = D *ᵥ (ψ · x) := by
    choose D hD using fun j => h_step_25549 (ρ σ (Ψ j))
    refine ⟨Matrix.of D, fun x => funext fun j => ?_⟩
    have := congrArg (fun F : matrixSubmoduleComplexDef_3 X.Ω X.lattice (16 ^ 2) => F.1 x) (hD j)
    simpa [mulVec, dotProduct, Finset.sum_apply, Ψ] using this
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin m) (Fin m) ℂ, ∀ x, (ψ · x) = C *ᵥ (fun j => (ρ σ (Ψ j)).1 x) := by
    choose C hC using fun j => complex_sum_eq_lem_18 hρ h_step_25549 σ (Ψ j)
    refine ⟨Matrix.of C, fun x => funext fun j => ?_⟩
    have := congrArg (fun F : matrixSubmoduleComplexDef_3 X.Ω X.lattice (16 ^ 2) => F.1 x) (hC j)
    simpa [mulVec, dotProduct, Finset.sum_apply, Ψ] using this
  have step (r : ℕ) (r₀ : r ≠ 0) (hr : Even r) := complex_ne_zero_lem_72 (ψ' := fun j => (ρ σ (Ψ j)).1) E hΛ hκ hD hC
    mem (fun j => (ρ σ (Ψ j)).2) (fun j => h_step_43143 σ (Ψ j)) r₀ hr a
  obtain ⟨u₀, ⟨c₀, hc₀⟩, -⟩ := step 2 two_ne_zero even_two
  refine ⟨u₀, fun r r₀ hr => ?_⟩
  obtain ⟨u, ⟨c, hc⟩, κ, aux_sym_6518, h_step_27920⟩ := step r r₀ hr
  have aux_sym_5045 : c ≠ 0 := by
    rintro rfl
    obtain ⟨κ', h_step_18478, e⟩ := hκ a
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (E.ne_zero (aux_sym_5201 X.Ω a))
    have h₁ := congrFun hc j
    have h₂ := congrFun e j
    simp only [Pi.smul_apply, smul_eq_mul, zero_mul] at h₁ h₂
    have h₃ : ψ j a = 0 := by simpa using h₁
    rw [h₂] at h₃
    exact mul_ne_zero h_step_18478 hj h₃
  have h_step_18277 : u - u₀ ∈ X.auxDef_170 := mem_of_complex_lem_63 E hΛ hκ hD hC aux_sym_5045 (hc.symm.trans hc₀)
  obtain ⟨l, hl, el⟩ := AuxNs3983.aux_iff_lem_123.1 h_step_18277
  obtain ⟨e, e₀, he⟩ := AuxNs648.complex_ne_zero_lem_42 (X := X) (r ^ 2) hl u₀
  refine ⟨κ * e, mul_ne_zero aux_sym_6518 e₀, fun F F' hF hF' cF => ?_⟩
  rw [h_step_27920 F F' hF hF' cF, show u = u₀ + aux_sym_152 l by rw [el]; abel, he F' hF', mul_assoc]

end AuxNs4304.AuxNs98
