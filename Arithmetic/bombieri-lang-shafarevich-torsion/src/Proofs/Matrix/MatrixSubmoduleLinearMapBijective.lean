import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.Submodule.SubmoduleLinearMapFinsetEq

namespace AuxNs4304.AuxNs98

open AuxNs2092.K aux_sym_1701 Matrix AuxNs3983

namespace AuxNs2684

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem aux_bijective_lem_35 (h : aux_sym_4990 Ω) : Function.Bijective (aux_sym_5201 Ω) := by
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  exact hP ▸ P.bijective

theorem aux_eq_lem_14787 (h : aux_sym_4990 Ω) (n : ℕ) (z : V (Fin g)) : aux_sym_5201 Ω (n • z) = n • aux_sym_5201 Ω z := by
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  rw [← hP]
  exact map_nsmul P n z

theorem aux_eq_lem_2937 (l : (Fin g → ℤ) × (Fin g → ℤ)) : ∃ q ∈ AuxStruct291 (Fin g), aux_sym_152 q = aux_sym_5846 l := by
  have e : aux_sym_152 ((fun i => (l.1 i : ℚ)), fun i => (l.2 i : ℚ)) = aux_sym_5846 l := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [aux_sym_152, aux_sym_5846]
  exact ⟨_, AuxNs4764.aux_iff_lem_1106.2 ⟨l, e⟩, e⟩

variable {g' k' k : ℕ} {Γ : Subgroup (RingAut ℂ)} {Y : AuxNs3983 g' k' Γ} {X : AuxNs3983 g k Γ}

theorem aux_injective_lem_162 {φ : Hom Y X} (h : φ.AuxNs437) : Function.Injective φ.real := by
  refine (injective_iff_map_eq_zero φ.real).2 fun a ha => ?_
  have key : ∀ b, sym a b = 0 := fun b => by rw [← h.isometry, ha]; simp [sym]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simpa [sym, dotProduct, Pi.single_apply] using key (0, Pi.single i 1)
  · simpa [sym, dotProduct, Pi.single_apply] using key (Pi.single i 1, 0)

end AuxNs2684

theorem aux_lem_215 : AuxNs4974 → AuxNs2684 := by
  intro cut g k Γ X G W ψ χ g' k' Y φ a b ν hψ h_step_24484 hφ hν hsep hab
  classical
  obtain ⟨h_step_42721, h_step_34826⟩ := ψ.linear
  obtain ⟨h_step_25598, h_step_4152⟩ := φ.linear
  obtain ⟨h_step_15755, h_step_26108⟩ := χ.linear
  have aux_sym_768 := AuxNs2684.aux_bijective_lem_35 X.aux_sym_5808
  have aux_sym_4699 := AuxNs2684.aux_bijective_lem_35 Y.aux_sym_5808
  have aux_sym_2422 := AuxNs2684.aux_bijective_lem_35 W.aux_sym_5808
  have full : (LinearMap.range φ.aux_sym_1762).comap ψ.aux_sym_1762 = ⊤ := by
    by_contra hU
    set U := (LinearMap.range φ.aux_sym_1762).comap ψ.aux_sym_1762 with h_step_6651
    have sub : Submodule.span ℝ (aux_sym_152 '' (U : Set (aux_sym_9092 (Fin g)))) ≤ (LinearMap.range φ.real).comap ψ.real := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1 hu)
      exact Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨aux_sym_152 y, by rw [φ.fld_2614, hy, ψ.fld_2614]⟩)
    have hcx : matrixSubmoduleComplexDef X.Ω U := by
      intro v aux_sym_6589 w hw
      obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1 (sub aux_sym_6589))
      obtain ⟨y', hy'⟩ := aux_sym_4699.2 (Complex.I • aux_sym_5201 Y.Ω y)
      refine AuxNs2684.submodule_linear_map_mem_lem ψ.aux_sym_1762 ψ.real ψ.fld_2614 φ.aux_sym_1762 φ.real φ.fld_2614 w y' (aux_sym_2422.1 ?_)
      rw [h_step_34826, hw, Matrix.mulVec_smul, ← h_step_34826, ← hy, h_step_4152, h_step_4152, hy', Matrix.mulVec_smul]
    obtain ⟨w, -, hw⟩ := AuxNs4304.AuxNs3983.aux_iff_lem_123.1 hab
    obtain ⟨x₀, y₀, h₀⟩ := AuxNs2684.eq_of_linear_map_lem_78 ψ.aux_sym_1762 ψ.real ψ.fld_2614 φ.aux_sym_1762 φ.real
      φ.fld_2614 w (ν • a) b (by rw [map_nsmul, hw])
    have hE : ν • a - aux_sym_152 x₀ ∈ Submodule.span ℝ (aux_sym_152 '' (U : Set (aux_sym_9092 (Fin g)))) := by
      refine AuxNs2684.submodule_linear_map_mem_lem ψ.aux_sym_1762 ψ.real ψ.fld_2614 φ.aux_sym_1762 φ.real φ.fld_2614 _ (b - aux_sym_152 y₀) ?_
      have e₁ : aux_sym_152 (ψ.aux_sym_1762 x₀) = aux_sym_152 (φ.aux_sym_1762 y₀) + aux_sym_152 w := by
        rw [← h₀]
        exact (congrArg aux_sym_152 (add_sub_cancel (φ.aux_sym_1762 y₀) (ψ.aux_sym_1762 x₀))).symm.trans
          (map_add linearMapDef_43 (φ.aux_sym_1762 y₀) (ψ.aux_sym_1762 x₀ - φ.aux_sym_1762 y₀))
      rw [map_sub, map_sub, map_nsmul, ψ.fld_2614, φ.fld_2614, e₁, hw]
      abel
    obtain ⟨m, hm, h_step_49257⟩ := AuxNs4764.aux_lem_29426 x₀
    have hν' : k * m * ν ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero X.ne_zero hm) hν
    obtain ⟨r, hr, aux_sym_8919, F, hF0, hF, h_step_17180⟩ := cut g k Γ X U (k * m * ν) hU hν' hcx
    refine hF0 (hsep r hr aux_sym_8919 F hF ?_)
    rintro _ ⟨j, rfl⟩
    have aux_sym_6589 : j • ((k * m) • (ν • a - aux_sym_152 x₀)) ∈ Submodule.span ℝ (aux_sym_152 '' (U : Set (aux_sym_9092 (Fin g)))) :=
      zsmul_mem (nsmul_mem hE _) j
    refine h_step_17180 (j • a) _ aux_sym_6589 (AuxNs4304.AuxNs3983.aux_iff_lem_123.2
      ⟨j • (k • (m • x₀)), zsmul_mem (X.exponent _ h_step_49257) j, ?_⟩)
    have e : aux_sym_152 (j • (k • (m • x₀))) = j • (k • (m • aux_sym_152 x₀)) := by
      change linearMapDef_43 _ = _
      rw [map_zsmul, map_nsmul, map_nsmul]
      rfl
    rw [e]
    module
  have h_step_18323 : ∀ u, ∃ y, φ.aux_sym_1762 y = ψ.aux_sym_1762 u := fun u =>
    LinearMap.mem_range.1 (Submodule.mem_comap.1 (full.ge Submodule.mem_top))
  have h_step_46806 : ∀ x, ∃ y, φ.real y = ψ.real x := by
    have hle : Submodule.span ℝ (Set.range aux_sym_152) ≤ (LinearMap.range φ.real).comap ψ.real := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, rfl⟩
      obtain ⟨y, hy⟩ := h_step_18323 u
      exact Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨aux_sym_152 y, by rw [φ.fld_2614, hy, ψ.fld_2614]⟩)
    exact fun x => LinearMap.mem_range.1 (Submodule.mem_comap.1 (hle (AuxNs2684.submodule_eq_lem_56.ge Submodule.mem_top)))
  have h_step_45167 : Function.Injective h_step_25598.mulVecLin := by
    intro z z' hz
    obtain ⟨y, rfl⟩ := aux_sym_4699.2 z
    obtain ⟨y', rfl⟩ := aux_sym_4699.2 z'
    simp only [Matrix.mulVecLin_apply, ← h_step_4152] at hz
    rw [AuxNs2684.aux_injective_lem_162 hφ (aux_sym_2422.1 hz)]
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective h_step_25598.mulVecLin (LinearMap.ker_eq_bot.2 h_step_45167)
  have h_step_34380 : ∀ z, LinearMap.toMatrix' P *ᵥ (h_step_25598 *ᵥ z) = z := fun z => by
    rw [LinearMap.toMatrix'_mulVec]
    exact LinearMap.congr_fun hP z
  refine ⟨LinearMap.toMatrix' P * h_step_42721, k' • (h_step_15755 * h_step_25598), ?_, ?_, ?_⟩
  · refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    obtain ⟨x, rfl⟩ := aux_sym_768.2 v
    obtain ⟨y, hy⟩ := h_step_46806 x
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← h_step_34826, ← hy, h_step_4152,
      h_step_34380, ← h_step_4152, hy, ← h_step_26108, h_step_24484]
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := AuxNs4304.AuxNs3983.aux_iff_lem_123.1 hx
    obtain ⟨y, hy⟩ := h_step_18323 u
    have hyL : y ∈ Y.lattice := hφ.reflects y (by rw [hy]; exact ψ.lattice u hu)
    obtain ⟨l, hl⟩ := AuxNs4764.aux_iff_lem_1106.1 (Y.le hyL)
    refine ⟨l, ?_⟩
    rw [← Matrix.mulVec_mulVec, ← h_step_34826, ψ.fld_2614, ← hy, ← φ.fld_2614, h_step_4152, h_step_34380, hl]
  · intro l
    obtain ⟨q, hq, h_step_18431⟩ := AuxNs2684.aux_eq_lem_2937 l
    refine ⟨aux_sym_152 (χ.aux_sym_1762 (φ.aux_sym_1762 (k' • q))),
      AuxNs4304.AuxNs3983.aux_iff_lem_123.2 ⟨_, χ.lattice _ (φ.lattice _ (Y.exponent q hq)), rfl⟩, ?_⟩
    have e : aux_sym_152 (k' • q) = k' • aux_sym_152 q := map_nsmul linearMapDef_43 k' q
    rw [← χ.fld_2614, ← φ.fld_2614, e, map_nsmul, map_nsmul, AuxNs2684.aux_eq_lem_14787 X.aux_sym_5808, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, ← h_step_18431, ← h_step_4152, ← h_step_26108]

end AuxNs4304.AuxNs98
