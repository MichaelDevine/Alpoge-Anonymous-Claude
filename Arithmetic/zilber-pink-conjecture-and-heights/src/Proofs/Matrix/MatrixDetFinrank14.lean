import Mathlib
import Proofs.Convex.ConvexMvpolyPoly10
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_lem_5439 : mvpolyComplexDef_6 := by
  intro G d e _ _ h S Γ L hS
  let φ : aux_sym_953 G d e ≃ₜ aux_sym_953 G d e :=
    (Homeomorph.refl _).prodCongr ((Homeomorph.refl _).prodCongr L.toHomeomorph)
  refine ⟨hS.ne, ?_, ?_, fun aux_sym_6643 hw0 => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hS.mem p hp
  · rintro γ hγ _ ⟨p, hp, rfl⟩
    exact ⟨_, hS.aux_sym_940 γ hγ p hp, rfl⟩
  · obtain ⟨r, hr, 𝓑, hfin, hB, hc⟩ := hS.loc aux_sym_6643 hw0
    refine ⟨r, hr, (fun σ w => ((σ w).1, L (σ w).2)) '' 𝓑, hfin.image _, ?_, ?_⟩
    · rintro _ ⟨σ, hσ, rfl⟩
      exact ⟨fun w hw => (analyticAt_fst.comp ((hB σ hσ).1 w hw)).prod
        ((L.analyticAt _).comp (analyticAt_snd.comp ((hB σ hσ).1 w hw))), fun w hw => ⟨_, (hB σ hσ).2 w hw, rfl⟩⟩
    · rintro _ ⟨p, hp, rfl⟩ hw
      obtain ⟨γ, hγ, σ, hσ, h1⟩ := hc p hp hw
      exact ⟨γ, hγ, _, ⟨σ, hσ, rfl⟩, by simp only [h1, aux_sym_5466]⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨W, hW, hi⟩ := hS.inj p hp
    refine ⟨φ '' W, φ.isOpenMap.image_mem_nhds hW, ?_⟩
    rintro _ ⟨⟨q, hq, rfl⟩, aux_sym_1323, aux_sym_1386, e1⟩ _ ⟨⟨q', hq', rfl⟩, aux_sym_1492, aux_sym_5010, e2⟩ hh
    obtain rfl : aux_sym_1323 = q := φ.injective e1
    obtain rfl : aux_sym_1492 = q' := φ.injective e2
    rw [hi ⟨hq, aux_sym_1386⟩ ⟨hq', aux_sym_5010⟩ hh]

def aux_sym_4258 {G : ℕ} (τ : aux_sym_3628 G) : AuxNs196 G ℂ →ₗ[ℂ] aux_sym_3628 G where
  toFun := ev τ
  map_add' := fun a b => by simp only [ev, Matrix.mul_add, Matrix.add_mul]
  map_smul' := fun c a => by simp only [ev, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem eq_of_complex_lem_646 {G : ℕ} {τ : aux_sym_3628 G} {y : AuxNs196 G ℂ} (h : y.toBlocks₁₂ = τ * y.toBlocks₂₂) :
    y * fromRows (0 : aux_sym_3628 G) (1 : aux_sym_3628 G) = fromRows τ (1 : aux_sym_3628 G) * y.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks y, fromBlocks_mul_fromRows]
  simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, fromRows_mul, Matrix.one_mul, h]

theorem eq_of_det_complex_lem {G : ℕ} {τ : aux_sym_3628 G} {y : AuxNs196 G ℂ} (hd : y.det ≠ 0) (h : y.toBlocks₁₂ = τ * y.toBlocks₂₂) :
    ∃ k : aux_sym_3628 G, fromRows τ (1 : aux_sym_3628 G) = y * fromRows (0 : aux_sym_3628 G) (1 : aux_sym_3628 G) * k := by
  have h1 : fromCols (0 : aux_sym_3628 G) (1 : aux_sym_3628 G) * y⁻¹ * fromRows τ (1 : aux_sym_3628 G) * y.toBlocks₂₂ = 1 := by
    rw [Matrix.mul_assoc, ← eq_of_complex_lem_646 h, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hd.isUnit,
      fromCols_mul_fromRows]
    simp
  exact ⟨_, by rw [eq_of_complex_lem_646 h, Matrix.mul_assoc, mul_eq_one_comm.1 h1, Matrix.mul_one]⟩

theorem aux_lem_8398 : detFinrankSubmoduleDef := by
  refine fun G => ⟨fun d1 d2 _ _ z τ ω t h0 hs hi => ?_, fun σ τ A y x hd h1 h2 hx => ?_⟩
  · let φ := Fintype.linearCombination ℂ fun i : d1 => ev τ (ω (.inl i))
    refine ⟨LinearMap.range φ, ?_, fun b hb => ?_⟩
    · have hk : ∀ j, t j ∘ Sum.inl ∈ LinearMap.ker φ := fun j => by
        have := congrArg (aux_sym_4258 τ) (hs j)
        rw [map_sum, map_zero, Fintype.sum_sum_type] at this
        simp only [map_smul, show ∀ i, aux_sym_4258 τ (ω (.inr i)) = 0 from h0, smul_zero, Finset.sum_const_zero,
          add_zero] at this
        exact this
      have h1 : Fintype.card (Fin z) ≤ Module.finrank ℂ (LinearMap.ker φ) :=
        (finrank_span_eq_card hi).symm.trans_le
          (Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 hk)))
      have h2 := φ.finrank_range_add_finrank_ker
      rw [Module.finrank_fintype_fun_eq_card] at h2
      rw [Fintype.card_fin] at h1
      omega
    · refine Submodule.span_le (p := (LinearMap.range φ).comap (aux_sym_4258 τ)) |>.2 ?_ hb
      rintro _ ⟨i | i, rfl⟩
      · rw [Fintype.range_linearCombination]
        exact Submodule.subset_span ⟨i, rfl⟩
      · show ev τ _ ∈ LinearMap.range φ
        rw [h0]
        exact Submodule.zero_mem _
  · rw [det_mul, mul_ne_zero_iff] at hd
    obtain ⟨k, hk⟩ := eq_of_det_complex_lem hd.2 h1
    obtain ⟨k', hk'⟩ := eq_of_det_complex_lem (by rw [det_mul]; exact mul_ne_zero hd.1 hd.2) h2
    have e0 : fromCols (1 : aux_sym_3628 G) (-τ) * fromRows τ (1 : aux_sym_3628 G) = 0 := by rw [fromCols_mul_fromRows]; simp
    have e1 : x * fromRows σ (1 : aux_sym_3628 G) = fromRows σ (1 : aux_sym_3628 G) * (x * fromRows σ (1 : aux_sym_3628 G)).toRows₂ := by
      unfold ev at hx
      rw [Matrix.mul_assoc, ← fromRows_toRows (x * fromRows σ (1 : aux_sym_3628 G)), fromCols_mul_fromRows, Matrix.one_mul,
        Matrix.neg_mul, add_neg_eq_zero] at hx
      rw [fromRows_mul, Matrix.one_mul, ← hx, fromRows_toRows]
    have e2 : A⁻¹ * fromRows τ (1 : aux_sym_3628 G) = fromRows σ (1 : aux_sym_3628 G) * (y.toBlocks₂₂ * k') := by
      rw [hk', Matrix.mul_assoc A, Matrix.mul_assoc A, nonsing_inv_mul_cancel_left _ _ hd.1.isUnit, eq_of_complex_lem_646 h1,
        Matrix.mul_assoc]
    have aux_sym_7858 : A * fromRows σ (1 : aux_sym_3628 G) = fromRows τ (1 : aux_sym_3628 G) * ((A * y).toBlocks₂₂ * k) := by
      rw [← Matrix.mul_assoc, ← eq_of_complex_lem_646 h2, Matrix.mul_assoc A, Matrix.mul_assoc A, ← hk]
    unfold ev
    rw [Matrix.mul_assoc, Matrix.mul_assoc (A * x), e2, ← Matrix.mul_assoc (A * x), Matrix.mul_assoc A x, e1,
      ← Matrix.mul_assoc A, aux_sym_7858]
    simp only [← Matrix.mul_assoc, e0, Matrix.zero_mul]

end aux_sym_2832.aux_sym_5475
