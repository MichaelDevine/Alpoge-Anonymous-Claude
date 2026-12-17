import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical Pointwise

theorem aux_lem_7569 : auxDef_2749 := by
  intro hC h_step_17689 h_step_43722 hK aux_sym_10652 aux_sym_9857 hSU h_step_49945 k F _ _ _ _ X hg Q Δ hΔ a b a' b' i i' hb aux_sym_8921 h_step_34781 hSp
  have h_step_50657 : Q.Y.K Δ = 0 := ((hK k F X hg Q).2 Δ hΔ.1).1
  have hinj := (aux_sym_10652 k F X hg Q).1
  have aux_sym_9163 : ∀ (n : ℤ) (i0 : ℕ) s, s ∈ box ⊤ (X.R n 0) → s ∈ aux_sym_7754 X.D i0 →
      Q.ι s ∈ aux_sym_2217 Q.Φ (n • Q.Y.K + -Finsupp.single Δ (i0 : ℤ)) := by
    intro n i0 s hs aux_sym_6589
    have h1 := (hC.aux_sym_3971 Q.Φ Q.G _ _).1 ((aux_sym_10652 k F X hg Q).2.1 n s hs)
    have h2 := ((aux_sym_9857 k F X hg Q Δ hΔ i0).1 s).1 aux_sym_6589
    refine (hC.aux_sym_3971 Q.Φ Q.G _ _).2 fun P' => ?_
    by_cases hP : P' = Δ
    · rw [hP]
      simpa [h_step_50657] using h2
    · have := h1 P'
      simpa [Finsupp.single_apply, Ne.symm hP] using this
  have h_step_8015 : ∀ (n n' : ℤ) (f f' : F), f ∈ X.R n 0 → f' ∈ X.R n' 0 → f * f' ∈ X.R (n' + n) 0 := by
    intro n n' f f' hf hf'
    have := ((h_step_17689 k F X).2 (n • X.K + 0)).2.1 (n' • X.K + 0) f hf f' hf'
    have e : n • X.K + 0 + (n' • X.K + 0) = (n' + n) • X.K + 0 := by rw [add_smul]; abel
    rw [e] at this
    exact this
  have h_step_26470 : ∀ s t, s ∈ box (X.R a' 0) (X.R b' 0) → t ∈ box (X.R a 0) (X.R b 0) →
      s * t ∈ box (X.R (a + a') 0) (X.R (b + b') 0) := by
    intro s t hs ht
    refine of_submodule_lem_39 (p := fun s => s * t ∈ box (X.R (a + a') 0) (X.R (b + b') 0))
      (fun u hu q hq => ?_) (fun s1 s2 h1 h2 => ?_) hs
    · exact aux_mem_lem_1640 (fun f hf => h_step_8015 a' a u f hu hf) (fun f hf => h_step_8015 b' b q f hq hf) ht
    · rw [add_mul]
      exact Submodule.add_mem _ h1 h2
  have h_step_52203 : ∀ s t, s ∈ aux_sym_8373 X a' b' i' → t ∈ aux_sym_8373 X a b i → s * t ∈ aux_sym_8373 X (a + a') (b + b') (i + i') := by
    intro s t hs ht
    obtain ⟨hs1, aux_sym_4074⟩ := Submodule.mem_inf.1 hs
    obtain ⟨aux_sym_799, aux_sym_4050⟩ := Submodule.mem_inf.1 ht
    refine Submodule.mem_inf.2 ⟨h_step_26470 s t hs1 aux_sym_799, ((aux_sym_9857 k F X hg Q Δ hΔ _).1 _).2 ?_⟩
    have := Δ.aux_sym_1014 hC.aux_sym_7194 (((aux_sym_9857 k F X hg Q Δ hΔ i').1 s).1 aux_sym_4074) (((aux_sym_9857 k F X hg Q Δ hΔ i).1 t).1 aux_sym_4050)
    rw [map_mul, Nat.cast_add, add_comm]
    exact this
  set A : AuxNs84 Q.Φ Q.G := b' • Q.Y.K + -Finsupp.single Δ (i' : ℤ) with hA
  set B : AuxNs84 Q.Φ Q.G := b • Q.Y.K + -Finsupp.single Δ (i : ℤ) with hB
  set M : Submodule Q.Φ Q.G := Submodule.span Q.Φ (Q.ι '' aux_sym_8373 X a' b' i') with hM
  have h_step_5088 : M ≤ aux_sym_2217 Q.Φ A := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨s, hs, rfl⟩
    exact aux_sym_9163 b' i' s (aux_lem_19508 le_top le_rfl (Submodule.mem_inf.1 hs).1) (Submodule.mem_inf.1 hs).2
  have h_step_31574 : ∀ P' : aux_sym_9762 Q.Φ Q.G, ∃ s ∈ M, s ≠ 0 ∧ P'.aux_sym_61 s + A P' = 0 := by
    intro P'
    obtain ⟨s, hs, hs0, he⟩ := h_step_34781 P'
    exact ⟨Q.ι s, Submodule.subset_span ⟨s, hs, rfl⟩, fun h => hs0 (hinj (by rw [h, map_zero])), he⟩
  have h_step_4785 : (B - A).aux_sym_377 = (b - b') * (2 * aux_sym_2928 k F - 2) - i + i' := by
    rw [hA, hB, aux_lem_22815, aux_lem_25787, aux_lem_25787, aux_eq_lem_11932, aux_eq_lem_11932, aux_eq_lem_6122, aux_eq_lem_6122, finsupp_eq_lem_38, finsupp_eq_lem_38,
      hC.fld_1093 Q.Φ Q.G Q.Y, Q.aux_sym_9579]
    ring
  have h_step_46712 := h_step_43722 Q.Φ Q.G Q.Y A B M h_step_5088 h_step_31574 (by rw [h_step_4785, Q.aux_sym_9579]; exact aux_sym_8921)
  have aux_sym_10764 := hSU k F X hg Q Δ hΔ a b i hb hSp
  have hAB : A + B = (b + b') • Q.Y.K + -Finsupp.single Δ ((i + i' : ℕ) : ℤ) := by
    rw [hA, hB, add_smul, Nat.cast_add, Finsupp.single_add]
    abel
  intro e he
  obtain ⟨he1, aux_sym_5187⟩ := Submodule.mem_inf.1 he
  apply h_step_49945 k F X hg Q
  have h1 := aux_sym_9163 (b + b') (i + i') e he1 aux_sym_5187
  rw [← hAB] at h1
  have h2 := (mul_le_mul' (le_refl M) aux_sym_10764) (h_step_46712 h1)
  rw [hM, Submodule.span_mul_span] at h2
  refine Submodule.span_le.2 ?_ h2
  rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨s * t, h_step_52203 s t hs ht, map_mul _ _ _⟩

end aux_sym_5167.AuxNs6291.AuxNs417
