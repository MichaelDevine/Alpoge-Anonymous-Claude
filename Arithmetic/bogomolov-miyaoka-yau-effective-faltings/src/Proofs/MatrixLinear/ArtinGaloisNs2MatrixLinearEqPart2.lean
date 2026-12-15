import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred16
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

namespace ConvexMeasureNs1732

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem matrix_linear_eq_lem_9138 {p q : ArtinGaloisDefsNs6 L t → Prop} (hp : WittSubspaceNs266 p) (h : ∀ b, p b → q b) : WittSubspaceNs266 q := by
  obtain ⟨a, ha, hp⟩ := hp
  exact ⟨a, ha, fun b hb => h b (hp b hb)⟩

theorem matrix_linear_eq_lem_8412 (hM : ArtinGaloisStruct332 L t) {ι : Type} (s : Finset ι) (p : ι → ArtinGaloisDefsNs6 L t → Prop)
    (hp : ∀ i, WittSubspaceNs266 (p i)) : WittSubspaceNs266 fun b => ∀ i ∈ s, p i b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun b _ i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert j s _ ih =>
    refine matrix_linear_eq_lem_9138 (hM.both _ _ (hp j) ih) fun b hb i hi => ?_
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hb.1
    · exact hb.2 i hi

theorem sum_zmod_eq_lem {r : ℕ} (a : Fin r → Ω) : ∑ i, a i • (Pi.single i 1 : Fin r → Ω) = a := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem matrix_linear_le_lem_630 {r : ℕ} (b : Valuation Ω ℝ≥0) (κ v : Fin r → Ω) (hκ : ∀ i, b (κ i) ≤ 1)
    (core_arithmetic_eq_lem_15176 : ∀ i, b (v i) ≤ 1) : b (κ ⬝ᵥ v) ≤ 1 := by
  unfold dotProduct
  refine b.map_sum_le fun i _ => ?_
  rw [map_mul]
  exact mul_le_one' (hκ i) (core_arithmetic_eq_lem_15176 i)

end ConvexMeasureNs1732

open ConvexMeasureNs1732 in
theorem matrix_linear_eq_lem_9530 : IsMatrixLinearEqPred1532 := by
  intro k L Ω _ _ _ t hB r ν hν κ hκ
  have hM := k.val_fld_1726.mean L Ω t hB
  have hD := k.val_fld_1726.degree L Ω t hB (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)
  set e : Fin r → Fin r → Ω := fun i => Pi.single i 1 with he
  have hbe : (⇑(Pi.basisFun Ω (Fin r)) : Fin r → Fin r → Ω) = e := funext fun i => Pi.basisFun_apply Ω (Fin r) i
  have h_mem_hyp_2074 : Submodule.span Ω (Set.range e) = ⊤ := hbe ▸ (Pi.basisFun Ω (Fin r)).span_eq
  have hli : LinearIndependent Ω e := hbe ▸ (Pi.basisFun Ω (Fin r)).linearIndependent
  obtain ⟨-, -, ⟨N, hN⟩, h_step_hyp_2712⟩ := hD.basis ν r e (h_mem_hyp_2074 ▸ hν) hli
  obtain ⟨N', hNN', h_step_hyp_8940, -⟩ := hM.level N (Finset.univ.image κ)
  have matrix_linear_exists_lem_1318 : t ≠ 0 := fun h => hB.trans (h ▸ isAlgebraic_zero)
  have hA : WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => MatrixLinearNs1310 b.1 (ν b) e ∧ b.1 t = 1 ∧ ∀ i ∈ Finset.univ, b.1 (κ i) ≤ 1 := by
    refine hM.both _ _ h_step_hyp_2712 (hM.both _ _ ⟨t, matrix_linear_exists_lem_1318, fun b hb => hb⟩ (matrix_linear_eq_lem_8412 hM _ _ fun i => ?_))
    by_cases hi : κ i = 0
    · exact ⟨1, one_ne_zero, fun b _ => by simp [hi]⟩
    · exact ⟨κ i, hi, fun b hb => hb.le⟩
  obtain ⟨s, hs⟩ := hM.finite N' _ hA
  choose c hc using hκ
  refine ⟨insert 0 (s.image c), fun b => ?_⟩
  rcases hs b with ⟨hon, ht, hk⟩ | ⟨b', hb', h_step_hyp_50286⟩
  · refine ⟨0, Finset.mem_insert_self _ _, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    have hv' : ∀ i, b.1 (v i) ≤ 1 := by
      rw [← sum_zmod_eq_lem v, hon v] at core_arithmetic_eq_lem_15176
      exact fun i => Finset.sup_le_iff.1 core_arithmetic_eq_lem_15176 i (Finset.mem_univ i)
    rw [map_zero, sub_zero, map_mul, ht, mul_one]
    exact matrix_linear_le_lem_630 b.1 κ v (fun i => hk i (Finset.mem_univ i)) hv'
  · refine ⟨c b', Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb'), fun v core_arithmetic_eq_lem_15176 => ?_⟩
    obtain ⟨γ, hγ⟩ := hM.conj N' b' b fun a ha => (h_step_hyp_50286 a ha).symm
    have hfix : ∀ x ∈ N'.1, γ x = x := fun x hx => γ.commutes ⟨x, hx⟩
    let γ₀ : Ω ≃ₐ[N.1] Ω := { γ.toRingEquiv with commutes' := fun x => γ.commutes ⟨x.1, hNN' x.2⟩ }
    have hR := hN γ₀ b' b hγ v
    rw [sum_zmod_eq_lem] at hR
    have h_eq_hyp_6162 : ν b' (fun i => γ (v i)) ≤ 1 := by
      have : (∑ i, γ₀ (v i) • e i) = fun i => γ (v i) := sum_zmod_eq_lem (fun i => γ (v i))
      rw [← this, ← hR]
      exact core_arithmetic_eq_lem_15176
    have key := hc b' (fun i => γ (v i)) h_eq_hyp_6162
    have h_eq_hyp_1834 : t ∈ N'.1 := by
      simpa using N'.1.algebraMap_mem (⟨t, mem_adjoin_simple_self L t⟩ : L⟮t⟯)
    have h_le_hyp_2026 : algebraMap L Ω (c b') ∈ N'.1 := by
      have := N'.1.algebraMap_mem (algebraMap L L⟮t⟯ (c b'))
      rwa [← IsScalarTower.algebraMap_apply] at this
    rw [hγ, map_mul, map_sub, hfix t h_eq_hyp_1834, hfix _ h_le_hyp_2026]
    convert key using 3
    unfold dotProduct
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hfix _ (h_step_hyp_8940 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]

end Arithmetic2.Parshin.ArtinGaloisNs2
