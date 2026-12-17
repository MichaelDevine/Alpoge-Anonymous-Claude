import Proofs.IntermediateField.IntermediateFieldKaehlerMatrix
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

namespace AuxNs5430

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem aux_lem_21580 {p q : aux_sym_3292 L t → Prop} (hp : AuxNs1717 p) (h : ∀ b, p b → q b) : AuxNs1717 q := by
  obtain ⟨a, ha, hp⟩ := hp
  exact ⟨a, ha, fun b hb => h b (hp b hb)⟩

theorem aux_lem_19815 (hM : GaloisFinrankAlgHomStruct L t) {ι : Type} (s : Finset ι) (p : ι → aux_sym_3292 L t → Prop)
    (hp : ∀ i, AuxNs1717 (p i)) : AuxNs1717 fun b => ∀ i ∈ s, p i b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun b _ i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert j s _ ih =>
    refine aux_lem_21580 (hM.both _ _ (hp j) ih) fun b hb i hi => ?_
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hb.1
    · exact hb.2 i hi

theorem aux_eq_lem_200 {r : ℕ} (a : Fin r → Ω) : ∑ i, a i • (Pi.single i 1 : Fin r → Ω) = a := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem le_of_valuation_nnreal_lem_6 {r : ℕ} (b : Valuation Ω ℝ≥0) (κ v : Fin r → Ω) (hκ : ∀ i, b (κ i) ≤ 1)
    (aux_sym_6589 : ∀ i, b (v i) ≤ 1) : b (κ ⬝ᵥ v) ≤ 1 := by
  unfold dotProduct
  refine b.map_sum_le fun i _ => ?_
  rw [map_mul]
  exact mul_le_one' (hκ i) (aux_sym_6589 i)

end AuxNs5430

open AuxNs5430 in
theorem aux_sym_7510 : auxDef_10870 := by
  intro k L Ω _ _ _ t hB r ν hν κ hκ
  have hM := k.fld_761.mean L Ω t hB
  have hD := k.fld_761.degree L Ω t hB (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)
  set e : Fin r → Fin r → Ω := fun i => Pi.single i 1 with he
  have hbe : (⇑(Pi.basisFun Ω (Fin r)) : Fin r → Fin r → Ω) = e := funext fun i => Pi.basisFun_apply Ω (Fin r) i
  have h_step_26873 : Submodule.span Ω (Set.range e) = ⊤ := hbe ▸ (Pi.basisFun Ω (Fin r)).span_eq
  have hli : LinearIndependent Ω e := hbe ▸ (Pi.basisFun Ω (Fin r)).linearIndependent
  obtain ⟨-, -, ⟨N, hN⟩, h_step_2341⟩ := hD.basis ν r e (h_step_26873 ▸ hν) hli
  obtain ⟨N', hNN', h_step_7865, -⟩ := hM.level N (Finset.univ.image κ)
  have aux_sym_9449 : t ≠ 0 := fun h => hB.trans (h ▸ isAlgebraic_zero)
  have hA : AuxNs1717 fun b : aux_sym_3292 L t => AuxNs3290 b.1 (ν b) e ∧ b.1 t = 1 ∧ ∀ i ∈ Finset.univ, b.1 (κ i) ≤ 1 := by
    refine hM.both _ _ h_step_2341 (hM.both _ _ ⟨t, aux_sym_9449, fun b hb => hb⟩ (aux_lem_19815 hM _ _ fun i => ?_))
    by_cases hi : κ i = 0
    · exact ⟨1, one_ne_zero, fun b _ => by simp [hi]⟩
    · exact ⟨κ i, hi, fun b hb => hb.le⟩
  obtain ⟨s, hs⟩ := hM.finite N' _ hA
  choose c hc using hκ
  refine ⟨insert 0 (s.image c), fun b => ?_⟩
  rcases hs b with ⟨hon, ht, hk⟩ | ⟨b', hb', h_step_44515⟩
  · refine ⟨0, Finset.mem_insert_self _ _, fun v aux_sym_6589 => ?_⟩
    have hv' : ∀ i, b.1 (v i) ≤ 1 := by
      rw [← aux_eq_lem_200 v, hon v] at aux_sym_6589
      exact fun i => Finset.sup_le_iff.1 aux_sym_6589 i (Finset.mem_univ i)
    rw [map_zero, sub_zero, map_mul, ht, mul_one]
    exact le_of_valuation_nnreal_lem_6 b.1 κ v (fun i => hk i (Finset.mem_univ i)) hv'
  · refine ⟨c b', Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb'), fun v aux_sym_6589 => ?_⟩
    obtain ⟨γ, hγ⟩ := hM.conj N' b' b fun a ha => (h_step_44515 a ha).symm
    have hfix : ∀ x ∈ N'.1, γ x = x := fun x hx => γ.commutes ⟨x, hx⟩
    let γ₀ : Ω ≃ₐ[N.1] Ω := { γ.toRingEquiv with commutes' := fun x => γ.commutes ⟨x.1, hNN' x.2⟩ }
    have hR := hN γ₀ b' b hγ v
    rw [aux_eq_lem_200] at hR
    have h_step_35519 : ν b' (fun i => γ (v i)) ≤ 1 := by
      have : (∑ i, γ₀ (v i) • e i) = fun i => γ (v i) := aux_eq_lem_200 (fun i => γ (v i))
      rw [← this, ← hR]
      exact aux_sym_6589
    have key := hc b' (fun i => γ (v i)) h_step_35519
    have h_step_10498 : t ∈ N'.1 := by
      simpa using N'.1.algebraMap_mem (⟨t, mem_adjoin_simple_self L t⟩ : L⟮t⟯)
    have h_step_7475 : algebraMap L Ω (c b') ∈ N'.1 := by
      have := N'.1.algebraMap_mem (algebraMap L L⟮t⟯ (c b'))
      rwa [← IsScalarTower.algebraMap_apply] at this
    rw [hγ, map_mul, map_sub, hfix t h_step_10498, hfix _ h_step_7475]
    convert key using 3
    unfold dotProduct
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hfix _ (h_step_7865 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]

end aux_sym_5167.AuxNs6225.AuxNs18
