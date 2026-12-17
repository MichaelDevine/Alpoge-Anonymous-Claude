import Proofs.IntermediateField.IntermediateFieldValuationPoly30

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_170

namespace IntermediateFieldValuationNs28

open Filter AuxNs6291 IntermediateField
open scoped NNReal Pointwise Classical

variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem aux_lem_611 (i : K →+* Ω) (b : aux_sym_3292 L t) (a : K) :
    (⟨Ω, i, aux_sym_7835 b.1⟩ : AuxNs147 K).v ((⟨Ω, i, aux_sym_7835 b.1⟩ : AuxNs147 K).φ a) = (b.1 (i a) : ℝ) := rfl

theorem eq_of_ring_hom_finset_lem (i : K →+* Ω) (S : Finset K) (b b' : aux_sym_3292 L t)
    (h : ∀ a ∈ S, b.1 (i a) = b'.1 (i a)) :
    AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ S = AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b'.1⟩ S := by
  show (⨆ a : S, (⟨Ω, i, aux_sym_7835 b.1⟩ : AuxNs147 K).v ((⟨Ω, i, aux_sym_7835 b.1⟩ : AuxNs147 K).φ a)) =
    ⨆ a : S, (⟨Ω, i, aux_sym_7835 b'.1⟩ : AuxNs147 K).v ((⟨Ω, i, aux_sym_7835 b'.1⟩ : AuxNs147 K).φ a)
  congr 1
  funext a
  rw [aux_lem_611, aux_lem_611, h a a.2]

theorem ne_zero_of_finset_lem_38 (hM : GaloisFinrankAlgHomStruct L t) (i : K →+* Ω) (S : Finset K) :
    AuxNs1717 fun b : aux_sym_3292 L t => ∀ a ∈ S, a ≠ 0 → b.1 (i a) = 1 := by
  refine Finset.induction_on S ?_ ?_
  · exact ⟨1, one_ne_zero, fun b _ a ha _ => by simp at ha⟩
  · intro c S _ ih
    by_cases hc0 : c = 0
    · obtain ⟨w, hw, hw'⟩ := ih
      refine ⟨w, hw, fun b hb a ha ha0 => ?_⟩
      rcases Finset.mem_insert.mp ha with h | h
      · exact absurd (h.trans hc0) ha0
      · exact hw' b hb a h ha0
    · have hc : AuxNs1717 fun b : aux_sym_3292 L t => b.1 (i c) = 1 :=
        ⟨i c, (map_ne_zero i).mpr hc0, fun b hb => hb⟩
      obtain ⟨w, hw, hw'⟩ := hM.both _ _ hc ih
      refine ⟨w, hw, fun b hb a ha ha0 => ?_⟩
      rcases Finset.mem_insert.mp ha with h | h
      · rw [h]
        exact (hw' b hb).1
      · exact (hw' b hb).2 a h ha0

theorem log_lem_20 (hM : GaloisFinrankAlgHomStruct L t) (hU : eventuallyFinsetDef) (i : K →+* Ω) (S : Finset K)
    (hS : ∃ s ∈ S, s ≠ 0) : AuxNs46 fun b : aux_sym_3292 L t => Real.log (AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ S) := by
  obtain ⟨N, -, hN, -⟩ := hM.level ⟨⊥, inferInstance⟩ (S.image i)
  refine ⟨⟨N, fun b b' h => ?_⟩, ?_⟩
  · show Real.log (AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ S) = Real.log (AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b'.1⟩ S)
    rw [eq_of_ring_hom_finset_lem i S b b' fun a ha => h _ (hN _ (Finset.mem_image_of_mem _ ha))]
  · obtain ⟨w, hw, hw'⟩ := ne_zero_of_finset_lem_38 hM i S
    refine ⟨w, hw, fun b hb => ?_⟩
    have h1 := hw' b hb
    obtain ⟨s, hs, hs0⟩ := hS
    have aux_sym_8118 := (hU K S S).1 ⟨Ω, i, aux_sym_7835 b.1⟩
    obtain ⟨a, ha, he⟩ := aux_sym_8118.2.2.2.2 ⟨s, hs⟩
    have hle := aux_sym_8118.2.2.1 s hs
    rw [aux_lem_611, h1 s hs hs0, he, aux_lem_611] at hle
    have hsup : AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ S = 1 := by
      rw [he, aux_lem_611]
      by_cases ha0 : a = 0
      · rw [ha0, map_zero, map_zero] at hle
        norm_num at hle
      · rw [h1 a ha ha0]
        simp
    show Real.log (AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ S) = 0
    rw [hsup, Real.log_one]

theorem aux_lt_lem_1339 (i : K →+* Ω) (b : aux_sym_3292 L t) {a : K} (ha : a ≠ 0) : 0 < (b.1 (i a) : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr ((map_ne_zero i).mpr ha)))

theorem log_finset_of_ring_hom_lem (hU : eventuallyFinsetDef) (i : K →+* Ω) (b : aux_sym_3292 L t) (S : Finset K) {s : K} (hs : s ∈ S)
    (hs0 : s ≠ 0) :
    Real.log (AuxNs727.size (fun a => b.1 (i a)) (({s⁻¹} : Finset K) * S)) =
      Real.log (AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ S) - aux_sym_6360 (b.1 (i s⁻¹)) := by
  have h1 : (1 : K) ∈ (({s⁻¹} : Finset K) * S) :=
    Finset.mem_mul.mpr ⟨s⁻¹, Finset.mem_singleton_self _, s, hs, inv_mul_cancel₀ hs0⟩
  have aux_sym_8036 : (({s⁻¹} : Finset K) * S).Nonempty := ⟨1, h1⟩
  have hg1 : (1 : ℝ≥0) ≤ (({s⁻¹} : Finset K) * S).sup fun a => b.1 (i a) := by
    have := Finset.le_sup (f := fun a => b.1 (i a)) h1
    simpa using this
  have hsize : AuxNs727.size (fun a => b.1 (i a)) (({s⁻¹} : Finset K) * S) =
      (({s⁻¹} : Finset K) * S).sup fun a => b.1 (i a) := by
    unfold AuxNs727.size
    exact sup_eq_right.mpr hg1
  have hU' := (hU K (({s⁻¹} : Finset K) * S) (({s⁻¹} : Finset K) * S)).1 ⟨Ω, i, aux_sym_7835 b.1⟩
  have hcoe : ((((({s⁻¹} : Finset K) * S).sup fun a => b.1 (i a)) : ℝ≥0) : ℝ) =
      AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ (({s⁻¹} : Finset K) * S) := by
    apply le_antisymm
    · obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup _ aux_sym_8036 fun a => b.1 (i a)
      rw [he]
      exact hU'.2.2.1 a ha
    · obtain ⟨a, ha, he⟩ := hU'.2.2.2.2 aux_sym_8036
      rw [he, aux_lem_611]
      exact_mod_cast Finset.le_sup (f := fun a => b.1 (i a)) ha
  have hmul := (aux_lem_11285 i (hU K ({s⁻¹} : Finset K) S).2 (aux_sym_7835 b.1)).1
  have aux_sym_3753 := ((hU K ({s⁻¹} : Finset K) S).1 ⟨Ω, i, aux_sym_7835 b.1⟩).2.2.2.1 s⁻¹
  rw [aux_lem_611] at aux_sym_3753
  have hpos : 0 < AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ S := by
    have := ((hU K S S).1 ⟨Ω, i, aux_sym_7835 b.1⟩).2.2.1 s hs
    rw [aux_lem_611] at this
    exact lt_of_lt_of_le (aux_lt_lem_1339 i b hs0) this
  rw [hsize, hcoe, hmul, aux_sym_3753, Real.log_mul (aux_lt_lem_1339 i b (inv_ne_zero hs0)).ne' hpos.ne']
  unfold aux_sym_6360
  ring

theorem aux_sym_5298 (hA : ValuationNormNnrealStruct) (hU : eventuallyFinsetDef) : auxDef_5085 := by
  intro K L Ω _ _ _ _ t ht i
  have hM := hA.mean L Ω t ht
  refine ⟨fun A f hf => ?_, fun S s hs hs0 => ⟨log_lem_20 hM hU i S ⟨s, hs, hs0⟩, ?_⟩⟩
  · obtain ⟨S, T, -, -, hS, hT, aux_sym_398⟩ := hf
    have he : (fun b : aux_sym_3292 L t => f ⟨Ω, i, aux_sym_7835 b.1⟩) = fun b =>
        Real.log (AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ S) - Real.log (AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ T) :=
      funext fun b => aux_lem_11285 i aux_sym_398 (aux_sym_7835 b.1)
    rw [he]
    exact hM.map₂ (fun x y => x - y) _ _ (sub_self 0) (log_lem_20 hM hU i S hS)
      (log_lem_20 hM hU i T hT)
  · have hs' : i s⁻¹ ≠ 0 := (map_ne_zero i).mpr (inv_ne_zero hs0)
    obtain ⟨hψ, h_step_43690⟩ := hM.product _ hs'
    have hφ : AuxNs46 fun b : aux_sym_3292 L t =>
        Real.log (AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ S) - aux_sym_6360 (b.1 (i s⁻¹)) :=
      hM.map₂ (fun x y => x - y) _ _ (sub_self 0) (log_lem_20 hM hU i S ⟨s, hs, hs0⟩) hψ
    have hsum : (fun b : aux_sym_3292 L t => Real.log (AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ S)) =
        (fun b : aux_sym_3292 L t => Real.log (AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ S) - aux_sym_6360 (b.1 (i s⁻¹))) +
          fun b => aux_sym_6360 (b.1 (i s⁻¹)) := by
      funext b
      simp
    rw [hsum, hM.fld_1035.add _ _ hφ hψ, h_step_43690, add_zero]
    unfold AuxNs727.ht
    congr 1
    funext b
    exact (log_finset_of_ring_hom_lem hU i b S hs hs0).symm

end IntermediateFieldValuationNs28

theorem aux_lem_29951 : auxDef_6448 := fun hA hU => IntermediateFieldValuationNs28.aux_sym_5298 hA hU

end aux_sym_5167.AuxNs6225.aux_sym_170
