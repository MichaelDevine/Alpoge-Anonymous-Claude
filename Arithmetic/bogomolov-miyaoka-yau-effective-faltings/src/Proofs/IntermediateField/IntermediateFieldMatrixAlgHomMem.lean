import Proofs.IntermediateField.IntermediateFieldValuationMatrix11

noncomputable section

namespace aux_sym_5167.AuxNs6225.Inter

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace AuxNs323

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : AuxNs5357 L}

theorem aux_decl_412 {g : F → ℝ} (h : AuxNs4922 g) {e : Ω} {z u : F} (k : ℤ) (m : Ω →₀ ℤ) (he : e ≠ 0) (hz : z ≠ 0)
    (hm : ∀ ξ ∈ m.support, z - algebraMap Ω F ξ ≠ 0) (hu : u ≠ 0) :
    g (e • (z ^ k * m.prod (fun ξ j => (z - algebraMap Ω F ξ) ^ j) * u)) =
      g (algebraMap Ω F e) + k * g z + ∑ ξ ∈ m.support, m ξ * g (z - algebraMap Ω F ξ) + g u := by
  have h1 : ∀ ξ ∈ m.support, (z - algebraMap Ω F ξ) ^ m ξ ≠ 0 := fun ξ hξ => zpow_ne_zero _ (hm ξ hξ)
  have h2 : m.prod (fun ξ j => (z - algebraMap Ω F ξ) ^ j) ≠ 0 := Finset.prod_ne_zero_iff.2 h1
  have h3 := mul_ne_zero (zpow_ne_zero k hz) h2
  rw [Algebra.smul_def, h _ _ ((map_ne_zero _).2 he) (mul_ne_zero h3 hu), h _ _ h3 hu, h _ _ (zpow_ne_zero k hz) h2,
    h.aux_lem_492 hz, Finsupp.prod, h.aux_decl_100 _ _ h1, Finset.sum_congr rfl fun ξ hξ => h.aux_lem_492 (hm ξ hξ) (m ξ)]
  ring

theorem transfer {R : Type} [CommRing R] (M : AuxStruct121 Ω F S) (β : S.aux_sym_10325) (m : Ω →₀ ℤ) (o : aux_sym_9762 Ω F → ℤ)
    (g : aux_sym_9762 Ω F → R) (g' : Ω → R) (hm : ∀ ξ ∈ m.support, ∃! x, M.Over x β ∧ x.val (M.par β) = ξ)
    (ho : ∀ x, M.Over x β → o x = m (x.val (M.par β)))
    (hg : ∀ x, M.Over x β → o x ≠ 0 → g x = g' (x.val (M.par β))) :
    ∑ᶠ (x) (_ : M.Over x β), (o x : R) * g x = ∑ ξ ∈ m.support, (m ξ : R) * g' ξ := by
  choose pt aux_sym_2202 huniq using hm
  rw [finsum_cond_eq_sum_of_cond_iff (fun x => (o x : R) * g x) (p := fun x => M.Over x β)
    (t := m.support.attach.image fun ξ => pt ξ.1 ξ.2), Finset.sum_image,
    ← Finset.sum_attach m.support]
  · refine Finset.sum_congr rfl fun ξ _ => ?_
    obtain ⟨h1, h2⟩ := aux_sym_2202 ξ.1 ξ.2
    have h3 := ho _ h1
    rw [h2] at h3
    rw [hg _ h1 (h3 ▸ Finsupp.mem_support_iff.1 ξ.2), h2, h3]
  · intro ξ _ aux_sym_444 _ h
    exact Subtype.ext ((aux_sym_2202 ξ.1 ξ.2).2.symm.trans ((congrArg (fun x => aux_sym_9762.val x (M.par β)) h).trans
      (aux_sym_2202 aux_sym_444.1 aux_sym_444.2).2))
  · intro x hx
    constructor
    · intro h
      have h0 : x.val (M.par β) ∈ m.support := by
        rw [Finsupp.mem_support_iff, ← ho x h]
        rintro h0
        simp [h0] at hx
      exact Finset.mem_image.2 ⟨⟨_, h0⟩, Finset.mem_attach _ _, (huniq _ h0 x ⟨h, rfl⟩).symm⟩
    · intro h
      obtain ⟨ξ, -, rfl⟩ := Finset.mem_image.1 h
      exact (aux_sym_2202 ξ.1 ξ.2).1

variable [AuxNs699 Ω F] {t : Ω}

theorem aux_decl_135 (k : AuxStruct41) (ht : AuxNs311 L t) (X : Frame Ω F) {b : aux_sym_3292 L t} {M : AuxStruct121 Ω F S} (hM : AuxNs4937 b.1 M)
    (β : S.aux_sym_10325) {f : F} (hf : f ≠ 0) : ∃ (ε : ℝ) (j : ℤ) (m : Ω →₀ ℤ), (β ∉ S.aux_decl_114 → j = 0) ∧
      (∀ ξ ∈ m.support, ∃! x, M.Over x β ∧ x.val (M.par β) = ξ) ∧
      (∀ x, M.Over x β → x.aux_sym_61 f = m (x.val (M.par β))) ∧ aux_sym_6360 (M.v β.1 f) = ε ∧
      (M.aux_sym_120 Ω β f : ℝ) = j + ∑ ξ ∈ m.support, (m ξ : ℝ) ∧
      (β ∈ S.aux_decl_114 → aux_sym_6360 (M.v (S.aux_sym_2786 β).1 f) = ε + j * M.aux_sym_272 β + ∑ ξ ∈ m.support, m ξ * aux_sym_6360 (b.1 ξ) ∧
        (M.aux_sym_120 Ω (S.aux_sym_2786 β) f : ℝ) = -j) ∧
      ∀ x, M.Over x β → x.aux_sym_61 f = 0 → aux_sym_6360 (b.1 (x.val f)) =
        ε + j * aux_sym_6360 (b.1 (x.val (M.par β))) + ∑ ξ ∈ m.support, m ξ * aux_sym_6360 (b.1 (x.val (M.par β) - ξ)) := by
  have hC := k.aux_sym_5632
  have hV := k.aux_decl_222 ht hM
  obtain ⟨e, j, m, u, he, hj, hm, hu, rfl, ho⟩ := k.loc.factor L Ω F t ht X b S M hM β f hf
  obtain ⟨-, c2, aux_sym_10146, -⟩ := k.loc.coord L Ω F t ht X b S M hM β
  obtain ⟨d1, d2, -⟩ := k.loc.clear L Ω F t ht X b S M hM β
  have hz : M.par β ≠ 0 := fun h => by simp [h] at aux_sym_10146
  have hξ : ∀ ξ ∈ m.support, M.par β - algebraMap Ω F ξ ≠ 0 := fun ξ hξ h => by
    have := (d1 ξ (hm ξ hξ)).1
    simp [h] at this
  have hu1 := hu.2 β (by simp)
  have aux_sym_8119 : AuxNs4922 fun a => (M.aux_sym_120 Ω β a : ℝ) := fun a a' ha ha' => by simp [hV.aux_sym_7718 β a a' ha ha']
  have s1 : ∀ a, M.v β.1 a = 1 → M.aux_sym_120 Ω β a = β.2.aux_sym_61 (M.red β.1 a) := fun a ha => by
    simpa using hV.aux_sym_7887 β a 1 (by simpa using ha)
  have e1 := aux_decl_412 aux_sym_8119 j m he hz hξ hu.aux_sym_356
  simp only [hV.aux_sym_5399 β e he, s1 _ aux_sym_10146, (hM.par β).2.1, s1 _ hu1.1,
    β.2.aux_eq_zero_lem_2154 hC hu1.2] at e1
  rw [Finset.sum_congr rfl (g := fun ξ => (m ξ : ℝ)) fun ξ hξ => by
    rw [s1 _ (d1 ξ (hm ξ hξ)).1, (d1 ξ (hm ξ hξ)).2.1, (hM.par β).2.1]; simp] at e1
  refine ⟨aux_sym_6360 (b.1 e), j, m, hj, fun ξ hξ => c2 ξ (hm ξ hξ), ho, ?_, by simpa using e1, fun hβ => ⟨?_, ?_⟩, ?_⟩
  · have := aux_decl_412 (of_valuation_nnreal_lem_12 (M.v β.1)) j m he hz hξ hu.aux_sym_356
    rw [Finset.sum_eq_zero fun ξ hξ => by rw [(d1 ξ (hm ξ hξ)).1, aux_sym_1385, mul_zero]] at this
    simpa [hM.ext, aux_sym_10146, hu1.1, aux_sym_1385] using this
  · have := aux_decl_412 (of_valuation_nnreal_lem_12 (M.v (S.aux_sym_2786 β).1)) j m he hz hξ hu.aux_sym_356
    rw [Finset.sum_congr rfl (g := fun ξ => (m ξ : ℝ) * aux_sym_6360 (b.1 ξ)) fun ξ hξ => by
      rw [(d1 ξ (hm ξ hξ)).2.2 hβ]] at this
    simpa [hM.ext, hu.aux_eq_lem_3950, aux_sym_1385, AuxStruct121.aux_sym_272] using this
  · have h1 := k.AuxNs336 ht hM β hf
    have h2 := transfer (R := ℤ) M β m _ (fun _ => 1) (fun _ => 1) (fun ξ hξ => c2 ξ (hm ξ hξ)) ho fun _ _ _ => rfl
    simp only [Int.cast_id, mul_one] at h2
    rw [h2, if_pos hβ] at h1
    have h3 := congrArg (Int.cast : ℤ → ℝ) h1
    push_cast at h3 e1
    linarith
  · intro x hx h0
    have hp : x.aux_decl_218 0 (M.par β) := (hM.par β).1.1 x hx
    rw [← eq_of_valuation_nnreal_lem_15 b.1 h0, aux_decl_412 (of_valuation_nnreal_lem_14 hC b.1 x) j m he hz hξ hu.aux_sym_356,
      eq_of_valuation_nnreal_lem_15 b.1 (hC.fld_124 Ω F x e he), x.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926,
      eq_of_valuation_nnreal_lem_15 b.1 (hu.1 x hx).1, AuxNs270.eq_of_valuation_nnreal_lem_24 b.1 (hu.1 x hx).2, aux_sym_1385, add_zero]
    congr 1
    · congr 1
      by_cases hβ : β ∈ S.aux_decl_114
      · rw [eq_of_valuation_nnreal_lem_15 b.1 (d2 hβ x hx)]
      · simp [hj hβ]
    · refine Finset.sum_congr rfl fun ξ h => ?_
      have aux_sym_6589 : x.val (M.par β - algebraMap Ω F ξ) = x.val (M.par β) - ξ := by
        rw [x.aux_lem_432 hC hp (x.aux_sym_1816 hC.fld_124 ξ), x.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926]
      have aux_sym_8036 : x.val (M.par β) - ξ ≠ 0 := fun h' => Finsupp.mem_support_iff.1 h (by
        rw [← sub_eq_zero.1 h', ← ho x hx, h0])
      rw [eq_of_valuation_nnreal_lem_15 b.1 ((x.aux_iff_lem_31 hC (hξ ξ h)
        (x.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 hp (x.aux_sym_1816 hC.fld_124 ξ))).1 (aux_sym_6589 ▸ aux_sym_8036)), aux_sym_6589]

end AuxNs323

theorem aux_sym_6725 : auxDef_5064 := by
  intro k L Ω F _ _ _ _ _ _ t ht X b S M hM β f f' hf hf' hd
  obtain ⟨ε, j, m, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7⟩ := AuxNs323.aux_decl_135 k ht X hM β hf
  obtain ⟨ε', j', m', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226, aux_sym_3940⟩ := AuxNs323.aux_decl_135 k ht X hM β hf'
  have hs : ∑ ξ ∈ m.support, (m ξ : ℝ) * ∑ aux_sym_444 ∈ m'.support, m' aux_sym_444 * aux_sym_6360 (b.1 (ξ - aux_sym_444)) =
      ∑ aux_sym_444 ∈ m'.support, (m' aux_sym_444 : ℝ) * ∑ ξ ∈ m.support, m ξ * aux_sym_6360 (b.1 (aux_sym_444 - ξ)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun aux_sym_444 _ => Finset.sum_congr rfl fun ξ _ => ?_
    rw [b.1.map_sub_swap]
    ring
  unfold aux_decl_871
  rw [AuxNs323.transfer M β m _ _ (fun ξ => ε' + j' * aux_sym_6360 (b.1 ξ) + ∑ aux_sym_444 ∈ m'.support, m' aux_sym_444 * aux_sym_6360 (b.1 (ξ - aux_sym_444))) a2 a3
      fun x hx h => aux_sym_3940 x hx ((hd x hx).resolve_left h),
    AuxNs323.transfer M β m' _ _ (fun ξ => ε + j * aux_sym_6360 (b.1 ξ) + ∑ aux_sym_444 ∈ m.support, m aux_sym_444 * aux_sym_6360 (b.1 (ξ - aux_sym_444))) aux_sym_6691 aux_sym_5404
      fun x hx h => a7 x hx ((hd x hx).resolve_right h), aux_sym_6438, aux_sym_9087, aux_sym_6135, aux_sym_7089]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_left_comm _ (j : ℝ), mul_left_comm _ (j' : ℝ),
    ← Finset.mul_sum, hs]
  by_cases hβ : β ∈ S.aux_decl_114
  · rw [if_pos hβ, if_pos hβ, (aux_sym_1912 hβ).1, (aux_sym_1912 hβ).2, (aux_sym_4226 hβ).1, (aux_sym_4226 hβ).2]
    ring
  · rw [if_neg hβ, if_neg hβ, a1 hβ, aux_sym_8407 hβ]
    push_cast
    ring

end aux_sym_5167.AuxNs6225.Inter
